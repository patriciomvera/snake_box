import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 127557442535506) (lf 57349)) (node (lf 88859811120682653817520134) (lf 100065222246416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14832771269) (lf 1135007169977679926) (lf 14832771269) (lf 14832771269)) (node (lf 13429734148749317144620) (lf 1004423676470984774) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 12617883818) (lf 8043645193033766928412) (lf 12617883818) (lf 12617883818)) (node (lf 51132995625029) (lf 8265123242996786741326) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 12616957964) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836931262867980292) (lf 11678277678) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 981877083783987240) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398294557) (lf 882786897200971796) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 11140382756) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736230924) (lf 16107724912) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 11677368366) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 14497079384) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 882796790993584166) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1204363) (lf 3178841) (lf 7674692309255023198258) (lf 1204363)) (node (lf 57727112241189) (lf 9298086833846011674640) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405666967755) (lf 8265105217603160948794) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584211023) (lf 1062963868517261392) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973575) (lf 107212048072720) (lf 1140973575) (lf 1140973575)) (node (lf 1071961176664260750) (lf 1008892084881096732) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426780905495) (lf 9298167937122211463254) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248887001) (lf 990907372917112844) (lf 17248887001) (lf 17248887001))) (node (node (lf 12282159251) (lf 138546787024931) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 819749693805723692) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218653) (lf 14965735460) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 13959299108) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 119859854393428) (lf 221199) (lf 221199)) (node (lf 581699) (lf 8265069182209072152622) (lf 581699) (lf 581699)) (node (lf 7047274535) (lf 1004410480989077554) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 8707755008982864412714) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3228003) (lf 990910671452045368) (lf 4630814725)) (node (lf 1400875) (lf 756690504942682140) (lf 1400875) (lf 1400875)) (node (lf 62127843434513) (lf 8265123235300205346880) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 936823494652755976) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 44531361882121) (lf 89620667334684) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376418857106) (lf 8043555127638289121320) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 122604673761288) (lf 53332287348821) (lf 53332287348821)) (node (lf 9298289549712696230074) (lf 107762072190996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 118757994446984) (lf 927843788759089210) (lf 118757994446984) (lf 118757994446984)) (node (lf 68723570860085) (lf 837764094328520748) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537232) (lf 12819152934) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 127550328602660) (lf 3187075) (lf 3187075))) (node (node (lf 1826959) (lf 1080987066810892384) (lf 1826959) (lf 1826959)) (node (lf 12027736550504854511682) (lf 105558753935412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454227497) (lf 118760074313784) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277113) (lf 15570108472) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 8707836088069808390212) (lf 13356032135)) (node (lf 8633859947400709554314) (lf 963856087936040988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 63228026200147) (lf 131955757547606) (lf 63228026200147) (lf 63228026200147)) (node (lf 7986896947) (lf 8117504215927661133832) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570224147) (lf 1134999476013858856) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 7084387486198430908456) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 14965735436) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050813) (lf 990873288056438804) (lf 17249050813) (lf 17249050813))) (node (node (lf 12550627467) (lf 107215269298240) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472891) (lf 123156845821996) (lf 139101174472891) (lf 139101174472891)) (node (lf 106994141370981130044981282) (lf 1826872) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 990910671452045348) (lf 3375377) (lf 3375377))) (node (node (lf 15100813457) (lf 8264898028930557345808) (lf 15100813457) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 131948912214068) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960523) (lf 891820491177246788) (lf 7449960523) (lf 7449960523)) (node (lf 3195205) (lf 127556503011396) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 90119) (lf 3490127) (lf 129756868477016) (lf 90119)) (node (lf 100616656707719) (lf 105562780467216) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062970472298791108) (lf 9298167919530025418806) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 16980484331) (lf 1004418179181199434) (lf 16980484331) (lf 16980484331))) (node (node (lf 13624369291) (lf 113260637044803) (lf 13624369291) (lf 13624369291)) (node (lf 15839232173) (lf 10469670940) (lf 15839232173) (lf 15839232173)) (node (lf 51133264076821) (lf 981902372551442516) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023607) (lf 13959299084) (lf 2023607) (lf 2023607))) (node (node (lf 83418980840616371454885892) (lf 105564055535668) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1405154423445291048) (lf 8265105207707556298792) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725987057693) (lf 1004418175557320724) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 936839987327189028) (lf 2105535) (lf 2105535))) (node (node (lf 121506840682645) (lf 16913031292) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564855) (lf 7600896323561772761134) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 14967079004) (lf 7047258149) (lf 7047258149)) (node (lf 3227941) (lf 8560172046994641551398) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3178845) (lf 945859281344233528) (lf 1597587)) (node (lf 31338833158153) (lf 1134986279256752144) (lf 31338833158153) (lf 31338833158153)) (node (lf 131405532717255) (lf 117660629778496) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 1062964968028889170) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 1080953530431176720) (lf 9731956875) (lf 9731956875)) (node (lf 32439284441139) (lf 9298140883638609985564) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441748167) (lf 105013293342740) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615675) (lf 801722100888141844) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 864791194952532022) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 927836086473228332) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 122608834625572) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 15570108452) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319063) (lf 131954482479188) (lf 1319063) (lf 1319063)) (node (lf 1630403) (lf 837769590141796404) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1004421476105519154) (lf 16040927463) (lf 16040927463)) (node (lf 3440943) (lf 107764085456946) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1105927) (lf 3211625) (lf 7748515319844572790844) (lf 1105927)) (node (lf 90068884532266470469812234) (lf 774704901304713244) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206735) (lf 9298239982621621616704) (lf 15101206735) (lf 15101206735)) (node (lf 132507192107217) (lf 97865662087176) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10035389081661512728584) (lf 981874339434151964) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339638579221) (lf 7600842277067709333544) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101272279) (lf 936823495659749384) (lf 15101272279) (lf 15101272279)) (node (lf 14020102025499227553852) (lf 120956211920916) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 3959660571) (lf 981886984287633466) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 105564659515436) (lf 35738221977645) (lf 35738221977645)) (node (lf 106390194929471083827036192) (lf 12819185706) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 990895278289027108) (lf 3293443) (lf 3293443))) (node (node (lf 6509830173) (lf 6862891436130552741904) (lf 6509830173) (lf 6509830173)) (node (lf 118211393151111) (lf 13825065012) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621357445551800360) (lf 882808887433527356) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3473723) (lf 114361826410556) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740061023700435124228) (lf 3219847) (lf 8707854109065387671632) (lf 9740061023700435124228)) (node (lf 33538124898341) (lf 6863008536317934354460) (lf 33538124898341) (lf 33538124898341)) (node (lf 63227757748243) (lf 138553095848026) (lf 63227757748243) (lf 63227757748243)) (node (lf 1990867) (lf 294924) (lf 1990867) (lf 1990867))) (node (node (lf 10403094675) (lf 837764099630121004) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 864783493069537320) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 122608834625548) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980484285) (lf 7748479269057321205780) (lf 16980484285) (lf 16980484285))) (node (node (lf 1286173) (lf 1135012670153392192) (lf 1286173) (lf 1286173)) (node (lf 106115557073053) (lf 963864884029325356) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876163) (lf 13154902084) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 6936741474914936373286) (lf 3522833) (lf 3522833))) (node (node (lf 319523) (lf 6862963493724590800912) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 1135026961187029044) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 936856481008582724) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 120959567364166) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3162451) (lf 846774590507515954) (lf 1138821)) (node (lf 6715398561535624495238) (lf 113259361976336) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 129757137682628) (lf 8043645209526441345082) (lf 129757137682628) (lf 129757137682628)) (node (lf 16980517101) (lf 1044946171204460618) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559941) (lf 89619861766160) (lf 15944059559941) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 138548935098396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12544200348022960848916) (lf 1080983764853276756) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577781943) (lf 15838576652) (lf 16577781943) (lf 16577781943))) (node (node (lf 85771907383428) (lf 5637570595) (lf 85771907383428) (lf 85771907383428)) (node (lf 67624059232299) (lf 8855446054063609479208) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492372788973043740) (lf 1044916484390510612) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023663) (lf 936842186350477348) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 981897979403911246) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601592) (lf 11677630510) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906709733) (lf 15839256684) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 11408965674) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 945863679390810168) (lf 1409359877)) (node (lf 10920940896786378440712) (lf 9298167898639304491024) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8781650092566125297862) (lf 138551351017536) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 1062972122102333528) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 89620667072540) (lf 11745222795) (lf 11745222795)) (node (lf 92487031319406406267060242) (lf 774711498374479912) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 135804116164807) (lf 105012487356424) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 945837291111481364) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805747849) (lf 107214598209590) (lf 10805747849) (lf 10805747849)) (node (lf 9224227823600260169882) (lf 1135001672419278892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 115461539381284) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 945853783786012708) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 1008923975214694486) (lf 1269911) (lf 1269911)) (node (lf 1459221260487139394) (lf 864793387331960884) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911047) (lf 1062947375842844722) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 129754318340146) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3244397) (lf 7969939299124273365052) (lf 9597689991)) (node (lf 102815948431499) (lf 8264916049926136627228) (lf 102815948431499) (lf 102815948431499)) (node (lf 132505178595473) (lf 131955220676686) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419347153) (lf 114358336749576) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 87970662170760) (lf 774711505823563816) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538930286629) (lf 92364614303784) (lf 33538930286629) (lf 33538930286629)) (node (lf 51133398278219) (lf 14965571596) (lf 51133398278219) (lf 51133398278219)) (node (lf 14020102025498287898684) (lf 7674647256766074994708) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 6107127819) (lf 12885426211) (lf 6107127819) (lf 6107127819)) (node (lf 68723839311917) (lf 8043645201829859950636) (lf 68723839311917) (lf 68723839311917)) (node (lf 8302034753247350751392) (lf 1004406082405629994) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 1044942872669356068) (lf 3211529) (lf 3211529))) (node (node (lf 1319069) (lf 702640712344371216) (lf 1319069) (lf 1319069)) (node (lf 1035941177349128326) (lf 15033172020) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145189) (lf 1004413780195098684) (lf 16175145189) (lf 16175145189)) (node (lf 3375425) (lf 127555966140476) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9731907717) (lf 3473789) (lf 9731907717) (lf 9731907717)) (node (lf 59927477723179) (lf 837755298235498524) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 963883575726997582) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 118753161674764) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 927836092177694764) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 11274977320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675162) (lf 129757338238988) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056891) (lf 8707745989688981749780) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 1335380) (lf 51129237020685) (lf 51129237020685)) (node (lf 864795044787617948) (lf 8043744281021662281772) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892547) (lf 14966898758) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 107763280150566) (lf 3326229) (lf 3326229))) (node (node (lf 1400995) (lf 783705503489703952) (lf 1400995) (lf 1400995)) (node (lf 129207314800843) (lf 864791189650931766) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 1004423676336767044) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 120959835799626) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 945853783786061874) (lf 1138823)) (node (lf 8486322024707295297670) (lf 131951059927056) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929465358) (lf 131953878499386) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676909) (lf 972891875097378896) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652997286160605194) (lf 10939924496) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 131403384971407) (lf 8265069172313467502620) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254355) (lf 1135039055815114836) (lf 65426915254355) (lf 65426915254355)) (node (lf 16577798361) (lf 936852081955274764) (lf 16577798361) (lf 16577798361))) (node (node (lf 1237139) (lf 117658683621428) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 6862972516317008347180) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853149) (lf 1564708) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 12616957988) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 117658683621460) (lf 270363) (lf 270363)) (node (lf 106115624304800) (lf 138550143057966) (lf 106115624304800) (lf 106115624304800)) (node (lf 15906676933) (lf 860290894866645042) (lf 15906676933) (lf 15906676933)) (node (lf 3424553) (lf 129753781469226) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 990900775847247928) (lf 2483134469)) (node (lf 127554691580040) (lf 6715371533333206204444) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092016033906830) (lf 1008911876090396736) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 74770548883464) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 10940022812) (lf 13892968591) (lf 13892968591)) (node (lf 133603213598867) (lf 94569274638376) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 860280996443275272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315707) (lf 8560036929110215540756) (lf 16846315707) (lf 16846315707))) (node (node (lf 87970997764232) (lf 1135007172595253302) (lf 87970997764232) (lf 87970997764232)) (node (lf 35738222026781) (lf 819749695819005996) (lf 35738222026781) (lf 35738222026781)) (node (lf 1843297) (lf 122610311200804) (lf 1843297) (lf 1843297)) (node (lf 17248952545) (lf 111055640920100) (lf 17248952545) (lf 17248952545))) (node (node (lf 1237135) (lf 1135024766928781398) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 1008908577555300404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15503777959) (lf 122608700391480) (lf 15503777959) (lf 15503777959)) (node (lf 3424565) (lf 13959299128) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208351879) (lf 3408241) (lf 7969939303522319876164) (lf 11208351879)) (node (lf 129205167055019) (lf 837755296490618908) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353681) (lf 15033172052) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731837136) (lf 129751499767816) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 936836693155233928) (lf 13087604776) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363464596172608782356) (lf 1134999473396023336) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 104575551798932480008470554) (lf 778252) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067180253) (lf 909808493555810324) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550643867) (lf 927847087293972544) (lf 12550643867) (lf 12550643867)) (node (lf 68723570810909) (lf 113261241024556) (lf 68723570810909) (lf 68723570810909)) (node (lf 843877) (lf 1062972119015325738) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 990906273405468708) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 6346436645261274316816) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 981897974504865844) (lf 58829979639883) (lf 58829979639883)) (node (lf 1925227) (lf 990895278490615868) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 114362363281476) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 9297996768450533867548) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089990970752647314) (lf 1135020364117213262) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16913416420) (lf 891806189405683724) (lf 16913416420) (lf 16913416420))) (node (node (lf 7748434236364146507923) (lf 981879287706239020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220161190) (lf 131952670539816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332555817045) (lf 14966489108) (lf 53332555817045) (lf 53332555817045)) (node (lf 1007727) (lf 8707809040083765051412) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 14631329882) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135011022429847708) (lf 8855419034664868462636) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925283) (lf 13960208464) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 120957419880486) (lf 3490077) (lf 3490077))) (node (node (lf 88255274414891845003001860) (lf 9664102416) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15906513099) (lf 131953610063926) (lf 15906513099) (lf 15906513099)) (node (lf 1941613) (lf 1062972120760156228) (lf 1941613) (lf 1941613)) (node (lf 3195211) (lf 127557308317776) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 90117) (lf 3359055) (lf 129756465823826) (lf 90117)) (node (lf 100617059377319) (lf 8264961079325340647440) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906513093) (lf 8265105215404137693238) (lf 15906513093) (lf 15906513093)) (node (lf 13429788191944845590572) (lf 1062972120894373958) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11476787339) (lf 89619861889040) (lf 11476787339) (lf 11476787339)) (node (lf 129754989961386) (lf 8265006121918684200988) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995624981) (lf 9298140911126400680014) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023667) (lf 13153894412) (lf 2023667) (lf 2023667))) (node (node (lf 10182981046450943836164) (lf 13087653934) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 1008898681950863400) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605853) (lf 909808494965243924) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 91263223513124) (lf 2105591) (lf 2105591))) (node (node (lf 103914386186389) (lf 16912449571) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 927837185984856110) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 14967046232) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 990883183661088806) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1335435) (lf 3359067) (lf 8117414167024857743410) (lf 1335435)) (node (lf 31338833174537) (lf 981863889644453904) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300559) (lf 9298167921729048674362) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584210991) (lf 1062972121565462608) (lf 7584210991) (lf 7584210991))) (node (node (lf 3154255887) (lf 963859940119330832) (lf 3154255887) (lf 3154255887)) (node (lf 1071961176664227982) (lf 1134992876326518812) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 103367511432038939215151174) (lf 8855446081551400173658) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140753999036632) (lf 1062968266563715084) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 14429642899) (lf 138549404860468) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 837764092583641132) (lf 103916399583387) (lf 103916399583387)) (node (lf 16980353181) (lf 122608163455012) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 14093533220) (lf 8658067521) (lf 8658067521))) (node (node (lf 778267) (lf 123156241842260) (lf 778267) (lf 778267)) (node (lf 614467) (lf 1135002771931168814) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 891817741525762098) (lf 7986798663) (lf 7986798663)) (node (lf 3391789) (lf 8707836073776157229098) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 1044956066809086008) (lf 10000343173)) (node (lf 32438747504683) (lf 7895963154052764991516) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192721) (lf 9298140903429819285568) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323209296) (lf 91268592222216) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 44532435656717) (lf 85767544659996) (lf 44532435656717) (lf 44532435656717)) (node (lf 8929061901273685835922) (lf 8264916056523206393896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549291054346977364) (lf 860290892048072712) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 2072701) (lf 114359142055956) (lf 2072701) (lf 2072701))) (node (node (lf 118757994430600) (lf 102265520816186) (lf 118757994430600) (lf 118757994430600)) (node (lf 33539064438813) (lf 8043618180232095678508) (lf 33539064438813) (lf 33539064438813)) (node (lf 106389051217826615441096736) (lf 14966636582) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3219847) (lf 129749620293668) (lf 3219847) (lf 3219847))) (node (node (lf 8191210140627507527822) (lf 1135030262339436640) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 963875879145439284) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 122610042732600) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359035) (lf 15838576696) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1122313) (lf 3252619) (lf 8707908145663846449220) (lf 1122313)) (node (lf 8633913990596238000266) (lf 1008892084880834588) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 50033483997203) (lf 138552827412566) (lf 50033483997203) (lf 50033483997203)) (node (lf 7718199347) (lf 8560226073697495678984) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 94568939159596) (lf 5570256915) (lf 5570256915)) (node (lf 31339772698647) (lf 102265856147496) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733439131) (lf 103360468844556) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 1062930883168108564) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111115) (lf 981890282822516800) (lf 14698111115) (lf 14698111115)) (node (lf 103916399599773) (lf 131952938975276) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 12819333180) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 1062968266563715108) (lf 3408145) (lf 3408145))) (node (node (lf 15101075617) (lf 8855193839290336739344) (lf 15101075617) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 138546787287092) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8255266891) (lf 1004411581708681284) (lf 8255266891) (lf 8255266891)) (node (lf 3227973) (lf 129755526299716) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 155655) (lf 3539279) (lf 127558113624156) (lf 155655)) (node (lf 127005875314855) (lf 864770298930003984) (lf 127005875314855) (lf 127005875314855)) (node (lf 120960239354052) (lf 105565599039546) (lf 120960239354052) (lf 120960239354052)) (node (lf 15906726061) (lf 972888576562495562) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624500363) (lf 734172510832263184) (lf 13624500363) (lf 13624500363)) (node (lf 1433647) (lf 119857237147676) (lf 1433647) (lf 1433647)) (node (lf 48933972254741) (lf 1008923970718318676) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880279) (lf 14496235532) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981059645553156100) (lf 1335348) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 1531963) (lf 8855401018067335692328) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 972858889748545556) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 1062940778772611108) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 113260637093966) (lf 121508719730837) (lf 121508719730837)) (node (lf 1564847) (lf 105564793733166) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 15570821224) (lf 7315693637) (lf 7315693637)) (node (lf 3260709) (lf 8560226090190170095654) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3277149) (lf 990895278289027128) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 8265105194513416765456) (lf 57728185999397) (lf 57728185999397)) (node (lf 113813078204559) (lf 119859653066816) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 1062972121699680338) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 9731956871) (lf 9731956871)) (node (lf 63225878454323) (lf 8855446047466539712540) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415315) (lf 122607492390962) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255332443) (lf 81367618846740) (lf 8255332443) (lf 8255332443))) (node (node (lf 10134659209) (lf 12215148598) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 94563637559340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 111057050353700) (lf 778331) (lf 778331)) (node (lf 2105597) (lf 15838576676) (lf 2105597) (lf 2105597))) (node (node (lf 1319055) (lf 138549404860500) (lf 1319055) (lf 1319055)) (node (lf 1663171) (lf 864791188308672564) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 1004423675128807474) (lf 16577798375) (lf 16577798375)) (node (lf 3457327) (lf 114361155321906) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3309929) (lf 7969876248729490063420) (lf 2617319431)) (node (lf 102816082665643) (lf 7084324429206577840156) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948559) (lf 13825114190) (lf 16174948559) (lf 16174948559)) (node (lf 132507192074449) (lf 9127264264) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389081661512712200) (lf 1008895937198424092) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 33538661834789) (lf 837761893560385576) (lf 33538661834789) (lf 33538661834789)) (node (lf 1777879) (lf 1004418174752014344) (lf 1777879) (lf 1777879)) (node (lf 14020102025499227422780) (lf 127553281785876) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 6107144219) (lf 1008908582051905594) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 7600923344060025405484) (lf 35738221977629) (lf 35738221977629)) (node (lf 123709890961617) (lf 14966669354) (lf 123709890961617) (lf 123709890961617)) (node (lf 3318163) (lf 1044938474622779428) (lf 3318163) (lf 3318163))) (node (node (lf 4362346513) (lf 7084252365015470014480) (lf 4362346513) (lf 4362346513)) (node (lf 127007486173319) (lf 688180) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621357445551783976) (lf 1004410481660166204) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3506491) (lf 115461338054716) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188972292462395396) (lf 3375485) (lf 8707836095766389784658) (lf 1188972292462395396)) (node (lf 24741897609229) (lf 819740899725983772) (lf 24741897609229) (lf 24741897609229)) (node (lf 102158438020456222141603906) (lf 131956428636256) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1990835) (lf 3758391308) (lf 1990835) (lf 1990835))) (node (node (lf 12013707411) (lf 864785697394393132) (lf 12013707411) (lf 12013707411)) (node (lf 65424633258023) (lf 8265006128515753967656) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407790235) (lf 122609103093772) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980353213) (lf 7969840197942238478356) (lf 16980353213) (lf 16980353213))) (node (node (lf 51129237069837) (lf 1135012667535679552) (lf 51129237069837) (lf 51129237069837)) (node (lf 139101174472877) (lf 981879282807242796) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876131) (lf 13154115652) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 97867675353126) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 7084324422609508073488) (lf 352291) (lf 352291)) (node (lf 15772377291) (lf 1135030259721961524) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 1004418178778546244) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 129755660517446) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 891810587452309554) (lf 1204357)) (node (lf 8486322024707362447522) (lf 9664364560) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129757137731780) (lf 8265006138411358617658) (lf 129757137731780) (lf 129757137731780)) (node (lf 139104396091565) (lf 1062972121162809418) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 24740957921293) (lf 819744752043212816) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142328850567594819598) (lf 927827290783072284) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12544200349672429617172) (lf 1135026961187029076) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577650871) (lf 107756703383564) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 10939433012) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 9298167911833444024360) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305051) (lf 1062930883168428052) (lf 15101305051) (lf 15101305051)) (node (lf 2023647) (lf 972870983906312228) (lf 2023647) (lf 2023647))) (node (node (lf 990895282853224602) (lf 1008919577168183374) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 96718788228421268288241696) (lf 117659421818926) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908965) (lf 15838576735) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 103365502009386) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 972885277557686328) (lf 2483101701)) (node (lf 128104447402121) (lf 9298239956233342550032) (lf 128104447402121) (lf 128104447402121)) (node (lf 8191291231262545068174) (lf 927847081992372288) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 1044956066809110620) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 819744752848519196) (lf 13892706443) (lf 13892706443)) (node (lf 102816619585683) (lf 6715389554328785485864) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116066455) (lf 122604673400840) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599003) (lf 972858889278357524) (lf 16980599003) (lf 16980599003))) (node (node (lf 14563942549) (lf 963870386754863158) (lf 14563942549) (lf 14563942549)) (node (lf 1548349) (lf 7084369473998944649260) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 122609640030244) (lf 1827035) (lf 1827035)) (node (lf 2105585) (lf 972875381952888868) (lf 2105585) (lf 2105585))) (node (node (lf 1269903) (lf 1008923977362178134) (lf 1269903) (lf 1269903)) (node (lf 1459212463387459588) (lf 12482723892) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16040911015) (lf 105015977410616) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 12616958008) (lf 3227955) (lf 3227955)))) (node (node (node (lf 10134560903) (lf 3342701) (lf 8117540273311982485564) (lf 10134560903)) (node (lf 129205167038635) (lf 783712100559470620) (lf 129205167038635) (lf 129205167038635)) (node (lf 16175079633) (lf 138552290541646) (lf 16175079633) (lf 16175079633)) (node (lf 9445818464107210014928) (lf 118756383326216) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 936836693155233928) (lf 837761900606865448) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 33538930286613) (lf 963862685005807656) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278171) (lf 105014769303564) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599021) (lf 7748434233061047418900) (lf 16980599021) (lf 16980599021))) (node (node (lf 6107389979) (lf 12886237248) (lf 6107389979) (lf 6107389979)) (node (lf 68723839311901) (lf 8265006130714777223212) (lf 68723839311901) (lf 68723839311901)) (node (lf 9445746397716005191840) (lf 891817740988891178) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 1062957271447273508) (lf 3293449) (lf 3293449))) (node (node (lf 10805813393) (lf 8264843985735028801552) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575395639430) (lf 16107044916) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 1004418178241675324) (lf 15638241449) (lf 15638241449)) (node (lf 3408193) (lf 129754989428796) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11342520453) (lf 3506557) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964941) (lf 7896044218846057807900) (lf 59926403964941) (lf 59926403964941)) (node (lf 1089990970954113218) (lf 981897974504915022) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 11140382732) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 94568939421740) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 117659019165736) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029609626) (lf 105013292859412) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 7969903248337021779988) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569877) (lf 1597524) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730668) (lf 8265105209906579554348) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892515) (lf 13557555274) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 114360350015526) (lf 3375389) (lf 3375389))) (node (node (lf 1466531) (lf 95667175669776) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 12214501430) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1044942878508122180) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 115462680232016) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 972875381952938034) (lf 1204359)) (node (lf 1384489) (lf 138548129792016) (lf 1384489) (lf 1384489)) (node (lf 100949364644900102929432590) (lf 138550948364346) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 990906280049344592) (lf 16980484269) (lf 16980484269))) (node (node (lf 9887652997285959254020) (lf 13087408144) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384938639) (lf 8855364982673246896156) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587159) (lf 8265123247394833252438) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105577) (lf 972880879511109644) (lf 2105577) (lf 2105577))) (node (node (lf 1237127) (lf 119857706909748) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 7084333445201925619756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766813) (lf 1826852) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 13153894436) (lf 1827007) (lf 1827007))) (node (node (lf 270351) (lf 117660831105108) (lf 270351) (lf 270351)) (node (lf 1153027620231151776) (lf 927837186387722286) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876165) (lf 846774592856358962) (lf 1876165) (lf 1876165)) (node (lf 3162411) (lf 6936777505910978658346) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 972888576092618808) (lf 4630618117)) (node (lf 127554691580040) (lf 6862945485923151052828) (lf 127554691580040) (lf 127554691580040)) (node (lf 1712209) (lf 1135012667535818816) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 81372987424776) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 13087506460) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 7600833269868454576168) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061472918) (lf 12818907144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250203) (lf 97866467393556) (lf 16846250203) (lf 16846250203))) (node (node (lf 972865490509791368) (lf 864793393975787578) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 68723839311931) (lf 8264961094718503436332) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555800657) (lf 127556167467044) (lf 53332555800657) (lf 53332555800657)) (node (lf 17248952513) (lf 114354578456612) (lf 17248952513) (lf 17248952513))) (node (node (lf 1564823) (lf 1008926174237950042) (lf 1564823) (lf 1564823)) (node (lf 125357547602052) (lf 1080966172666970164) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 122609103093816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 14093533240) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 8117513256112264724548) (lf 13355835527)) (node (lf 129205167022219) (lf 864776894657495068) (lf 129205167022219) (lf 129205167022219)) (node (lf 1080987069898670224) (lf 16107044948) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011731804368) (lf 846751500763332616) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114359947894920) (lf 981877088682983464) (lf 114359947894920) (lf 114359947894920)) (node (lf 11363464594523139899412) (lf 100066832859176) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 104576584825608357357961242) (lf 1826828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180221) (lf 936830091722686484) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14698127515) (lf 105558753935395) (lf 14698127515) (lf 14698127515)) (node (lf 68723570745373) (lf 11543412780) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 12819251250) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 1044949469739221028) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 756683905725431824) (lf 1581217) (lf 1581217)) (node (lf 50033081278475) (lf 1008919572671742004) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255283307) (lf 1004423675799896124) (lf 8255283307) (lf 8255283307)) (node (lf 3522881) (lf 115461874925636) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 105563585773596) (lf 59927477723149) (lf 59927477723149)) (node (lf 51133264076883) (lf 8043744299713359953998) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023543) (lf 972870983906312204) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1008900885470511148) (lf 1220629) (lf 1220629)) (node (lf 1107989974220161174) (lf 138549740404776) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 68725987057755) (lf 122605479067668) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 8117540251321749930004) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280084) (lf 15033720928) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898615964) (lf 9298140892434703007788) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1990851) (lf 13959422032) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 127554489745446) (lf 3522845) (lf 3522845))) (node (node (lf 88255274414894044026257412) (lf 79170474770448) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14832722117) (lf 138550679928886) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930667) (lf 936857586962661446) (lf 68727060930667) (lf 68727060930667)) (node (lf 3244363) (lf 129756331606096) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3408207) (lf 120960775323736) (lf 155653)) (node (lf 96218610196615) (lf 9297978747454954586128) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906611409) (lf 8265123229802647207990) (lf 15906611409) (lf 15906611409)) (node (lf 139104396091627) (lf 936859785985917002) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624270987) (lf 92369916026920) (lf 13624270987) (lf 13624270987)) (node (lf 15839109290) (lf 9298023790048298139676) (lf 15839109290) (lf 15839109290)) (node (lf 46734814781461) (lf 9298167932724164952142) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023655) (lf 13288128524) (lf 2023655) (lf 2023655))) (node (node (lf 10182981059645553156114) (lf 107214061338670) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 35737953558569) (lf 1134999473396285480) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057749) (lf 936853735786283028) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 882796790993436708) (lf 2105583) (lf 2105583))) (node (node (lf 121506572230805) (lf 16912769148) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 1135002771930906670) (lf 1581247) (lf 1581247)) (node (lf 7315726437) (lf 14765514844) (lf 7315726437) (lf 7315726437)) (node (lf 3178789) (lf 1044926379994841126) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597579) (lf 3391835) (lf 882808885621522488) (lf 1597579)) (node (lf 57728185999399) (lf 1008885487811330064) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967751) (lf 113262583201856) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 1004421478253002834) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301739535) (lf 981874338628845584) (lf 5301739535) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 8265105201110486532124) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103366625961301253300994070) (lf 9298167939321234718810) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056315) (lf 747678904554389524) (lf 2056315) (lf 2056315))) (node (node (lf 12282159239) (lf 138546787147828) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 864785690750517292) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232520860) (lf 107764957872164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657969249) (lf 14496235556) (lf 8657969249) (lf 8657969249))) (node (node (lf 86441664369572614215221262) (lf 123158389325908) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 680003) (lf 8265105211006091182126) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 1004413779524010034) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 11945836594) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3342691) (lf 1062970465587003448) (lf 13221568645)) (node (lf 58827831894059) (lf 8043537106642709839900) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271053890756686) (lf 8855446067257749012544) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132188991568) (lf 7674593206973476683784) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10035172900632860393480) (lf 107212853379100) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538930286643) (lf 8855211866882985787432) (lf 33538930286643) (lf 33538930286643)) (node (lf 189121973370964) (lf 846751503112175624) (lf 189121973370964) (lf 189121973370964)) (node (lf 68727732019293) (lf 115458653700116) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1269787) (lf 107214866645050) (lf 1269787) (lf 1269787)) (node (lf 68723570860077) (lf 8264979109117012951084) (lf 68723570860077) (lf 68723570860077)) (node (lf 106390194929471084095537184) (lf 1004406082137194534) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227907) (lf 936852081955274788) (lf 3227907) (lf 3227907))) (node (node (lf 2214830097) (lf 1135039058432458864) (lf 2214830097) (lf 2214830097)) (node (lf 12027736550504384708614) (lf 981890277923356724) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 122610311200824) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3391803) (lf 107764756545596) (lf 3391803) (lf 3391803)))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 8117504250012521594950) (lf 22541129293831)) (node (lf 8633913991695749628042) (lf 1080949679992504348) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026216531) (lf 123159932829786) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023667) (lf 9932275724) (lf 2023667) (lf 2023667))) (node (node (lf 5570453523) (lf 94562496708652) (lf 5570453523) (lf 5570453523)) (node (lf 65424767508519) (lf 8264979106917989695528) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003542139083) (lf 122608163454988) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224653501) (lf 7231970434992514236436) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698373275) (lf 1008911880586788928) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021037) (lf 138550008840236) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 12617244732) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 1062977062656868388) (lf 3457297) (lf 3457297))) (node (node (lf 1335331) (lf 774698304234946576) (lf 1335331) (lf 1335331)) (node (lf 14698537163) (lf 1008923970718318644) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 909834883244310596) (lf 7181262891) (lf 7181262891)) (node (lf 3260741) (lf 114362497499206) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 129757136912476) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 8265006115321614434320) (lf 127004935774343) (lf 127004935774343)) (node (lf 129756332376260) (lf 864793388674187322) (lf 129756332376260) (lf 129756332376260)) (node (lf 139104396091621) (lf 990902975072010314) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 909820593553129611) (lf 756694357259911184) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 25841409253391) (lf 123155772080156) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 1135024762163740756) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880247) (lf 14764703756) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 1597492) (lf 10537312403) (lf 10537312403)) (node (lf 33539064487979) (lf 8265123222106065813544) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839366271999406669852) (lf 1004421474092253204) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056431) (lf 11408850980) (lf 2056431) (lf 2056431))) (node (node (lf 846764701413228692) (lf 113262784577614) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 9298023799943902789678) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 15570108511) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 8560235097389424853030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3342685) (lf 1044938474622779448) (lf 1089541)) (node (lf 57727112224777) (lf 8265123208911926280208) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405532717199) (lf 123158187999296) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194287) (lf 990910671653404760) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 774708756574732316) (lf 11745239183) (lf 11745239183)) (node (lf 92487031301390908245950482) (lf 9298167905236374257692) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804250415303) (lf 122608163479612) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 882786895388770324) (lf 8255135803) (lf 8255135803))) (node (node (lf 14563860629) (lf 13087719478) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150620029082) (lf 981879282806980652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 122609103093796) (lf 778327) (lf 778327)) (node (lf 17249050865) (lf 882803388063301668) (lf 17249050865) (lf 17249050865))) (node (node (lf 1564833) (lf 138551552344148) (lf 1564833) (lf 1564833)) (node (lf 1728707) (lf 12214255668) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1044940128856637490) (lf 15638257863) (lf 15638257863)) (node (lf 3506479) (lf 118759201898546) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 7969903270327254335548) (lf 4764803079)) (node (lf 96218878664843) (lf 94568469331996) (lf 96218878664843) (lf 96218878664843)) (node (lf 14027448465) (lf 119860592590926) (lf 14027448465) (lf 14027448465)) (node (lf 141303419347177) (lf 103363220307976) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 114908697059465) (lf 1008913529384468508) (lf 114908697059465) (lf 114908697059465)) (node (lf 33538661834773) (lf 864783491727261736) (lf 33538661834773) (lf 33538661834773)) (node (lf 1843417) (lf 1004423672310235144) (lf 1843417) (lf 1843417)) (node (lf 114852675792889672121417788) (lf 129752305074196) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 1080966176089964602) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311925) (lf 864785692092792876) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890961569) (lf 860285396771553322) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326211) (lf 945863679390810148) (lf 3326211) (lf 3326211))) (node (node (lf 6509830161) (lf 85771570872336) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575865442498) (lf 14362001460) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175145191) (lf 1004411581171810364) (lf 16175145191) (lf 16175145191)) (node (lf 3522875) (lf 118759872987196) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9731907719) (lf 3391869) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964965) (lf 7084387479601361141788) (lf 59926403964965) (lf 59926403964965)) (node (lf 102157552558725185994768402) (lf 138553498501216) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 108856349065228) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 11544059948) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 9298023796645367906344) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956933029675210) (lf 122609640030220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104127525053) (lf 7748515297854340235284) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 51129505521677) (lf 13825761358) (lf 51129505521677) (lf 51129505521677)) (node (lf 139101174472861) (lf 1008900880974118956) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 14966882372) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 11140530214) (lf 3277077) (lf 3277077))) (node (node (lf 417827) (lf 94567664025616) (lf 417827) (lf 417827)) (node (lf 14698504331) (lf 8264979114614571089974) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 1004421477313478724) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 114362765934666) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 909824986230226994) (lf 1335429)) (node (lf 8486285992611741450374) (lf 119856431841296) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 9298023806540972556346) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 945870283775557712) (lf 16175177901) (lf 16175177901))) (node (node (lf 9887580933094851559428) (lf 837759150552727568) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 7896134290838605381660) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1080987063388209236) (lf 1761367) (lf 1761367)) (node (lf 2023657) (lf 108856349229068) (lf 2023657) (lf 2023657))) (node (node (lf 3691175955) (lf 5637693492) (lf 3691175955) (lf 3691175955)) (node (lf 67623924949035) (lf 783720896652492844) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 122606686879780) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023615) (lf 11945787428) (lf 2023615) (lf 2023615))) (node (node (lf 990895282651873428) (lf 1080977171206242382) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 11806492703664705601568) (lf 123156980039726) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15638241477) (lf 15839518828) (lf 15638241477) (lf 15638241477)) (node (lf 3309863) (lf 114360618450986) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 990899676335603768) (lf 4630585349)) (node (lf 11342758024) (lf 6346436651858344083484) (lf 11342758024) (lf 11342758024)) (node (lf 8781650092566125297806) (lf 9298086860234290741312) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 1062970465587028060) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 837759151358033948) (lf 11745222791) (lf 11745222791)) (node (lf 133603213631667) (lf 6862963506918730334248) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 105012487553032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980598971) (lf 1044916484390027284) (lf 16980598971) (lf 16980598971))) (node (node (lf 14563844233) (lf 1008906383028650038) (lf 14563844233) (lf 14563844233)) (node (lf 35738222026805) (lf 100067101294636) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 122610042732580) (lf 1827031) (lf 1827031)) (node (lf 2105569) (lf 103358120001572) (lf 2105569) (lf 2105569))) (node (node (lf 1564827) (lf 1080981569252753494) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 102260219002932) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16577781959) (lf 122608163455032) (lf 16577781959) (lf 16577781959)) (node (lf 3326259) (lf 13153894456) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 8707836083671761879100) (lf 11208302727)) (node (lf 129204227498123) (lf 6862972507520915324956) (lf 129204227498123) (lf 129204227498123)) (node (lf 15101206673) (lf 14362001492) (lf 15101206673) (lf 15101206673)) (node (lf 1153054011731837160) (lf 120955406614536) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 114358941237384) (lf 864783498371137576) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638464533) (lf 981877083783725096) (lf 31339638464533) (lf 31339638464533)) (node (lf 67626206978123) (lf 122606955347980) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599005) (lf 7969795161945964691476) (lf 16980599005) (lf 16980599005))) (node (node (lf 10537361555) (lf 12885450816) (lf 10537361555) (lf 10537361555)) (node (lf 33538661785629) (lf 8855301941074556616748) (lf 33538661785629) (lf 33538661785629)) (node (lf 9445746397716005126304) (lf 936853737262678058) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326217) (lf 1062958370958917668) (lf 3326217) (lf 3326217))) (node (node (lf 12953329821) (lf 8855139796094808195088) (lf 12953329821) (lf 12953329821)) (node (lf 8486466157489704943750) (lf 16912449588) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145129) (lf 972880879981101116) (lf 16175145129) (lf 16175145129)) (node (lf 3440961) (lf 108864805060676) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11342585993) (lf 3539325) (lf 11342585993) (lf 11342585993)) (node (lf 33538124849165) (lf 8264979100320919928860) (lf 33538124849165) (lf 33538124849165)) (node (lf 981902380672499858) (lf 1008919572671791182) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2072819) (lf 91263223513100) (lf 2072819) (lf 2072819))) (node (node (lf 14161240211) (lf 107213927120940) (lf 14161240211) (lf 14161240211)) (node (lf 135801968418983) (lf 119858042454056) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 81370236092436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056863) (lf 8117504222524730900500) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569869) (lf 14362894422) (lf 51131384569869) (lf 51131384569869)) (node (lf 1135012671898730652) (lf 8855401020266358947884) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 13556768842) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 115459861659686) (lf 3391773) (lf 3391773))) (node (node (lf 29140078370853) (lf 837748699420852240) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027415749) (lf 117659958689846) (lf 14027415749) (lf 14027415749)) (node (lf 16846250155) (lf 1044942872669577284) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 118761215164496) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 990889780730855474) (lf 1335431)) (node (lf 31338833174565) (lf 927820693713305616) (lf 31338833174565) (lf 31338833174565)) (node (lf 100949364644899552838074382) (lf 7896134307331279798330) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9298240007368016167084) (lf 990906273606893648) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997286160605188) (lf 927831143100301328) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 855780147877691534) (lf 963856087936303132) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426915254343) (lf 9298140915524447191126) (lf 65426915254343) (lf 65426915254343)) (node (lf 2105561) (lf 1062958370958917644) (lf 2105561) (lf 2105561))) (node (node (lf 1499287) (lf 123156241842228) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 95669054717996) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980386013) (lf 122607492284452) (lf 16980386013) (lf 16980386013)) (node (lf 9445859000902036996286) (lf 13288128548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778273) (lf 119852807913507) (lf 778273) (lf 778273)) (node (lf 140750441922720) (lf 7896134300734210031662) (lf 140750441922720) (lf 140750441922720)) (node (lf 1892455) (lf 1004406082942500914) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 846770192461004842) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 972892974139195448) (lf 2483200005)) (node (lf 127554691580040) (lf 7084306414808068325404) (lf 127554691580040) (lf 127554691580040)) (node (lf 62128917192783) (lf 8265105220901695832128) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 9127100424) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187857) (lf 927831143905607708) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322978) (lf 774711500521963560) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 14966390792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250171) (lf 9932570644) (lf 16846250171) (lf 16846250171))) (node (node (lf 118757994446996) (lf 12483584058) (lf 118757994446996) (lf 118757994446996)) (node (lf 33539064504365) (lf 7084387488397454164012) (lf 33539064504365) (lf 33539064504365)) (node (lf 70925010280529) (lf 127550328922148) (lf 70925010280529) (lf 70925010280529)) (node (lf 17248821441) (lf 118753161838628) (lf 17248821441) (lf 17248821441))) (node (node (lf 1826967) (lf 1080983768276009050) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1135009369000722484) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 115461539381304) (lf 1908841) (lf 1908841)) (node (lf 3178809) (lf 14496235576) (lf 3178809) (lf 3178809)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 8707809066472044118084) (lf 11208417415)) (node (lf 6862972516324592599178) (lf 10469408796) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 16912449620) (lf 1728595) (lf 1728595)) (node (lf 1153054011597586640) (lf 990866690986672136) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3422724115) (lf 1008898686447255592) (lf 3422724115) (lf 3422724115)) (node (lf 11363464596172608667668) (lf 819747496795750440) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 104576584825608357357895706) (lf 122607492284428) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249050861) (lf 945837291111645204) (lf 17249050861) (lf 17249050861))) (node (node (lf 12550627475) (lf 105564055699520) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187757) (lf 117659287601196) (lf 106115557187757) (lf 106115557187757)) (node (lf 942183) (lf 14966734898) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 972892974139195428) (lf 3293453) (lf 3293453))) (node (node (lf 1843361) (lf 92368640737296) (lf 1843361) (lf 1843361)) (node (lf 12175328519692063694914) (lf 119852807913524) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7315742795) (lf 1044940129527726140) (lf 7315742795) (lf 7315742795)) (node (lf 3547567) (lf 118760409858116) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3473791) (lf 5033271307) (lf 5033271307)) (node (lf 11068532865973856059404) (lf 864776895999770652) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933972369477) (lf 8265105228598277226574) (lf 48933972369477) (lf 48933972369477)) (node (lf 7986896983) (lf 11945787404) (lf 7986896983) (lf 7986896983))) (node (node (lf 29139004465171) (lf 1080958479508570156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107989974220062870) (lf 8265069178910537269288) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332555816989) (lf 846758100181942292) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 8707836061681529323540) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736280076) (lf 15033983072) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 8855446056262632734764) (lf 532543) (lf 532543)) (node (lf 1990819) (lf 14966980688) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 129753513033766) (lf 3359007) (lf 3359007))) (node (node (lf 1368103) (lf 1134986279256490000) (lf 1368103) (lf 1368103)) (node (lf 15906463941) (lf 981884780365381686) (lf 15906463941) (lf 15906463941)) (node (lf 68727060930661) (lf 1004417079401119814) (lf 68727060930661) (lf 68727060930661)) (node (lf 3260747) (lf 118761349382226) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 548869) (lf 3457359) (lf 127557845188696) (lf 548869)) (node (lf 127005338443943) (lf 8264979093723850162192) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 9298140897932261146678) (lf 15906611397) (lf 15906611397)) (node (lf 16175177963) (lf 936859779543466058) (lf 16175177963) (lf 16175177963))) (node (node (lf 11476885643) (lf 102265520676922) (lf 11476885643) (lf 11476885643)) (node (lf 129754989961386) (lf 113260167282716) (lf 129754989961386) (lf 129754989961386)) (node (lf 51133264076869) (lf 9298239990318203011150) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023639) (lf 13556596748) (lf 2023639) (lf 2023639))) (node (node (lf 10182981059645083369476) (lf 102265520603188) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35737953542185) (lf 8043744278822639026216) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555767837) (lf 936830092729516052) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 891803990382395428) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730843) (lf 16912449603) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 7600878309163263246382) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 14764728412) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 7674692302657953431590) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3490139) (lf 891816085010481208) (lf 1335443)) (node (lf 57727112241161) (lf 1080943082922999824) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967695) (lf 12885590080) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194347) (lf 1004423677276291154) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 1008895936393117712) (lf 5301985295) (lf 5301985295)) (node (lf 1466419) (lf 8265123215508996046876) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 9298240000213807661152) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8389615707) (lf 9932406804) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 837769597188259894) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 11543150636) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 122608700391460) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 14764703780) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319067) (lf 131952334995540) (lf 1319067) (lf 1319067)) (node (lf 1614019) (lf 9298140893534214635566) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1004418177570586674) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 103366038880306) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 7305793462074738245692) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 8264898035527627112476) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1513271052884099088) (lf 9298167925027583557696) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192107241) (lf 93467615510536) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10035389081661512728588) (lf 963859940924637212) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339638579237) (lf 9297933724652820332584) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272279) (lf 882810539452432392) (lf 15101272279) (lf 15101272279)) (node (lf 14020102025499227553884) (lf 118757188632596) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1946378259) (lf 963872585778118714) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 9297996777246626889772) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095471648) (lf 1062972118746890278) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 972880879511109668) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 702640710196887568) (lf 4362346525) (lf 4362346525)) (node (lf 127008023109831) (lf 1008911876090232884) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621353597059760168) (lf 129757338239032) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3440955) (lf 108864268189756) (lf 3440955) (lf 3440955)))) (node (node (node (lf 22541129293829) (lf 3187075) (lf 8560280156475442823248) (lf 22541129293829)) (node (lf 1417261) (lf 1134992876326256668) (lf 1417261) (lf 1417261)) (node (lf 50033618214931) (lf 131956025983066) (lf 50033618214931) (lf 50033618214931)) (node (lf 2056435) (lf 936830091722391564) (lf 2056435) (lf 2056435))) (node (node (lf 10134659219) (lf 819749701120606252) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508503) (lf 105564391079976) (lf 65424767508503) (lf 65424767508503)) (node (lf 121510733373595) (lf 122608700391436) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980484317) (lf 7674692292762348781588) (lf 16980484317) (lf 16980484317))) (node (node (lf 8043618171440365453450) (lf 1135012667535654947) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100906021021) (lf 8265069181109560524844) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 14966816828) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 93469628776486) (lf 3490065) (lf 3490065))) (node (node (lf 303139) (lf 6715389541134645952528) (lf 303139) (lf 303139)) (node (lf 15772278987) (lf 1008926169741606964) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 1004413780731969604) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 118760544075846) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 129757942218856) (lf 1106053)) (node (lf 127005875364007) (lf 9298023783451228373008) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137731786) (lf 7896071256936496496698) (lf 129757137731786) (lf 129757137731786)) (node (lf 16175177957) (lf 1004423676739420234) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559947) (lf 774708755769425936) (lf 15944059559947) (lf 15944059559947)) (node (lf 61026049810471) (lf 131951865233436) (lf 61026049810471) (lf 61026049810471)) (node (lf 12544200349672429731908) (lf 1008926169741606996) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577781975) (lf 15570108428) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 113260637044788) (lf 10537312389) (lf 10537312389)) (node (lf 33539064422427) (lf 9298140890235679752232) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492374438441861148) (lf 990873288258060308) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056415) (lf 891806189405683748) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 963883580894396494) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11806208975238779568160) (lf 113261375242286) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6778560549) (lf 15571083368) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 8707908129171172032550) (lf 3326245) (lf 3326245)))) (node (node (node (lf 872488965) (lf 3318163) (lf 1062952873400696888) (lf 872488965)) (node (lf 57728185999369) (lf 9298140877041540218896) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 131954281152576) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 1004423677678944344) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 878296495806578716) (lf 13892722831) (lf 13892722831)) (node (lf 92487031319405306755432466) (lf 6420241649148895789096) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441649815) (lf 105015977697340) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 936830091722522644) (lf 16980599027) (lf 16980599027))) (node (node (lf 14563860617) (lf 927841589735833654) (lf 14563860617) (lf 14563860617)) (node (lf 9224227824150619963546) (lf 1008900880973856812) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 114355585286180) (lf 778319) (lf 778319)) (node (lf 17249050849) (lf 936846584397053988) (lf 17249050849) (lf 17249050849))) (node (node (lf 1826977) (lf 981902377450422358) (lf 1826977) (lf 1826977)) (node (lf 1613893) (lf 100061195714612) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 1044932977064927282) (lf 15638257831) (lf 15638257831)) (node (lf 3522863) (lf 120958225186866) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4765048839) (lf 3195245) (lf 8117504244514963456060) (lf 4765048839)) (node (lf 129204361732267) (lf 774704903452196892) (lf 129204361732267) (lf 129204361732267)) (node (lf 132506252353743) (lf 123159127523406) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057856721) (lf 107761266884616) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 114909770817673) (lf 1134996726765027356) (lf 114909770817673) (lf 114909770817673)) (node (lf 29140480991253) (lf 11274715176) (lf 29140480991253) (lf 29140480991253)) (node (lf 1794139) (lf 1062954524547579912) (lf 1794139) (lf 1794139)) (node (lf 14020088513050138345532) (lf 7231925398996240449556) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 6107127827) (lf 1135009371618508858) (lf 6107127827) (lf 6107127827)) (node (lf 35738221912093) (lf 7896071249239915102252) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005191888) (lf 105014769418282) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3350935) (lf 972885277557686308) (lf 3350935) (lf 3350935))) (node (node (lf 6510092321) (lf 7600761199080276983824) (lf 6510092321) (lf 6510092321)) (node (lf 963883583311200390) (lf 14630469684) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257833) (lf 909830485197799484) (lf 15638257833) (lf 15638257833)) (node (lf 3350935) (lf 120958896275516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520455) (lf 3416479) (lf 11342520455) (lf 11342520455)) (node (lf 33538124898317) (lf 102265050841116) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438002440724053245970) (lf 138554572243056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 114354578292748) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 13087637548) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 113260972589096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191345281055680184474) (lf 122610042732556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 8117450179329202356244) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 33537050976269) (lf 13826023502) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 1135001672419541036) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990887) (lf 13289119814) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 103365233573926) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 8264916043329066860560) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 105565330604086) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 990899676537126980) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 118760812511306) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 936846584397103154) (lf 1597573)) (node (lf 8486322021408760414342) (lf 123154966773776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 12482936890) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484325) (lf 945870277333106768) (lf 16980484325) (lf 16980484325))) (node (node (lf 9887652990688889487364) (lf 864780748316999696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 8043708243428550230044) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 1135030259721961556) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023641) (lf 127550328602636) (lf 2023641) (lf 2023641))) (node (node (lf 5838921751) (lf 13086916660) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 6715398563727063498796) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353243) (lf 122606955348004) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 458788) (lf 1958111) (lf 1958111))) (node (node (lf 990895282853224596) (lf 1135020366734786638) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 11806492703664705568800) (lf 131953073193006) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1941733) (lf 122607492333618) (lf 1941733) (lf 1941733)) (node (lf 3326247) (lf 120957688315946) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1044942872669356088) (lf 1409392645)) (node (lf 15570641062) (lf 756690502795198492) (lf 15570641062) (lf 15570641062)) (node (lf 8781650092566125265038) (lf 981890277923520576) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 9126903816) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 864780749122306076) (lf 13892706439) (lf 13892706439)) (node (lf 133602945163411) (lf 7084324435803647606824) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 122604673597448) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315739) (lf 91269397528596) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563942537) (lf 1080963977066709046) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026797) (lf 7600878308063751618604) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 120952655151140) (lf 1827023) (lf 1827023)) (node (lf 2105537) (lf 107756703383588) (lf 2105537) (lf 2105537))) (node (node (lf 1826971) (lf 1135024764781297750) (lf 1826971) (lf 1826971)) (node (lf 11953940565910645915652) (lf 963872580610506804) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 107764957872184) (lf 16577781927) (lf 16577781927)) (node (lf 3391797) (lf 13556596792) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355786375) (lf 3375473) (lf 7969903274725300846660) (lf 13355786375)) (node (lf 102816082649227) (lf 95667980976156) (lf 102816082649227) (lf 102816082649227)) (node (lf 16174948497) (lf 14630469716) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587536) (lf 127552476479496) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 114359947894926) (lf 11275624488) (lf 114359947894926) (lf 114359947894926)) (node (lf 33538661720085) (lf 1008898681950601256) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133398212635) (lf 1564684) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598973) (lf 882786895388934164) (lf 16980598973) (lf 16980598973))) (node (node (lf 10537361547) (lf 13087801408) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810925) (lf 9298023798844391161900) (lf 68723570810925) (lf 68723570810925)) (node (lf 9445746397715736690848) (lf 1004423674591936554) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3178765) (lf 972888576092618788) (lf 3178765) (lf 3178765))) (node (node (lf 15100813469) (lf 9297861653864642740240) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 113255335444532) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 1004421476776607804) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3473729) (lf 111063828348996) (lf 3473729) (lf 3473729)))) (node (node (node (lf 756683911430455428) (lf 3359103) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723173) (lf 8855274910680699322396) (lf 59927477723173) (lf 59927477723173)) (node (lf 1089988771729391762) (lf 1080977167783460942) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2072805) (lf 11408850956) (lf 2072805) (lf 2072805))) (node (node (lf 14161436819) (lf 963864889196724268) (lf 14161436819) (lf 14161436819)) (node (lf 855784546461073558) (lf 123156577386536) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810525) (lf 122605478903828) (lf 1810525) (lf 1810525)) (node (lf 1007735) (lf 8117513229723985657876) (lf 1007735) (lf 1007735))) (node (node (lf 85835946946058649289785356) (lf 14631067738) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9298023808194401632412) (lf 8265123224305089069100) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1925315) (lf 14966931530) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 118758396592166) (lf 3473693) (lf 3473693))) (node (node (lf 88255274378863047984037892) (lf 864770297587728400) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832771275) (lf 123157516910646) (lf 14832771275) (lf 14832771275)) (node (lf 15772246187) (lf 1062957271447494724) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 120960238452816) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1062947375842525234) (lf 1597575)) (node (lf 22542605918217) (lf 8265069165716397735952) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912858300615) (lf 1135009369000935482) (lf 114912858300615) (lf 114912858300615)) (node (lf 1957999) (lf 1044949469739343952) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 89619862028304) (lf 1171471) (lf 1171471)) (node (lf 1071961176664260774) (lf 981870486714220572) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48934106488855) (lf 8855446079352376918102) (lf 48934106488855) (lf 48934106488855)) (node (lf 1908953) (lf 990906273405468684) (lf 1908953) (lf 1908953))) (node (node (lf 1761431) (lf 123158389325876) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 8264925065921484406828) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101304989) (lf 12818251812) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 13556596772) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 119857706909780) (lf 221207) (lf 221207)) (node (lf 565315) (lf 8043708253324154880046) (lf 565315) (lf 565315)) (node (lf 7047274567) (lf 882810542271004722) (lf 7047274567) (lf 7047274567)) (node (lf 3309867) (lf 7674692304856976687146) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 990907372917112888) (lf 4630683653)) (node (lf 15570641032) (lf 92369446043676) (lf 15570641032) (lf 15570641032)) (node (lf 53331750412305) (lf 9298122889031309770816) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 846751500763168776) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 44531361898509) (lf 85767544397852) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089971177395601554) (lf 7895981175048344272936) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 860285394489851912) (lf 1777753) (lf 1777753)) (node (lf 16846119099) (lf 103364025614356) (lf 16846119099) (lf 16846119099))) (node (node (lf 118757323341960) (lf 13087752250) (lf 118757323341960) (lf 118757323341960)) (node (lf 33539064504349) (lf 102266124582956) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332287299617) (lf 129757338239012) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162371) (lf 120952453529636) (lf 3162371) (lf 3162371))) (node (node (lf 1564815) (lf 1135026963804553306) (lf 1564815) (lf 1564815)) (node (lf 47834057990151) (lf 12885426228) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129454243881) (lf 122609640030264) (lf 62129454243881) (lf 62129454243881)) (node (lf 3211577) (lf 14764703800) (lf 3211577) (lf 3211577)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 8117540277710028996676) (lf 13355901063)) (node (lf 8633913991695816810658) (lf 85767544537116) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 50033618231379) (lf 123159664394326) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 8560136001704948105224) (lf 7986896979) (lf 7986896979))) (node (node (lf 5570207763) (lf 1080956280485314600) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 8264961092519480180776) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 12818251788) (lf 121510733439179) (lf 121510733439179)) (node (lf 17249050845) (lf 972858889278521364) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698111123) (lf 105558753960000) (lf 14698111123) (lf 14698111123)) (node (lf 106115557187741) (lf 119858310889516) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 1564728) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 1044950569250865188) (lf 3326221) (lf 3326221))) (node (node (lf 12953329809) (lf 7600815242275805528080) (lf 12953329809) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 123151745450036) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315742763) (lf 1062952873400983612) (lf 7315742763) (lf 7315742763)) (node (lf 3178821) (lf 120959433146436) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (node (lf 130304812884139) (lf 7896071240443822080028) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933972369429) (lf 9298122896727891165262) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896951) (lf 458764) (lf 7986896951) (lf 7986896951))) (node (node (lf 46732801187861) (lf 1135001675037114412) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 8855364989270316662824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 1004406080929234964) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 765703198936973348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663780156267462668) (lf 16107462768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 9298167914032467279916) (lf 516155) (lf 516155)) (node (lf 1597603) (lf 14966997074) (lf 1597603) (lf 1597603)) (node (lf 3408159) (lf 846767993437749286) (lf 3408159) (lf 3408159))) (node (node (lf 30239724216359) (lf 6863008529720864587792) (lf 30239724216359) (lf 30239724216359)) (node (lf 15906611403) (lf 1008906378532257846) (lf 15906611403) (lf 15906611403)) (node (lf 68727060930605) (lf 1004418178912763974) (lf 68727060930605) (lf 68727060930605)) (node (lf 3293515) (lf 120960372670546) (lf 3293515) (lf 3293515)))))))
set_option maxRecDepth 524288 in
private def p29468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14c42a8454f8a62153a2aac5310aa945c61d49198a2bf0eb48af513f83e244fa2bfc57f22e144760ea911ca18314d486050e783e6439a864c389219146ae316865a81b3036402c82148543084410b85b305411dfe3bf81a4a353060c0e151a7807e0eda8d2c1092117422c1db479990ca1e623ddc8650f75468e3168654a34305640c6439b83aa0e6a8cfc1db0735467602c91970429466e302860d0b010a6e38e829b0385466603085b907a9465e05a80b100550ede1cf83b6a32b15c400f8214a3270e24344811d05f5464629487290a89463e7648fcf02de3a328c6c339231511de1d68476a317141c8ba50b1871602b48585189829205ea8c3c1630152070a8c2c1c9107a05ec3bdc7dd0ef545d60e79174a307054c356845f09b546060ec8138a2ff1ad41954179a1fe05e22a4c5290a910eee02283baa2fb18a43138580a2f70e2408e82f6a2f30e7c01f810721160eda23bc67301ee11da8bbc72d21d645742c051758a521ca42a290f5072913660a5845f09b145ce1d585f70b0145c62b8801f042d0cb61c3832ca2df069c0d881388f431f3c3d0516d835e06f409c516ba2b645a60e881b10321459e0768478a2cb4594240847b1e9d45967ae84871e99458e69c8d3308f634d28b0c055042d457e299853508e545762db85b30e390ab60f682aca2b7074409c515984f639a28abc3ad01da11da8aac6b5065943ae39690eaa2a70eb423b51518b3e01342e3806b229f212c3a9c82f0ea545360ec8140a297047417e5149875216b41e850a583de16bc10947a5a14a1e928a3c0a3052519862d2866105d61584100874f108945160e983670a464502197c387065d450e1c386b5065d45060ac8192a27f17dc0458262a27b074c06b42a387160a8a89dc38503aa0e6289cc5870b8d44de14f91358c6a18c42c044c5892e13121d9c39f076544ce0f5807b04911e6e139879a873b1cf41ce442187e6108420951318e161c04351512f8e3e1b2a896c11f097144ae1c386670cd60cc2894c03b0771449e0d381b1027544960f5808104910ee62c583b88f37162c2ef839f03d601ec01d82490f360ee23f3c82f0fcd448e0d381b1028142fe85f81068edf20bc3b7508b8fd21dc63e78770908315b42b786c08f3b16e4845479381fe05ea3b2c7310ddd045622181cd0e4a14a4311838301460c2c418883710f221743be87a510ee1d9442d91210526031c06486410c8609042d0804b00f600bc2ef858504921e7c3ce882f10c61d244208793001a158410081150cfe069437f81450d4a0cba890c6230706028c148485990da21bc42c511f815a035a88ec36d22371cc41cd51198c4617fc32051178a521c942218546a22b077c1cd5113873e162c1da47b18d5e1cac38e4143875214dc29a83d481b7219c3d840d581b606ac06a413f827e06a40a142ef87020bba3a8c7510fc143c61be90f0a22300d41da510f8fa2443643c87a4a21720cc3bac86f0ee9442608f81408d5f1ac43578580a20f3c847b9821f1ca144162f78638842b07bc10a508b83de422a881c3850e6e0e72880c385073943fe0d080c6a1fb1acc28d86eea1f7052c26e50f98c46190a21ac537017210d287bc529039e43c42a390f58fb220e641d8838a1e70e0418290f1839e0e5a877c6ad02a60c62876c3870d7a43ae313871ca1d314cc1c386bf0e39439e33980f7057d065e33286850b0106560ca81a7032d43462b090d10c0543962c481f8a1c7169c02783c480d307dc03490e18f0e1d464348750a1bf18b432c50dd809a01aa3a1c7e1009a1d0c3a8806aa1b71ad438e50d990a21e2286bc22d03ed435601780c1012d434e2b090d1909a219c41f50cf83ce00e413c81faa19b1774300476d83a204f23a3c7e50e8e1db408150cb8646070a863c7e310a3218c428479ba18e1e6a864c69302520bea3fbc7f7218f219c3ef50c58fee219c3c250c3826204ac0e150c18d2604a425c50bf8f1642f642a876ca177026c85cc7f710ce1d5a85bc6950d361c7285ac44b216718ac32c50b18c5a0a8a857c6b309e1155e29885568cbb1a64350871c8caf195c382865ca15b177430140e781d2039c0e144358c6e10d2855c38b054142a629b8637087142060f990808f2f14dc21a474f8e9e1e5a3f9c82f0fe5429e37f864310ee429643c88568fd7219c3fb47418e821faa851c8670f351fb63f687f8a13f177c84f4815823e070a003c7471029000600380010b3e0f0a850c5c710931d0c42447ed8e861fb284fc84d0c05427630187ff8fee219c426429d87160a723a5c74b0ffd1e4643387908f7b1e4443387bca1370e9c1dd47b38f66218c3ce40cb8196426641b909790ba1d9284ac125024200aa849c11b023200aa1cdc38507354246359815b09e1423e05180c8a11b19642c8865aa117018410b50898a66112c1f28434a10f0d7c0ea839a872b0df41ca508581d60afa062c0930189420e73b82791f3130467348f2b04e63c325a1cc1106920cd45a18b4509f22d02608d08318220cf45a884f916a5304660984f91821420e5a6833d18194206075866b057d41fe0d481b1032541f60e8811d028141ee0f7801f0ae2086283cc1ab0366064a0fbc1e703ed41de0f7856f056a086283acfd30c7a3f42839d02d0c7a40ba838c05900ba070a77bc47d090e3bda837c27104ee3c32836c1cf0725) (ReplayFast.packedGroup 6 0xaa92dc2430635496626491088eb3026c2e388490eb1495e0ad91f2a39b473432052558bf21042929c849109d49461eb8418a48f024c92352158e4e48528e7c72f0a3a473a927c29d054618c4131524d8b1e492e02083b103f249263c787e8a48f028c12180c7224249168868760a48706e409c524183ba154a91fd09505f948f6053841aa477180c035875510a548e60e38509244548de39d9158a46b1afc27a5233828e05ea8efc1c90886024c88b91df106e068484b80c6a46301d406a522f8c2a195a916c6a90a121c84915c83324532154365522780ea48960ec80d0a447110c8ed5221823a0bea8ebc62123ad487e051921d872a478c063521b8d72057415c8330a433188c90a5217849642aa90ad1e724274744320521190461dca3bdc77b10e9483e0a986ad063539ee73d82791f4548360be8777018d482e1328284a413076406b520780aa08528d9d1b30a8d43fe87f817ca40b066418d52038c5a194a900c5af042947fe0ee8554a3fb14742aa47a183ae1e828fdc15b09e547e6310841881a706cc06951f78296140c8fac6a709b947ce1f284f2a3e3163413c90cf21b3436430151df8392477a8f7c3e90119472e35488790c46090c42b910d0f86472c14851ed815e035a8f5c85f0c851bce1f2864582ca1afc279463f8c8a1bcc31f51e98392151a8f3c1c723cb1c9c1ca51e38ece1f628f0c7290729477e88b910b02f9477605691bea3b71ca41ca91d9a1ea151a8ebc0a5083142260579088a3ab216c32151d38c36104a8e8c7db10c1473e0f084550aa947368e08548a397068418d51c9a30601da8e3c14b0d4e471622f84daa387151c8e0c83910bd46fe31690aaa37b18dc85551bb8c4a0a4a89bd1370c851dde84b8776a373001c3f251b78d4e136a42cc8590d9946d60dc8140a3671b348d8c855106546be88b919da13203228c3c2271e510e761c2839c8f43147c2aa47838f421e0a8c1c05100a6070a8bbc7490f0145660ed91008197110c0659116a29706944215147818e190489bc76910c144663158436a22318ac32950fb814a032287bc7210a121512879c85b0c8143ae316829e8f9b1f3441e50e581ee19cc160508f8d020bc2836c00f0036044208ac387022922060f7917685370e2c14d442187561082150c1ef054121fe1c4914a8cc307a4330487d871644da43dc1ef2339136629584d890f31c7c88c486f86fa43da062c1c5018921b6299918690d314ac8c146b18d6243aa433c27722b121961c1914687730e7c1dc4863873e444242ec52b21f520ee0f390e4905f1ca4879439786fa0e5a148c383052109260f58248848f07ac12348278396423a2a3c5290a8d0f061d083c0878b0e841e242f187020bc2100c1e904010a4e1c1829287c30e8c1f0431786fe0c5a0fcc1e703f107ee0f381fa856307b415842af83da0aba3eec37d20d90e4e1be839287230df41c8438f86fa0e3a1dac39f07690ec61cf83b088df0e9423743c387420f0a235c3a508d511b61d2846c89bb14ac26e44198a5e10623edc7dd0fb51f363ee87cc8f5f1f743d747698fba1da20d2c83b03491de641d8778901320ec40447cf9076209a3b3c83b0ecd00363e7800c8f1f1f3c3c7475f8f9e1d7a3aac7cf0ea91ed63e787b48e9320bc3a4475d905e1d7242dc85d10b5201e42e88068f5721743d5481b90ca206a3dcc8650f71207e432881e90ab21bc436482590de20923e2c86f0f891ede43787b68f4721bc3d1483f90f220fa3a6c8790e99208e43c8822900721e440147c390f21f0a415c85510551f0642a87c0901f218c40747fb90c61fea3adc8630eb52036434880c8f7f21a43df456190ce158239fc8670e7d204643388108dff21f437f487791021bfa422c87b0dfd210e43f86fe907f21dc37f4561907e15823c1c8450ac11e064218560834b1e0c0d2477d8f0206923a6c77d034900363a6800c8e931d2400647458e8a003239fc73f001946b60e485290a8e20cc437886d0d521b2a18cc37f06310c6e1bf831a89b714ac26d44a38a5a128a253c52d094d129629684a4883b14bc20e441b8a5e106a1efc3a307bd0f8e1d183e287bb0e8c1ee4471874a11c22a2c5290a89150629485408a8714a42a14ef789163bda8c8c1cf232145fe1c3917e87770e9c1dd50af8a6642ba1cec1e3073945860f79160a25b14d4896517383e245ca8aac38722a9459e1d69166a22f073488b50f18e5243c2892c5e52249433e2c690cea1df0dfc87750e38742438a8ccc5952135424628d9090853f0e2c14f42a587160a9221cc537087109760f8825c84c307c4130425f83e2097a276c53309d90fce1d583f2a10b07cc84244338a6e10ca218c537086110de29b843685f30e2417c42fd87120bf217fc38905fd11ce1d6847286630e1c198432b870e0caa194c3870651085e0f78216842707bc109421983de0862131c1f104c50aee0f982ba857f07cc15f4475875a11d2108c1ef04210f4e1d483d2897b14d425e44bb8a6a12ea25cc53509710bde1c482f685f70e2417d5087870e421a161c1f305850af60f982bc858307cc160426583e209921eac3a907a90f461d483d0879b0ea41e643cf87520f3a23cc3ad08f112d629a84b4896f14d425b4399870a0e622a9c5310aa54226315908889eb14cc27a44f18a6613c2277c53309dd13ce29984f28aa3)) (q (ReplayFast.packedGroup 6 0x37cc2c78d3a9b5b4d643d288649b3f01049d481f89a9f00f41149344997f4e9c65f8d251b3e0b1c6db4cbf997e34626a6c66922ad32fe1c38385008232fc16582c71a9a36b46d9837304ce09fc0fb878d0eba0e1c1c2837304ce0dd40b48d4f26f2337a6d6c6e91b65368e9cd83b49a9b0e241c5821b04264d742b1856f1a9a37746ccc6e90cf135361168cba997f4e9c9ca8da31b5a353410d822d26ba32fa6a6cd4d00824ea40fb4d4d870e0e1413392691a9a09a49b18d98a7531e1c4249370a73f4e7c0fc53a7870e0e241c582bd057615bc9d2c01b0431368e1c3838926fa368a9d1c07b012d4e862b68218a73f1e343f38862a73b17dc0458264a7371fa43aa806a9c3717941f04e15882e386c2688e149a0b386c0b88d048fe303046bc400788de001c3f853998b124a0441d53978a5e029c0d2539587120e2c9c9c5b900c208629c8c56d0032086298dc07d2636026a9c3c07d270d4e3e31e8600a71b015c1e9538b810217941f1538980fa026a9c3c78d0eba026a9c2c04723311ece001800504921ecc15753838f5e21da934c387071649a29c0c45701ad4dfe0dd81ad02714df633582bc977b0ce45de537b90a6026a9bcc07b01354dde3ad878894cf011c9334a5b8cd21b9c33c4a5994b6296419d8a66a6eb167c9b9c04d078942fe01e90bea6e3167c89c536f8952455a9b6c5ad07a54dae33180e508dd42fe85f81f8a6d30e1c1c2860301361b0c0b48374a6cf011c84d53658b360eea9b1c6e906e54d86568830517814d7e2ca83baa2cf19a48b3535d87120e2c9adc05504214d663118640a233114488c535786fe1aa441f5355835606cc0c65249a4922efc19d8bb2a4930d041a68c0aa43b1c9c628c1cb243928466288a11189e110450b4a11888610f45084c519432314421f8c6a876301041d8924903ed4d4e0f881ef053d4d4639985d50ca919b6338866c8d9b1aa436652d38056465c96944598e72078422c8554a69f078422c87390aad4a36053928ca69b1c0c3888654a45713ec3538721039249c41ac922aa6970214206534983a6064a9a3c1db07314d1603590e1a1c207e23a8c04b006a01ac3a883b2a687059435f84f0a68302a4055802aa67f1cd499a533d82ae055494fc071253d47f639791fca3c7478c1cb533b82921aa418c53398a3a4ce296dc1e325b54ce6397861b06ca1bba99bc72109f6151a99ac1d70aa54aa60e6843f25510bc6340811705e14cce0ef91028f8f1eec3e353318a122c12997c2291e514cb62c783b6a6573cac115900ea653392c7e0822d1e2d4c9e21e8a8ea64b3a3c13c8f28a64739fc13c8f169d173c9480482791d154c8609484bca3671a9c8d9531f81ea03c40e1531d832645040ab8262a637140c1f15319870e05640e1531782b20cba95ac2610c5e4ad298ac637017210da989c26b1a3147be0ab80b323dd4c4678c8e8104d63e4a970c11725c14c3e19b920f8486483a986d30d0729478612183370d5a054c8f0831b261b1f143e952bfa57e0ed2985c5ed04c14c268878290a5330d9c94c5307839e478293ec36f24f94c160ac9154a60704d411d530183964484393910d0fa20e5a97fc14b0a021e4a94dc83f253543fe0e287670ef243fa97ec0a5038a10fc97dd27125f3426406352a58e4a0734952529da53a031a979d2f302be0aea97bc04b04014b8e31b92e2a5eb0a740dc82fea5e7439c15e867109e144be282912ea5e3201c41b52ef86c64502976c2a921dd4bae1548318a36303ac15d512fa25e46c488b52e9823e12ea8d9c72123654b9e8cb82a2a5cb0eb41d584eea5c702e415152d58486448496a831aa5c31a0417752df886a44fc8de43ed87da058c27952d987ca4b628a3c71f038a17fc0499146a5bb057c0e152db8e7a155296cc7010e0a4b5e27981b30f2d4b563e287a6a35b14248d652d3849a42aa968c14b09b51d2e20d84190b3e1d2c1f152cf87ee13d2966c203054606e417e52cb8b7201841e952c983fe0c0c7b652c7849646f605c91bca58b1d7c3f452c38492012c960c7490f3d48ce07e9232a57f171c95ec8490fc14a2e1c3928aa577010c8c1802aa57346c42a252b7869e4aaa95ac5f70f2d4ace2da83d2a3e71acc8f951db823a04f2731c1cf23b5391605480d69c83398c72082211c894ac60e88192a55f209441952ada3c643c2955c39502fa1de43ec52a9814a031a953d249076d4a9631080a5228d4a8e7fd82771e41445639d9114a4db052493652a182aa055c015526d868e49b294fc06d0055446e0ef911aa53b425c3be4805904a201294dc8570c814a660ac9142a507188c051880b10061da43d7885725054a5e31180a3106220dc886909710b64a0e8909283018d4a56381870b0ddd4a4e30188538ebe214a948c2431f254a3e345871ca51b189420c528b8d720cb4336c66d0e394a2684d8410a50f1894148528583aa4502941c2730c814a062e3927f90921e1a93ec61b051149ee3ec88390a911d2e3a58780a4f31af419752778146188c8a3527586a61c8c1ca522d868e48b2939c0a3018d49c6284926f8e42151a398c731233d43e641b885b212e20c488680a30c4643e44328227019148e61a99238a4db1aa418d526b8e721552934c5ed04bd499e2cd909a902b14d440a52658e721e82931c72324c30e54366925f90aa1f4a92ec10f021a) (ReplayFast.packedGroup 6 0x5b60a1915f1c4e0e8c0b6853518a905b6233873f0092380424b804d1c5e04d46664049809214d429b83ce8287079c69c400b8016038e07084811ad903868af8d7e801736948af800b09a235fa04ac5ed0c39002e8af8d7f082236940d781b70a66002c04a81931b9605d454f40958a6614d4644899d0a6e31cc2cb807d07461ba46938679007215bc3358da11ac6039440b800d00920efc0a18de2801714dc2998c730a62323c20885970bf2369403e81af036e149c2c3803b076e1f7c3f487e50fd620443af882b196a358c2af85e308e20384071800b153e144404a81930d861c8405281cd06661b2433c88730cd632ac0d2400b9b4a17842f285310a66323c205843b082217e48af816902ea05b4649850915461ba43088d231aa232440058725097e47326d2d15f1c12383c6f38587007612041db87df1022495470985971b7634ec6d2866b0cf21ba49f181751ba136ee707915f1c1212047098dbb27cb14c462c4dbb9c1e165c27d84fd27c634b45f186790cd636941638dbaa7c706bc0db861b0dd2064c6e88d2d04ea293a649c5310a664f8c6478b6b0a12186c64953e38a6214cc283850b16ee186c652532d8b360eec8b64dc58b1200e40fd4d6389a234ea6a2c66b195b03ac160446b807216243ef87e90fd620443af878f1ac607dc1158dbb00fa026c6568ddb1ba613446dd8d3b00fa0f7c04d83e3012e157c0e280a508e20384071846b195b05d46e2446b8a4e32b416c87b70efd002e01c85890a6a14dc13a93e31b96376c6eb8dd31ba213441db87df0f221fac4088cb51a76156c2af8d9d08e211ac840800b092e0b7c6e69171265a35129f1c2670b1217b42cb85330dd2187431d8d6d1afe35dc6c483b709a21f845e7884903ea172a962c58f1ac54276335909c877309cc9bc92c507714f8602785a7078542ee85d83e2a7bf0eec533916ca1c3438486e53dd8a6a14dc9dc53db887a32429ecc56f057d32fe65f87e8954714c42998aa3192613f464b53d78a6614dc9eac08b0bee0fca9e9c6eb0a494f4633582c08e8f00dc06f83a5090a1d1c89453cf8a6a14cc29b83cd079e15b400c83f28ea3087c3a85287814e4a1a9e6c0d108b54f2e0e493c98eb6151a9e3c5350a6613ec2828c88a78b14d42998c8d09f232729e1c4570cb54f06053862526114efe3938621039611046ee8396a3ab1c9422191170eb7470432147458eb61d126eed1d50fad212e6ee884aa77b14d429993bca2bf19a48af53bd81da11d29ddc6ed031614929dcc057079d4cd6397852126694ede27d8a9ea76b1afc0b2832ea4c31c8c3539260a4cb114c93253ad83de08da993d327150d4e9e39986a2a1b71cb486d538fa57a17129b4c2250b8d4d8e98f915281a7069c069532d84420802990c55f08e1434e869938ea6371acc27652f784c215b410a4447882a111a955c07d012d427618e82c09c2b01f470a507b8b3e01341e14e158bba0f82658c59f196138162ef8273226537ee2d092f69bc3167c2e34d8b8d264c826b1c04103f5355603e85dd213a0f82157c0e505960abc6aa81fa9ab701049964d5581b61e126a9c74d0fa135060e392aa9a77039433184709a0b1b9c66fc5970cf1334e1708308999f4a9c0fd4cc78bbe180a661c33b1649296e2cb8a5a997f1dc40834cb984f207da65ac07d09a20f8a3f8c7f11ab64e9c6a04cb1809a4eda3f8cd41272a32c43f88d6e9963362c68c8d41043608b465f47f19b161fc49d68cb11a3216240fb87850f1a1e243c387eb0eba21444248cc30fe24eb465a8cb11a32362c2c48cd71af20fd42008d7319723612661c59f0c7a171265cd0ad0bba4c6a3f8cd9119ae06fc65a840307fa101c9d68cb11a32362c2c48d41272a0e241c5907b03de06d43f8935d00aa011410d821903ee15b43c2878d0fd61d7465c808d0056352403d9379198637ec7028d050bca03b41f18e1507c1330e03d8d41272a35bc9dc8d72997332d420393ad196235041c3838b1a7609fc1328079013636140ba8d628fe332d420193ad196234646c58589070e0e2c65d822d0fe207dc3c6875d2746025c65c807926c532e69d68cb11a32362c2c48d41272a334c6a98cb91aaa013411680c100d132d69d68cb11a32362c2c48d41272a32d411681f70f1a1d4c3f393b521ba378265accb11a32362c2c48d41070e0e241c58ccf03ee07ec65a821b04560b2c108821326ba337c66180190ada331c13283b519721fa43f185df00f61d7c4289368999f32c468c8d8b0b121e343f383b51ad132fe9ae8cba996b34646c58589196a35040fb81fb043632fc9ae8ccea773179420b83e0a75b4eb468c4cb19a823464020802d07120e2c65880550432158c84d8d6899633464019803919614ede20b83c2a76b346401983b48f670c343d94d8b996a362a9d9c09b10a642b29d8c7ed07c14ebe3cf875d26f14eb66a082671a7635241358cd6a75719a48a953a9846605029cdc1bb035a050265ac3891a820e2c2d78219001e46646b48d4107120e2c8528233197634642c783891a820e2c8528233196a16bc10c80490436368a6f9cdf303f132d6020803519694e46144828126c717b4132534583ee37ce3c68ddd8fce0ed23c0c7f30f011e0e2f28783224936de1178035273536ce3aa90dc9a770e1c1c4838b04be4e4412e4d259a7616242c38d249a77))) (q (q (ReplayFast.packedGroup 6 0x1fce18f82c08f2b1e543f990e283bf073c0ef524f8646021c92753e98646098a93dc1b901a146468c890f50fb9077e394927b0fb902760ef91008133080c43f4003813a000c04c514980ae45225abc0ad05392d1e5ab834d066a2d1a5abcb3d06822d5a9f3c1a7036603429f1c0ef057d4f860e9818ca7bf015c1e8538fa71e0ed29e9c4251be54f3e2a58524a78f074c06842af8cc60aba9b1d15f26c51e0e1d18782a5a74d4c96944218bde10826f1c1cb1bc535b627c8d6ca78b161c92553bb80760ed28d9c4fb23650ec62c783b09b5b188c6d64d9f8b0e367a6a7c2d51a9d4c96992900ea54b110495252198e4e48628e5c3452395487e0e5921ea35b0d048d64e018b5238026d5c1cd1b55333e2c78cce9ab313f46ac4d518b12354265cc039197131de01e8c76a34f161c8d350db870e436a9dac03b076d4e8e9e393c4a73f162c856539787064e5a9b5c1cb24e5488e0e69222a38f14048e344d98a0213625bcc58f16f1091e1398246a6771cec8804209824a08222afc0330abd37ee1138dfaa6730d1c99d52758d6a4ce2938c1c724e949660e49270a3e7145c8f9525783ba4962894c51924ad0e7e1cf91288fbb1ca43ee4dbb889236ea88cc0af223142462999090a6c3069c0d980d6a65f07cc0f8932d86e60dec0ac8330a643005400b917ca5f3161c431424780f6177c12352dda49e097295bc18b02214a9e0738110a4ab0fa40598432a34b16a42d5871c99a708741638cd2a1af092c9da50d38a8e4bc420d4e2f98ca285421f8c4c9c4f056c2784e2383ae1542709c05f079d383e0d881a9031d38262f783f29c03179c2c885809bf3146423c4df38b620f426f8c05b0385082610482fc9bcf08bc9974de3871e443c4324cbb8fe2087c65d4ddba2ba41c410b4dd18cda0b026e5c537015e070a531c3350672298a530c335067229826e3c2a905b1371631785809b77144c1f292d90aaa069c0d584f31b731c343cb4dab8146110c97c91169b4b072439492b690df1ca44374da18bfe1c7c3204d9d814a1104310841a8e7b078c39e8552999f0104667486d83b221b494f853325b9365e39b91589b2b18848ea4d7188fe122c8af8dea9ab3052c6ac4d6d898221a495785429abb073421f93369ab307240be4d39907a1f6c8784ce58dd20dea65bc49726d5040e08187130b7a1c1c3514cb38a6a2f32081c10316eb35b43b8c59b27bd1d0e9b38cf8820716f42c380e11ac2040c3a1822b1a463344005803702de356406f82d323491d0e0818d6101c2161c2de874300162dd46688ce519660104168939e8e87161c6ac803f01be0edc3f487710f1e31dc6918cd105a63572081cd611a721d0c6598b751a72358407085871ab200fc06f83b70fd21dc43c78c7702052dd609a8cf88e8716f45ba80351a86161c6ac87429967161c2de8cb3196e002c01b8c771ab24a9a69ccd61045603842c385bd19a2002c01b8d5901be0edc3f487710207040c298853302d24f4c66881711a711d0e3a183b69abb05bc0844c7785aa07e2513cc77192a10fc5134bafa6c22eba65ac4d1264232d26accd591aba35c416a8db922be12146df4d71a2be357401e85891ae212146df822b1be535c66ac8d6c9abb35748af8d329abb35642428d269ab303ec99644638a6a14dc2314d438a6a14dc6b891711a851dbe075811083f707ec080c78d0ede04026abc0df08fe041a6a3c59f0b3a351a6a8c22d03f1352e07d813c9a8f35c429a8537079933ae67582c705a23672675cdb50596365a66acc730a0a320a649c0411be52de602083b496eb002c66d479b99aa4f5c67545c58e82438a065c1cd019511c615f833088cb384c2688e2a8017002c68d416d8a061424647400b8016363c6498d4702da119429a85370b42167c23844658a6e16249eb8ccd007214c423281f70f1a1e1c3ae87e710924e8c1da85c5017a37e431d83f51422388a232c22b1b8d05b667c8d4700164f5c6498ccd1b1e1c5c3838655050a05b40f38589007211949e78d7088cb0e942ef859f08ca35f41fa83f71ada36241da84810fbe1e6c2b0830b1a8a198c6ae4465874a14d4299863d21a62dd42328b789a8f002c69dd3d71a95333613c826b1ab1324e00593d7192609ac6a54c938072363c2c48ccd0fd20ed46494ccd8a66002c29b85eb07e6006403c80110072363c2c4875f0f1e025c0fb855f017a086c11580771981324e00583fd1ad9002e0058cf91a36333401c8d8f0b1235dc6ca82791a76177403e8c929a7732e41158d60999b00e46c78589080e35b41da87e90f1e33346b382751b8a0b2c2308d5c999b14c429993ba9957105c9f04c938a6214cc3c687890eba214404d8603133b05a42f0c6c30a49157e2c490d688e3380c8b88d4688d7062c298853327a5119e2f6826288c734548b88d2888c319ac68243bf839e1ca41cb90f5232105b69de8d7e8287011c024c5992135002e6c7915f19f2299c6d283a300fa002c7138df10b0e00ec208814302da11f47178135199a0ed43ef87e90fc21fac3c78849077e0f8c23084630ac21cfc2cf80491c010efe2cb855b0bb234e411681f70b8a099c13a863b0c3a1ba46ed416d9b1e33e45338da5001637c401d858722be389c03e81af036e14cc1db87df0fd620440b683e31a7617946d58d571a8a0c745ee8d390326376c2358355153d) (ReplayFast.packedGroup 6 0x1c3438086548d5f17442e686aea9cb4a1c94688090f594f069e093068207040c6c754e383ba1334a70c7350aad484e3939213072142fe2ea810b8e66196a082c58f090a037c85f40058216001408254df8b5a175a9e5c7252795524e0b881751d7d2bb651e8aed068e2b82a36d49328d9537614b94cca9b71c943908c489503141c27c8a80a9b32c345898503148d45e62839178a9af162c9dd51e1839e4782a5bc58f296d48f6312923c9aa300cc6a84cb98b1a32e2a07c6b3281d4fde34993f6a7df16e49f7530586ce4c127bdcf7b043a3ca22d4c6470b51420e1108f6c982330447b1908304d63a423ccc7990fa9535602b8df2a9a73c846678fd8a9a33c9480382211eed533e61c8a7d09fa30daa66c0552969532e1358f9e8b8b17143ef4c938b1e324aa64d11f296939ce74782211ce53a8e7e88f1904423dba738ce711d45531e05680d0a98b16cc10951c38e4a470c3204f039e06392aa10d42116c54f269e48e6f04e63c427d1cae710de2bda7b1cc1104da420a73dd00f1cb208b47954e719cf63c4c1398e709d473e8c751826b1ec5530e93d914ca9472bbc57b843d15f12d165a294a2a9832b9c55c834f147d52f6a5e91e4a97f073c0e48a3ca97b4744a4e4e1b8102386aa5dcb4d149e0ce45a0517989f229128bbc04f22ed3e160f882829c8708a47214f4181be12148bc4f039f0a3c0c1138f409f0b08b410f8f84a973463455a54b78b16161c7b250638b1216342c79062a96b16cc10a54b38b4208849cc54b18c7a3962a56d1871cae52b471e5187a962461c78054b1845a087c7bd54af9cae08ac71e54ad845a088472154ab98b6312c21e8c58a9533fec9e4c26d1f2916a62d48f8b8b22175a784c725279139067848e409eb72bc457b8507147d3c267ad8227045a3c227adcf5b043e3e2a73dc26d1cf54a4e84981408ce709e486c40f78ce603da04bc5df04e601ec9498096a947528c54154a79e4209e47444f999f32529a837cb3f14f62d241a18c0a9f3341bc7cc82691e55529e7c98fd304da3c626eec7271bba479aa52d2f12519528e609834316a52cfea51834f06722cfaa51ca4d066e29ba3e4c7c90f564a1aa50d31f08e9527e2688978a93730b4a4d8c2e872f1c9c1cb549d8e4e19028e0d1c10c7d526e21e8c24a39b1c948e65499839e525e394854921ea4c1a5a2cb4514ea0cdc5285495a3a247925a2c34f06722d12a49d49306760d4c53a549398460ce4556526d8d4e052c28184da8f9b49643e6926ca92306c40dc808d2125523e0cf831893ff0cec4ff548d887e3092a45c61528b152260f8828093ef283c1ac89f6a90f013c1005485867e0d0454249c986960cd44e44ba1814a028c5d0548386b2308aa40c4fb150151fe0e785488ecb0dac3b246c790aa1b1aa3ec23f046e01bc10c47658c361d9207bc0f708f14d162c79344a1a71c8486949d793ae0d341a989c693af275c1a589fca8f707742ab547988ae1032a3bc2b306e951d619f8c0aa573142495c547384a20232a38c08728cd51be2b985790c7151b65418c13068e311a1eac5b107a951ae33582bea8d302bc2194069806601a25e7cbd517a213ec5e754678be20992a32c4fd0a0e315aa31c501188107860f08556a8c316c41e6527b835249eaa2bc56328ad517e54284fd18851ede3db87d2a8bb0cd41a5834d14f1516e142828906c60992a2cc1f10509515e2b2863897770d2c19a8a6894ab0d2c19a8a5494cb29dc5328339177529de1a5833514ed512e38c870d0e2e1c14a25545586620dd2a1ec95711760d2c486524f8e321c5c14b8299249d432e38c8717287a504c8655453801e004405d545180b60f42a27c5f104c1513604381c2a897457410c544983660cc2a23c1f103e6258c9f8893aa88b148422c5443835250c2a20c11305fd50fe0a581a4a87b17c412f52f583e207bc0f992f4a69f13349a7543b91de23b42c054398b52175aa1bc1ef046950d60e6843f0a9146462829190a86715bc2ba8638a85337cc25e48818e321c3438b871122fa22040f881f32851049617d82f9024a0852a18c1b901ad50a6a1482fea85f115c06a542d86962d223bdc50b0ef550ae0a4833f0f2550a60d88330a84f179c30e4ef983de07cc17c48458a5a471c3538825108937163198dc49de33be423e8ef0a7ff0c049ff4127897212d409383d0a84b0eb41d484b4a84707cc1d686730b0150865b0843d16b1054e356815309b5507e0f881ef16ad507626584baa837115c06c541982b6063aa0bc1c91395505628b84f2a80f12eca0384b4a827020c130541188ae195a3bdc6cb0ef605ea18bc6a9062d4ae695c86cca3230d348c840d9a40e0362a07c51b23f51d163a2809aa81b114c32b412982520bfaa05c5070a85129e08b84a6a30b46142a354098aae10142a95407824611e2a02c1b105fd500e27984ed02be454a8ecc34903bd1f7639491d90fb9500639285488a831c942a053ff8696077a927d24f03854ff62cf9398a7f70c9c0e153f981e6070a9fbc12905f94fd626386a2a6ef01040fc534580824d123f9c0f30fe5431641287d2800700e4001937703ed060686283e282ff05fc0cc8180a35b1c848d649e387a202d414e49df93c6277c4f0c43d13c14fce02e8216a7e3059419853ef80c208529f6c70522b1493e0d9924f05394fae02f84af07a5)) (q (ReplayFast.packedGroup 6 0x138423942ad81ca0ab26e4c5d50cad36e62e785d30b0136c6205951b082536be0c582889b3740cc81e84851dbd364e0f8950a9b1b147c7114d3d8baa4e9a090c38902424fe467ec68905f5338e950818c998b45f432a4ba9858a2ea2657c043254e06148614ca999523bf4830848520d532a6778848b08fe417261ec30503fe3db2601d4931cca05cc74041e983d245da5f2c589045a157c93f8de0954b13fc43449b38a024b424d8c50125fe484443444b58d0e12d240ec825103918d61c586350e391aee8be865a81e310eca7180f082c716b41e6415f82c6057a09dc1d10275146e0e8818e896f37646e4848d19f903c6078852f049314a462740f18a360f94124843b01e2146c25b92d90dbe19e228dc43b29c6557a25bc0f10e6a12dc33480f10e0614ac2968529193644b434e80f0896f19a407887050e0210ec1f284b68987497c1ca44b7886255b43cb40f1896e03c4ab443f18d6e16041f884f2896f03c42958dbb18ad111633386691c4d0f760b2923508ee130a078c3dd0df614ac29381a3033a1bd429685292aca326c4d989b101e22a945f280ff088a0ccc3bd8ca10d66550c33a86770dd6146ca018d4d07e232a425b451b8d66550c33a86770dd642bca0181b507e212de0cb871c888b559429683dd0a5203c45528be501fe14ac64d8527088a32bc67e8d4d0a3612dc0ec8131145633140608ce28a3714ac294852d1936300c8408d9b0552308427ac16509871afc19644b78d12464c08e866b195a059491a90e9085a070a222c34b233e30f2078d56507ba14b4294852b1936074427a8ca102b62f9407884b7098619e4222834d073630f2261c52d0a5219ac3339193065a300c61083410552366a25bc3dd2aca14a4296852b1936074427a80f10666111433c86670a5214b4ab283dd0a5644a464d44458a5a14a421d859b0b2e164c2619557193e12dc71484851bed03c60e8852b0a5214b464d815b0a4e10ec334847722a619e48c980f10aca165c2c99557193e111435f832d06624c641b180b9282513d60ad90910a3635340c744c38a5a14a421d859b0b2e164caab8c9f096e37dc6898ddf1a9a062c71484811c6912de31e8d8c888b14b42948c2117ca300c15e82a91b5e18f46d8442f8b5a4e321eec43b07ba06ac217955f098e155a217c3dd037e149c2179531037214a421d83e51b7610c41d483c709961a1c38e84b90d76138422284090b2e25ec2c0442f87ba06e4388842f283911162cd909b002a16021eec4cb07ba14ac294843b28f63192214c3ab0b2e55721eec43b2ade0f741f2824887bb10ec21486690e22509431786331b721602124c59b0b2612dc1248de51bea18f4222424989860f747088d2b0c7a0922261c7eb0fbe1fe440684c316f234f225bc5971b2510a638884b7097210a427a4db98a5236ec4bd415f82be00aa093c687024d13d60d881b91b7213d2ab7c3e50f2d55b60d9842b09e912de25b84b503721c4421b454f8e5e14742a741e18e6a078291ac165246955ae28b84ecaad314a462c46b78d6e1aec2c055678c561e5aab2c43b29c5558e0578436aac31ce48ff555f8a5614a4632555d8bd61602aadc03b07be1fdc1da55598a5a14a46108b73068a3282222c52f0a520f74222880d0ff1555e297852d0a5231f431595558e66194aaa9c52b0a52146428f8c64898714bc294863d08890f7e297852b07bd11b6296852908fe130c2368821902220821eec52f0a5617741ee5551845631da1efc07d07bd553e0b8850c88db14ac29680df08d955361ef87eb1051203e076802a849314bc294880e80ff428c03f8249029a1cfa156c6630559552e2408ccea29b01b48a655498bba0f8a6dbc04b1b6d4f2e3108507087a4f2aaa3c4cb1ef5551639285468fbb073c3ee55438cea19dc6e2554187121a2438e553f8c5a42faa9cc0612a7115460ee8550aa7b17442e68580aa771ce43158555035610da838d071043154e62dc83d0aa6f1a3c25d480f96f2203c22255358b5e085a407c80f0fc554ce229865aaa63199c332871caa5f07141ad809302f954b635a8330aa57072ca94c3510729437e39990dea377072c19b83949b87029c8dd4dc19b8637040e155278c4a07fc43255258c462192a91c61326a1466e33a919aaa4318842208640a3c7072c8f1551f823a07748c98d4502794aae95590b91c29478e8f180c881331a2404c551d8e4a07342218548a3db074c22891ec9ef71a1c25d4cc399863dec11582251e01546e2f583f2aa3316d438e5517a136104aa7fd24929fd449e893818eaa2b103c024840aaa2735348485511a5960a8c31b9460aa1f043c086838b232e070c0ab925caa1b4d4c015919700aa0a8aa85c1ef0549542600a801d00ed541e0e594bcaa0b0eac1d38410aa070d041a68c0caa03072c1ca54ff98620cd460d53838a5e0e0c3129383052553f608e8138a9f7112421a4101807a04040fc54f980b610c2a7bc66908e54cfe28f933ea9eb0d5c5df835117a90d5e1a48357186123be47688ef005553ce28f81d729e31334a77c7350aa553b62b79450a9d712347ed50838ac615b430e500180ee014402b84369f83110490e4cc39f82420c78b405b87a6016c3cb4b47968e2c8c6618b309d9740047f084851d9553a67ef8fff090a3b22a47c5e90c390bbe3ea87d10f761f0ca4782eea9cf) (ReplayFast.packedGroup 6 0x358a1d3c029074e005c759891f02223b924dcc3530a3a26e270ac9170afe38549a3895706a614744c44e158afe05a470a8973123f00a400b83ad123d245e0b48d410afe00a400b83ad12ea245c70a8973123f3acc23e81111dd1245e48f934712ae0d2c48b491f89824d1c4ab834b123d3ace1d383ad08fe122c8244e15874e0ea41d69049092e411a6b1d34712ad350625f913a902f1a9c39186ca902708a492647b5812635022bfc57b0ad25642158cfbd1142099c012857707560eb42bf82c505920b1c7a38eb31eae3d748b280e50cc64adc7b095931ac6205c40987b50ff64e2c789826323f20c2c18082b08aff15fc70a8eeb9e4a08747bb4e158afe086c153801f0ae2464c10b48f58b1e4dda2bfc8f51ca60ea41d68f251ffa3f9c2c78d9f26ee401c3c280db055a0b7c1708f77046615fa5dec417277629663fb8e14920b056419448f5874e3f72457ca59177922862bd85690cf222841d383ab0dd21bac20848a19e4a0e9c457904b16f21f8c42888a1075a41441d5904d074e412c2bd80290ad2005c08886791dd61b0c242939f11ea186c82a48a1875a41441d3904b0af615a40b486790a46414c24088a0915f3c9448288af121a0b4416b903b16f21f8c4288ef30af615a433c4ef38052005c1d586c302223bcc373939f1df922be4868905207a22bc1a591f8a07b0e9c1d584110c3655ac45d503b874e40ca08ac115088643e2482cf25074e0eac81e890520ae2de43f4878f258a0b4481d503d874e0eb482c8b790fd21e3c96282d12079241679289050af615a42918678920b2414a4f83a720be2de43f4878f258a0b44820516580520e9c00b83ad22ca3d3c088818b1ec14ade0148017256d564e1d583ad1eae13447ae556b86b2262269ec6891a79438639a92409ca73c9472983a7075255ac10d8fdd006a3f9c1d6858f1f7a43846c58975075a3ff42bd8029121a0b1c7d682c10616356422f8972a1c324b48fc830121c156463758678aad7236479282291f7954162c58862a93b162c1398601218e218aa43c5a7290d3d8e2fc8f62a84b112c1d483ab12614abe28481c90e4213048e392af0a8935661d583ad127e48d44bc47778eee3562972cc1111dd48b60ea9102a3f3365c4ab51bb8c5a18549a8485da45a4962402d1f9100a217289dc687284926b622994e2935303fc3bd49a583ba1474a7849a183ba53c24c6c687098e5092366c3470d9925861d583ad0d6655aa4a2c63707520eac05c8438926318ac218490582b64b92450c8c5134a4ac40ad89a102b2251448288a1039a24c44b0911d135a56441a0891692634ac448288a12a0a056c4d08159128a05144c689310c3626b2498c729128a1ab447a91bb066e1f443e18319054e245c9769193126126360e7833b2b21241648288f52562056c4d08159074e0eac208840b0c3610ec4d684fb128a44ec4b0833b1cc52416958815b134205644a28569004a15dc1d383ab04ce098c4828961222a104488e861c920b0e9c1d581cf0e520cdc8f0890523ba26a41ca87d710b6104420585f908761134a4e8621131949169549245250d42a605c90a8ab230e9c1d58411081617e421d91b2934b53cc4d250e5a7a2439407990aeab1f1a2417d81a9220556362b1856f0b9a3312a6cc66f08e551760e8931894b30d4c52c4bbd94b251745de541983a250628bcc44b2a7137e66fc818e8dc745e4a6c46d98dc61b6438e558ba73a10428d0c36323415626861818ea8e70584a39558785aa0412ac2c43d15dd560e0e484fd2309560622693b8aaff02241f9557d8b6a1a1c9c6557b880a0a12abcc4cb277155de31594d48bcf179c2f4871caaeb165cab9c6690cf155c630c860b0b0155b62928db0a7f70bcc9fd55698e561a8a57fcaff087e2c427a7cf4f1eba1214759555d85aa122c92655578e5619e2091c123097152de3348478a0c71c4438286a29ea7418ca5b8f530b0a3d42a8dc6750cee1602a85c36922750976130825d0bea0cb225cc68709714ebe2f693aea92700fc1da54858e5a196a7c1c5a11f0551ee38187110cb54fce3098282a75f119c12f808305450f5631583d4a6d302bc31584510f2d4b8608f8687099612e2845c1c909fa151a433c11d27e5001684580048d27219c79582751d2104a634981289c0b4ebc70247c786820aa497687c725c11cfe2d0936880d7012c0354469809a0e943a0873f08d24dd2035c22300d551361458246a87f107ca9c541d842e429402c90aaa7f3166c33c507b8e8241ea4d9c45f0df226ca968c0a5038e0df42978397277e1f64a1f92d0a7031a2443f52d18fae216c3ec88090ece1c9c0e595210c4202942c28419018e1774049808f0c061ffcaa4528f8a0e21ba93fc33923cd497e0a4834702f949462b285750cf1296652c945d290a29b2923c4df22cd48463ec88090882188405292510fae216ca9085f9081d47061549010a35314d4947519f815a45de0e99380858719b41615129888252f2874c0e7022204b48d4506b9f223e941868fb2901f010c4074fc1814a3f02830c62b20bb112c32d43eb87d6500a39dc73b233d3db639d809c9de35314852865a9dbf158c2b786789c87110c8e091169c530974041944c9c4f087410f8e4a9c47390c7b64df78d121a8a3adc6230e4a5474221875a9beb1c94a8e8443252d37960e292469bbf)))) (q (q (q (ReplayFast.packedGroup 6 0x4d4c14e88a7118e1c44382870d013e06cc97a8331126a252c4d7915912c926be1c081f303de07c439381cb1f563e547b989a386260bae18a82e905d6452a4cfc1ef03e243aa4ccd52d06e1263e33d82fe92931c8ca954947814a478a463c37f120212844a388c7114d251e1bf89010942110c2208992924f3cbc79d82c91d5d24669118e63118f10f444e48b38a12398a435c86b1376232c28089a290d721ac46484f9118121ae27e8507133d21a643488ad067223a2434c337069e22d2422c8eb12d20d1449d481d83e607c4194832b03661c346c944a78396358a250c0b90c6e364a1bfd4f312024d4c0f881ef053a06ac0d9870d0e0a4b8c2be8027004615e41bf83f30a2613c42a984c922a50dfe480941f113224049a9870503e207bc14e81ab09421c340d98553097e13cc38892f503e60cc41bf88b912561a044bb8971127a129c28086cd903a21a21bfc90126a607bc97181f121d60a7404f81ab0e224bd42b580150e0a128438681b3213600740dc85530afa009c27984791ab212fc0f983310c3e263c4cc88c7135e14041bf84110c3623dc0498e8c89432404a0f935303de4b8c0f890eb053a027c0d5871125ea07cc0d9870d066206e4382861f0afa009c00e84f71a7212fc2a591fd0a2611e46ac84a106fe22ac4498895114a227c4a388a28943265c497898b131e25044a3899086ff24641bf88b3116a23244608947119d0dfe1bf8949124e250c4a6894f07021a0438f884486ff15ac2bc81f1136a17e430e828106660dfc49b89bd138a251c4d3437f838a0dfc4d589bf1362248a1bfc14906fe071429786a90e3e1b34439886b1012069441f84a11b3926d60f88c1128b223e447f88e711e6251e3408aa4923326644db8947118e26d44d786a7068e1c7c0a481c5135224626acc711285134e62ab857d0ad615e42b981f1080a3044a2c943a982f3a241358f209807115c9184a0d89f6498a4c6d4cb1d3126261678176930307c4988497d8bf251624bac1f303e20d948bf49738c3651624b7c36b03e24fca158c16505611b4600b81d901aa391494f46cf8da21bc436749578b5e08cc8b0494589524b2a496c6970d3a1c72486c6490ca254c2481cc6d151a140c63248d9891a121481f48bb9e4a11fc79148a18b1e161c794489b97be110c4fd482f8d0a16ea3e3cc57182e317462a87c717e51ea602280768b4f005c35c86bd2a7907a62d381e88af714042858507194915c6601918e8ad318ac08543ad9d32413c0b88ee687571ccc82e43a78392071c0e28a0c856307cc0f886bf066102760e381c5112d00a600b81b9016602dc0a0880f0279005e00b88bb0139005e8fc80170052228204ec3a70ad23ef2014c3ab1df900962219276803f175411b4017856202741d6801f0ae226042ea80170432133491b897d12ae08f403180751289005e04e8981121a15a41d38029003e009400b91f92a7e10ec2bd88ef23b2114c4be457b930246ec04e43a98e66468a158c3ad0af600a415f83a7056215a480d409d9302027446c801f075a15c410b89730ad20ea4496889b223242c44b78903014e18940ff82930f5244343dd87d105e220bc4ba898d12f925ce4ab8f6d1135027604e91f9074e005c00f80bd00ee394c4a288bb899a25f204ec09d074e018c72984cd12fa3bf48fc88a18ad20e9c2bb409d875a2604399809d12ae007c2b88217216223644968c3d120515de3948d38875b15a41d3801f004a15dc00b9193270204744c083ad1ca6228469e807704ce46540ec91dd015a098c1938dc0875b1a248c9938123f20ea41d68d8b0ad20e9c2bd8029099a22ec8ca862d12fa25cc160890d061646446ac89891b7e436a45dc5d51176389e09a823e917704748fc8eb3117525e611985d692c31a04253493f8872116a410c507285515a6713893f2666255c2bd80290ad2005c0ec80751042464ca7e82c10222451433c493fa3f222ee44d88bb099a25f40e68efd12e60eb49708975074e00a400f8025002e0e34a4b83331eba23bc80389890e56258430d89791ada24fc35a86ef0a4650f2803c34d12193d761d3889b039a3bf4a4b8349121922ee8fc83a71ca6018c1d692e112ea226c0e5894512fa0774a7194f11eba1d8441194f30a2614744b988bb12f2471c4c44f5d88760e9c7298063019202947ae49459136072c1d38efd0e521524711883712de425c4a288271205389e46c91f9060e2432711c0a5087e4674a1a4d9f9e42367c7ec47bf9c4e388a3c3c7bf0f0d3e4634482fc9b471c842a24035806a368a750c0931d413d76224896e9ab325d422f8d58954b129c40e8aa4894f117c2534f5788861902789c1d1031934e669c947e9dfb226c21f844312de50944c04ef386be24126fac1cd1be93bb67c88f1704d639fa774c1cd23393b96390952b21ea50d2759c075230123161a391888d8f1b1c41943a7897e44ec46284bf074e43844be48c5918a25d270ac47f20b5358e31091289a8311ec77643ab87520eac21d843d28d225ba151c217054526e678b93451f69266e0e8818d123f06c409e4821921a0c0449644c5898a125c0728663104211ba48bc72323c523360e39260918b13044b9457f8e4e190a1d3cd4112ea0e9c2bf857b0ad219e446684c10a462312466c523119915fe28f88ba874f35042bf89171c2a266c0b483a71372) (ReplayFast.packedGroup 6 0x5c43e47b1802e1ec20cbc017032d391600b90949c43005c849402b802e00aa2c0c0170b01387e146897506de22d2434c869081938760f78cc285d33db40f9919305d207c44858eed060e0c0c4944e198e1a196a70bce7504423a5a487c1c9121d20860e488208aff188c2bf4bbd8b162ef2457c38d115d381e92788fc9bf34cbc1464de98e5251fa6efc66f1bbd32ee65d8d189b271acca0a4d8b8b1255426bdc11b22990e5e0e583969acb113ca9d4d63899a547a6acc72929b5341e0788d069a7303c46bd4d2f81e237a2664c0f11991305e0788e1e954b03c470e49c181e234ba4cac0f11c4126460788e06931f03c470b498181e238624a6c017051609c48cb492f83924612487c721257123f62f890ca915319a49b1478383d61e0a434c4130a320fca111c7bf1e023c5c1118e3c8e9b305c7ca4579859e3eba174c2e929162702174c1d305d20a34199827103e607bc3a68129291623fc47381ff11524c1c4348578915309c40f981ef0252239c0ff87f10fb21f443e7910d1b8623c4057936907ae422440a88f9028a13ec8fa474d92021d34a45827103e607bc47381ff10d326047b5474d92020a3419982710af24c1c3ea87bb291623dc47381ff022e0c14847457983e607c4a4588e91de623aa174c28d06de15f42b585790ae650ec13881f3260a0ba41c8c24312790c560f883138c223042175c271120e090c47142e9843600740f781f1002a0ba47868f67043e01dc72342e983e64c14146836f06da0ccc138944523da0ba418982eb11d64f0447842eb851a0db40f99305288a47b4174831304e207bc0f881f51dfe07fc175431384360a341998271129625944c98307250e1e9c88687c50fa20e441c786f124090bae8f681d3051a0db44a981f3260a0a3419982710afa009c0f793070fa244349438941125e478409489912122056ca898df885d30a341998271123a24249e0890e851b0ba4146852305d61cb430890fd0ad6008c2bc801506260fcc225951686270bac17486111ab10bae5528d39051a0bac1899489062a1d346b188eb11ce21a447d93070fa21f0c9a4815b11f24bb4471486991520baa3a6c28d0a460ba218ac1f303de0a34174852320fe0bda189c94d05d70a34174911d03e221a469c89951ac62a94138838303e607bc0f8888f11fa23ac051862303961c9c8f28f931ede35943e88313062a1d34175883f0226263c4734d63954a34e413881f1252134e6a448d39133d356614682e90a4615ac00a92889a732a94138824303e234e413a8e769a7307c47864aa583e607c4174917f1279271605787969383499447d49bd9cee09a473449a3804e0054088493981fe227a454d1cf05d10a3614689a505d121a6141861b05d10a3e983910f05250a3614682e90c363e14146c86903e607c4174917f04e207bc49c88e9115a23ec0a481c9115226547b78315051e0a344c088e70f661cc447549818552238a454c1f303e20ba48bf88a88f6714a4138838303e607bc39493070fb21f440d287b3107d24e60f981f105d245fc454898090d30ba4398893903e607c4174917f291221a4475494da2360ba249cc26703e607c4174917f115224e23d2c6230e4a44843d28f5690d321a47c9493983e23e4a422c9390a12211249cc8c909f6232a422c50313750ba6174898113450ba617489a304ce4d1c0f981f106a20d6c4228905116d0ba64d1934703e607c44b482e9066e0d3c4a78905119d0ba64d18271268e25a40f981f1137a090c4a782b1065225340ac89bf028a24e4467852b038e248c18082e90fb20e3a4dec1f303de07c47b48f9b1f3a0b848bd8938936f1a9435386a9288d26c619a89b085d309c41c181f303de07c418090111efe3e74174828d034921d63e8910d0fb20e0c05181cb10ca0bb40d2431990ea1f6c93842458632091418d49b1860247024d1d489133f15f42b585790ae650ea4cac1f31f4d231e3fd8e1a8f6719eca20439183e607bc1c89307118e2372157c6630f660aba4a6c1f303de07c419583290e165012480c1f303de45ea330c56b0ae6175a122c2450cc1231e182917b126909c648081ef03e22d5c13848a99152231c47483551169231e19e833f115922a64718907068622c2451c11f2a8d20763928621226e4aa2250c1f118210dfe24e88a284e32404250837f04e2267c22d4271920226c4138941f118e265421f899f115109c64d8890104e207cc0f781f1283e4d4c875829d0e22187c382870d1152027c0d992f50662456444a872503e2225c0e7881d111e0cdc7ca8f2104da52f240ec897039e22544498529103a25344d188ab11220c043ee89af8a0a227a4d1c36f1122222c18087dd0a0e227a4a6c38103e607bc0f890211f3e268c7c3481d86665222138c90104e2254c9f6935284e326c405e8529120212840f781f10e5209c44a689b712324c1c40e9353053a1c4430f809f25ea26bc49749b784e207cc0f889b59f560c347ca494d933e25fa138c901136209c40f981ef03e24d4c875829d0e1a51244a64995894207bc0f890eb132909c639484a103e609c47319307103a2504158899109fa13ec45e9305132d207627b921084e31284199881d128209c4a4488e884e307c44da92a504e209dc78849b583e209bc13a8f1093630dfc48084a11326267c4e086210a5e07cc0f781f1283e)) (q (ReplayFast.packedGroup 6 0x1b0c0b48271003e188c051914711c60a341ae88b0811f007c38f82b1061609c4311828d0666023c09480a3038a451c18b814b0d4e26a447941298e3e0a341998271114a223c35385030bfe216443c408f803e1c7c158830b04e2188c14683330706099c1ae809d011e227445288970a5e029c0a586a70a0649841ca88050bfa1f643e887cf1012443441f91b7247a4a1c2d18128811f0ac4047850312ed023e38f82b106160a34199808f12c626dc0a589a912b904a632f8782811f09c4051871f0c460a3419981e52a0e4874a8085fb011e02443ec87d10ef21d9c404910d2466209c8908293009644cc3cf874907423674444401fa12a25fc00f8129029a0bac4bd826704e2028c1468333039a0c4c1bc837f12de0d744838941129e1894284925921a620c4419910d10061dd4946923325fa370c0478091110e09c40f2804f0e921e7c892928686ff24ec158897512c625a491588b086f30a341998e630a1213f42838943056225d44df4313851a0ccc45a8e1f05620d7446788b7108a398a175c14d0252007c84a82eb06f222e40e6828d066609c41898317012649cc84b88370fae4964983896912761ad4a234313851a0ccc27e83131cc623aa1bcc271051a0ccc47d894b1196024c15881c524e626ec3b1814b0eea21ac0be42eb829a04a400f9095051a09c417588fb1296232c04982b106c2071493989bb13861d8c0a58845062b1dd4a9742eb803e0534094828d066607c40e682eb115a22d415883611192233c7b191b285d707341388315062e024c9398763212e1dd441b925906f2250492282eb06fe141c4a1437f851a0ccc0bf80ff12850de614682b106c226fa18bc8e9056223e218ac28d062623a41b088ff2456238a189c1cd051a0ccc13880930eee49ca0a6c129003e4254146888b114e225415888a509fa0c4c1b0814c86270a341998e63112d066615888a512ea0536455922b112104a6094948b12fd04a600f897f051a0c2c1bc831511d9007e146831306da2614146831306be0da44bf909504e20ccc0cc801f132623ec4a5891d04864a1c3d387c5062e0aa44808934803f0a341af836902d224f44b686a90e4214a4138838303e607bc312814d0f5a210c943824306fe23dc09488e72a4e007c468437f8d022404473414d84e218943548721039a14a4051838310721d9c4048d5d286a4aa487d928d247a00bc026814d06fe127443b87af0e9d0dfe87183c50b464e0a0a6c3a300fa0a34199827103ca1fd43f7875f001a1fec04d814d27161f2492d4199851a0ccc138838303e607bc44e88a7111e2254448852f0c4a1c843548243250e1eb43d387ab107220243e286ff247a0c5c92d82a90332224c2a4812906fd0c4e4bf9095051a0ccc1388313113a229c44b93071cc61f64404928d07ae1ecc4d788aa8f670a34138836706de503c44a888f23c22292189c28d04e2262c86583131386264c1b3836f129623ec12194e5250e0f5c3d3940f0f8a4c3c4dd4313851a07c43d9899706de0c4c47847b384e20a341998729243e4c1c3ec8767104e00bc3e8910d1012398ca4c81690c4a4a3491e92871b8601f43d984d50e9f36cc3a747b3809a0e8c1468333260e1f6c39481cd0a5209c4051838303ca21dc24e90e30fea1fbc00687fb2716053c3d988751255432e146833304e225644b4836706de24ec475824329ca4a1c1eb87a7281e1f1490789629317432c4bd89530e4205a4146833304e24c1c731921f0fb21f4428284fb0ece2024886882713161d3e017806304e207bc0f8928d247a4a1c6e18081271620043a7875f290e026c8c391070c9e3042865c28d066609c4865896513261c8ca8087d90fa21d9c88688272a4e018c46e81ef21c3175411c50cb84e20a34199872121964c1c731921f0fb21f4428284fb0ece20248868827005e262c6d9d28d247a4a1ca93938b1b662002865c1cd051a0ccc1388959219624ec1b182b111d6258c99b91b3106220dc8869097250e09cc95450cb86161b0c146948b06e542564d289898afa15ac33c491b9cd2262473e48b19162248c146833306ea2424158872324e2246c3e986a70a0648a2849c23911a1423e0f782372a114226a7988a6a0bb472c44a505ba396252a6ccc5971b31416628c815b2041415e2c98678a0a72f345e884c1179541462c8861c9be3017c6f8504d8e4a47a2824c09318a1411e729818ea0833d740c7503d811617dc130503b8e021c342d38652a043074c0c7500783a245bc0c64f9f83fa45742d781029f3b02dc0154f9b869e398a7c3c533216d27869f784352a7125e622181cd235d1e0622089e087871e041e14961898252623cac795290d172e2d781ef0b261a6c85b95310bea16022e4c5af12f115662e585590b9116c62d895188d9b1b344b04017802e546a7c2c0172ae13dfe00b958c9ed3005c973480f802e203a6dcc0171b710fc600b83f08d6f005c35b4cc5802e33120afc01702bd338e00b8ce28d77005c35d4f67802e54327aec01725411abe00b86ae9eaf005c8cd4f3b802e543a797c017247d3bfe00b95429dfb005ca9e4ef3802e4a4a776c0172921371600b8dc49103005c440486d802e21b2700c0171c013b9e00b929e9d67005c99e4eaf802e4b4a74cc017268139de00b925c9ceb005c89a4e53802e4aea43dc01710f5391e00b917c90fb) (ReplayFast.packedGroup 6 0x3794479408f814625e2027c43b009e15f42b581ef0cf2153c34f908f295a4eb446b404f8876007c027808f0c5642fa047c97f1132110c4bd404f83e607bc027808f1c3a1a5417c8097126e224c2218934812f09c40f792c8811f237c446844311b9013e21d801f03de005431590010446235a012c1ef0f7e0c1c78b401f804a25fc027801f113249944b6843f12f5013e45c890b12e2009c00a80ff022207cc7538ebb058e3af2012c01f113211044b6401f851a0ccc138801f0c46023c012804f0146044c04b9507243a4c1c14787d90fa21f5c3b3910d10b6209c890857f005e012c2ef82730139044e0e680a30e4a188c405880325061ebc3b4885722420a4c06480c726b2190c025802f0bbe02762c282272475025e00f8025009e027404781cd04e21c94294862323ae367404b81e30226470c8e684d509ae0662089c27104860f641ed83a301460794089911712f236ac6ca8831005e01342c2859f1046180c868884d0d5601fc23484da822709c412181cd09fa135426b8113255205ac84b88372801044e1d181cd04e2028c39285290c460a34199838302261d6ca008e230b0a20c487c802f009a44343e1883f1c0a09141494113877a1c9429482710c460e0c0f981ef097e0aac32190a710be215c33d849d272e4434089817705250aae2de85850b3e387485690a1109d090e1ed81cd01461c943119121248a1eb488688390ece215c84580c926b2190c01785852765078e047804f039a007c39285390a5218ec13881f11bea4a5c2a384d509ae066422d93c8833312fc1de82710c460e0c0f981ef1b5a190494d885f0cf612749cb811302ef0bb417f84bb126505ae0e6827101461c94294862307064aa440e929d0ec216f424f910d107e387414982ed0f29025e027801f004a02748eb808f04e2028c3928623012e1eb442f912105264d6432185a10b7a16141754129998e1ffc9c5409d851a09c44cb895906d60db41b088f1117a37944a04097839a09c4051828d0ece031c04b899712b20dac1b688f1012622f204bc1cd01461d9c06380c90e4a20e42a3951d0a520e0c8eb8d9d00fa025c24f84c1034a05ac28888290fd655249c587a4812f028c311809710ae4434890829327161fb487140978c464d6432195490fda4dd2027c025011e0a34138889d1156013c44b836d06d60d84445888f112a224412192870f5a1de4410889e809f0094455889d011e09c400f8623051a0ccc48c9307039e52f43ec87d10fae2024886885b251a4a1c2bf83d70b0a1ecc445812909fa22549c582430fd6427a012c01f011e0a341998025009e26bc48c404f84e2225c04b888b24b220dc42d8879111e066444891ad1129009600f808f0e4a09c4311828d0666028c0e6809d009e190401291b310be215c3b38809221a03240178d9704e225644808db31251013e02785ff0bf209c428480a312f2018c31191d50b7a0734392925921f207bca2c9092809f17fc138862301461c940bb81e323d609c40518623039a078c3d68293224217ec2fe85ff0e4a14a40f785bd009e202c3b480c9018e018c113804b055608e4442404f84e2028c31181e30f5a0a4c89085fb0bfa17fc3928529070607948eb8d9d07460204027830b044e0aac9548dab0ec213ec362883f0e9619fc33e8794861709c43d6912123ae028c31182930b4216f42fe897909f60bae70e938b21421fe2155c7cb051a0ccc138838303ca00bc1138e0526f21aa43ab884300fe09120f1c5fb0bfe073441c876710124cdc06480c7005e475c03e90ba82ef0a3445e895906d223c20a6c5fd0bfe188c0e680a30fb21f443b3910d0192031c8908293005e089c03d85a10eb10276138801f0c46023c05187250a520a3419983832472541c90e8919260e0a3c2ff85fd0d8a1f643e887d7107e1d9c886885b0b4a209c890857f005e089c03d8758811f09c400f8623051a0ccc04e814d011e05dc4b289c32a0e17e42ff945911f5023e0a6808f003e05dc14682711386232c1b4835f20b623ea0bbc08f29e622e20a6c08f051a05341b688b8829b027404788b90d8609c400f8623051a0ccc013801d004607c400a836f2196541c2fc92e4813b023c844888a812f0a34138836906be4174447408f84e20a2c00f863b28de188c011801d0176023c0a6889d114e22540f1809711561c7c1ce814904e2029c297828d066607cc0f7809d112e0e543ec87d1272e44349ab8113052619ec17682ff1125025e4478149110605a41388623051a0ccc0f981e50d860dac04e88971122268c6ee872724320e5449c85850fb21f443bc8809221a05dc946923d250e17942cf809721a200e41558ea883c705242988271051a0ccc8e5824311565394943872f07ae1e9c88687c50fa20c6c93f86a50d5a225c452838503c61454276871d0e7a12ac454414d803e023c0a681c504e2028c17580c70ec2443489082710722267a175c027003a008c00a809311dd053614682eb06d6007c4a982710c460a34199814c85d7365c047816906ea0a320a6c97d2a0d023e047814d12ea26120a6c027003a008c00a88ef003e023c09481c504e2028c158828d0666024c939921d0ec61dd40a689bf12464bfc4d5414d851a0ccc0f981f106c254b40a2891b121104a6146833304e207c4455836506c2223c44b8f632431023e0478891011e))) (q (q (ReplayFast.packedGroup 6 0xdb418643798e0e1c4c82b86a2861b0c340468d890dd6457c29885330a4a33e40b482d5059233446998d1d006e19ac33c8cdf057a166c69f831d1a4e345c24283b886db1c4c0de81fd05fa0d821b5c04302210d860468d89210211ac6758d1d058a348a18bc0fb02710c4e3f588111969053665f814c861b0c341898cfb05a233fa189c2d505ae36d2186cd2119ee0b4c691430b8b1e0b1c92542f99a6a0b5468642af8b5e175a104c30d055d001601f800483bf35140c7416d9a2a34fc6948d2719a234cc69a839f092e1712071c5ed0dd209fc30e408d8616077c08181fd1b1e358411282f92606077c08181fd0e2606f417e83131ac2038c0b685310a66023443584f70e2e1c3c383916d19f24f742dd80170cea182410486ef05aa0b2418094cf06c20af468e431381c60234298853314d62ff427e8bfe8617077c38387130d45077e34f830b05f217540d781bd0a6214dc0a0807503be28446be430b81c602343838531035e14cc1049101299e0c1c6b042f981c60234298853305f106660cc8c7485f3290458184fd1601038e071859b05f2120c3a142f9a2be1dc46f5848d090e34247128dbf026a332c34f82ef9b1e040c6db92f885d7002c676416d811a0bac0b68aa285d714c4299857b05d613e427f8aac85d714cc298857b15521414553416d811a14c4299816d276e2a820b6c5310a6605b2104c08d0a6214cc5ef8bdd09fa297a046c4f7036e06bc046818e83bf14c429b85d508b5023610481df011a0be417582ef274613040ef808d038214c40d785370616360c18b8607062604d49e6431783be099c185831701190bae0ef8267011a0be418582eb24a20c5e30e864f062707040d780d7062e35f2185c4f718224f5c9b3841085d70f641b681df011a4ef419985330a6e17e4308830b18e630dc18982eb19210c2e6bf8d1b19b613441358d3b1aed0be627b85910b2a10449eb8c10811b0824046819b8d3e360a046c531011a066c61c8707035e4402104c4f705f1066e2988533011a323c1ec81df277a082464b86a70a6a322c29b8c75066607042938723033632546bf84d309360c2c8bb8a2486170df405289490396354a0cdc37d0a4e18840cd42098a6202342998c8f277a0f6410481de833735fc2688497093220fc37f87d1100e0e540cd841c84131ba4185408da77a0f6407d81df0a6214cc046836705de002c374830b19c208245f342efa77a0f640ef84f705de11ec34f8cef0dd238c413c916285df4ef41ec81df19da1ba471582791a6502369de80fb0a6202341b58beb19da002c6df93bd20ae34cc33582c71b4d02369de83d901f614c429984ff17ce02341af82ef04124ef427b8d450d3e458c1638da708f636a2104c0fb001633441638d4519b90236299853109fe2f9c4dd83d903be099c0e081bd036e1c4c1b98c4108ca0c041838c05161a0bec17e8209063a0ad40fe8e77011a0fbc6dc810285df07040de81af036e36fc670847b07b5077e0ef84f7035e06dc0c741df83be0f649de82ef06de0de46bf42efa77a0bbc23484ff03be0dac6bf446983be0bbc1ec84f7037a14c40d781b70e2614cc5bb92ef06d2063c5f38c4108ca0c0424e8c0488cb4ef4232847b1b7d119607d81c1037a06bc0db8ce107b7370434f800a83bf0bbc1ec85330a0a13e41ed846503be11a45bd8369188511a61b7836d16a1119629a8533193a0dbc5b843db97d20dbc59641df85de13e41ec81df06de14cc5af41df85de130427c850507b20ccc29983db03be37a41838831161e44342328301180d119629b853319061c5c0de871305fa4b340fe8dc3174d0f6e0e0843b227a0c5a177c53318ae0f6419984f7037a14c429a81af036e1c4c1ed846508d22dbc64692ef06d2063c60f8be318761ab40e7872905de300424ecd4505f511be153919288d30f641b7833306da2d3429a8b69165614c41ed84650e520d9c5a086ad039e0bbc59c81bd0e260bec153930d21dd11965b6836f192d0f6e27d93e487b313dc0d781b703250e465b784fb16d50dfe28284f916f50de629885350a662dcc5bb845f16d90dae29885350a663284652845f192d0c5e29b831709f213ec63c843f14510c5e2998537062e10fc66a43179446141451743138a6614dc9ed8c7285df1a0418082a905de0e4a185c31306164f5c6668d3f04e6345a185c46504f20c2a189ccf119a233b413684d10f350c2e69684d11a650be60d781b7031e336c07d800a85db006403b42eb8c42073ca5e42ab8d124e0435185af240e085409f907d20d9090e28586ca83cb181c307858083c7182430b8196833310fc2208c94829b00fc1d9409d81be121423740978fae216c38f8623088648e49ac814d0c85007600e890a809f024c97d402583de52b446b40238eae4de200ec023003a17548479436803f0714049920c803b365c0f9801d03de005400f8077004a45ec04b8928803f007c011888d11aa0a34199804f11c21ccc39195010fa6215485a85f90d921a9c35488db0562234a027c28d0dd21b8485a40238afa15ac33c828d0dd2008c25086eb009e009c00a81990222078c43582b128b20274456850711f5078e0f98ec90af23c9a0ccc28d0dd62682011c28d0dd20a341b78027003a008c0f8801525c905de77d8ef71ddd031e0e680c682d71c94321409d84e2269c44f89431182) (ReplayFast.packedGroup 6 0x1a342c04323851609c41c58257064638840cd47ff8dae06ba0afc15f09e517ce2f981ae8ff70b3c80f46ed880a2682288c1d10a211b96376837a8db7021c23346c18db61b940d744b38ce21b0202fc05f09651fe604180ba8feb1c2438c86548fdb3164a328a888f9304b4099819a832306cc0d581908f4b1f243d28a7a8f930d441a78a908f8b226c5f047bf83a220523d9c64d0b2217b42d785810772464c4ab47838c1a1cb429386d30f051ec62cf879e8f4f0e2c14b85af0f4d0ae615c85808f4f065c15547a586b630c23cfc587271d1e6e2ea8733226234f43cccf9f04311e0e7cf85808eef4e9c2cb81968ee304dc097819a894b3d740cd44a381d600aa0cfc8351062207c41184a3094a1bdc0cf84da8edb166cab9476b8c4237723b4ce210ed91d0e3a189ec8ec7529c7fd476182be13c23adc1ad037e035a3acc6b709d91d5e16a8f208e9f1c0c38886588e9719ac6dc4749850a0c8c144474396b210fc5b0473da6463f0a0c0c5dd03011ab6044808507c10c9e7758fbc863f0c7c193828689d70ee415f426d89d61cba135c6ad04da3a741358fa084db09b413c8e788e5f17cc1f9471d93ba10fc5774231860a07fc118471ba91a282238bca1b18a610fc63647138d6e13ca189c3870b4e06ba084c0df02e200dc189876b02111c3e0b0802a8e0f1c1c16a82c71da11c1e76d82cf202d1b6636c8f190dff3c5c1698ea68db31b147d982d71d791b1616882c71f4d1ac616782d520351ab67368f5504e63c3a340cbd3179210f45e8467f8a1213ec545467d82c219ee0ae802a8cdb18aca1c44b389664aca228c4512165197ea5292588cbb07440368eb3033602a473b818e8c830cdca4c46358356490a2fdc389023a066a2f3c7330b9717548d145c5816602a422d45b1899a1cd40ee8689023a4e049d486a28b4b074c1d945a383b202b40cd423184621e64878459595f2277457b95632b0915ee8b985ed0819138e2c894de89c312c427084e3035e002c9e945538e5e14742a9405d80ba01640cd41b787160e240db87f08af343249c9456b8d263eca268c0cf019a04748c9819b10da04842688eb3010e059a2adc0870335153e0ea815906be063229bc4570c2a104a005c00b1be114d600585ca8a67002c2d845318016411a293c00b12191456005892c8a23002cac444d78016179a26ac00b28b9134e00586d889a3002c9fd44ab801643a2250c00b1c510b0e00582c2893f002c31a449d801632ba090c00b0241126e00594a08933002c6e8446b80163cea234c00b2a611196005907088c7002c8e4441d801655021f7c00b254d0f8600590c287b7002c6ed43d9801646921e0c00b21b50ee6005866c8767002c98c439f80164c7a1b6c00b1ca50c5e005928a861b002c8c1429b80160a6a175c00b0d610aae00587b084f7002c85b41c3801643b20e0c00b0cb9039e00580e6835f002c38e419b8016070a0b6cde7295d05360e88e0f0279040e00581ef0da61b74304915d0b01038601c80371d55023681e8644801714dc0d78b75075e040c0708cdb0076002c8a4827b011a17e467b8d29277a0c345de819b222634b40b687df27ae0de4851944d1a2d023613d8d3f029a0c3413d8537035e038466d800b22922dd4081803b011a36241ff819b1a5234d40e08d2d0766125c03e84170fbe1d043f583c10ab60f8213dc0e119f22dd466d827b05d6333c13a808d05563622175c08d1b124ef45ba858f19b600ec13d830d076a1fa43c792c504ea11ac6eb847d1ba5066e0708b75038211f469a414d99f2038613d8b75007e038406f84850299040e1758b75035e09ec383871322be066c6c786a30206351c2c3813519f200fc7a08dbf044a4afa175c2eb062e125c07042eb86da06bc9ee8d8f1a860bac6948b7504f60884926436d96ea06bc0468d890a6e45246fe836d19d2101470183b9073d0db65ba847d06d90ee60d78537229209ec3f4878f219e34a21bcc05504664802175cb75075e11f46b8915f05d50c5e13d8cb2861b04d40d742ef88862bf20dec56f0ace175a0dbcbf703fe2e520d7ccbd036e06bc114827b061a45b453381bd192637b20dec1b722da299c07d869f05de002c67341af837a06bc0a081bd035e0c5c67b83790d3e363a1bcc5bd01f6002c668436da2be37fa1b0c14b2b05070669993bd19ed06de6908cc1038206f40d781b7061a370434f803304f6363c6a3822d27310c360de81af097e050217cc2792689038e2cb80e284f709ec6b042ab88d6359a13dc27b0556363c112810285570aac34f830d05f10aae2c9827b043602346c4871b0e1e06f438381b70e260d842358ef905f60bf43358d451f3e1604197869f04b20aaa186c4bf037a06bc389830d03fa0bf41b6430d837a06bc0818593027a09ec10d808d1b121c6c38781bd0e0e06dc389836108d63be417d82fd0cd635147cf858105560964197427b861a040c34f81bd035e352c18681030e2606f41dc82fd0b5e3be42c982fb0cd616040468d8922be1c3c29a81af036e0de469a8d3319ee118c2358d4508c2125c691832f1a7e3344129827b27522afa1bcc5350a6e1c4c0de83b905fa45c417d866b05a20f641bc808d1b12457c29a86eb1bae37346e9849715e50f6638981bd07720bf41868103035e4ea21dcc1bd035e0db61b0813c861b1c4c0de81fd05fa)) (q (ReplayFast.packedGroup 6 0x34ca08896d0b55034e60180d2897b094419844518baa184c4b742b9851a0ae4197439381e6066a069d42f11ce034c4be828881a7115ca21897d12ba034c4ab8f6d0e6611448a4869f1ef623fc7759053060e0c0c5f743278fe2087468c40d392ba4d7c473897d050a25744ab90b128f24e742fb808b08ae510c3a7853728b21ccc2e8892908a2187cabb8e0909be12f434f80d3064e2bdc57988f712d10c9e473828504820ccc8588f6d12460c9c904809f07262e545fb8c3d18590e4e29f853d13560e4c4ba8c2687274c241c949ab972613045c849a7851a3a624d1ca3f15f60d4c573447180420584238499f933e268c5e3833f1825268e531834b1771267e5418a6314e926660db8af6932f519c00c944a8573094c15c832c93272b9c5c581ff17dd262e0438264930b522c473497d8c2a239a4aec45712b925e652e8bbf06a62f524bbc8af15d925d62608c288d8f1c84363854692bb48bc473c0d311ce25742ea8ab892bb257403a823e92e31a1cab4496d840642c24a1c5d512864eb44b7896d046d25be9d687f58e5a1fd44b749438e5a196c4a1865692df4d347bf82eb002d25b60fe87f10c0a1e0a4a1c6291eae1ba414645ab88ae0354a21837905fa0bdc38187110b561d3c0f9908d128525a681993451e79259672381ae819f033c066819a909b21340d749638e663dfa4aec0d311ce2ae2487c347121d256643381d900ba168c10a49538e5a1bba4a1c3890c9a181c0f2880507720bfa473c8e7128602b4912494392a617344a1821b03b2506a4a9c8e71271253e31694c49287239c11148ef832e1b4c0d748e78436239c496935d00e201b439989430b9a0de4a9a886723ba168c20e85f511dd252e19082bc91cf42c4031821b01a64d3c9c08d97198616f447349438e664f0a4a0c05d042916961bd85a506e5246e1bd8fb2921b2cec0ff8b1e92171c34377490996ca0d4c526447988f224247a582291cbd2426115822f1c7d11e68168f35045a396a1cfc39f08f1240e0ae8ee691fb26641bd48db870e236a473cb4915722c745b08231166923865a48b6116ba25845ad480da68611dc44b47b38fe23e7a329c6532222382227fc4ff16ed1e7e380870d0ca5111e39991aa81a750bc48d844701a64454a7a4459a8262422223c8fd0c2223f406982750bda237c14682670c1e111c32686470f6624a49d7444784ce034c13a88fd0bda238422b93610c763f4444684471f8e1e7c7e283fd080e11647e784f30cfd1e7e2cf8f191d0200e43cf822b11cd111e069826704ea23f42f688e108ae300c31d80bd2aee210c7e88fc91e32111c7e283fd080e27847e78ea311b9111e5bc890d0fc23dbc40684472a7123868cf941322ed19fe481867f152213f463448dd95f62bdc2848a3e91b719f43b848d5851a064c0ca80431eb9211654094ce8213120c084466fa6622902174c32f02ba13ac19540d39eda034a158c5091511034e47e8611269e034c19988fd0bf2300c133837b06e637e417482b10d4a237447088d511b6073c50640d391fa184422b866f04ce211448580d31281242e33788fd108a18441338071121625061b9912b19bd170e2c3884b0b8521163998457235623f4303861104ce504c422493d8e6651ec351493b857e4cb249cc16d265124de7c08f37044240da49ac22504563c12499ce171cd524b631694cc925739cc734466f91fa193c33780d49253065c18949239e423dcc10e8fb88cdf3db447e891b0c9e1d6ca2193610b9a191c326859104ce482403680a906f6248c73b866e9247300c17488d68cdf181c0cb81e51dce06bc338866f01f124761c3819a9237184447e4919851a005a486c0410b4208843cf490b80da3acc33e837689cf0fcc273841292130984043877091db2bac1a78a46810317940408417276232aa1a2ce210056039c09e425f8bea097a19bc8ed066e29b41a28a8483d30e840f448fd88ae099ca218c1111c61ccc86f865903b223f2483cae729322bda480cbd122ea2efa320cae715ee190457148ff959e23ee573830115b523e65798af109822bda47bc4c115e123ce66b8d9104f23462478c4f71cc523be043826304c205743168f66866f0cdc1a88a7891db0d3c1ad8343182923ae4758c31068a302a475c351066e306a474c2691f2909d698889bd04ea09bc78648df84ce49a446f48e79f6639fc13a8f1691c71a4c78c8e8104f23f4a46fcd492626335a469c5870b0a3f8a467c9a1080a538a465c5eb0f2d23261dc8efc9183201491048bd829224ba45cc08727d122de28993d4914f45bca7e88a6916b06ac0dc813c83ab075499d48b1914e08d2456c08704c522ae2c88898903f0cc435c881e914f16bc23248a5852e08d244fc6b90d7a36e2427c5ad2a6d070e0e1884e913b1ae4198479b846e01543cd489b8a1252023cdc237274e1c543cd489989ae187244bc6bf27e1225639686549127165c293867891234324965488f835a06fc068488d8e023862445c4371421002e00583d2911301741084887a7b20f42442d3a5057d04062c48100910720140d748798e160c8417d487580b2085a435c00b079d1fee7a187fb1dc52166395841c90af3e7c10b484f8d721602426d1a90d1e1602422d17706f5210e39c9532907f486c198881f8d7a1602405d21b06621afc2394807943a10f451248058d22) (ReplayFast.packedGroup 6 0x2bac1808ad686c313041b04add95ba2ba41808ad0958f10ec95a82ee91db365c40e85352262418c10988e315862b1451a8ab713b22b1c221885915622acc55e8301251d017e02f8438903b14d49a693a68e3b1c7457b474da982241a29ac881244a32ec29a874d1b2e4e6c109813f22460074430881d03a2043c0a08eed07d23bca40ec01d10c217e42de881d19ca09d240ecac3158a276451a8ac71c8613f48f98ac08e9b14d465d813f273622041098d97244a00741778861103a074408781411dda0fe43a68ab8903b007443082ef0bf216f4476881d08b61d3240ecac513b22aec55b881d146a390c0ba84a690c316442f68095032e1cac5de83d9002d14d665d85bd1102084c8918b071b2e14d48de922518222b0c56289d9156e2abc22181cd0c4615fc8ea885f10c213dc3b387db26d647941998175256228d240ecac513b2207455d4535a98632ec29a821305de116c3b18ff515862afc2608abc960f164ca618cbb04262c1c585903d055e4b8a585c2131976530c4408b071996175c2d68438960f0bbc22d876315712bf679093451fb123b65618b11148e2bac476876b15f90d865858a4306c22c1a427c1f1187114d665d811f109e14d2563cac3156e2b144ec8a3524722b1a65dd39b1976034c65fc01d0c8e334265dc2131976304455c4cbb827e084c65d864b157223cc069801d19a132ee2e890df207a3242440c1ab2369084e49c8cbb044607bc2d782130b2216a466885d68427088c2d782130a6b164c2eb4213827e088c2d78867028207440d581ef1b2e448c2e88535237e084c8c986891a8a19ac18985a7065e22041bd4535a24632ec11185af12b2336c65f8cd5044632ec29a4cbf844616bc433814103a207bc6cb8cc1232632fc8524cdb844616bc8918cbb12b2238c29a8cd58c9618ac3a183cc99a317442e68c3896bb2d845ad84c116b933362d6800a86c31c941b04ccb8b2650e265eccbd1c7133064718b7506e132fe1b8837b04b2005a65ece97045a39aa65ac1af07b218e2659cac3158a2aec51a93cb15790f367908e5104523ee217ed3f7079a384c2da82fc994318dc6504caf8d0e0f4a655c0c113b9328605c82a4993b49e42c04c958b5e5072648d3670819323e00c816700b9323609290a4990f17c42fa827a98f3191c0f2864d1abe11a2341c6850d0530f602e920098731a6c34a82ab08d2415a60ac18300b9304e33386d520ad301e06989f88d071a0c0f240ef81de0b0233dcdc508610cae195832d04ae19ea1accc0718620d6453d420f8d12083a0bbcef702ee12246a041779dee38540bb420f9cea083a272c413081a139439745678aea159a603c34d06962a42601cc31185a13ec6154c01a49253fc5ea4a2189f214146344795892e1e521c9c393144228c42208c84944310f42218a2097ff2d344378b6c841f083c155483f8dba1b4c44146538ca610320d4c1b1035105760ae883e94670b04a198498872728cc653843f190d03be077839297fb1c5438486a297d31cd46fb4be78da60a225e3c5630ade555a1b4c36903292ef62cb84d70da61872107c20f105d2e9e2c4928103ed2c161428b0505112e4e76084811d892dee2b78cde96af0a845ab491da8d619ac07980ef123a0af25b8c2d716e12dd6608831d11c52dc61678fa69097161c9b8803b10952dbe30d828505120d949ce4b6b8cd619e25b4c2d516830b2478a4b3b9e2e3af41678fa48be750cc23445ef8bde17ca59cc72f1c1210724ddc9bb007e00ec7324b359bbe03e20e9c1d323411d5e3ab8ec2961f0154a6e8857883a215a582c24b06e92c0633b82aa95ff14fc1604aed8a7e4f42554c3890d12135a553c6f924c524264848b48954706ac21c48838712220a54dd04f1d3e05bc77a49df93be08ac7654a79a37a44fc8544a6d83360a547c8457b8ada15942bd46918d22481a535c56d0aca175a531c5070a0a2a422cac43b0b2929062cc83ba945f2ba458283531481288e9938a8c943b3adc7b884851ee928367da8ebd090a3eea4efcf1b1e46121475349d584563c9a477c72b11dd22ee45d8ea6810335246b780811ae5270e50583bf144926fe46f86c104e908867bc900b04423c9a2b3c5670c391e0654d89d5087e2aaa177c9df15fe277c3c082ee937b371421b49bb9d0600dc76042a1a6ba01549ad80ad054104267dd8e7f1f6e3efc0848ebc835306a40c643138e660c4a081c617020526de1a7904884870d64121481d887a2072014c1ab005126be1468ce288d7074423541138886044a4d5d3531ed121f64ba887c864f0c9c6af494b8ce2252a4d4c1c921ed168e1c585a283cb25f40f249858882475a4bec985003925d6a0f801c8f6707f43d9496f88824b424b6c359135125a62ef949c80ff07ac03f47b5869e1ed24aec2731c0924a60e8912691ef07fc6f148e7a192083ca1142b982ba0ae23a7c74f1dae11fc81848c99d823c6c1678fa88e9f11f42458edc8af715d42bd44e789ce1032176c01105d9034e9a780d2856f22bc15b44df85f63be47224457851a39dc78942b7a49230c2069c45711ce48bc22b897d056e510c069874f09be0e2417f85af26c2256215bc457056d16ae142853f04c90ade0f980d30e6625f432c86570ba2391c15b86d08a7f0a1418e82888a7b1ccc0f986471191137e473861509bd14de77c8f2e89bf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x339214fd1bf10ea0a7a1eac3d50cb50cf61aa833d147502063f880811af131f62458ec2981f120c8184be58a5214b42978c7c97533fe4790822b1f712b2e31694b4893f005c0cb849e95371ecc10c4a7f85c22ea2524c47d1d61227644e8ff6944f0a543fc49cf880a0fe4277439387fe3bb20ccc393033125fe7a49023058e40aa2a8c4790aa1258e53f833f181d202e83692212895201e8328e611eb22f94833478386f2202a134c6050f05082627d880682ef09a4104415d897e05da013c02702b903d623b80f492130d7c94248f38e6a2422473c7232a51237e46f88f2914f15cc4b142998be20a62136c08904d9128e0f984a28def0074069897e848b1bdc12241158e4a04523cdc5d50f351e9e0f787a689a313449c043c3838a48321d0c3a10785202e9bf88a68f0707bc3c1474b83e61d2a403c35122e9082616582088f03239c9fb40f581ea202a0ccca270332201a1c9c7810a160e4a3c0c78119ce110c3c089cf19cd06662218198931b0cfc55a48e99eba064a346cb3114921424597417382e62a6a1a1ca3715620d0c56540f3857e0af4079914284df09bc474898c85330a64a09426f9cde3c441378f44824b15bc34681249a7f2534691ce75215526d64da8fc89a4341ec3ef4cfb839a505a15cc2bf05720af2677c1bf0e321e5a5e2c797086618cc1e94bc399de2f4a5dbc29724012ec63ce90a919f510d621a93ef1a450eb667b8dc50f2d05ce0b983ac94c32edc5308bc297572ec45e28bab0d9a2f0a44ece5501823a3243ec87d20151a2e345912c90fb39547938be51fd10a7643e829d036622725cfccf7086d2e7679383b11fbd2e261c382ba90d712740c646e39b9621aa337c6e30cdd278e4f193928f431cd43d049e3a37a278a05ad511016a02e41e74205840a11aa4f1cd212a72158c4f14b87970e2e245cf86cd173905ce0b981751ccd34f64a6829c86830d0419f94829a77064c8a0898a9a6b53a424194ea9a6705dca748ffd09023f721e2c04d0b3e12541e24c5798ae3172696cf1b1fc208b472742cd859a2dc478a4bb397662efc19c8a5c9a530cd451d4d279782303419f8a7c9a4710cc21880b7296934868de953910fa53b414e4d1d9a1a345223dc47b1fb530560fe82110fe2305268dcf211ff208b47284c15982a41b268bc67f1a2b3c9c9a28fde9a1b3c9c805822d1ca9342674c922499ff30bc6378353151d33ee9f78211298a016421c4cf993ba2be42218af699db33b40d74cf781663e72537c33514dd273e21e89ce9593188c3108ac899e3188c9094cef93f2110c5e844a795ce2bec567834d094d06260c48185033533b63d986388ce346c48428671262d33ae35994d8983f540c61d8335183d19be3378b0298af13ec62b4a07940e280c51686cd145524fe1fc893e99d3116c6d84aad839a43e253ac735281128e651c8a43148a1b3451d4341955a0d0453a4ce78f02274c2208a9899cb14cc2c049619cee456a300c9610c0132b62b1856d0ade32b44604ce3959628dc19c8acc99b7336c5664ce195962b3456c8ad70676526266ed23706e533565e89499177d31e666a823d246e31e266dd49915ad31e663c9381295a23fa66ac2230baa48dc63c938111fd19063208ab898f3335430a8c79047a31e466e84cd246e33547818cda99bb08ec1094cdb84262bdc57384bf15e20efc282861115f531e666a85cd18f133561118c8e83d3198c0f44cd18032119a665d34d10fd32ee546843f150d013e0e6804e995f2b9c57d8af713ba2ae47728aee993b52b438e4c8f9f863ed478b82f91cfd2d1e7408fc901823932402c80510fd2c4628383be8ab7020c2ad4b0b862e3272372c4130dca1032583c0eb0931242634393f491d723ac5a347a58f4a2422579c685195d0f0656383c095d71b5c28a4ac781a600743138629002d27de0e68da293af324c73449cb93ae27dc4e5497986b225e238dc71b1859258686383b490c32adca4c8ac2903b00642d546ed8c5a26aa0b1ca1318b210fc625405b80b6058a372c3e50a49154681293451e6914d600d8c8e8427207410989391571084e29a82130dda084c29a86e503c2154400e86e712c11b9629a88610c9e1b92430c5a90b22175c84186d311be09ea372c2130a6a16a41ce81e129c236342a8801d035a1b9466888608dcb1b9413a4535842604fc4d0839d11c6062c29a481d84264e6c4d089ad1996304c13d45358dd60dea253c9dd15ce2bbc2538af886c31ecc4a042fdaa720bf2109d123027e084c9cd853506c2365c563828d103a258414685972262418c47788590bda42048a188ec958f44c43748df912c120761b085350b2e418c9cd828d103a23bc2f68274903b207406983610b2e025413a496199be49443bb8566903b0d8429a859720c64e6c40e801d0c1223ba40ec3610a6a165c40e92510c39207600e86070eed0d869cd88810426448c40e836120fa1efc6cb8ac70666530c5758ac3158a2adc55f8abd13b2110c4b04aeb8e7a3a2c56e8aeb09822bca563cd9706c204fc891907d0a6a084c8989081065a238c476cab715662ac44d88ab486c322049128d97027e14d48989063103a22041099123003a23b4199837106f655a442c86770dd61a1c0cb90811a9a54b4857825904b62b1c1b08ac3146a2adc55e85071cc50d8607d873d1d162b741b08aeb95be) (ReplayFast.packedGroup 6 0x95408f8f7a8f2701d40388d7b03b225d43c9425581a207642dd80cd00e20fbc09e811d00ea35ec21d87ff051a0a249a38281068a0934128825514ea165c9ad8197198655a447c89be8fff365c0ec80d100e20fbc09e811d123a046403a8d7b20c644c47578ce526b619dc3748675105e5164142858104aa0d123c9c345049a2d5a3b5cb59149a2d8c3b58b488e3355a433c46dba0ae1b5413d46cd837a1a542c9869b20ae50e43ff414591fe05122ddc0d129850d0e47186db04e90a8629983d2828b3d6c7d1412191f2241a06ccbb31aba0d2c53740d181a2076488f875b054203441a181d901aa510c9b080d71b9602a436684cd01b204842dd81450dc71a7c66141459b2e076406b80a901aa01c4a2181ef26b6051436840d9a6be07641dd8cc30ac60362366c2a101a2076406b80a928864d846e580d5068612fc06980bd099613346cb86e30d9a1654511949b28ae0eec09085bb15f60d4c41d46cd85420344a2181d926c2372c6cb84cd01ae02a406a8343097e4d94090898d0b77145c8e941459a8e0acc4939390824355b430d8b6f08190346068807100da365c26684cb06860a8409093650d3e0e1c21d84bf064e26fc4b9871526ba1c6422693b90b760e1c1c580cd087612fc0a289bf0c36145c1c58a32828b051430d84051f0a25dc337866b159e0dd44bf4145819a208451941218d3e076406880cd025e0a84366897510da01c4036834311b605142669365024211345ab93d50f26186c6618edf22c11e4e41084108d9b0d0c06986cd0cc21b341a180d314d606f4068812f019a07640cd807100da0a8446d886d13160a1430d85a91f0a21040e046cd828a387406880cd00e201b41a181d911b61e4c0688343146a05161a188d701a20334038806d0686076446d81450d9a2d5c090c12127a2464a366c0d1019a04bc436807100da0d0c46d844d1b2e133415093d526ca1b3420288218a4a1bac14446cd8822186c13f89770cde3f3a0a2c1d909960344066812f10da01c4036834311b6066c0a28d97099a0a843668793a3264e04903856f01dd1b3622680cd087612fc0698af10d9a52fc9b2887d09ee28e42a18833159e1dd43c9882106962b8243ec69d0be6277c66f8a3281a3133426583430542099c0ec927b298e4f9c068888f1a8202a45259193270211dc61e8941127215b42d5861b080a273c337887c949707641a1888f1496365c2668223087612fc5678a3f15b62bdc9ff8ae69497531c9f38888946b4d6c6614a33a8b2104414288db2739277e30d8b6f082126fe4bb890686072ebc183830317e126364d1890692072e1c5cd483b9446526c578918b15ed16de03e9548868701d41509437244e06e405581d9027202bc05681bf0366034c11f823511621a842e7919301d628cc83b8f850a7d0a8634f80d3068601d441d80ad1b2e04bc26581d9015e16dc26682a100e201b424d8e990d8208446a382b32842359a360ccc3157116de1a1883b1b2e04bc0ec81bf015e02b426682a100ea01c403684bf01a616dc481869914d6504c60882750b521b048284903998626322dbc0ad01525324903821125ee16dc6a38c1104ea26fc49348d183de352241dc2a12411126e0f7849a8f0f3ae47c684851f1113463c3883a8937330c468439f83b221b41cf42a18d3e0d0c066843b025e01d4038806d03b2132c2668d97054213440f7935d11b621b424d89031b2e133421d8135097e35f49b289df1419240e55b8abd15862afc55a8ac1039e35b2268c0cd097e330c4688ab7157a28d456188db29710a861a18d97025e237c0678a4b03de240c15084d106e209d2525c343099a10ec03a84bf1b2e330c3a648b1916208fa4c6d4a30e991af61a58b2a8687076406980d127ce49ec05580ad015e13346cb83430d7a16f40de8a6b240204e4a098223270232cc84288fd04e91af66cb8343099a035421d84bf12721d321a1c1d9099a365c06880af015a02ac06a843b24f64f9c44784bf01a604e4a1b823f0b7a4e1434c86a10b9e08d410c919301d628cc83b8db90d7a17bc55481c10822330414c84f7149649e219ec343067a263451a4a4b866629446b8917516aa2d2c9e58a4a8d9b2c245238adf161a2b9428086cc9b1f23f41944d8da8ae50e26c4d03511b23b826c1cc2f293231aa387cc6d293230c2073c12d03e2039c3e4870f094135fe0fe87f129fa45bc2324a5194a22d4c5be876b16cd35f6a5d8d709aef0c1c1818b329acf41bc47046bf8d7e359a6b9c6b3280535c65b69499169935be546949914f524be283892e9acf4b3c9a1468d8f4a2cbc346917516493586a318a829abf330ca358acd11fe2cea6aed47514f5354e6a6942d149935361a4835514f510f621e8af69a9713f46d24d499986235a6a3c2f705f616dc06c492783e651dc74c47078e0e249a6a1c21d1f1132869958fc2847308e40f78d08854b4b2c1528ca128c1350644793e70dc5339e3858701177922b6965823a82ef177c0bb42a180ea4d6c8b082a10b4615b44564ce583620dec1ba833103e20944710490382c2240a07cc1b901f233da566cacd1cc62b5a486c90d15851c8639085489137226ca2f4c7d8ace337a5c4cfd918fa3fd2450c8a11e3616247f04b719ff2367c7f243d58e660f52165c2cb1d75275e4eb8e8294773afc5b88f1889d72e24275465b89ae)) (q (ReplayFast.packedGroup 6 0x1e0e112822b1e0d1d7649a89368a37056428d40bb82b20e1c0e88003003a0fd41fb818f026a043408787c9129a33dc04280bb08b6016463c46618e660c4c32a840502151936086810f0cc1155e27b84cd097e000c5098c5913ee20f43ed89491b2e309a1c0cba3192e32646fa8a2886fb0e041be8b328a772bac76f41bfa262418c42b409ba19e1e343ae87850fd600e42ee807d07c647c404d84cf133906de00895148103034c0408cbe835b54d46688c948103185432785d51af219340d685571b02191c06985cd010206dc67789990a760ffc6c241b7a7be1daa040cd7924d206fc21b871d036e020429d8d8481030ffc040476b8c2a084a3adc2292b0d1d3e02a80768e2b1d7486a471394b25412044c0890ee11c2676c9015059e3ce2368ce7528cd0c0e1818adc86df0dbc0c446cd81a60074348c6af29cd0a9615290a88ce722e40c7466199ee1f2232ec039270e074a2f9c039006638da0bed37910a6331a05fc1a1017e05f202fc1b900bd16ee13a857114991696021813c88d704ac23545a3847e084a23fc47f0916292223fcf4d08fe3ab22bec63d0c0114de873934325e50ace0a591c4826f4b8496585b1000608cc09b935108b628442694137a5c2365c2d880030416080c119805503fa1fc40f7870d0c72418c6e48137087614dc159802b02c22dd43b88a27065e0ccc470453781de0b0401080cc8a4307f43f881ef1601134e5d48fb90eae2dc224dc44929c51216272840d220a06ba22cc5ef19691156269840a887b32dc8dc8d5a87b752542bf439f8afe4744983438584fe025212acfb507623c5a11cc705121508c69b688ac8403192c13d41e18032004403bc00300ed0766037912283a700e40fb41bb83e238840dd40e7825a043c08681d103e206ec00c808308d6039a0ddc26304c2253426a41b5816a42a20c4c5230329035e5b189ed08862d82068c013003601da066c051017502f61e384ba815b39a471b822d1d1d029e62780a7172902ae2fa826081532a046b0408da0d23a7c13c8f5880eb023444b40719b26420c389406d8b0a04a2012c5a10401000e06980d1004a000c056806d026a36045fe8593037a537c82b88a3266a0c9c47c4003804a06d406893e1004a06ec0ec813d01a200940da902100da01d425f8333037606fc1c280030b4a1d6c19388df0a4210ec430400381a20094036807507120e140b480bd04ce41649b28d6919ae132c34f832729ee34940018d1f19e634c42428adc80db223c012c02503b2034c05680cd0cc202ac036807101ae03440ec81b90152051673b813c80e3034406980ad004a19840558eb300e2076409781350ee2132c34c865d0b46372c9aa878301523a6429b8d8d028a0702066c0ad004a034406986610156033475983e11e26034c36640ab81a60094056866101a24f1c93d80a901562582067d0570d3617ca056c07501a24f1c05480ab015a50dc73b40ad81a201d40f04025804a01d403880d1015a04ac086818911a21972057d42111c102b6012806d03b2034403889af019e01d406980d728864d84056813d204202bc3758edf24a231f44a0845918221b02057c0d1019e4d8481081d9288604f406b80af015a02a4012806d00e226bc069836f24a21a740e985f31a09033e012806d01a2076406680cf07c212740c188d4819f009403681d901a201c44d78333019a10ec03a823104aa3acc8208771019e17ec27b81190dd63b7c6cb9161047109560f8857d093636646084231804a01b40ec80d100e226bc19980cd087601d4a858231027a053408c811d09ee1e4c9ad8239a67e357a118c0d106de0094066877113123aca0e9c1d32415009611c80d10462043408780251a1108e60688231021a043c11c41898316269c0c4423181a2078631a93c6828b252c59a40d183b2034c0688255028a1c240dd8d810aae07842de85bb00c601d49af81bd1ad204f42c994df1146455c47c87f107120e2c1c28999132608c4260847d17ea0c146de41e181a22ff40a2c14504aa076488f41459b2e16ec03a83db01a60e7c0688255028a078453580710b7a07641f7876f036602bca098d8f11fa09d4a10906f0ed50f6e0a285bb01a601d406882550cc206f4038806d03b21b440108345015e363413d86cd17ce415a118cc5917222fcc1188c26828b076412a911f073e16ec03a80d300e2095406881d902560fbc3b780af05ee05121cfc25501a20764a18813c867b1d3c6cd42f785ee1a449104145a6b607846cb8cc30289096e2c686731971051657c8aef087a051212ac0d104aa360438a80d3067a096c03a859329be4ba4193845511f10cf60688bfd04a9096e447825581a2076406985bb00e201d4066825526be06f4330833d26c6096c34a869b0b2650e40d78bbd037a0fbc36686db11c634cc2b88a4e867b047c1cf84b884b716ec03a825501a61a542c994390d3606bc0de86790d9a2f9a0f4cfdd1eee3fbc7d68fe71ffa3b1c804858b0bba03740f442558b76033403880d103b2095408f825a84ab16ecac085bb019a01c406881d904aa047412dc3ef027909562dd80cd00e207641f785bb019a095406881d9027a04640d8807500e235ec48e90632262365c12d832d067a26ac4ac8bc707b50cf69ad8cc3067a28ec567425ba26206c4672837111fa19dcab481f1032e096c1a2425581a2) (ReplayFast.packedGroup 6 0x11ae0ff82a91ed506de2f68261207a06da22bc4ad016911561688c92885b3ecc7e8822b1e310f566168443185d0f2e3198431079616b42dc89c507aa08dc3d443d587aa10b42b1856d0c6633bc21885b508aa186c5bd445588aa18721eac63308620f1c1e585ad07a9111e6a18f50885b158c1dd840c84b7107c9ef418180fa32e40c085dd04f21974281825a80d71cfc8a7806a845f08bc8a8442b83a235fa1e8c49718a90ece1fb90a8870308dc3d9947c86ff06542dd4367836606ac0c7435f832a2932194c59700c216e41e984ad07a24e540f7869d09ae1604333866b235218dc2bc432383720bec43a42a3854611ec7ee42999ede39340258298854712042438ffc853339347e98fc50b1600d212bd29504720aaa128cb9f1b6107e69d0826483d30dfc27f8b7e82331604105880481cf1ce48d540af815e12342459004815f3b1c2438ec880f311fc7a7405380e6175a005c053015e0744005813d01ce04fc08f842f23b6255c08c81b90d36421c2c98159070e000c00e891d260a494476f93ab0cf24d7c40f8c3904a2086c03985d51376388430e8079011607a412b833d1176287465481370b1a07e43c587c119a63ea42458eba84af2d6c5e58c2717e60c0439e4251837a0bb43168260836b0874115878680a702bc073805282db414c66a413788fe0b541638ecf08fa3b4a073c1d12341014e0e8800b015e476c898813d0372039c09f805320c605641c3800313360d9c9288edf026e0c8ca3e8462826f004403982a304c1039e0ac80e6819f28947318a0a816f433403e937a815f043c086800b02b20e1c0e88003003a02bc05d8019016e11ac35680cf2702464c34482b506f21c642cd85970821033e1c38159016e0f8405781d10016043408780bb20f20d8c4848003003a33dc00c846b036a4a6412881370b4e033a09bc16d08e102de0da929903a20e1c0ac800b021a043c05d80af1342000c00e907d016e0d8c10982510baa227c09b91bd08e2116c9c2856708250946898912b08e106d60e8838702b2002c086810f017602bc041825704a217ec28881368177000c00e836d1de502be0058159031602bc05d9081065904de458821281f3000c4408083019902ee1c3870d22621ae436d40b782b219c419440af821e04340058159070e0744001801d270241f42fd805d129a33dc3fc837922624c5a055c0b52629002e34f81590176000c0e880ab1e260d9c8d0854f070e1dc405b84cb099a002c25f80b5262a02bc2238a10815f3fe47dc8e51045e08fc657400b82b202ec00181d101560ecc7898e0f2342153c08d83870bf61dc405b84cb099a002c45888888017002c63c84070cad002e11e8333097e002c81e8bc5142202ba005c23d066612fc1c380f9026e14ec0054137911602ba07cc70d01cf247419840af9c82241a055c0bb0c6a02ec073800301f202bc05c81d1099602dc059801d026e02ac0ac838726164a64841800b08620ffc0c740ab8176039c00180f9015e02e400e80b70d3e04dc05984cb099a0e1c0e8851526ca1ad405581b50856134c60880d6836b05641c384311dbe002a09bc62f0c6610b49b2801718fa103207cc0af016e000c00e862b0f2615a2057c0bb02b20744057818e81eb1a8434c88aa815f03d41af83330a4602ec07380b7099613340ac81d1000603e4203813714221d8c0574137899a0e1c001801d20761ccc25f8dc921be195c657836126be088a07cc0f506be0ccc29185190176039c05b83870006007407c81370c1e1a0c330870d0532391c0b6c66b265904de399934b081a13943298e09038103e626584cd097e000c50880af1b061c3c2ff8c7d1ff503d605d81591e25039e1b19354817702dc2668159070e0744001801d026a04b4086810f0f92253467b80f50a3202ec2ad80e704ce094c07c84070c2a28441e68afc81f3299c43440bb81ea132c05b810f02b20e1c3e4810d129a000c00e8cf70176074448286712702017473b808514ce118420640e7825a07449ea80e70ab64c2c2b28c9081eb132c05b810f02b20e1c3e4810d129a000c00e8cf7017607448a040bb86c6062ca8a8085207a20341f98db10aca4d9a05bc159070e000c00e81370c9a04dc00181d102b2063405d8363003a05b405b863500e633dc21384cb070e063c28c80f501f20c8428a40f588e603d42ba941282db02ec05b8159070e07443b88f1306ce1a7c76f8d7f047902ee09b84cd0176132c0da40b7826e115c9718137089610ec26584cd097e05641c381d1016e1f241d987710232153c78991a11c1e0ccc1b38519080211d41c08a0d0d3e05b44834381899a12fc0018d710aae0e0205bc137016e000c00e80b31cee109c22b843b099a05641c381d10a9e3c4c8d0818f066610143718c11064a1452371c4bf0dc6218222bc137099a02ec2658159070e0744965805d176242a410a85fb296a02cc29d8456826f13340ac838703a2000c22d8137026a043408787c90ffe299c63c805d10f6289c94c8ede8fff116c28dc5d5047d04de266800308b605641c381d10a36146420284010a4604dc1d987710bf6046c63c8edf042e179c6bf41378c6a056478981d123421334001845b0e66421c2658387061a1ffc06694530ff2008417684750baa4d443868627265a44aca358137046d1ffe001801d0c5a0ea43c9c6990625))) (q (q (ReplayFast.packedGroup 6 0x8d41094771801e2f123aeca4d038e07144f5474d93f22f245df93bf17a51b7e4fd8be117823f045eb4447926e1d7422346c58d8a08741158f8e8d8b3d941128f0a864f0c9c36240bb864e02ea07ac32701e9095e19382568d5b0c9c3564089864e02222adc3270ab506fe19381be88b30c9c22c42a1864e0a82100c32704011b0619388b08cb70c9c32d4641864e25022bcc3270af117c61938cec8bdf0c9c5834583864e2baa1b0c32706c10e26193838881df0c9c0774557864e333229ac3270a69144619385108a7b0c9c6434533864e2262298c32719cd149e19385ee8a2b0c9c42b44e5864e14f2270c3271125135e193884c89a70c9c4774345864e0d12268c3270f9112ae193877089430c9c4444269864e09a224ec3270f7d126619384e080bb0c9c02e4485864e155a23cc3270a6511a6193853088cb0c9c2934463864e1452216c32709ad0fbe19384aa83830c9c0e043e1864e1282161c32705850f66193849c87730c9c234436d864e1192197c32708c50c3619383ee85d70c9c40a42bd864e0f82155c32707b109ee19388a884bf0c9c1dc4233864e0db2108c3270619083e193827a835f0c9c0d7419b864e066a106c4432931082e0a58d4a83ff082c32b90df0baa07fc32b85d5079a2b9a0ffc37927022fbc5c58ae703fe3dca105c0d30e6642cca71871a80b3016411b42078a12072492c910b24bd077e193855b04c906de55b87dd158503ce079917e82330c9c33b872b020a000c00e9569099604640db81af05562bac36986b5105e4d1c9be80b504be330c11b820a836f0464ab484cd0cea19dc0828003003a3bfc73a845b1422077c68286e9036e03cc8bf8fab1ee63ee44da8a7f1f91077eab484cd0006007477f8119046e000c508845b0ec61b0208cd56903be0c9c001801d020a1cac33b86750232040cab484cb2596133425f8521035e2bac36f86b5268e08341038a7908b628445d48640841b097c1068211047e04d41bf420d841a015449c820b9f3223b20efc3270cea040c26686770e560414001801d0e1a16cc77f8e7508b61e6400780192136121208cc327057a51ac35a801b035e39d43cc4103864e040a082c32723264e04082866b02060bac0019381003a041434482332ad2132c96584cd0cee464c33581df04160464290862f08b6284411f813526ca134a0efc1df00064e040828689046619dc8c9866b003a55a426592cb041e1cac19780170a42481c2f889391f322ae2197c7b30dbe1ad412f8d4506fd0bae19381050d1208cc001801d0e560bac56384e50ca908ce193810503be4e0434485af04660bac48c4233a702000c082872b03be464c1198479232635144364233864e4e042d786b512321a7c6438a6b065e08cc8914105a702464c00181051a8a10b434f869b08f204fa216d193020a077c9a388eb1a8a3afc16f8fb31fa23c64216868309a111e6193823301a20b0424c892d037904168c982b50cf2077c9a3800b0f4a464c2cd859308f204147d98fc51e3210b47e6955d1d7e010c3b7410583be464c265813508ee041223cc5830b2621640ef934700161e94435832703be11e49a38003047e168c25f851529ce33e43a645838b26166c2c181df268e002c3d293812326418c2658477259621f423c8fd11f8a3c647e38e4d0082454243ec135020b3afc7d98f1905aa041242cd193056a337a2dcc5970c39077e6cb88750dd2365c08e938123261a2400181df00160ad443c837b10b226942d9801d0dd619dc77f85b91cea441422d840e83bf464c1b983710a46074443e81b303bd21f6193867501dd21d61bd800b06e51346184803d09a104167e58ebf1f8a10b40828f1890db1a7c09f486ba32613346b18be9056a415a0e1c70b038521a6193813106d9129619381d1094915c69be870686bf238c2b8835e90c30c9c2f886d715d609ec2d1485396562cbc28384f9149a4244596484f8bf616d2420d56508f520fe19385910d361a542e784d7002e226241dd393218245c2410cd53164e2efc1a78a5c88e70c9c239481f80de04e22aac7350aa9203601c858d02f91ffe0018a108ff3412c82a82f91e8d19f603780730cf91fc67fc859f1fc91f062c68589201d1ea610d892d1985001e24b8006864f0c9c533832726ca4dfa3c9c00308b51e1e037807300550c9e19388df1a324d146b447778b0e4afa3a7c66926dd001e00393728dbf1b5436f87b28dc716bc64646db83de391c3168125129d1b4610d893322c232f2362c3d90d451ae625493aa8d431ccc901468f8826104422593d48d073ecc78c86c505aa351475f46718c460a4a330c43b0006538c5e14435886a2842326c0450e9d180600d801300ed17fe335959082ef16340bb45bb81021dda0c0c58d030107c60f886d08567140415942a581720a9202fc71100bd02f634780bc897b0a5c4cb416182c212f202cc059144d16e6069801d03fa1fc439689648b6b085c2b781ef0ac6348c108458b839e000c67d457990d6064a08ac1cd02290e262c98c38841f0e2410745738b1618021c3c28d16150ba61c382e887170e2c53645578d663e1a2a7c9751a7d0b3619982cc8a7715cc656405b8b5a016a195c28d065514462c9884e89ff4d7458744e58b2e20fa256c00313b111fe1808a0088f72f445e48681087e301a239c55b04c111c614681d111d1) (ReplayFast.packedGroup 6 0x5ec0068cd90a5614a47068d0302ea05c4286882b0fca356c695408980e205ec66c800d0a5614a40448e0d1a06382c0b8848d0a1a20ac3f291a70d3e3842044c07119b20f7c3fe882b01e203f434f800d19b202242c3817b1c661fdc68840fd99b20f7c3f587df02f6003407e869f1a22161caad40fd80e2003424680fd0d3e38ca07ec00d0b0e524a078c17b001a33647168d0b091a1fda038c0710a2603c40388d390a5e14ac2248c7281e303c407e417582f6003412d8d0281fb01c469c852f0a56112428f8a9681e301c469c86fb0a5e14ac0d1819d0dea03c43758449190625b45ec40f19a7201c42a5817b001a33640788d0307be1fac20287df29ae344a078c00d19b205bc2458dd480e314ac2948c65068e03f42948c5900e2145c37d81a3033a1bd42948c6d12da2f42038c0710a5e34e4225824880e30d1c69c800d075e03c413381750de60f942268411003a165c298807107da13b40d984670cd2371421c8369054a12c42998737066e0ddc18c42a584ce1bec0d1852d0a523084aac8a2b193e0a9496a8ba486d3165c36e860908f216020bac0f1068e336429785291532024c0018a1e81e3000c1a38d39001a0ebc296852901e2116c1f284110b2e0da45268b7302ea0c64374861d0d0e1cdc21643699a72116c00683af07ca104430d8cdf2aea199c276431982f600341d78cd91b9e3afc25b884d1bb105d60bd8cd902de05d468740f1868e00341d780f10dfa14bc294831916ce2df45a989ef0de60f945a284110bf2541a18ccd3906320f9422d4319868e00341d786fb0dea14a420886450bf2186ca36836908da329c62283190d9111b607886fd242a03c437e86fb0dea14a462386c921e621c21b4c0f10dfa14a44e98aab2a0e2a0a1a3cd3919b2003401d8169068e1134225801d0932165c1fc840506d2056c038826708da35d21b4c49902f634e420281950dd20ccc2fc83470896113407886fd0df614ac37a8529194628b465295070d923104438836910b636845bb4499aaa60d1c00683af0a5614a420883e518c90d1e1a3852b0a5214bc640817b1a720fdca0c43478a5614a42978c8102b600341d7940f0a32135c277425b8916382a0bdc49904b634e4294817b0cd2455c07683470992113400e84e920ae04440218939047e2bda274c0ed02b60d02264c34702f6096c093800d075e14bc2948c850992135eaba8410899314a412d852f18ea126437d81a3033a1bd428c8a9912da2f6a1a3c17b0cd2455c24c825b024e00341d7852f0a521acc28b84110b2e0e8c36e8609051a135c6e28c4e868312740878cf682f7049c24c800d075e05ec98d84ed0822199c66f417b8932049c91a851901fa126428b84f704b603ec69c8cd90df614bc0d1819d0dea14a41a0817b0ee61de43e188730d963214611844d063628c412080932af62dfa1a0c4990a32145c12d852906822ee412d84990a3214a428b8341068e2faa24cc25b0a5614a42968c9b22ce4b8212dc52f0a5614b4274825b22ce4b8463d425b84b619a424c915684b7049c27480fb0a2648d4a79931b09da096c38584c9225913a62248d3889331a1c24c425b8df614bc0d1819d0dea14b46388a9518fe143c60e4127824e157c4d041279a721dec001845b100214ac294852f190231d43b6800d075e1bec0d1819d0dea2f6c12d8c851dbe25b4265812728a22a64274849c84b750fc39686b308f2096c63c480191461db23bdc3e52abd1db6295852d0a522f941f28c9a8abf0fdc69c450f868e1dea222cd4500161dba1f8c69b20ae304c1558016874719a46cc41e79a6e213469541d7aafa1a8a006c87d0746340466c81d7001a079c6f7400d801a14bc29583f10892144c62643f183ae14a41d1887d1a022a3462c80ff17a1075eaa9800d10fa14bc29583f103ae063c0ad855e87e321f42958529283231921d1c00d10fa14bc295852d0a52166c1d1850f09ee0fd43b68c65189e317c4bd844502b60fc46e2818f078e2a8a3b6c3a303ae063c0ad852f0a56157e2248c4c8a1f21f40068401074605a466c8d0f1a6e00dc20183f51c6a383413c846d87be42e49c443a399b210041d180fd02e2361a1d1c40107ea100c2978d0f1a26340c07e88590a1633d42c68856801b21f466c8d2f1a0e11b40068aa503cf05c407ec52f0a5614a45438a8d1b762a2a006cd07006e14bc1fd8407132226541d1807d07be20043af878f26ca270466481e704f2433c65c9389255603f4032800c88db05a466c8d0708da2604aa98aa526ca33242878829105a1fac3c78815132a27042af869f182d143e29585290a1e14343618483111111b6683888b154a11b44c785230ed9222e44593651991222e25f84f700c624a2444c76d131d21f65338d6a876f161c1db486b8bd2083a42cc52f0a5231642248c4a90af09e46aa484d80fa14bc295954d0fed157e13c855e902b0ff41ef89908fef14ac294954e81130f7c3fb93b4810b02140444499899244b497481dd0e6a268424c94e28fbb307c5e08bb506762f8a0fdc03d03f51ac6001801d129a09343064137867a01e409b82c70d623b520a2c1d1000600740dc8051016605123e4c003003a01cc03784a48c1b38840cd46058d2a415c2c9869b0cce19b40d745a5823e074425285a52211134e306860509a51efe2c690d903ed042659d81088f33)) (q (ReplayFast.packedGroup 6 0x22441744b5927e10da0e9c6d303a50ede39f92bd076d12c608e93e2886b330c21a8d1a895b0eb42a7883a894b162c1d38a8289471e9448d4177803a39d40bb449980aa1264157449fa9c6284224cc29f240112364ab886c8913362446c8c0e86bf4e14201840112fa192c0e086af0b4e122466e835e891325f432581c10806169c357935f270a10041448d9706ea11e6707915a88e30a241af43918c564002004c279001107a60f4839116d910c69658234854b19b4218429f8182174404087330c5a034c00e829f054a10743338678853f03042e685d50c5a144414f40c18e6618b48d180d3003a0304270810a88d70d4c45944218b1a09e432e44198c9a330a20bc0030039074e36e81ae835b32c420b88c70fdd05d608281ac8183134c3fa40698d2a149c0ba4009818216340e980690f1a002438a43b3913e44c21cfc6af03810dfe0d3891e86c311dc9fb90e6800f167c003431d89e242bc76f86b685ff011c335876f0a464fe2177c37b06fd0b760018cf8815702ac50842d98766116a158c003003a047c884912d027a015c176880e85573ee47288ec31fb21d6c7f942a9896a19a4a03429b959e2bec1a68ae6851702bc76084891fb909ae028843884bf0dd429f837a8387034c00e837303864cb210fc25f15fd07760ee85fa842b338c0f88a3d067e2b820f8c34b1a5105de6e280cc82bb1af45a6401b80360854374821f03e619ac33b86e10dae006c20e8dc50dd605dc20841578cd60c7484e802103e1006e33b86eb0dae1ba433582bf0026426c9be83650dc2006c0ab90e727c612e4150831d0a6e420400c800324820a2c0ae8b5b04d60f443f68a131d422a22145ce71149a000c09f80d104362d6c5b0850720be4d147b041578dd219dc0ab41778dd61b8433582c121ca05da0abc21f0dd6104437086d70cd607cc14581570d1210742938e751c8e17c49c0428b843e1bac208866b0dae0afc29b802104e31084231421f8cd6087c13882c0843f087c138c01324cd087e33582bf042b0d9408241fb997627320dbc5930556175a0d4c24919862bc20c7c7b3042906269a28f2a82ef008459c41579b8a0f9c4414155a1325472077c0d3003a391a04fc28b04e239d2036cf2705a23efa00cc06d24fa006488e82b103a206a404f819b01de055426a93d103120ddc7038c11052a2cec93e8019223a0ac40e8806d0352027c0cd80ef02aa06241bb8e0718220a54375815b296e53cc4298fbe81df01b40c481d10cca01b40d4809f09aa03bc00c911d24fa0ac43858711041e066c0aa815b296e055ca7981690dd6063c00781b7182205da0dbc7110e161c0c28a92dc831f1bac388806d0352074404f819b02ae055426a82b124fa063c608867307c23d9c430418f8dd60744332806d0352027c26a80ef0032447493e82b10e161c44107819b02aa056ca5b94f302d205de14a81771676214a0bbcec91e4e3ffc7d787c1059e07ea04fc1b326aa1bac0c7406d8a4649f400c812d021e04340e882b1223a53cc0b48445260a01b404f823920f2064c0ad815722ce05dc98e92dd0ada14820bbc8e30d8605dc4298b431fa63c64740880d1f25027e98280fb0562006493e8003003a4474a7983330dc21b5c1bb81830536187c703819b1a7a0bfc6088cf7052a027c0db8b2516362cf42358b32836f06dc4f7890d1bc62c7a0dbd0f10fa244340db89e5162a2ca4a938b20836f43c43ea87b905b20b740db82a9163223dc4f441b7a1e21f448868729166e279c58b843f128e087c432409f852a2ac45618ab715662ad487887b71b8d01b60878445260a49f400c812d021a07441588003003a4474a7986c30e061c2c3889295041e195419981830336027c4a68cf706c20f846618c1105de12b455e8ac3156e2b145578abb052a06dc1cf84f91592044c678930100da1062096c12b025a084a158c1d10dd21b9c00c927d223a53cc0ca81932282056c0ab82b11a8a119c14a906b1f7e3ecc5a18b2283f7037c0fd41779e4e3ffc8068f971f9e05dc7d7401980321b9c36986e920fe41e4238871103a21f24231814088e319d400c86d30dba06bc2168597000600742c08e010b6608da006c00d229511b6006935687db00343bf43e5801a1df20d2c00d03490f7e006887686ef1b8436b81ae835306a43758e0e86a31a7c11b4191832245a43e4916a8033148c00c8336868f07442ad81ba803300640c186d7021a148c0e88003003a0d1c388820f06a208fa1a3c01903061b5c370810f0a46111408681d10006007491081af068e0d469b284690d5a10421a3c23f0d82164c318849e8033043c29181d100060074238801900de3bcc166c69f047d0b2e16682cb1d4d0d0e25184de866f07440c78e0f03661f248b74319821e129214ac295020a35dc55b830115650ac60ac834285370a6c1b042a58d22107214acb2515620c140828b2084b7184450842499a6a2e4ca7441f983660a5410c81f922aa3b7a092c62d024a531463c41e7936e06843da41a3834631b4546850b18b1068e53182b118b9067623e8fca82f70d4438d41758b260ee42c04171897e04fa093d2e1085d03f689184f281e308ac89c40898da6083a038ce010b2621ac2c0400d824e05ec0068071011203c424584871a1d03c666c807101e20f7c3f587df02f600346ad81e719e903c604484bf00e2) (ReplayFast.packedGroup 6 0x2fcc61383011795087e23f8a0881ab116c50880da802b365c00a8285043e093c02180d5046a043c11f8b050ba61e9a10fc21f0086035411f82350b5e003c8c98218843f010c06a8235002a004c008853f05762bfc10182c281ab365c02180d51272003c1119535002a0a145db92010026043c5829193043e2bfc39681bc85bf22448bd40d58026011c00a8c8f01aa2bb48c940d59b2e23fa00ac0d50d3e233c00a804301aa02042718591055e088c57c85a90b7a2bdc18b82df021e28fa18bc4430b290b7e2fc863f10be20e492c861b15f500560878014857f19fc5ce401581aa010c2c8851b1b2e000c00a82350b5e182c46781970c360e243a592211016229431b828108b60afa06ac0470086099c49c823f0bf2185430d80d5080a34740018043047e24e416f810f11b90b7e1ce8449094d0356021809b01aa538c67c42c38aea16aa15fc09f057e062c292837502ca44aa15fc047002236c429b8897021e0dd2143c70b10f217bc17d41c38e6e4d1cac7841d064217ba0dbc01d01a20bb4434416781d6538a0b1c37b0946238c14a40eb8d36000c00e8069037a29ac07583f11341055e11988b481d701a4001845b037a29ac17680d126be00742c981b70c0a0fc4a1c86d30dae1ad400c84850822059c21182bd08e101a634f80030baa055c082806901d60dfc17680d1003a365c14f81630ba2173439984eb0a22070c00c88fc82c717442e6870d0c4e513c00b80f12659055e075808100d2000c9af85d1003a0a14143862b0c96391c0ab94e30cd2036c23d813702c50a1e040825d850a173428840eb81020a2407580030baa01a41bf88b505da034408289570e660a7c96e944f04ba0c5c15f40eb80061754034899b06fe0204068935f0ba217343998f99050e041416f90b50e8603ac325838705861b6459342df820a255c87585d5268e17442e687330006018ca71844f0876192c1c382c30db20a544f28b25167e0b7a034c5d5008601dc0018131042204d404082ed26be1734399801d068a1a5403485270c56192c27343458baa010c03b8051026a02049af841102620f62193c3e70871078e39581e3035d0bfe76f947c81c3158c2b786850e3100f62e7838880733af4070803d1cd500de01c8ea7006e39a217ac59b0cd603ba01cc03d0072399216fc1cb071e1f643b390fb104e2e0a158cc6d077e30c2156c7230986205a036c06d1f9d0aae0a492ea84d7000c06b41f38806036a0b7c05704d5049e001834508b60fa421c4107823e0ac425d4101959e2b9c56d89b115c5036e075859b0776036a078c66b003619e2075c09b1d8600c45c48fd9007e3ee43ab80eb09a6164c79080f1217a041c06e8fab1fea355c7f990e701be534a078c78b11ea086c24c892281d700c404d8e5117123f647908fb90eae204a06fc2670209036e04d8031027d026e533809b1752036c7908fd907621d8c2cb80db1e423f6404d803117520ec4133924d1ab61f8442480411ff216247dc85a3076e03c416382d10556010c7b985590b3a1fc47d58fc903de18ec075866b01c610a425640db9e4200c47fa8a671fb2121c23e8ff71fe6037c0188a671fea3f6423e8ff3090e296c7fb409b80623fd404d8ff301b611f40b740db9e42036c7fb8fb903e6026c7f980311fea04047d593851fb210f47f28813024e3942080cf2101b63fdc7dc81f305fe11840808fd883e70b1c1688fab1f92164c2ff40db8b263c845338fd900823ee406d8e51079a204c6ad83b1058e0b443a887e91f563f247b9875503e603ac33590811a8a427417a83e5064252a434d865a81b73ee42c9809b1fe63c840188ff50086036c16382d11f563f24075866b210242742a782df21820de42178f7312461e547f240db94ce3f6404d8ff31e42552c3b180310102164c5338fd91e420ab4926409b81363fdc0188ff50b26036c24383a281b7164c7908fb906c2036c7fd83271f924a8c66783a3a6ce3f62193c5930cd23ee41b080ed0062244c82b8e890d2a1cac361801906ee1b5c8f8832702223bfc9908e750bb218e21b0c2c705a23eac7e486690036415a06dd38501b50aae92682d107463f2206dc0311fea026c7fb8fd9090e02042c88f21055a0aac7dc924d058e036a155cfd903de0aaa156c21b055e248a155c0311fea026c7fb84871f723c8433483a300e23f242d782d1124649320b7d3851fb104063b18cce81373c848b392471f723fb452d809b01be3f6204dcffb1e420bfc2898e890ec63eac163809a81bf491c7f68ffb0bba459c2678b790fbe1fac1f1807d1d11036e1b08faa80631a7c06d80df09ae39447fc8f211d8600c425484771f560b3c6a8878d0d72004c93384b681bf036c26b8e511ff23f940268ec31e4216246a78fb881b7299c269403189aa135c7288f2100660f347dc80311fe603ec06f848305aa0aac7fb859b0d3e3fe411f8e891b1604043c2878d02de036c3a98fc921ba17fc7f28fab055a0fec17089e11ee500c601884d59d86299c26a44d389a63f62018c03101f61d5c7dc40319fe6037c26b8e510062041c85e878b0d3e3fe46a88f2087cb0f9472844d7a6ca13567ec869f09a72ea47dc8f21268a324c16382d11f563f243358d990ec513262d693ea896f3fe43f38fd925f239421f2d0dd1fc9040e1f287ab0521022633a86170c1200746e285810206)))) (q (q (q (ReplayFast.packedGroup 6 0x48e451f91fb15ea13ec18b414d889a0074224828b0c36099c1fc840501d60344176913120c605bc015804306fe014c0a684f3057d0a2e1fc84051b2e165c10980eb0006233c8989063003a034417680d503c605bc04a802b00860534177428189c60a92137d3ef0f3a4b2c3c090c084a3371449f89bc82c3000c06a40af80062f0a029c0af05163f7a013c5930baa094434a869b0d3e10b4299874b04de000c00e8db90cce0a040299159003a17541c285cf06ea0584013878680a700742ea83850b9e01740e88053029a0e4c09e42818baa094434d8695085a000c00e8db90cce1a7c2c9826f0e9609fc1c2828122b20dd2140d123066109fe02e813e84df094434d8695085a0a346dc86670d3e4d1c3a588cf04de09fc140832d0cfa448a140c2b71f9a1a0c829427f80ba266a13ac42f086109be1468db90cd24b82128c5d50c361ba4146883e849b01741b542199c7639241678e3c840b01740a641f586ba4d1a027c509009d07a6a588e5683bf002c60041dd8aca15d42f5867a8277017409d41d9a6ca0b320cecfcd033a3f12084c10926b5066e21d8cf907221c720c7c6232979062e0488572830b14d40c7418381fe3af20a0d12311020772096d271218a47da093c86525860a42090c295072d046e02e9006821f53cc616410d801600641b9410188ba4b82070c71d08f607d43a140bb8a36084a04dc1cb142d0176070950b03a2043c086809b0016048408080e100ba185405d41018366253443d853b09410176086810f29e6000c08d805d01770384090809b021a043c0e882850512060c1f7812d017501760878049024205040708101021a53cc0e88003024e0174358824d052e056c128405d82420384140809b03a2060c02e884e824f03840908101013607440938281030617ec60a412784fe049a090c0e10242185407081850509048600181d10136043c0c58183065e0ccc08694f30236088c24e8cf90241062e0c2828101c1061608080e1021a043ca7981d100060614358824d0306056c14486ed25c60124674418582020614070827f14ce002cac5418583a203840808289024f17b469d41018016038404d810d021e074400181850316049c197819b03b217b435881df023a088c8d8810083b303840c582808337000c0e8809b021e0614070818b021a007402e8e77050204b6358855b023a1282093cdaf01c3002c07080191b2e0dca070c09b025a0744086810f024e066c4a683e1003203849a388eb1f66304414a412783064d1c0ad8183030a006404d94f311d6049c14a81e92055049e0c1801901c2026c096810d021e3e64928834681c3049c070809b021a043c09681d10306066c001801d19ee53cc06a812701c200640058cdc824f026c096810d021e17b41a340e183a20e6413a809b052a00647d9800b11d5026e04d80e1046e08fc095812681c3002c04d81d1040a03848318d452326076410c823d26a253cc001801d00de04ac9b28e7706321ab42e2840c8433074404d820501c2002c6a2919303b2000c00c9251021a043ca79801d047a16ec037812b02360c62106cc31143631b41068c6e840b026c71341d986da076410c417d805e05f20c9c41f08210506965811f021a043c001801d00c254e467b8318824f000c00e82048137049c001801d021a043c67b94f30baa284404d80da824f026c0a085d5021a043c0e884d101760bac2ab94f30006495406a411b803a33dc06a409b8136050408791990baa0434a7981d10006007422d8cf7033638848f7808b0236062c13f8410823705040e88003003a043408794f30baa116c67b85fb033638848f7808b013651cc1a0855709a2046c09384bd2a160af400c91990436064c2028c01053106ee3fc8e9a813705042ea810d021e53cc0e88003003a0bdc0c5809b08b60d0467b85570af217ec16c86c08137006417b85d529e6000c0dd80d7013506ee0c5810d021e4664a798003003a06ec2c8856707fe02541d68a1104dd06ee086810f1f3210342bd808b03750bde00c8141021e46642ea810d29e60744001801d03260bdc209841108b633dc1f4860c85ef17542c88567291e02540828d97127505060d981b10f92074434f814084a3007449f825085570d2c1a48a4c835306a428d429f867e0aaa139c47d087905160a28880844b046c40f4179812607140bc42178b0e15f20bec27302f905960b286be83530a7c3cd40bf838a02fa084c11d05ed014675e80510456089475240519d6a087475c4031899a1a7c0848051042e000c6618cf90061042634f80d300a2042431587a90e3a00c2084c69f0216014610b869f0212015c028864908ca20bc0f24051899a165c001801d08b6042402b8051127e371433484050d3e04d410b93650351042634e800301a21a7c0978135042e165c9b2840507f20c8434b8f91099613349d5845b070e456408483b90cf1042600e8dc50cd609241818108870f186c08c43218006007434f82170b2e181c32484650896160441784cb079d085e2cb8055042e0c8434b837983a6337a10bc1ef0ade085c2ba866b11810d865df89f917a2488c5e94315954e52f2027c04f24b2068418a8832868b184c44a427d869e024c13e4321813e52d20d6ce871d1e06b474243178d4e1b1a161c37300320dc215dc2d505a23afa151c2a31ffe401423e8fde849f) (ReplayFast.packedGroup 6 0xb4018861501b610140b186510c22114c8ac80578f4a01260d1837b1f9d00b60f980db0ca2192463c83b904d2337a009c0bb0e2d003e00785d501c5003e02b8031016a54e417e8c790092050c0078013110e00b2071c0b52a7208da05ac0570c5602d401880d78baa0eaa05ac51b0c5602d402b8591038217a427282df0f3a31e49b3802c816b02d49f78c790b324d9c1fe844b0c6a559a05ac05708ae02d497184af078e1e7417d844b245e4b7c15a81e4817705ec3a1405780ae020449e40ab828a169202bc05722f202aa02bc0810ed6015c57993a68157020411b408d9d2e1ec474a405b8876016c4d2825b07fa02342cc80270501023602d89a507fa16641dd843b047e10d467c405b87fa10ec2cc814321360eec016800f2aca284402d860b011a18cca1192e10c6a2f12046c43b142218d43cb405baaca035c1fe859904ce101c02d9427087628443cb814306cd016e133801d0876017c0468a11080e159c2cc948f284e0ff433d879725ae016c0dc80f701ea12e2046c267080e1664a47942707fa10ec046867f25ae0662046c049080e0114686823f19f1017e0a1802d9b2e017c046802d0dd2017c20393650d3e076449c84030c2a0ff406d837b01a649941b381ee805b017c203802d032a184439d80d3011a4d9434f81d91272276c4d184e1168d023630a93650175017e20180db0cc200b60018a67005a0b2c51d86e9080e017c2cc83bb1b32100c3338707047e24e467c92db0aaa1e840d380e280bf299c01682cb004e28ec3748edf1f1500b6016869f010100b60f98a670876034c085906326ca076410c8939167632ac1ae400191463f847ea8f1b000208ac7da400180be22847f0859f29c6000c06d85c7108e1d04046802d137600040cd8135082a06a4123408d9e363f842cf94e31b2e000c06d8ba727fa099c17581051f8a0b0c005837b0d6a023467c85690e39023639594e300060e044a180aa80bf3c6c4508fe11c9e34b40199150808f27345048a1b025a2852008ca6704c64d94008804700060bd44d0845b084a0fd4201813900be13249f584631dbe00ae36b828902310046195800305ea2684023845b07ea023426584bf0876464c1d7801d215210e4382870d0c5e18cc00b869f24ce4d9413d800f0022004c09c916f1afe13c40158e0f295a19fc57c817303f2088440c881b104620d42a08a4716122c4c8e38b0c8443124c11080ff148507e66cb81f88443124c24780ff08be29120b9cad5146e2b5c5698ad1255e2b62046d3650c69011e19582f524ce003c0088013008e011409c8e0f066e464c09f863522de023426582f51342000c9d58463044210dcab792cb046252b467c870705421b5c0b942a199f219fc7fb4221827e1a741dc84630b361a5c8b782f50006007418e872f06f2103a046c4cb05ea268400187110e0a1c34150859b275613c404682471c12103c1c385330cfe099c403408d8e1a1c1400e8433262a3bfc1fe944b005619fc1108cf9011a201a19bd267008e011443642a980060aa2195c30d0cd64d942588138861b011c22242f585ea299c13142f58d3e100426582f526ca299c31a926707f61dc217ac401080e0c342668003003a091c39986a12aaa1e7c17a862726ca499c2cd88c1001e0044009944b00563272186c40101b50aa612380da84c74d9409f42478876127a11dc56528b507e65818a2f1cc62ba20f1c687055106ee35b8760833b2c141bd40dd81ba01ec960824682ef2614978911682c7017419b412b8496225a091c0030223034412640e9826204d4074855301d2538c09a813129de100402e8043022203b49a38003003a1e9411d88e3033a2d6a074c05d268e000c09a801d01d208ec0b1805d268e03a49b28043022203b409a8123004241b40829081000604c4095801d065503a602e804302220084098830d0006007433a867702ee03a436981e281d3017409881052102010c186906d0222008407481f9268e45548378f990376086c14a8fb28377017409881052102010c186906d0222008407480ed026a048c0fc934722aa41bc9b281ba83f3455413181f908ce14f4661823711c62ae2195c21b0f4a494411d81bb08e6098c1d9832a847749442dd8c7c83773e645ae81ba80572a6c01580450475080634f80d30102080400e8667050a17d477e435d9cfa0b2473241a5834a1eb4338435789123af21a3c22908a90abe157822286831a24852433f8b5e1754433433181a60074357820e8643193c32580d3003a1a4410743199dfe0dda06ad2c701a90c5e02e915a85ef1bc437c864285df1ce420391fe81c7038ca2a42eb9a9a00641ab42d99fa239347e28fc71a424be2166c5a10eed0afe5a48b6524c22d7a152ca7b15224984545417382e628da14cc0570541089602e81d1044a401c03989ae8517132c45192e1003225c43348677007a3714a6a8df320da04fa137c44121f5082602e892883df559c38e415786f62d1a0a6c71b01374984104809a81670534145860b0c3209bc0598cc301d616a400188cf053102ce0a6828b0c16186413781ef055e065c83186a30e6a000c22d893f036606ac059888101a2055a137c4e304de330a0a6c405029a0a364d08160829b0a2c30d8af907f2101421d8d970bf21124226814d051a138c2d48299910224fa146d13115ce277457b8afb0396)) (q (ReplayFast.packedGroup 6 0x140462c40ab80322082040cc6528ca3e6c2288b5e80eb003c2f386b30a2e19d433b895301de03c4a91807506e101be31d9237001e179c39985d501a627cc5c580811732006452b9061171e26945ca843f00de141c5c84081801e1754024843b0bce034c4f992371716072c3918b81069a0e543ec8839269a1ccc35184bf0e42114c5ca406f80b6003c2f38f9b1cc62c741a5835308a22e1202dc06f29e626840408c6f0a26016a040c9a500df316c37b8c6b016e000c6cb8c2f010228440378c6f00322a3c58884bf0982318408f8971051602f4535801680df02dc6358d97185e43c43e988550fb21de441c87d51036000c0408a111432316c39486f70a0a27dc25f84c118c2228c97083c908ba02ac547806f17a603fc121817f0d9e12442ed8093031502de6358c5b000602dc005805d0032306463785051b2e30bc040833b142245d425f84c1028a0dfc24e8c60816f365c6358c5b151e141c0018a19039a1bdc6178729010210ec508806f22ea0e5425f84c10fb231843bc92e1023e02fc0148bd306020c1c97f8bf915f2319c7c880992ade07f45cb861f051d01be0378c2e811b0fe407e406f97a60d2c547405b98ce2a3c28186c3000628640e2805b1b2e0ab4617405b86664d1c67f40599442315a028c00f00b50116076824c80732bdc57388dd1346398a002c00500de034c00e80731eba48dc0e8805d007204340c64039800a011403780d3003a01cc7ae85d5001e4d349d384ab00720a12022c0050c56035a01cc5d501a60162002c00501a6003c00c873301a20bb40e8801d08d20214034906126ca4944abf8410800b034c068800b27a226b439980d300d2418407388a3000a00e48c98acf05da003c17a85190ca610ec068847509ee02ec031805101820334022405181a62b3c00780190016017439d899b097e0ea4062404580ba26ec034800502d2003c31d8187018212ac08494d1088e24ac02886c50222122c66787471ebd00e628c80d301a201a407388a308ea1ccc83082f500160bb402e93d10db2464c0c380c1019a12ac09b8d970605001602e8169001e034c31d80bb05da0344002812f0186011429185190e6601a400580e705ea194c1fb93d11dbe00e47a987fb19fa1c2405b8e930da20232022c005001e034c083804501a60344176800f02060214207935f1c125552083c0c301a60344176844b00ba4d940e880d3003a003c2348085082205641f9857505822cea081c1d101a600740078469010a10441368270808b104c31580452001030e02e8063135a02ec00284bf164e0dbc0e891a11b2e04bc06980d1001e1a7c9b28bcb27a21ccc2658cfd075241840618acf08f613dc28c80c4800b034c06882ed00ba3af40e88169135a0074007837f116a04f47de8769042217ec2d28e0f008a23e429185190e6601a400581bf296e3d4c223833d0f8e001207ac1cd255a43ea062c0f5020615dc0628a088207043c0818a071385040e5d08917056103d607a810f060a30245018bed180a072c19d82ac81eb03145049175060a27fc50240c5839a150c41b909721f603240518902817702ec034810281774d9408380f5021601a401b80e70176031431d8111018a48dc47f4111888e1e0c2cf85c28217034c0888107817601a411b4103801e4c9207ac0bb00d2003c66540bb801e304413381050e6601a400794e7017613fa073d577001e5554abe844b2af24e9a062c00f0e79030e9d583568177003c2e585d529ce0e0205ac1350262041a04dc00f0cb1022628c808481030e346358bd301022a3c0058019180231bc731850518b50206635834b1cc6141c62d405f8706040a02bc5d5001e5032024c00f0cad00b600189f8801b028c1ef800d0f5e0b8c432401380060222007c00f010200b421d893c801f185402b80b5097e0124018801300be365c016843b001e18443d29561013610541bd82d8813700b406981fb0e861c5c38e871b24e21f6441c89a9142e024c056405f805a10ec00783ff1262004c05a8049006231e402b860f01a60074446809b00be1ce4073851310861aec7788185056a049202fc02d01a6017a04dc057005a10ec00783ff1262012401880d30a9a017a009c4bf01360754009409b809200c402e8478810b0174a0c4049897e02140244013a4ca1844016843b001e034c2fc84f707fe14644988e2f0e861c5c38d8013013502160ea9265005a10ec007861101a617e40b184f707fe146411289311c5e0ccc3a1814d0e2d012602b860f005a10ec069801d00921ce405d926b034e021444686bb0cd213c2042c049005a10ec05d80b508160f5c0078d650c220e743d280d31b62011c0428156817718440168049073a1e9406985f909ee144c06280bb0185038e0e281cb14f503164e68a091436233450a40c3873a1e941bd8e808093015c016843b001e184425f80d30bf2012427b83ff126207ec3a1871706b648dc38d83a711ce45d43ec87d3189e285c3b387a3014a024c06281ad04f9012691b80d3005a030c31581fb0c221c5c3a1835b0091030e016843b00ae042a05dc7a501860a9404982be816b00b421d800f07fa24c49b2805701a608fc177805f92721c7202bc6070baa191c0e0803100ae139402f40578e16175432380d3003a31e41898174805b036c202802d0c22081401686512482365c30a8056805b) (ReplayFast.packedGroup 6 0x53600781fe826f003c09b404f8396013a0a0c00f0d9904be02e8f128237003c85a40e7801e1952063c4cd0b6205040b38be8816b000437240b38e1a0a1a057c00f0d1d02ae23e83d0812b0a14a388654811b0e0c17282e70349021e2218155018d01ce6cb8b4c80e3233c000405188863ba4a8e40039cd23ca478d884b1e3900060018001001e01442b3908300e101460288001001e000c84181610b2e02548de80872afa4e34039810528fa02d2039c001001e000c2cb94270a62118c0b0808d087622d4039408d8002003c0018597284e14c4231803100a2025406d80b3046e04144f140878002000c0078597284e14c423185a280e7003c30e9427119501460008003001e159c841805100e61e4c20280870b2e039a043c05d06cd01ce0008003001e01cc0b040518062003c0b0800100060144039c1990b7101460078161082a0004001840507f201448058e8d1fe23f7c2c3803b076a1f7c3f58e1b1f2e165c04a406d810e12aa028c003034500c602881f2805304942c58a8c80270f5406b4003801e058433a86d302ca004a000cd97001e000400180310c3200a416e80db080a058430d84bf00da0ccc483406d897e01b4670829b0d0501b6379811b0cde268c0368acc8053003c1578938800301cc001861b001e0d4434f823f005204d419481d90436099c06d8001137202bc9a2808c80e7000c30d869f047e00a409a81d90436099c20280ab04aa01cc46483b1011b2d04753407387f2101400181d90c32086c30d8267173a3b7caba812f179d00a630c8b6a804f00542224003804e000c52090630006003c0b08073011a0ffc1e5879729f200a4970408d80e6003c30c860b023a1a8c0b092d9040a186c13381a31a2e402c4ea8fbe80e7418c8988003001e186c0b08267080a0fe4059816302de086c039814d1a2d000e007861b02c2365c09f888114ce0174013913120c6066c0018405011a02cc8b3823725c24b2a001c00f00060582013c0270305000e3cb956f0cfe0f5c1ff889d0005060e2c8800f09c606f40b08197036622d40c188808313003c12e418584960a72053c0a70309039e073810b064d008600a8eaf00420d0a05bc1891fc5011e20b80b68007000c02341b7882e0c620d6c003048d06a620b81ba8337000c25a4199882e077206ac00301a9065e001841704a1063620b828a81c3000c070418b800608320c3c00306c10616001821e807b105c01e4183800606da0bfc417073d05ee001874c82eb000c3ae4071882e01c20b9c0030dbd059620b836882bf105c43440cf8006033a0acc41704ad055e0018caa819b000c066414d882e057a0a2c4171009050e001871c8277000c4e54137882e1fd200bc417002d04ce00187c4825f105c3ac412d882e0c4a092c003074d00a620b8028823f105c35b411d882e065a088c4171dfd043e001832e821b000c4e4410b882e3712084c4170465041e00189fa8207000c4fa40fd800627f207ac00313c903c600189ea81cf105c2c040e3800627c206bc0031411034e0018a1a81a3000c4e840c58006282a061c003138d03060018a0e817f2bec51f850b15e102f634f8798816f1ccc66240abaaea0922054c56d07a60c9a00ec003003a065cabe8326814f016c1ea844306022fda040c07d271205a42ee87df0fc61fac42883e3273e133c2f0407586821b8a028c00300a10106020821680af036c229810500ae036c001806f1b2e30b453d84a50d12464c04080751062132c4118c27185211dc0538c3110ba471c60581651855029e1908ac70689020602b80db0d12041403a84bf2816309a02bc06f0d12015c06d801f020a26b457b8bd100ea0c1c4d68a8d0102060c62c4081a4420414399887f003e003c0998201234635141e0831f1dbe190203ac73300e9015e02b838d01b600641908689274e0f0425f80d92931015e02b806f823a001418b4057871a14e400f80390006015c2358059060e297202cc53910de01bc02c407584021a8a02cc05910dd015e02b8a1a80df13dc04281a280af003c069873300ae036ca7190b50e2d015e21d801f15f6112c2298c6d00ae01bc1838bd480df318c2bb84c118b9015e62988a3023e132c62e953927022fec18280f510de018c09d8a62809f073408780e2803f003c9a8861f1b9210ec45385d500ae013c00f873320c201bc91b85e720c612fc03a8005047a0174215407581a618ec0d189791ade5264480870f24e20e9c50b80a7189e316439187d50fb21f443e98c5101fe206c3b3910d10aa124c87d829112d21b3a027c01f0baa1ccc830923701a61c6c6128c2d009e29ec03a84f7010a300a03ac0d3246e28240e685d50e6641846128c3124de20dc84b90fb00c601bc418910d0146189414981fd21c1013e0699237141207340378625014630c44aa895102d2197c92c92fd009e142442e807d106220cc41b8091221a1dd484b928721f617940938bbf12f248ca00fc5d50e66418491b80d3003201d40408c2718561c6c0548a7b029601bc06992371412028c00c8a7b08a22d24055801e810348dc069801900ea1754399906101022a340fd8a89151613e47318451015502062ea800f010210ec56395548103034c0378451016e028c04040b79426285c4f685071f35020691b801900ea020422880ab016e2d84a328e62816f052c049820b0786))) (q (q (ReplayFast.packedGroup 6 0x8c0518149028e049a00cc36309e9001621d84bf000a26b405d81350f4a0dec526868d1d7e03fc6b840078e5619dc003801d00321a7c038802b0dde056435985ad03c633ac151938508e100ae00c810d0d2a06dc4d28160803300640158037003a44c43b285a2805700640158583268d00ae08686770cea042c00c839d02c10066038802b0d2e043400e872b00321bbc0db828c8033043401b802b047e24e457c84bf003a006436b86b5042a41d434189a119b500ae01b813f00561cac00e89a100021bbc53380070cea00f44b89157054500f600e89a1021a1a5c0b3402b803a2684000810d0e1600aa01bc037026a00f434b858303a60074238403d803a19dc33a810b00e208e400d833301de1c3401b869f0d2e268408c84cb232604d40d6879306ca1d942b8816c806f007433a86770e5601c401b87110e1a042c04f80ef20c64d9422c840913421e4a01bc037003a001c01e935f0246014a01bc01d0cea19dc38c897122620504a7b8677077600741518006803b19d433b8047006e1b5437386eb0cee00643958041022206bc231805f00e622d400e4073851203a202fc463035e1a1c08e813f110241b40544037806e1b5437386eb09ee1cac02f841d041e4d1ca71818700b6036c053907280bf19d433b810b055100de33a8677006e03bc08581ad01b6010628e8792806f1bac39886770daa1cac0d7811d0bb21a1c342820f08c6107437386eb000e19d43618099008203cc2fb825907ba53dc17a805f067a32a4196888500f200dc0da82770f7d010628e86d50e5606bc343804100322984107841d09ee01cc00340998daa1cac0d7868700820064231841d21021bac02f832d14c2083c27b80070a3a01ce4cf84c100e6145c5d54073800e006404c81650876110ca428a64808319dc36a872b035e1a1c231841d0dd6001c00c804105560cd41a5816f14e629a418080c480831b5439581af0d0a107437586750cee010415c82cb0daa118c00c80070e56107433b86eb008205bc0d786850cea0ae4343896305ea455c03980c59f7a130428e899e80e70b441628f331e5a11f4798405f834e06c40d9813d07b2448a020c6770daa1cac0d7811d0d0e118c20e86e70dd6001c33a801920de03cc12085f704b20f740208b7522aa06c40d3813d01d2448a020ca4d16360df4078817516662d3c5a880a3022e052c1f6805f104a26ca003c67700321cac6cb80d9025201cc00386eb0082031453e8d2706aa05bc0ae4041800e1bac4d2867701b21cac03981af023a17646cb846300e21a14107841d025219d400c8fd1049e033c81784f705ea409479a86d90ad60ae40208bfe819f1a1c1278fbd2102455c8369011205213145799026800f036439580731b2e1074127867701b201cc231872b035e1a1400c868700e21bbc00d8fbd019e19d48ab906d022604742ec820f01a2410c80e9045207e1614072866302c639740038af32071058e7de8f3f02c60eec81a41638cc60e940f68d5b04e61f7c81c856125963e0a089c4f10352010c89140d1803226943f640cf803204a406c872b00e606bc34389a508c601c4377801b1f7a04fc75e80cf29ee0344167901d2032044c24b82992025044e6458c8909fa2a72068c7ed1e7d033e06c872b00e606bc33a8677028103160b1816f055501ce03984f7134219dc33a810b00e20364395807309ee1bbc1998d97013e03bc62d8b910c3e1c4400c86c3005252ac62c8725018a033c1ca818f07b603443ec87d10b0a028c90e8767221a03240be8290819f0ccca4c84bf1bba16f438c40c58cea19dc0778c5b18b201cc27b8d97013e2e4408580190d8603144228c33022626146ce83d7077a228c6b940739b2e19d433b809f01de316c5c8810b0c3e0064361807302d6269401494ab18b2398c06781130e4a475482691c323be30cc4c28d9d0b0a43e42ee8de124a6180a0b5c019151101ce33a867701de316c04f8b91021604a46cb8019066601cc06888bf118629f454981cb02c61c9c1a482ab088204cc93a8aa0826704542a340738666365c33a8677013e03bc62d8b91021604a400c834b06aa256c693895f018a30cc039844124ea04cc62c412981b2365c33a867700321cac52f8bc102520ccc1a7833916562ed40b780710dde13dc93a816a82df10740d782e904a604720b5cbdf122a2444083810b013e03bc3408b9118b604ce08a904c8253365c5e0801914be071c08380d90cea19dc39586c3134a00045ef810d18b604cc91191e709ee13f43ec87d10fae1bbc5ee8809221a216c0a081af036e187c04f8bd702e652f40b58b91130a024c2c281292241050634383eb0239043633a8677008f03bc198804681b31b5406c810d13422f7a086cd9701b22f0400c8a5f0d6a2ed419c86b317ba041c27e92230282316a06cc6b51b2e006406c81631a4d03666cb8019021a00a406c87c30fa21f2c41c86b30282316c62c91e5018a211488b410d8daa268206ccd970d661ad4352801901b2349c6068c37021a43bc2378bf082c70cd41a58a70821b0a7c9768a9e81b30e3436b8019179603643414099871a526400c857720de37a4418910d02c604341808307177607c404c868910fe114452a81fd2a4a29da0b3c1b702c10596061918d0205058e00c8a5d071a141c06c8e62808f003c02340b38e0202ca0aac05d0321) (ReplayFast.packedGroup 6 0x7602c806917a2012c00e80f5222e20f43ed802f1b2e04845df402f80d2007407a8075149a012c02c8bd1005e0ccc911922d177d00be0179347177d00be5e88069003a01d45268045071a01ea00ec01d1b2e2efc025804517a249f403580fd005e398a035c04b17a201646cb8bbf24460ccc0008288803b01d46cb8bbf17a2012c02c80c324460ccc00e8a53000201aa00ec01d009701a45938bd10a0a01d4026927d14b9007602c8075008a2f4400e8bbf039e21bc731800d01862efc00380fd005f0cec0058102801b5514418910d0c46470c78487251b56023c87c912110ca00bc4ae830f0622003418487bd1bf5007603a8069003a03d4a8580c2803b01643118bd10e4a01140e691171b56023c87c883123aa470c031910d0b7a161443281fd003a542c11e8a36803b0164311910d10ca012c89085df03d61f0c0178069000e1cdc5e88725149a2394598895d003a0e6c2368333048901d65e8850700ea365c5e881c900b20114aa2816900d22efc731846b0666001c09d892512420454457407597a2072402c80450a0e551441e87db00ea001c6cb8bbf011a49c407e408d977e2f4402c850702d200049118333104201ae046806a80eb001c5c2805917a2038c91c8074807b019401e408d84960a0a03fc5db0d4e1aac868407b800e002c47588f102a901e622f819e803b2194025807b005e007203acd97177d01be07f892e801b188c0518383011a0032035c007268e0ada034c0711b2e001c471826710e9018616482d305aa3c6400d8f1480bf0134636805f186201840638bfb06022f52030c04d18da559402f8c3101a601641cb87d710b61f643e7804d18da53cc5488061277e15fc17b8c53173236eca7d8c6907ae31740a5850109b901862de805f1862013463694f31522034c02c80c711e6126c5fd8c6318a6045c4b7405f809a0e74636405ba37a005a026c0590e4a034c2218539009a2a440d1805f1862079c02d405f8a72017c02681a31522034c0e68059088612fca0088330eea31749a3833323be2d940fa8c1b28562f52026c1d12206017c2658c6318ba034c02c8443039a002c60d8d6d18d2056c25f8539009a0ccc097405f81a60164221806100be365c61881df1cc5017e069805f00c6016403080cb1522024c6cb805a80c314e40d184f70409017e02f84f70a7208240d1405f81a6073402c84432a8a20dc84b88330eea1c9413f813f152203ec0bc8b6500b607d49a38c1b066622f202dcb6500b21c940698443039a14e44c389831862398c19982b700ae04cc5cc401383a2017409e4005800a004a02cc00500b50046002801080af001406a404d800a062a024c00502f5011e002826a808b00143304041800a0b7201fc00514d500de0028d58806b00143ff4033800a175a012c0051891008631e800e803f00143c94017800a0582004c01f14ce001434f8939047e2be4007801701b600240f44017801e1a7c49c801705f2393a00bc00f0d3e24e400b85f305f2003c65c878910a21e343a987850fd616340108fd70bba10840c085b70c0605a47ef84cf0d864f3a010c69f1fc23ed43c890dd1faa50fc20f82fd1ee24204025802505c23ea200fc0170be6003c2c68e370d3e02b40fb878d0fce299c4318e82802f003c13c869f015a00d45338e7f1cfa0b1c4eb400f801e396400f8135003e402401b800f1cb2007c00b847d008a400a00bc0051f863cac0078e590042164c00b821d0b923df200bcf2b003e0ec4185801680433f0c795801f201e32849e283b1058e005e01a8fb0801f005c807801f1e5600cc7e180211efa52cc00782c7061a3ec2010c063002e3cac0198e7b201e007c0108feb0b3e1ddc01bca671fc5008601b900900c6005c11f8e911cf6007c030879d27de54e434491bd052e00840e18ab90d26055c96584c7120d00de0318017047e3f0c79587c10066403c00f84bf00d608bc2d18f7d1fd601843ce93ef20c61a24010400f802e018c73d800f201d00d65ba8d44802f3f0c01a8fe300c6007c7958229068e324c00b80b71fa60b1c7f582671f6202f4840866b0b2654e417980b30216083a01ad385003f00d48048ecd003e39647e18f2b05aa08a434f823f159d00d60b8801fa6ca007c01a9008803f007c79593651fc63b342458fc319420b5410e8f7d12ae037c667401f9e564d947f18ecd003e4024aae8fc2803f4d947f18f2b0b1e3b347e18c770f1a1f9c00f4035803e1fa43c7869f1e563b348078d8b1f85007e7f18ecd007e1a7c80788d30769005e7f1804d006a163c795400f8096234c01a8fe2800b365c399803701ce189c3168629006e010400f8733001e012402381e1019a015c2558017000a1d2404a40578e2200dc9d34047806e012421d801f135a011c02b8ae715ee23fc09b8058808f24e401bc01f008217440348047135a192c06d8143029a11ec183801f135a192c06d81430c4e18b40078f170446038436d881d006d011e0238069003e0624109404780d21ccc023805f18f1011e399804700bf0d7c04d4047803e173434c817f025a17440e0811f008e12cc191807500d226b48df80af0a4a0cfc18b40478b9a17440e0811f0d3205fc399801f001e149c2fa8411192a26b4037852480831ccc08d403d8142032201bc01f1595008e0118fb48057086c9af841880474d94725401d80fe)) (q (ReplayFast.packedGroup 6 0xbc82b86690d16007413a80ab0049003e001800d0ba6001c5b58038800700340018031005608fc53382890017002c01b400380b200d4038802101b6003c013821b046e08fc001803b287e008c01982670052004400f94d6804f076401a8009005a086c01988a113761ddca4982cd0aba167c3ef8027004a20449658945092a027400e403b8e6a075a01cc02b006f2da4016401380261bfa001c013000500d60098f288067004c78d402f80263c92016c0131d4d00ae0098f168053004c734402780263c02012c0131e39008e0098f1e803b004c79140159e32004e0128013002a24e411180178b5e007200ac069002a4d1400b800c802b299c006801500450096009823f001a086c19b801700d24d1200bc0151f520b1c7da4015802a166c0134015804a005400980170d3e01c401482130506092c6a2813e8053005c0128013046a080c840848c802f01a400a8013047e005c00480710512084a013c00716d5009600a801300d2009401380091a8a084c038853e804f004c4368016804b0054009823f00e208d42d7866b110a0a2408240178026003415d8ebd05ae154200ac017002a420200dc0410071005600b8445002a041200bc01b002d00762c9803280371a7c25f866b0666004c11f8939099a12c4020813903b6241a00bc13f0027005c009801980e201ca009d3650025005e9b280170026017400480711b2e001c8c9837510ea00642c98957030a001c02e82850e920c9415e820f01f2109c24d80b48033365c00b800710ea004c02e8375232604c40218071033a1d2417f810e802f004c02184448027006403480172689002e33587f30962006c0388d9704be21d400581d100260a149be838b0cf2007411d402396760b1c16a8eba80330034031802305aa3b0200bc21b002e006402a8d97000a180403b8043001a0c1c75e82d71f66427459d401980e2005c02a821b050a04149ad85b5036606ac058860100b6042426688b4802f086c6cb800500d200ac66180eb124601c400b828529c6011a00bccc3043603ac2bd892308261034045801725c622dc01a40178436098413285ab0e9200341838b3b0c02057a004c13500321a7c49c823f002e01a45338d1500122694a7980be8013000400440198d3e24e411f80171e4e38f400c8a671e364be457887df09021d0479180ed0e9e4eac1e28f1c803304d400c4017826a005c00cc69f00e2006200bc0170a96036c038802100b1007e3f4875f0076020200cc0091e51005e000869f026a005c20a8019047e036c49c8040803304d400783f70802002478f8e3d1e361c4c73440118002009c2094005984e00bc06b8005000e004402c84f90982445c41888230032017c53d8c29020249b200cc02f01ae0014008805909f2445c41888230982002c00c81531815006622e92e11851004602c80190022022461b4011803230ac0e8801100ba001425f851900a500660178007009a00bc06b8443039a001c01b8ae700d2006441a8833106e43e43dc8855212e216c6138b49185629ec5c5801f056e302c354912e803f110c0e6803721ae04ac19982a7001a012407f824303420b6c17b822d01910066221911724b2141453e4005800e035c002802f006e006400f80290096226c2a2883110062b9c0348045004a25ac4b38a8500d6310c61d802d187e4b8445180f7077a464c6ce879d25c630d2016c837212e00f442d883110460acc26c807905ee1aac2f185c10b7e00b41d04045809630ac00f8a7b0d4e00bc01b8019003e00a4025889b0a8a20cc42a8044800b0064002401f803200140b4804b005e00dc573806901ae01644a88955009e2d240268c03185654743538831106e43e43e19097171600f406d801f0c6e02e402b805100b6485c1208c0b18020c6a02bc0d700b254744188823009e021c0d091b708ba002c9708c0b184e35b46144051834205440a7805100ce1d12025c02f00322b9c034804b01ae2d2404481cd006e001402c854921f22e2c419877510621f0c026895512a201940338a7b00da015c605406d8a12243c46287cd26720374103406b806e00940608b8d2a3a110c556404b8096022453d404b81ae00640028019024a00bc01b8549106e425c06481a1184e01260b48037001a25e40374045984e090c006402f803230b2016c45f09f2445c41b9097007a216c41888230e4a43ec95481772a42019c03e807f0566136c0a787448033016461389a1134a017c38f94f314f6035c027851318561a9c0a58018804f064c00f401d810601b200cc96d001b003400c839d177d006600689a517aa00b402c80450032072c1c694f3134229744bc84f724e20c543ec85fd0ece202487f849b01222f2431080a504de106c8a88ddc80330064182800d018e2eb200cc019003a0164420802d001a1c9c1cb87d517921eec4a38063044e495c0638bcd05e22eb200ec49b00190066006849b071a0122006c01d020e012c6cb8bbf17a20734017801d00b21c940228b91000e2f8c91c809714be54041cb83330fba003427b8bcf032a009c00c404b80d600bc025950b09ee00bc00e8bd114be13f42848bdd17c61acc3b2406b977e012c27b802f003a01d452f927d00d501d600e805917a248e40038be280d702145e7404b97a201646cb8bbf2446001c199802f003a0004141824b0fb900be00e80691655) (ReplayFast.packedGroup 3 0x365c0008069000600aa000c005134a53cc006800106b20052002c009000e09fc0348011002a002c007818d0009001e0068007001e005400c801280130034004802b005a004c030800f00290006000837a80230004410400f800221d2005c001008d001600088e080070a54000c0030056000401f80170b26365c0068145000a0c1c47d40018002000c0158009000e365c02e8005001a0c1c47d8be900350006000869f00150006000800b801a000c6cb8005000e017c1a680150056002c09f4001800600d402c84bf005613340068d970002004c0028021060e241a001c0070006003c00483370066))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29468 : (runProg 6 (evenMask 217) (s29468,get4 s29468 0) p29468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h106 h122 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R (R Z7554 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z941,(R (R Z4828 u36 36) u100 100),Z941,Z941⟩,⟨(R u102 Z1961 102),(R Z5637 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R Z2776 u38 38),Z6588,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5143,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2141,Z5828,Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R (R (R Z6948 u24 24) u70 70) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4330 u36 36) u100 100),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1395,(R Z5293 u106 106),Z1395,Z1395⟩,⟨Z2355,Z6131,Z2355,Z2355⟩,⟨(R u127 Z3248 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z697,(R (R Z4580 u36 36) u100 100),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),(R (R Z6382 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3464,(R Z7333 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3725,Z7581,(R u65 Z28 65)⟩,⟨Z974,Z4882,Z974,Z974⟩,⟨Z2006,Z5694,Z2006,Z2006⟩,⟨(R u63 Z2814 63),Z6647,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4024 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R Z5174 u106 106),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2209,Z5859,Z2209,Z2209⟩,⟨(R u124 Z3114 124),(R Z7023 u70 70),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4417 u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R Z5327 u90 90),Z1480,Z1480⟩,⟨Z2390,(R (R Z6188 u82 82) u92 92),Z2390,Z2390⟩,⟨(R u63 Z3267 63),(R (R (R Z7208 u24 24) u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4656 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5484,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2598 49),Z6412,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,Z7459,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3769,(R Z7678 u92 92),(R u1 Z45 1)⟩,⟨Z1023,(R Z5066 u106 106),Z1023,Z1023⟩,⟨Z2040,Z5743,Z2040,Z2040⟩,⟨(R Z2883 u24 24),(R Z6757 u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z366,(R Z4162 u106 106),Z366,Z366⟩,⟨(R Z1286 u90 90),Z5203,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,(R Z5984 u92 92),Z2243,Z2243⟩,⟨Z3175,(R (R Z7085 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4482,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1507,(R Z5356 u106 106),Z1507,Z1507⟩,⟨Z2475,(R (R Z6238 u24 24) u88 88),Z2475,Z2475⟩,⟨Z3318,(R (R Z7235 u82 82) u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z755 79),Z4710,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1786 u36 36),(R (R Z5535 u90 90) u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2660,(R Z6474 u92 92),Z2660,Z2660⟩,⟨Z3585,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,Z7761,(R u65 Z130 65)⟩,⟨Z1072,(R Z5109 u90 90),Z1072,Z1072⟩,⟨Z2089,(R (R Z5776 u36 36) u100 100),Z2089,Z2089⟩,⟨(R u49 Z2927 49),Z6865,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4250,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,Z5247,Z1343,Z1343⟩,⟨Z2327,(R (R Z6056 u70 70) u92 92),Z2327,Z2327⟩,⟨(R u122 Z3216 122),(R Z7114 u92 92),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4528 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1530,(R (R Z5378 u36 36) u100 100),Z1530,Z1530⟩,⟨(R u49 Z2524 49),(R (R (R Z6356 u24 24) u88 88) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z7283 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z793 79),Z4780,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),(R (R Z5569 u90 90) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2712 49),Z6534,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3633,(R (R Z7528 u24 24) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3686,(R (R Z7559 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z951,(R (R Z4849 u36 36) u100 100),Z951,Z951⟩,⟨(R u102 Z1971 102),Z5649,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R u102 Z2787 102),Z6608,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3943,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z5150 u36 36) u100 100) u106 106),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2149,(R Z5838 u106 106),Z2149,Z2149⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z484,(R Z4378 u90 90),Z484,Z484⟩,⟨(R (R Z1418 u12 12) u60 60),Z5299,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2364,Z6148,Z2364,Z2364⟩,⟨(R u127 Z3252 127),(R Z7181 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z710,(R (R Z4588 u36 36) u100 100),Z710,Z710⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5446,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3742,(R Z7637 u92 92),(R u65 Z32 65)⟩,⟨Z984,(R Z4888 u106 106),Z984,Z984⟩,⟨Z2015,(R (R Z5711 u36 36) u100 100),Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6667,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4038,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1236,Z5186,Z1236,Z1236⟩,⟨Z2217,Z5883,Z2217,Z2217⟩,⟨(R u63 Z3128 63),(R Z7040 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4426,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z5332 u90 90),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6200 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4664 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5509 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6432,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3539,(R (R Z7491 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z88,Z3794,Z7691,Z88⟩,⟨Z1048,(R Z5074 u90 90),Z1048,Z1048⟩,⟨(R u102 Z2058 102),Z5751,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2888,(R (R Z6793 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R Z378 u24 24),Z4170,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1291,Z5214,Z1291,Z1291⟩,⟨(R u76 Z2275 76),Z6003,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R Z3199 u58 58),(R (R Z7091 u24 24) u88 88),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u15 Z621 15),Z4494,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,(R (R Z5363 u36 36) u100 100),Z1511,Z1511⟩,⟨Z2479,(R (R Z6294 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3325,(R Z7244 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z762 15),Z4756,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1809,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1809,Z1809⟩,⟨(R (R Z2672 u36 36) u60 60),Z6495,(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3594,(R (R Z7515 u24 24) u88 88),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3868,Z7828,(R Z164 u36 36)⟩,⟨Z1081,Z5115,Z1081,Z1081⟩,⟨Z2099,(R (R Z5782 u36 36) u100 100),Z2099,Z2099⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u65 Z437 65),Z4266,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,(R Z5261 u106 106),Z1355,Z1355⟩,⟨Z2339,(R Z6068 u70 70),Z2339,Z2339⟩,⟨(R u122 Z3221 122),Z7122,(R u122 Z3221 122),(R u122 Z3221 122)⟩⟩,⟨⟨Z671,Z4550,Z671,Z671⟩,⟨Z1540,(R Z5397 u106 106),Z1540,Z1540⟩,⟨(R u113 Z2528 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,Z7296,Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4787,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1901 102),(R Z5580 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),Z6543,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,(R (R Z7535 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3697,(R Z7567 u92 92),(R u65 Z20 65)⟩,⟨Z964,(R (R Z4860 u36 36) u100 100),Z964,Z964⟩,⟨(R u102 (R Z1975 u70 70) 102),Z5658,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u102 Z2793 102),Z6619,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z258,(R Z3994 u90 90),Z258,Z258⟩,⟨(R Z1153 u24 24),(R (R Z5156 u36 36) u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2161 u58 58),(R Z5844 u106 106),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u127 Z3062 127),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4393 u90 90) u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1456,Z5307,Z1456,Z1456⟩,⟨(R Z2373 u38 38),Z6159,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3257 127),(R Z7195 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,Z4630,Z720,Z720⟩,⟨(R Z1628 u24 24),(R (R (R Z5466 u36 36) u100 100) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2568 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3498,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R Z7646 u92 92),(R u1 Z37 1)⟩,⟨(R Z995 u24 24),Z4900,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2024,(R (R Z5716 u36 36) u100 100),Z2024,Z2024⟩,⟨(R u127 Z2847 127),Z6684,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4134 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1261,(R Z5194 u90 90),Z1261,Z1261⟩,⟨Z2229,(R Z5954 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3152 127),(R Z7047 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4444 u106 106),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1499,(R Z5339 u90 90),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6210 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7221 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4678,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5521 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),Z6443,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,(R (R Z7499 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3813,Z7718,(R u65 Z115 65)⟩,⟨Z1057,Z5084,Z1057,Z1057⟩,⟨Z2066,(R (R Z5765 u36 36) u100 100),Z2066,Z2066⟩,⟨Z2899,(R (R Z6799 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4190,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1299,(R (R Z5228 u90 90) u106 106),Z1299,Z1299⟩,⟨Z2300,(R (R Z6036 u70 70) u82 82),Z2300,Z2300⟩,⟨(R Z3203 u58 58),Z7100,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4513 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1515,Z5368,Z1515,Z1515⟩,⟨Z2502,Z6308,Z2502,Z2502⟩,⟨Z3352,(R Z7254 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4761 u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5547 u36 36) u90 90) u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2684 124),Z6504,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3614,(R (R Z7519 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3877,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1085,(R Z5131 u106 106),Z1085,Z1085⟩,⟨Z2108,(R Z5817 u106 106),Z2108,Z2108⟩,⟨(R u113 Z2956 113),(R (R Z6912 u70 70) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4282,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1366,Z1366⟩,⟨Z2344,(R Z6096 u70 70),Z2344,Z2344⟩,⟨(R u63 Z3232 63),Z7135,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,(R (R (R Z4562 u36 36) u100 100) u106 106),Z689,Z689⟩,⟨(R Z1547 u90 90),Z5403,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2532 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,(R (R Z7310 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4799 u90 90),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1911,(R Z5601 u106 106),Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z6556,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,(R (R Z7542 u24 24) u88 88),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,(R Z7572 u92 92),(R u65 Z24 65)⟩,⟨Z969,(R (R Z4865 u36 36) u100 100),Z969,Z969⟩,⟨Z2001,(R (R Z5669 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u102 Z2798 102),Z6635,(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4010 u36 36) u100 100),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1171,Z5168,Z1171,Z1171⟩,⟨Z2192,(R Z5851 u106 106),Z2192,Z2192⟩,⟨(R u124 Z3105 124),(R Z6985 u70 70),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4398 u90 90),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,Z5315,Z1470,Z1470⟩,⟨(R u102 Z2383 102),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4650 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1653 u88 88) u92 92),(R (R Z5472 u36 36) u100 100),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u113 Z2573 113),Z6406,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3510,(R (R Z7409 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R Z7656 u92 92),(R u1 Z41 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5060,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2029,(R Z5734 u106 106),Z2029,Z2029⟩,⟨Z2855,(R (R Z6719 u70 70) u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4150 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1280,(R (R Z5198 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2238,Z5970,Z2238,Z2238⟩,⟨(R u127 Z3163 127),Z7065,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4466,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1503,(R Z5345 u106 106),Z1503,Z1503⟩,⟨Z2454,(R Z6220 u82 82),Z2454,Z2454⟩,⟨(R u127 Z3298 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4692,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1737 u38 38),(R Z5528 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2636 113),(R Z6456 u92 92),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3566,(R (R (R Z7505 u24 24) u88 88) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3827,Z7754,(R u65 Z126 65)⟩,⟨Z1064,(R Z5103 u90 90),Z1064,Z1064⟩,⟨Z2076,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2076,Z2076⟩,⟨(R Z2909 u88 88),(R (R Z6804 u24 24) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4216 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1311 u58 58),(R Z5234 u90 90),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2317,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2317,Z2317⟩,⟨Z3211,(R Z7110 u92 92),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z647 79),Z4522,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1519,(R (R Z5374 u36 36) u100 100),Z1519,Z1519⟩,⟨(R u49 Z2509 49),Z6344,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z7274 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4768,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1885,(R Z5561 u90 90),Z1885,Z1885⟩,⟨Z2700,Z6519,Z2700,Z2700⟩,⟨Z3618,(R (R Z7524 u24 24) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨(R Z2134 u106 106),(R Z5822 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u122 (R (R Z3016 u90 90) u106 106) 122),(R Z6937 u70 70),(R u122 (R (R Z3016 u90 90) u106 106) 122),(R u122 (R (R Z3016 u90 90) u106 106) 122)⟩⟩,⟨⟨Z455,Z4294,Z455,Z455⟩,⟨(R Z1389 u92 92),(R (R Z5274 u36 36) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2349,(R (R Z6116 u24 24) u88 88),Z2349,Z2349⟩,⟨(R u63 Z3238 63),Z7161,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R (R Z4572 u36 36) u100 100),Z693,Z693⟩,⟨(R Z1551 u90 90),Z5409,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2536 113),(R (R Z6374 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R (R Z7316 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z888,(R (R (R Z4816 u36 36) u90 90) u100 100),Z888,Z888⟩,⟨(R u102 Z1953 102),(R (R Z5614 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2753,Z6564,Z2753,Z2753⟩,⟨Z3663,(R (R Z7549 u24 24) u88 88),Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3680,(R (R Z7555 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z948,Z4834,Z948,Z948⟩,⟨(R u102 Z1962 102),Z5639,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R Z2778 u38 38),Z6596,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3895,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5144,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2143,Z5831,Z2143,Z2143⟩,⟨(R u127 (R u124 Z3045 124) 127),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z481 u12 12),(R (R Z4332 u36 36) u100 100),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1396,(R Z5294 u106 106),Z1396,Z1396⟩,⟨Z2358,Z6139,Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R (R Z7176 u82 82) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z703,(R (R Z4585 u36 36) u100 100),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5423 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,(R (R Z6384 u24 24) u88 88),Z2541,Z2541⟩,⟨Z3465,(R Z7339 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,Z7584,(R u65 Z29 65)⟩,⟨Z978,(R Z4884 u106 106),Z978,Z978⟩,⟨Z2007,Z5704,Z2007,Z2007⟩,⟨(R u63 Z2815 63),Z6648,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4026,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R Z5177 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2210,Z5863,Z2210,Z2210⟩,⟨(R u124 (R Z3122 u92 92) 124),(R Z7029 u70 70),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4418 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R Z5328 u90 90),Z1481,Z1481⟩,⟨(R u102 Z2394 102),(R Z6192 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4658 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2608 49),Z6414,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3528,Z7481,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R Z7682 u92 92),(R u65 Z63 65)⟩,⟨Z1025,Z5067,Z1025,Z1025⟩,⟨Z2050,Z5746,Z2050,Z2050⟩,⟨(R Z2884 u24 24),(R (R Z6765 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z368,(R Z4163 u106 106),Z368,Z368⟩,⟨Z1287,Z5204,Z1287,Z1287⟩,⟨(R (R Z2264 u12 12) u36 36),Z5986,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3177,(R (R Z7088 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4486 u106 106),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1508,Z5358,Z1508,Z1508⟩,⟨Z2476,(R (R Z6240 u24 24) u88 88),Z2476,Z2476⟩,⟨Z3320,(R (R Z7236 u82 82) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z757 79),Z4718,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5536 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6476 u92 92),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3589,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z141,Z3854,Z7766,Z141⟩,⟨Z1074,(R Z5111 u90 90),Z1074,Z1074⟩,⟨Z2090,(R (R Z5778 u36 36) u100 100),Z2090,Z2090⟩,⟨(R u49 Z2932 49),Z6866,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4258 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1349,(R (R Z5248 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2328,(R Z6059 u70 70),Z2328,Z2328⟩,⟨Z3217,(R Z7116 u92 92),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z659 79),Z4534,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1534,(R (R Z5379 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2525 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z7285 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z794 79),Z4781,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),(R (R Z5571 u90 90) u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2717 49),Z6536,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3635,(R (R Z7529 u24 24) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3688,(R (R Z7561 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z952,(R Z4852 u106 106),Z952,Z952⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z5653 u36 36) u100 100),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u102 Z2789 102),Z6611,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3978,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z5152 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2151,(R Z5839 u106 106),Z2151,Z2151⟩,⟨(R u127 Z3056 127),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z485 u12 12),(R (R (R Z4382 u36 36) u90 90) u100 100),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1447,Z5300,Z1447,Z1447⟩,⟨Z2367,Z6151,Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R Z7186 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z716,(R Z4622 u106 106),Z716,Z716⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5454 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3493,Z7380,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3746,(R Z7639 u92 92),(R u65 Z34 65)⟩,⟨Z985,Z4890,Z985,Z985⟩,⟨Z2016,(R (R Z5712 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6668,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1242,Z5187,Z1242,Z1242⟩,⟨Z2218,Z5902,Z2218,Z2218⟩,⟨(R u63 Z3136 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4430 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1495,(R (R Z5333 u90 90) u106 106),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4670 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5510 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6436,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3540,(R (R Z7494 u24 24) u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3799,Z7692,(R u1 Z91 1)⟩,⟨Z1051,Z5077,Z1051,Z1051⟩,⟨(R u102 Z2059 102),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2891,(R (R (R Z6794 u24 24) u88 88) u92 92),Z2891,Z2891⟩⟩,⟨⟨(R Z379 u24 24),Z4174,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1293,(R Z5223 u90 90),Z1293,Z1293⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6008,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R Z3200 u58 58),(R (R Z7092 u24 24) u88 88),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u15 Z622 15),Z4498,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,Z5365,Z1512,Z1512⟩,⟨Z2491,(R (R Z6296 u24 24) u88 88),Z2491,Z2491⟩,⟨Z3326,(R Z7245 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z766 15),Z4757,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1810,(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),Z1810,Z1810⟩,⟨(R (R Z2673 u36 36) u60 60),Z6496,(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3595,(R (R Z7516 u24 24) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3873,Z7835,(R (R Z165 u12 12) u36 36)⟩,⟨Z1082,(R Z5120 u106 106),Z1082,Z1082⟩,⟨Z2104,(R (R Z5783 u36 36) u100 100),Z2104,Z2104⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R (R Z6905 u70 70) u82 82) u92 92),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4270,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1356,Z5264,Z1356,Z1356⟩,⟨Z2341,(R Z6072 u70 70),Z2341,Z2341⟩,⟨(R u122 Z3222 122),Z7123,(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨Z680,Z4551,Z680,Z680⟩,⟨Z1541,(R Z5398 u106 106),Z1541,Z1541⟩,⟨(R u113 Z2529 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,(R (R Z7307 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4788,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1905 102),(R Z5583 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),Z6548,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,(R (R Z7537 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,(R Z7569 u92 92),(R u65 Z21 65)⟩,⟨Z965,(R (R (R Z4861 u36 36) u100 100) u106 106),Z965,Z965⟩,⟨(R u102 (R Z1976 u70 70) 102),Z5659,(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨Z2794,Z6624,Z2794,Z2794⟩⟩,⟨⟨Z261,Z3998,Z261,Z261⟩,⟨(R Z1154 u24 24),(R Z5165 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2162 u58 58),(R Z5846 u106 106),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u127 Z3063 127),(R (R Z6972 u70 70) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R (R Z4394 u90 90) u106 106),Z512,Z512⟩,⟨Z1464,Z5309,Z1464,Z1464⟩,⟨(R u102 Z2376 102),Z6163,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3258 127),(R Z7197 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z721 u70 70),Z4634,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1629,(R (R Z5467 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6395 u24 24) u88 88),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3501,(R (R Z7400 u24 24) u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R Z7647 u92 92),(R u1 Z38 1)⟩,⟨Z1006,Z4902,Z1006,Z1006⟩,⟨Z2025,(R Z5725 u106 106),Z2025,Z2025⟩,⟨(R u127 Z2849 127),Z6691,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4138,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1273,Z5195,Z1273,Z1273⟩,⟨Z2235,(R Z5956 u70 70),Z2235,Z2235⟩,⟨(R u127 Z3153 127),(R Z7048 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4446,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1500,Z5341,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7222 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4680,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5522 u36 36) u90 90) u100 100),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2633 113),(R Z6450 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3817,Z7723,(R u65 Z116 65)⟩,⟨Z1058,(R Z5088 u90 90),Z1058,Z1058⟩,⟨(R u102 Z2070 102),(R (R Z5767 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2906,(R (R Z6801 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z401 u70 70),Z4206,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1300,(R Z5229 u90 90),Z1300,Z1300⟩,⟨Z2302,(R Z6042 u70 70),Z2302,Z2302⟩,⟨(R u122 Z3208 122),Z7101,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4514 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1516,Z5369,Z1516,Z1516⟩,⟨Z2503,Z6314,Z2503,Z2503⟩,⟨Z3357,(R Z7255 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z786 79),Z4764,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5548 u36 36) u90 90) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2688 124),Z6512,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3615,(R (R Z7520 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3878,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1086,Z5132,Z1086,Z1086⟩,⟨(R Z2130 u106 106),(R Z5818 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),(R (R (R Z6918 u24 24) u70 70) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4286 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,(R (R Z5271 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2345,(R Z6102 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7147,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z690,(R (R (R Z4564 u36 36) u100 100) u106 106),Z690,Z690⟩,⟨(R Z1548 u90 90),Z5404,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2533 113),(R (R Z6370 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R (R Z7313 u24 24) u88 88),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4803 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6558,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,(R (R Z7546 u24 24) u88 88),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R Z7573 u92 92),(R u65 Z25 65)⟩,⟨Z970,(R (R Z4867 u36 36) u100 100),Z970,Z970⟩,⟨Z2002,(R (R Z5671 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u102 Z2799 102),Z6638,(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4012 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1174,Z5169,Z1174,Z1174⟩,⟨Z2193,Z5853,Z2193,Z2193⟩,⟨(R u124 (R u122 Z3108 122) 124),(R Z6987 u70 70),(R u124 (R u122 Z3108 122) 124),(R u124 (R u122 Z3108 122) 124)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4402 u90 90),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,Z5316,Z1471,Z1471⟩,⟨Z2384,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3262 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4652 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1656 u88 88),(R Z5481 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6407,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3517,Z7412,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7662 u92 92),(R u1 Z42 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5061,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2030,(R Z5737 u106 106),Z2030,Z2030⟩,⟨Z2859,(R (R Z6734 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z349,(R (R Z4152 u36 36) u100 100),Z349,Z349⟩,⟨(R Z1282 u90 90),Z5200,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2240,(R (R Z5974 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u127 Z3164 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4470,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1504,Z5348,Z1504,Z1504⟩,⟨Z2465,(R Z6222 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3299 127),(R (R Z7231 u82 82) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4694,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5529 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2645,(R Z6464 u92 92),Z2645,Z2645⟩,⟨Z3575,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,Z7755,(R u65 Z127 65)⟩,⟨Z1069,(R Z5104 u90 90),Z1069,Z1069⟩,⟨(R Z2081 u100 100),(R (R (R Z5771 u36 36) u100 100) u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2910 u88 88),(R Z6818 u92 92),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4234,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R Z1313 u58 58),(R (R Z5237 u36 36) u100 100),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2318,(R (R (R Z6048 u24 24) u70 70) u88 88),Z2318,Z2318⟩,⟨Z3212,(R Z7111 u92 92),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z648 79),(R Z4525 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1520,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2514 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,(R Z7275 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4770 u90 90),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1886,(R Z5562 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2705 49),Z6520,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3619,(R (R Z7525 u24 24) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,(R (R Z5138 u36 36) u100 100),Z1096,Z1096⟩,⟨Z2137,Z5823,Z2137,Z2137⟩,⟨Z3018,(R Z6941 u70 70),Z3018,Z3018⟩⟩,⟨⟨Z459,Z4298,Z459,Z459⟩,⟨(R Z1390 u92 92),(R (R Z5276 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2351,(R Z6124 u92 92),Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z7163,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z694,(R (R Z4574 u36 36) u100 100),Z694,Z694⟩,⟨(R Z1552 u90 90),Z5411,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2537 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,(R (R Z7317 u24 24) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z889,(R (R Z4819 u90 90) u106 106),Z889,Z889⟩,⟨(R u102 Z1955 102),(R (R Z5616 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2755,Z6574,Z2755,Z2755⟩,⟨Z3665,(R (R Z7550 u24 24) u88 88),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3682,(R (R Z7557 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z949,Z4837,Z949,Z949⟩,⟨(R u102 Z1964 102),Z5643,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2781,Z6602,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z233 65),Z3907,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z5147,(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2145,Z5834,Z2145,Z2145⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4344 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1399,(R Z5297 u106 106),Z1399,Z1399⟩,⟨Z2360,Z6142,Z2360,Z2360⟩,⟨(R u127 Z3250 127),(R Z7178 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z704,(R (R Z4586 u36 36) u100 100),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5430 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2542 49),(R (R Z6386 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3488,(R Z7340 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7633 u92 92),(R u65 Z30 65)⟩,⟨Z979,(R Z4885 u106 106),Z979,Z979⟩,⟨Z2009,(R (R Z5709 u36 36) u100 100),Z2009,Z2009⟩,⟨(R u63 Z2826 63),Z6656,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4030,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1181,Z5179,Z1181,Z1181⟩,⟨Z2211,Z5865,Z2211,Z2211⟩,⟨Z3124,(R Z7037 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z555 79),(R Z4419 u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5329 u90 90),Z1482,Z1482⟩,⟨(R Z2397 u106 106),(R Z6194 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3272 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4660 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5495,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2609 49),Z6420,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R Z7683 u92 92),(R u65 Z65 65)⟩,⟨Z1038,Z5068,Z1038,Z1038⟩,⟨(R (R Z2051 u36 36) u38 38),Z5747,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),Z6772,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4164 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1289,Z5205,Z1289,Z1289⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),Z5987,(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨Z3185,(R (R Z7089 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z618,(R Z4488 u106 106),Z618,Z618⟩,⟨Z1509,Z5359,Z1509,Z1509⟩,⟨Z2477,Z6252,Z2477,Z2477⟩,⟨Z3321,(R Z7241 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z760 15),Z4726,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1789 u36 36),(R Z5537 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2670 u36 36),(R Z6480 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3591,(R (R Z7512 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z147,Z3861,Z7778,Z147⟩,⟨Z1075,(R Z5112 u90 90),Z1075,Z1075⟩,⟨Z2095,(R (R Z5779 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u122 (R u113 Z2940 113) 122),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4259 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1350,Z5254,Z1350,Z1350⟩,⟨Z2329,(R Z6060 u70 70),Z2329,Z2329⟩,⟨Z3218,Z7118,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z660 79),Z4538,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1535,(R (R Z5381 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2526 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z7290 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z811,(R Z4785 u90 90),Z811,Z811⟩,⟨(R u102 Z1899 102),(R Z5573 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6539,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3637,(R (R Z7532 u24 24) u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3690,(R (R Z7562 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z953,Z4855,Z953,Z953⟩,⟨(R u102 (R Z1973 u70 70) 102),(R Z5656 u106 106),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨Z2790,Z6615,Z2790,Z2790⟩⟩,⟨⟨(R Z244 u70 70),Z3982,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1141,(R (R Z5153 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2154,(R Z5842 u106 106),Z2154,Z2154⟩,⟨(R u127 Z3057 127),(R (R (R Z6955 u24 24) u70 70) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z486 76),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1452,Z5303,Z1452,Z1452⟩,⟨(R Z2370 u38 38),Z6152,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3254 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4624 u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u49 Z2548 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,Z7385,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3749,(R Z7640 u92 92),Z35⟩,⟨Z986,Z4894,Z986,Z986⟩,⟨Z2019,(R (R Z5713 u36 36) u100 100),Z2019,Z2019⟩,⟨(R u127 Z2841 127),Z6675,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4126,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1259,Z5189,Z1259,Z1259⟩,⟨Z2223,Z5910,Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z7043 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4432 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1496,(R Z5335 u90 90),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7217 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4672 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6438,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3542,(R (R Z7496 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,Z7707,(R u1 Z92 1)⟩,⟨Z1052,(R (R Z5078 u36 36) u100 100),Z1052,Z1052⟩,⟨(R u102 Z2060 102),(R (R Z5763 u36 36) u100 100),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2896,(R (R Z6795 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨Z386,Z4176,Z386,Z386⟩,⟨Z1294,(R Z5224 u90 90),Z1294,Z1294⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6016,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨Z3201,(R (R Z7093 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),Z4502,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1513,(R Z5366 u106 106),Z1513,Z1513⟩,⟨Z2493,Z6298,Z2493,Z2493⟩,⟨Z3327,(R Z7251 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4758 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1812 u100 100),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u124 Z2678 124),Z6500,(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3596,(R (R Z7517 u24 24) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3874,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1083,Z5127,Z1083,Z1083⟩,⟨Z2105,(R (R Z5785 u36 36) u100 100),Z2105,Z2105⟩,⟨(R u113 Z2953 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4274 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1361,Z5267,Z1361,Z1361⟩,⟨Z2342,(R Z6080 u70 70),Z2342,Z2342⟩,⟨Z3223,Z7131,Z3223,Z3223⟩⟩,⟨⟨Z686,(R (R Z4558 u36 36) u100 100),Z686,Z686⟩,⟨Z1542,(R Z5399 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4789 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1906 102),Z5594,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),Z6552,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,(R (R Z7539 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,(R Z7570 u92 92),(R u65 Z22 65)⟩,⟨Z966,(R (R Z4863 u36 36) u100 100),Z966,Z966⟩,⟨Z1977,Z5662,Z1977,Z1977⟩,⟨(R u102 Z2795 102),Z6630,(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R Z269 u38 38),Z4002,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1167,Z5166,Z1167,Z1167⟩,⟨Z2189,(R Z5847 u106 106),Z2189,Z2189⟩,⟨(R u124 (R u122 Z3099 122) 124),(R (R Z6973 u70 70) u92 92),(R u124 (R u122 Z3099 122) 124),(R u124 (R u122 Z3099 122) 124)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4395 u90 90) u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1465,(R Z5313 u90 90),Z1465,Z1465⟩,⟨Z2377,(R Z6172 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3259 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z722 u70 70),Z4638,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R Z1630 u24 24),(R (R Z5469 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2570 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3505,(R (R Z7404 u24 24) u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R Z7648 u92 92),(R u1 Z39 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5057,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2027,Z5731,Z2027,Z2027⟩,⟨(R u127 Z2850 127),Z6695,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4142,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1274,Z5196,Z1274,Z1274⟩,⟨Z2236,(R Z5962 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3154 127),(R Z7050 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4454,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1501,(R (R Z5342 u36 36) u100 100),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6216 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7227 u82 82) u92 92),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4682,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5525 u90 90) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2634 113),(R Z6452 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3561,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7725,(R u65 Z117 65)⟩,⟨Z1059,Z5090,Z1059,Z1059⟩,⟨(R u102 Z2071 102),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2907 u88 88),(R (R Z6802 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4210,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1302,(R Z5230 u90 90),Z1302,Z1302⟩,⟨Z2303,(R Z6044 u70 70),Z2303,Z2303⟩,⟨(R u122 Z3209 122),Z7102,(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4515 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1517,Z5370,Z1517,Z1517⟩,⟨Z2504,Z6322,Z2504,Z2504⟩,⟨Z3359,(R Z7263 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z787 79),Z4765,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1817,(R (R (R Z5550 u36 36) u90 90) u100 100),Z1817,Z1817⟩,⟨(R u124 Z2691 124),Z6515,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3616,(R (R Z7522 u24 24) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3879,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1093,Z5134,Z1093,Z1093⟩,⟨(R Z2131 u106 106),(R Z5819 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u122 Z2992 122) 124),(R (R Z6920 u70 70) u92 92),(R u124 (R u122 Z2992 122) 124),(R u124 (R u122 Z2992 122) 124)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4288 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1382,(R (R Z5272 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2347,(R Z6103 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3235 63),Z7154,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z691,(R (R Z4568 u36 36) u100 100),Z691,Z691⟩,⟨(R Z1549 u90 90),Z5405,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R (R Z7314 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z875,(R Z4814 u90 90),Z875,Z875⟩,⟨(R u102 Z1951 102),(R (R Z5611 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2744 113),Z6559,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,(R (R Z7547 u24 24) u88 88),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7574 u92 92),(R u65 Z26 65)⟩,⟨Z972,(R Z4876 u106 106),Z972,Z972⟩,⟨Z2003,Z5681,Z2003,Z2003⟩,⟨Z2801,Z6639,Z2801,Z2801⟩⟩,⟨⟨(R Z273 u38 38),Z4018,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1176 u88 88),(R Z5172 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2197,Z5856,Z2197,Z2197⟩,⟨(R u124 (R u122 Z3109 122) 124),(R Z7007 u70 70),(R u124 (R u122 Z3109 122) 124),(R u124 (R u122 Z3109 122) 124)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4406 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,(R (R Z5317 u36 36) u100 100),Z1478,Z1478⟩,⟨(R u102 Z2388 102),(R Z6184 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u127 Z3263 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4653 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1657 u88 88) u92 92),Z5482,(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨Z2594,Z6408,Z2594,Z2594⟩,⟨Z3521,(R Z7423 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z7673 u92 92),(R u1 Z43 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z5062,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2038,Z5739,Z2038,Z2038⟩,⟨Z2871,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2871,Z2871⟩⟩,⟨⟨Z353,Z4158,Z353,Z353⟩,⟨(R Z1283 u90 90),(R Z5201 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,(R (R Z5976 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3165 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R (R Z4474 u36 36) u100 100),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1505,Z5352,Z1505,Z1505⟩,⟨Z2471,(R Z6223 u82 82),Z2471,Z2471⟩,⟨(R u127 Z3300 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4698,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5531 u90 90),Z1765,Z1765⟩,⟨Z2647,(R Z6470 u92 92),Z2647,Z2647⟩,⟨Z3581,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7757,(R u65 Z128 65)⟩,⟨Z1070,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1070,Z1070⟩,⟨Z2083,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2083,Z2083⟩,⟨(R Z2911 u88 88),(R Z6825 u92 92),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z414 1),Z4238,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1314 u58 58),(R Z5240 u106 106),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2319,(R Z6052 u70 70),Z2319,Z2319⟩,⟨(R u122 Z3214 122),(R Z7112 u92 92),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4526 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1528,(R (R Z5376 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u49 Z2515 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R Z7278 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4774 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1892 u38 38),(R (R Z5567 u90 90) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2706 49),Z6522,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3620,(R (R Z7526 u24 24) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3884,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1100 u24 24),(R Z5141 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2138,Z5824,Z2138,Z2138⟩,⟨(R u63 Z3030 63),(R (R (R Z6946 u24 24) u70 70) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z465,Z4302,Z465,Z465⟩,⟨(R Z1392 u92 92),Z5288,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2352,Z6127,Z2352,Z2352⟩,⟨(R u63 Z3244 63),Z7165,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z695,(R (R Z4576 u36 36) u100 100),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5412,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2538 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R (R Z7318 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨Z917,(R Z4825 u90 90),Z917,Z917⟩,⟨(R u102 Z1956 102),(R Z5633 u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2764,Z6576,Z2764,Z2764⟩,⟨Z3666,(R (R Z7552 u24 24) u88 88),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3684,(R (R Z7558 u24 24) u88 88),(R u1 Z7 1)⟩,⟨Z950,Z4845,Z950,Z950⟩,⟨(R u102 Z1967 102),Z5646,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u102 Z2782 102),Z6603,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3927,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R Z5149 u36 36) u100 100),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2147,Z5836,Z2147,Z2147⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4374 u90 90),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1405,Z5298,Z1405,Z1405⟩,⟨Z2361,Z6143,Z2361,Z2361⟩,⟨(R u127 Z3251 127),(R Z7179 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z707,(R (R Z4587 u36 36) u100 100),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5435,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3489,Z7346,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7634 u92 92),(R u65 Z31 65)⟩,⟨Z980,(R Z4886 u106 106),Z980,Z980⟩,⟨Z2013,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2013,Z2013⟩,⟨(R u127 Z2834 127),Z6660,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4034,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1235,Z5183,Z1235,Z1235⟩,⟨Z2212,Z5870,Z2212,Z2212⟩,⟨(R u63 Z3127 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4422,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,(R (R (R Z5330 u36 36) u90 90) u100 100),Z1490,Z1490⟩,⟨Z2401,(R Z6196 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4662 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5502,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6428,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,(R (R Z7490 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,Z7688,(R u65 Z70 65)⟩,⟨Z1046,Z5069,Z1046,Z1046⟩,⟨(R (R Z2053 u36 36) u38 38),Z5749,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2886,(R (R Z6779 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R Z377 u24 24),Z4166,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1290,Z5207,Z1290,Z1290⟩,⟨(R u124 Z2274 124),Z5990,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R Z3198 u58 58),(R (R Z7090 u24 24) u88 88),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u15 Z619 15),Z4490,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,Z5362,Z1510,Z1510⟩,⟨Z2478,Z6288,Z2478,Z2478⟩,⟨Z3324,(R Z7243 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),(R Z4754 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1808,(R Z5538 u90 90),Z1808,Z1808⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6488 u92 92),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3593,(R (R Z7513 u24 24) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z153,Z3866,Z7827,Z153⟩,⟨Z1076,(R Z5114 u90 90),Z1076,Z1076⟩,⟨Z2096,(R (R Z5780 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z6894 u70 70),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4262,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1351,(R (R Z5258 u36 36) u100 100),Z1351,Z1351⟩,⟨Z2330,(R Z6064 u70 70),Z2330,Z2330⟩,⟨(R u122 Z3220 122),Z7121,(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z669,Z4549,Z669,Z669⟩,⟨Z1536,Z5393,Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R (R Z7293 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4786,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1900 102),(R Z5577 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),Z6540,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,(R (R Z7534 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R (R Z7564 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z961,Z4858,Z961,Z961⟩,⟨(R u102 (R Z1974 u70 70) 102),Z5657,(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R u102 Z2791 102),Z6616,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z249,Z3986,Z249,Z249⟩,⟨Z1142,(R (R Z5154 u36 36) u100 100),Z1142,Z1142⟩,⟨(R Z2157 u58 58),(R Z5843 u106 106),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u127 Z3061 127),(R (R (R Z6956 u24 24) u70 70) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4390 u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1455,Z5306,Z1455,Z1455⟩,⟨(R Z2372 u38 38),Z6155,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3255 127),(R Z7193 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z719 u70 70),Z4626,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R Z1627 u24 24),(R (R Z5465 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2551 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z7395,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R Z7641 u92 92),(R u1 Z36 1)⟩,⟨Z990,Z4897,Z990,Z990⟩,⟨Z2022,(R (R Z5714 u36 36) u100 100),Z2022,Z2022⟩,⟨(R u127 Z2846 127),Z6676,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4128,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1260,Z5193,Z1260,Z1260⟩,⟨Z2224,Z5911,Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R Z7046 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4438,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1497,(R Z5336 u90 90),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6207 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3293 127),(R Z7220 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4674,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1712,(R (R Z5514 u90 90) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6439,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3543,(R (R Z7497 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3811,Z7714,(R u1 Z104 1)⟩,⟨Z1053,(R Z5081 u106 106),Z1053,Z1053⟩,⟨Z2064,(R (R Z5764 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2897,(R (R Z6796 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨Z397,Z4186,Z397,Z397⟩,⟨Z1296,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1296,Z1296⟩,⟨Z2295,Z6022,Z2295,Z2295⟩,⟨(R Z3202 u58 58),Z7097,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u15 Z631 15),Z4510,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1514,Z5367,Z1514,Z1514⟩,⟨Z2501,(R Z6302 u92 92),Z2501,Z2501⟩,⟨Z3328,(R Z7252 u82 82),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z768 15),Z4760,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1813 u100 100),(R (R (R Z5546 u36 36) u90 90) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 Z2682 124),Z6503,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3613,(R (R Z7518 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3875,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1084,(R (R Z5128 u36 36) u100 100),Z1084,Z1084⟩,⟨Z2107,(R (R Z5787 u36 36) u100 100),Z2107,Z2107⟩,⟨(R u113 Z2955 113),(R (R Z6910 u70 70) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4276 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,(R (R Z5269 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2343,(R Z6084 u70 70),Z2343,Z2343⟩,⟨Z3227,Z7133,Z3227,Z3227⟩⟩,⟨⟨Z688,(R (R Z4560 u36 36) u100 100),Z688,Z688⟩,⟨Z1546,(R Z5402 u106 106),Z1546,Z1546⟩,⟨(R u113 Z2531 113),(R (R Z6366 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,(R (R Z7309 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4795,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1907 102),(R (R Z5598 u36 36) u100 100),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u113 Z2738 113),Z6555,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,(R (R Z7541 u24 24) u88 88),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z7571 u92 92),(R u65 Z23 65)⟩,⟨Z967,(R (R Z4864 u36 36) u100 100),Z967,Z967⟩,⟨Z1978,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1978,Z1978⟩,⟨(R u102 Z2796 102),Z6631,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R Z270 u38 38),Z4006,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1168,Z5167,Z1168,Z1168⟩,⟨Z2191,(R Z5849 u106 106),Z2191,Z2191⟩,⟨(R u124 (R u122 Z3100 122) 124),(R (R Z6979 u70 70) u92 92),(R u124 (R u122 Z3100 122) 124),(R u124 (R u122 Z3100 122) 124)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4396 u90 90) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z5314,Z1469,Z1469⟩,⟨(R u102 Z2382 102),(R Z6176 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z723 u70 70),Z4646,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R Z1631 u24 24),(R (R Z5470 u36 36) u100 100),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z6404 u92 92),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3506,(R (R Z7407 u24 24) u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z7649 u92 92),(R u1 Z40 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z5059 u90 90),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2028,(R Z5733 u106 106),Z2028,Z2028⟩,⟨(R u127 Z2852 127),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4146,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1277,Z5197,Z1277,Z1277⟩,⟨Z2237,(R Z5964 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3162 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4458,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1502,Z5344,Z1502,Z1502⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6219 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7228 u82 82) u92 92),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4690,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1736 u36 36),(R Z5526 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2635 113),(R Z6454 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3564,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3826,Z7743,(R u65 Z118 65)⟩,⟨Z1063,(R (R Z5092 u36 36) u100 100),Z1063,Z1063⟩,⟨(R u102 Z2072 102),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2908 u88 88),(R (R Z6803 u24 24) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R (R Z4214 u36 36) u100 100),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1305,(R Z5231 u90 90),Z1305,Z1305⟩,⟨Z2304,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2304,Z2304⟩,⟨(R u122 Z3210 122),(R Z7108 u92 92),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4516 u36 36) u100 100),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1518,Z5372,Z1518,Z1518⟩,⟨Z2505,Z6336,Z2505,Z2505⟩,⟨Z3372,(R Z7267 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z788 79),Z4767,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,(R (R Z5559 u90 90) u106 106),Z1871,Z1871⟩,⟨(R Z2696 u100 100),Z6516,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3617,(R (R Z7523 u24 24) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3880,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1094,Z5135,Z1094,Z1094⟩,⟨(R Z2133 u106 106),(R Z5820 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 (R u122 Z3002 122) 124),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u124 (R u122 Z3002 122) 124),(R u124 (R u122 Z3002 122) 124)⟩⟩,⟨⟨(R u65 Z452 65),Z4290,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1388 u92 92),(R (R Z5273 u36 36) u100 100),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2348,(R Z6104 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3237 63),Z7159,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z692,(R (R Z4570 u36 36) u100 100),Z692,Z692⟩,⟨Z1550,Z5408,Z1550,Z1550⟩,⟨(R u113 Z2535 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,(R (R Z7315 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨Z887,(R Z4815 u90 90),Z887,Z887⟩,⟨(R u102 Z1952 102),(R (R Z5613 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2745 113),Z6563,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R (R Z7548 u24 24) u88 88),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7576 u92 92),(R u65 Z27 65)⟩,⟨Z973,Z4879,Z973,Z973⟩,⟨Z2004,(R Z5692 u106 106),Z2004,Z2004⟩,⟨Z2806,Z6643,Z2806,Z2806⟩⟩,⟨⟨Z300,(R Z4022 u106 106),Z300,Z300⟩,⟨(R Z1177 u88 88),(R Z5173 u106 106),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2198,Z5857,Z2198,Z2198⟩,⟨(R u124 (R u122 Z3111 122) 124),(R Z7018 u70 70),(R u124 (R u122 Z3111 122) 124),(R u124 (R u122 Z3111 122) 124)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4408 u90 90),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,Z5323,Z1479,Z1479⟩,⟨(R u102 Z2389 102),(R (R Z6186 u82 82) u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4654 u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5483,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2597 49),Z6410,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3524,Z7437,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R Z7674 u92 92),(R u1 Z44 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R Z5063 u36 36) u100 100),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2039,Z5742,Z2039,Z2039⟩,⟨(R Z2882 u24 24),(R Z6753 u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z357,(R Z4161 u106 106),Z357,Z357⟩,⟨(R Z1285 u90 90),Z5202,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2242,Z5978,Z2242,Z2242⟩,⟨(R u127 Z3166 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R (R Z4476 u36 36) u100 100),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1506,(R (R Z5353 u36 36) u100 100),Z1506,Z1506⟩,⟨Z2472,(R Z6228 u82 82),Z2472,Z2472⟩,⟨Z3317,(R (R Z7234 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z754 79),Z4706,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1783,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1783,Z1783⟩,⟨Z2654,(R Z6472 u92 92),Z2654,Z2654⟩,⟨Z3582,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,Z7759,(R u65 Z129 65)⟩,⟨Z1071,(R (R Z5108 u90 90) u106 106),Z1071,Z1071⟩,⟨Z2084,(R (R Z5775 u36 36) u100 100),Z2084,Z2084⟩,⟨(R u49 Z2926 49),Z6836,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z415 1),Z4242,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z5243,Z1341,Z1341⟩,⟨Z2326,(R (R Z6054 u70 70) u92 92),Z2326,Z2326⟩,⟨(R u122 Z3215 122),(R Z7113 u92 92),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4527 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1529,(R (R Z5377 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2518 49),(R (R (R Z6354 u24 24) u88 88) u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R Z7280 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z792 79),Z4776,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),(R (R Z5568 u90 90) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2707 49),Z6527,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3632,(R (R Z7527 u24 24) u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1111,Z5142,Z1111,Z1111⟩,⟨Z2140,Z5827,Z2140,Z2140⟩,⟨(R u63 Z3031 63),(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z478,Z4310,Z478,Z478⟩,⟨Z1393,Z5289,Z1393,Z1393⟩,⟨Z2354,Z6128,Z2354,Z2354⟩,⟨(R u63 Z3247 63),(R Z7173 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z696,(R (R Z4578 u36 36) u100 100),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5414,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2539 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3462,(R Z7332 u92 92),Z3462,Z3462⟩⟩,⟨⟨Z922,Z4826,Z922,Z922⟩,⟨(R u102 Z1958 102),(R Z5634 u106 106),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2768,Z6580,Z2768,Z2768⟩,⟨Z3668,(R (R Z7553 u24 24) u88 88),Z3668,Z3668⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29468 ok29468)
