import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s30583 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 8117414143935113560072) (lf 57349)) (node (lf 55528357437477) (lf 1080943082922672144) (lf 8707836081472738623544) (lf 55528357437477)) (node (lf 1663171) (lf 1008908577555300396) (lf 1663171) (lf 1663171)) (node (lf 7449927719) (lf 860280998322323492) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760605869319544422404) (lf 3162451) (lf 9002893894868871446548) (lf 79791760605869319544422404)) (node (lf 11745452175) (lf 360472) (lf 11745452175) (lf 11745452175)) (node (lf 1053962173196812426) (lf 8265105214304626065460) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1974385) (lf 1004423674591936554) (lf 1974385) (lf 1974385))) (node (node (lf 10403094675) (lf 3506559) (lf 891802891542118436) (lf 10403094675)) (node (lf 134702859460773) (lf 837755296893321244) (lf 134702859460773) (lf 134702859460773)) (node (lf 1089988771729391762) (lf 8855446071655795523656) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 945863686705791044) (lf 16980599027) (lf 16980599027))) (node (node (lf 10478164998020239958042) (lf 1080966176089964602) (lf 8707691958588081111082) (lf 10478164998020239958042)) (node (lf 103916399648923) (lf 102259682132008) (lf 103916399648923) (lf 103916399648923)) (node (lf 51133398229021) (lf 134153237332063) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023663) (lf 1062972122370768988) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1204363) (lf 3309875) (lf 1098953083654373384) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 109960827043856) (lf 1098981670956695612) (lf 88859811084653856798556166)) (node (lf 98531217821735768159698950) (lf 117653516156972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1884360) (lf 105014366961700) (lf 1884360) (lf 1884360))) (node (node (lf 1269899) (lf 3539291) (lf 7453232293481722200100) (lf 1269899)) (node (lf 63225878470707) (lf 109955995140120) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523139599) (lf 12482773050) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986896947) (lf 1004418177570586674) (lf 7986896947) (lf 7986896947))) (node (node (lf 99516339626117) (lf 123156241842200) (lf 8707854084876131860516) (lf 99516339626117)) (node (lf 101717107957911) (lf 8265042150715703230492) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 117661569302606) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 1004418178912763974) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270351) (lf 123156241842252) (lf 972870983906623530) (lf 270351)) (node (lf 33539064504365) (lf 622632) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944732) (lf 882780300131205128) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050849) (lf 6789140484234552836104) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 6936723450620822208532) (lf 13221568645)) (node (lf 1400875) (lf 123154966773776) (lf 8707836088069808390212) (lf 1400875)) (node (lf 40136939708425) (lf 117655797940268) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941613) (lf 860288695038050342) (lf 1941613) (lf 1941613))) (node (node (lf 5301739535) (lf 3244397) (lf 6936777502612443775012) (lf 5301739535)) (node (lf 31339638579237) (lf 13825064984) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434573) (lf 8053686336) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434676557187077582389300) (lf 105015709139000) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 963870385950048390) (lf 138549404860456) (lf 6936804525309719674918) (lf 963870385950048390)) (node (lf 31339772813337) (lf 102258474057768) (lf 31339772813337) (lf 31339772813337)) (node (lf 66526426767385) (lf 14362280022) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304224653533) (lf 1062972121162809418) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564827) (lf 1008923975214694486) (lf 7748515314347014651954) (lf 1564827)) (node (lf 95507501207548606221221916) (lf 117655797940264) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 106390194929471084095471648) (lf 860278798225293332) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326217) (lf 747672310303211528) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 7453313349478921994260) (lf 13355786375)) (node (lf 1053937981793255562) (lf 4295295000) (lf 972892974139195472) (lf 1053937981793255562)) (node (lf 13490495625) (lf 11677564974) (lf 13490495625) (lf 13490495625)) (node (lf 16108069098) (lf 1062954526560845862) (lf 16108069098) (lf 16108069098))) (node (node (lf 10035389081661512728584) (lf 3424633) (lf 7305757420083579682852) (lf 10035389081661512728584)) (node (lf 64325524299813) (lf 900805692213231644) (lf 64325524299813) (lf 64325524299813)) (node (lf 62127843385361) (lf 1008916274136842312) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880247) (lf 105015977574460) (lf 16577880247) (lf 16577880247))) (node (node (lf 6107389979) (lf 13087653934) (lf 882796791798988838) (lf 6107389979)) (node (lf 66524816023577) (lf 98960341893160) (lf 66524816023577) (lf 66524816023577)) (node (lf 138003542139083) (lf 1008926171352268890) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056863) (lf 1004423677276291154) (lf 1056863) (lf 1056863))) (node (node (lf 6509830161) (lf 6862891436130552741904) (lf 7453367412465659838520) (lf 6509830161)) (node (lf 516151) (lf 98960341893164) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 81370236452884) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 8707664918298619166728) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 90119) (lf 3309867) (lf 882780299124572168) (lf 90119)) (node (lf 88255274414891845003001860) (lf 819734301314039824) (lf 7453367414664683094076) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 524332) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2023655) (lf 860288694903832612) (lf 2023655) (lf 2023655))) (node (node (lf 900799099506311300) (lf 3342675) (lf 9002920916466635718676) (lf 900799099506311300)) (node (lf 8781505959233624260750) (lf 138546786959384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 59928820162635) (lf 12214337590) (lf 59928820162635) (lf 59928820162635)) (node (lf 1657395039200723024) (lf 860288695843356722) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 14161207443) (lf 13087408144) (lf 7969903257133114802212) (lf 14161207443)) (node (lf 9002857885867424759972) (lf 8264979100320919928860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106587207) (lf 1080977167783411788) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 1004421477313478724) (lf 16846315739) (lf 16846315739))) (node (node (lf 12684861595) (lf 1597504) (lf 846770193803214890) (lf 12684861595)) (node (lf 138001260109995) (lf 113254932676648) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 738665109907603464) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445859000902036996286) (lf 1099008059235991647) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597587) (lf 3424567) (lf 9003074032256896827400) (lf 1597587)) (node (lf 127005875364007) (lf 9298059812248247402512) (lf 7969885260326791331908) (lf 127005875364007)) (node (lf 127008023060679) (lf 138546787221548) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315742763) (lf 972882533879054372) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3408225) (lf 8707610890496253411364) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 117653516058648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465358) (lf 1135009369000869946) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 990896933328093234) (lf 16846332147) (lf 16846332147))) (node (node (lf 98966046916740) (lf 13087506460) (lf 6936741474914936373286) (lf 98966046916740)) (node (lf 135802102669463) (lf 113260167282716) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 13825409102) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 1004423676470984774) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778267) (lf 1008919577168183374) (lf 8707836073776157229098) (lf 778267)) (node (lf 68723570860077) (lf 13825065000) (lf 68723570860077) (lf 68723570860077)) (node (lf 778331) (lf 122604673957896) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 7453223270889304653832) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 6789167512429386874900) (lf 11074183301)) (node (lf 32438613270539) (lf 8265105194513416765456) (lf 909835981749305414) (lf 32438613270539)) (node (lf 48933703852101) (lf 1135030259721961516) (lf 48933703852101) (lf 48933703852101)) (node (lf 68727060930605) (lf 882810541465698342) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956871) (lf 3441009) (lf 8707664933691781955620) (lf 9731956871)) (node (lf 33538661834773) (lf 113257751363608) (lf 33538661834773) (lf 33538661834773)) (node (lf 44535523123217) (lf 14362001472) (lf 44535523123217) (lf 44535523123217)) (node (lf 16913441010) (lf 972882535221231672) (lf 16913441010) (lf 16913441010))) (node (node (lf 48929945329673) (lf 10939269164) (lf 828753596270444582) (lf 48929945329673)) (node (lf 66524816023607) (lf 113254932512808) (lf 66524816023607) (lf 66524816023607)) (node (lf 123159866687688) (lf 14630715482) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664527037) (lf 115455096930384) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826967) (lf 123156242038880) (lf 9002920932959310135346) (lf 1826967)) (node (lf 139100906021045) (lf 123153356161064) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564942040) (lf 1004396185324437524) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522833) (lf 6567806576947399835656) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 8707691946493453205524) (lf 13355901063)) (node (lf 59926403964965) (lf 117653515862040) (lf 1098997064119550032) (lf 59926403964965)) (node (lf 50033081294923) (lf 138550143057966) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 860285396771553322) (lf 7584211023) (lf 7584211023))) (node (node (lf 1225023081257508872) (lf 3539321) (lf 7969840206738331500580) (lf 1225023081257508872)) (node (lf 103916265447603) (lf 1080949679992406044) (lf 103916265447603) (lf 103916265447603)) (node (lf 101553901283135817486237712) (lf 8043708267617806041160) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1112522164304265398) (lf 1004421476776607804) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12550643867) (lf 1008905283517022260) (lf 8707755006783841157158) (lf 12550643867)) (node (lf 12416630964) (lf 963869282075574312) (lf 12416630964) (lf 12416630964)) (node (lf 120410684874907) (lf 105014367084580) (lf 120410684874907) (lf 120410684874907)) (node (lf 974943) (lf 1098993765584724050) (lf 974943) (lf 974943))) (node (node (lf 15100813457) (lf 79167790317584) (lf 8707746009480191049784) (lf 15100813457)) (node (lf 1564847) (lf 1008905279020367916) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 972858889748545556) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 7305739390291907379208) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3359023) (lf 7969885227341442498568) (lf 1106053)) (node (lf 98967120789636) (lf 102264245534736) (lf 891816085681651772) (lf 98967120789636)) (node (lf 13423386818) (lf 138546787123244) (lf 13423386818) (lf 13423386818)) (node (lf 16040911015) (lf 1004406082002976804) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576452) (lf 3539287) (lf 9002983966861419020308) (lf 109960827576452)) (node (lf 16107552912) (lf 12080021528) (lf 16107552912) (lf 16107552912)) (node (lf 51132727140421) (lf 12214435894) (lf 51132727140421) (lf 51132727140421)) (node (lf 1974511) (lf 882810542271004722) (lf 1974511) (lf 1974511))) (node (node (lf 7748434236364146507923) (lf 10939105304) (lf 972867685371740196) (lf 7748434236364146507923)) (node (lf 1499191) (lf 927827290380304412) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 15033172044) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846119099) (lf 1062957277017636932) (lf 16846119099) (lf 16846119099))) (node (node (lf 14832378013) (lf 131952334995520) (lf 7453367404769078444074) (lf 14832378013)) (node (lf 9224227824150620029082) (lf 8053588008) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 860285394489851912) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 6936642379230459625480) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 6936714443421567451156) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1080943082922934288) (lf 8117477227315245695044) (lf 1035927981061849222)) (node (lf 8486466157489772093634) (lf 113257751363628) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726091) (lf 1062954526426628132) (lf 15906726091) (lf 15906726091))) (node (node (lf 85771571773572) (lf 3514795) (lf 7231889378995314442276) (lf 85771571773572)) (node (lf 133602945179827) (lf 13422362648) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405532717199) (lf 138550948364346) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 1098983324385181746) (lf 16577880243) (lf 16577880243))) (node (node (lf 3691192343) (lf 10939269160) (lf 765703201487142950) (lf 3691192343)) (node (lf 135801968320663) (lf 123155772080156) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526963769431) (lf 963883578008715342) (lf 66526963769431) (lf 66526963769431)) (node (lf 139105067245789) (lf 111063492853834) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 86441664369572614215221262) (lf 14362001475) (lf 7969822200036403380274) (lf 86441664369572614215221262)) (node (lf 68723839311925) (lf 14362001448) (lf 68723839311925) (lf 68723839311925)) (node (lf 1827035) (lf 1004421473286946824) (lf 1827035) (lf 1827035)) (node (lf 3318163) (lf 8117306057544056471560) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3260741) (lf 9002776801278559600660) (lf 1006706695)) (node (lf 90068884532267570048622626) (lf 85764859985944) (lf 8707836089169320017990) (lf 90068884532267570048622626)) (node (lf 12101460469257547055112) (lf 6862999539014284247086) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110016824881924623630630956) (lf 105014501179430) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 13892706443) (lf 3539313) (lf 7305739405685070168100) (lf 13892706443)) (node (lf 64324987412501) (lf 16107044888) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 983104) (lf 53331750395977) (lf 53331750395977)) (node (lf 16913440948) (lf 1062954527768805432) (lf 16913440948) (lf 16913440948))) (node (node (lf 84628054252200188107210772) (lf 1597484) (lf 7231970444888118886438) (lf 84628054252200188107210772)) (node (lf 35737953542185) (lf 131948911886376) (lf 35737953542185) (lf 35737953542185)) (node (lf 15034163400) (lf 138553498501216) (lf 15034163400) (lf 15034163400)) (node (lf 9445872513900345131196) (lf 120952655151184) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 2214830105) (lf 138549404860536) (lf 9003001997752602951730) (lf 2214830105)) (node (lf 138551150198964) (lf 819750793317302316) (lf 138551150198964) (lf 138551150198964)) (node (lf 1153045214564909216) (lf 1004403881905946644) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326229) (lf 7305676339897124077576) (lf 3326229) (lf 3326229)))) (node (node (node (lf 22541666164741) (lf 3490125) (lf 7453331363877431509012) (lf 22541666164741)) (node (lf 1351139265865949226) (lf 95660598984728) (lf 8707854113463434182744) (lf 1351139265865949226)) (node (lf 99740291179273090748661770) (lf 12080119860) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194343) (lf 882810541734133802) (lf 16175194343) (lf 16175194343))) (node (node (lf 1319057) (lf 3391869) (lf 7305793448880598712356) (lf 1319057)) (node (lf 103915996995733) (lf 900805692213264412) (lf 103915996995733) (lf 103915996995733)) (node (lf 12470512453668972421186) (lf 119860189937736) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872496543863466033208) (lf 1098981670956818492) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14698111115) (lf 1135007172595253302) (lf 1098969576328790054) (lf 14698111115)) (node (lf 1515700) (lf 837769590141796392) (lf 1515700) (lf 1515700)) (node (lf 9224371956933029675162) (lf 105015709261880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105591) (lf 1062968272133914712) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 9664004112) (lf 7969903268128231079992) (lf 352291)) (node (lf 11806492703664705601568) (lf 100060658843692) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1089999768120737954) (lf 1062954525352886292) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3260709) (lf 8117396129536604045320) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1597573) (lf 3522863) (lf 945830694042075144) (lf 1597573)) (node (lf 56628540153895) (lf 79172890787856) (lf 8707773033276978577468) (lf 56628540153895)) (node (lf 98531217821735768226848834) (lf 1008916274136809516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16175128777) (lf 891802892548751396) (lf 16175128777) (lf 16175128777))) (node (node (lf 2885902347) (lf 3359067) (lf 6789149506826970382372) (lf 2885902347)) (node (lf 1466419) (lf 927841584031383576) (lf 1466419) (lf 1466419)) (node (lf 12249124504285601153092) (lf 12214796342) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2105585) (lf 1004413779524010034) (lf 2105585) (lf 2105585))) (node (node (lf 83417800140907063963435012) (lf 10939367448) (lf 7969939285930133831716) (lf 83417800140907063963435012)) (node (lf 65424633258023) (lf 1134992876326354972) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 1008923970718318668) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727732019261) (lf 909835982755938374) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14832607389) (lf 1080973872671359048) (lf 9002893906963499352106) (lf 14832607389)) (node (lf 35738222026805) (lf 1008916274136809512) (lf 35738222026805) (lf 35738222026805)) (node (lf 138553499295962) (lf 1004403881100640264) (lf 138553499295962) (lf 138553499295962)) (node (lf 8657969249) (lf 9002677715489687502856) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630814725) (lf 3277117) (lf 8707601874500905631764) (lf 4630814725)) (node (lf 31338833174537) (lf 8855364976076177129488) (lf 990899676335702084) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 16107044908) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 1099000915631702052) (lf 16846250187) (lf 16846250187))) (node (node (lf 10470113412) (lf 3309923) (lf 7969759141945038684196) (lf 10470113412)) (node (lf 8929061900174174208146) (lf 622616) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1071978770998018190) (lf 109959216431168) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 882810542673657912) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642899) (lf 1597480) (lf 9002776811174164250662) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 9298167905236374257692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882073) (lf 1008919574282502222) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067049149) (lf 972888583004946506) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564833) (lf 15033983072) (lf 9002857882564526833714) (lf 1564833)) (node (lf 33538661785629) (lf 983080) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555800657) (lf 1098983321566609416) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211529) (lf 6789149491433807593480) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 9002812830075578630164) (lf 4765048839)) (node (lf 102816082649227) (lf 1008892084880637976) (lf 990902974870585418) (lf 102816082649227)) (node (lf 119310502125705) (lf 8264961095818015064110) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623227781164) (lf 972882534013272102) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 7600842263877932630150) (lf 3342709) (lf 8117396144929766834212) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 117655797940248) (lf 31339638464533) (lf 31339638464533)) (node (lf 53331750395921) (lf 123153356161088) (lf 53331750395921) (lf 53331750395921)) (node (lf 8121147479) (lf 882810542942093372) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 123158389325868) (lf 7969840207837843128358) (lf 1269787)) (node (lf 66524279119913) (lf 900815587817930792) (lf 66524279119913) (lf 66524279119913)) (node (lf 104576584825608357357961242) (lf 8265123247394833252438) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 134148203995216) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 2214797329) (lf 79169132363792) (lf 846777890384609336) (lf 2214797329)) (node (lf 138551150149788) (lf 1008901980485435436) (lf 138551150149788) (lf 138551150149788)) (node (lf 876647) (lf 1004411578487455764) (lf 876647) (lf 876647)) (node (lf 3375389) (lf 8117333079141820743688) (lf 3375389) (lf 3375389)))) (node (node (node (lf 40134926082057) (lf 3211601) (lf 8707709960891962720276) (lf 40134926082057)) (node (lf 61026049810471) (lf 4295327768) (lf 61026049810471) (lf 61026049810471)) (node (lf 120410416439435) (lf 123157382692916) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943791) (lf 1004418177033715754) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422740499) (lf 3383707) (lf 7969876235535350530084) (lf 3422740499)) (node (lf 103916265447573) (lf 85769960390684) (lf 103916265447573) (lf 103916265447573)) (node (lf 102158438020456222074355730) (lf 8265105225299742343240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8389615731) (lf 1004413780731969604) (lf 8389615731) (lf 8389615731))) (node (node (lf 33537051025429) (lf 12483584058) (lf 9002812842170206535722) (lf 33537051025429)) (node (lf 32439015923739) (lf 1008906378532012072) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555817037) (lf 115461539487826) (lf 53332555817037) (lf 53332555817037)) (node (lf 2056439) (lf 1098997064119607384) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 900799095143497744) (lf 990893079265935416) (lf 1400995)) (node (lf 614467) (lf 1135007169977434156) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1099000914557960212) (lf 7852564549) (lf 7852564549)) (node (lf 3211559) (lf 7305757404690416893960) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3162411) (lf 8707709954294892953608) (lf 90117)) (node (lf 88253503491431971867082756) (lf 1134986279256424464) (lf 9002983986652628320312) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 109955995140140) (lf 1728707) (lf 1728707)) (node (lf 7986798631) (lf 1004396186398179364) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760605869320014209030) (lf 3195219) (lf 8707754996888236507156) (lf 79791760605869320014209030)) (node (lf 16040452267) (lf 123151745122328) (lf 16040452267) (lf 16040452267)) (node (lf 8634058124478159274122) (lf 102266795671606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 1062954526829281322) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 12013707411) (lf 3539327) (lf 7969885242734605287460) (lf 12013707411)) (node (lf 134702859460757) (lf 7379535384781250838556) (lf 134702859460757) (lf 134702859460757)) (node (lf 1089990970752647314) (lf 1008916275747618888) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 945863680263340100) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164998020038606868) (lf 1135009371618508858) (lf 7231970447087142141994) (lf 10478164998020038606868)) (node (lf 103916399583387) (lf 12482723880) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718605853) (lf 860268901815189512) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023647) (lf 1098999263142862940) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335435) (lf 3326259) (lf 8707836055084459556872) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 8043681215233716191248) (lf 8707836083671761879100) (lf 88859811120682653817520134)) (node (lf 118211393167559) (lf 123151745384492) (lf 118211393167559) (lf 118211393167559)) (node (lf 1966280) (lf 90166329475108) (lf 1966280) (lf 1966280))) (node (node (lf 1400971) (lf 3277149) (lf 747687703466000420) (lf 1400971)) (node (lf 92484965266054652776169490) (lf 5100797976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028331806791) (lf 1008908577555349562) (lf 61028331806791) (lf 61028331806791)) (node (lf 8255332403) (lf 972882534818578482) (lf 8255332403) (lf 8255332403))) (node (node (lf 810733704834072708) (lf 10939727896) (lf 9003074047650059616292) (lf 810733704834072708)) (node (lf 135802102669491) (lf 8855337961075482624028) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 119860592590926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727329235005) (lf 972886377539240006) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778273) (lf 131952334995532) (lf 990885382684540970) (lf 778273)) (node (lf 33539064504349) (lf 123151745384488) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553499295900) (lf 891787499385962504) (lf 138553499295900) (lf 138553499295900)) (node (lf 17248952545) (lf 6936714436824497684488) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1220741) (lf 3473729) (lf 747678907372978196) (lf 1220741)) (node (lf 32438747504683) (lf 131951059927056) (lf 8707854102468317904964) (lf 32438747504683)) (node (lf 48933703852103) (lf 1135026961187029036) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129722712109) (lf 1004403883113906214) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 3154239499) (lf 3309933) (lf 7231925407792333471780) (lf 3154239499)) (node (lf 31339638579221) (lf 963883575726948376) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523155985) (lf 138546787221568) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724918087124272316468) (lf 101161445752888) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 31337759301641) (lf 100066497314860) (lf 7231952430489609371686) (lf 31337759301641)) (node (lf 66524279136309) (lf 4295327784) (lf 66524279136309) (lf 66524279136309)) (node (lf 12691792317210438467608) (lf 138552827412566) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 141304224653501) (lf 1098989367538212938) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826971) (lf 117658683899990) (lf 9002893911361545863218) (lf 1826971)) (node (lf 95509714830349899919687724) (lf 1008926169741606952) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 106390194929471083827036192) (lf 747678908379611156) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3457291) (lf 7969741112153366380552) (lf 3457291) (lf 3457291)))) (node (node (node (lf 11208351879) (lf 3424585) (lf 828743700665794580) (lf 11208351879)) (node (lf 1053944578863022218) (lf 109955994943512) (lf 1062964968028782672) (lf 1053944578863022218)) (node (lf 14564270217) (lf 113261375242286) (lf 14564270217) (lf 14564270217)) (node (lf 16913375466) (lf 1098983323579875366) (lf 16913375466) (lf 16913375466))) (node (node (lf 1225023080250851336) (lf 3449251) (lf 7453331372673524531236) (lf 1225023080250851336)) (node (lf 64325524299797) (lf 927827290380107804) (lf 64325524299797) (lf 64325524299797)) (node (lf 62128917192721) (lf 1080973869248512072) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781975) (lf 103360469008444) (lf 16577781975) (lf 16577781975))) (node (node (lf 85232590957988797898440714) (lf 98966985769012) (lf 7969876236634862157862) (lf 85232590957988797898440714)) (node (lf 66524279021593) (lf 900818886352863272) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 1080987063925211232) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007735) (lf 1062964968028889170) (lf 1007735) (lf 1007735))) (node (node (lf 6510092321) (lf 702640711002193936) (lf 882806687403638840) (lf 6510092321)) (node (lf 516143) (lf 900818886352863276) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 945860935041040404) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 9002812823478508863496) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155655) (lf 3391789) (lf 7969876220142187741192) (lf 155655)) (node (lf 88255274414894044026257412) (lf 100065222246416) (lf 882808886426894396) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 117653516058668) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892551) (lf 1004403882979688484) (lf 1892551) (lf 1892551))) (node (node (lf 900799099506311300) (lf 3359063) (lf 972858889278717972) (lf 900799099506311300)) (node (lf 16174669969) (lf 98960341893144) (lf 16174669969) (lf 16174669969)) (node (lf 51132458688581) (lf 1008906378532094006) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200706640) (lf 1004403883919212594) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 12013756563) (lf 1008895936393117712) (lf 8117477209723059650596) (lf 12013756563)) (node (lf 9002839869819446395028) (lf 9297996768450533867548) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 113257751363660) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846315707) (lf 990899682979577924) (lf 16846315707) (lf 16846315707))) (node (node (lf 14832345243) (lf 117658683621440) (lf 7969840210036866383914) (lf 14832345243)) (node (lf 138001260044443) (lf 524328) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725718491165) (lf 1004392885984198664) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067577) (lf 1099008066416705644) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3277113) (lf 6272631656766815633428) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 927820693310636048) (lf 8707755023276515573828) (lf 819750800901554310)) (node (lf 118210990497927) (lf 13825065004) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 1004421475165995044) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3440993) (lf 9002758795676143108132) (lf 13624500363)) (node (lf 92487031319406406267060242) (lf 123151745286168) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100949364644899552838074382) (lf 123157785346106) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662547) (lf 1004423675128807474) (lf 16443662547) (lf 16443662547))) (node (node (lf 810733704834072708) (lf 1134996726765027356) (lf 7231889380094826070054) (lf 810733704834072708)) (node (lf 100617327796375) (lf 927827293198991388) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 138552290541646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 1062958376529264710) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 188431) (lf 1135020366734786638) (lf 8707854088174666743850) (lf 188431)) (node (lf 68723570860061) (lf 981897974504865832) (lf 68723570860061) (lf 68723570860061)) (node (lf 778327) (lf 945860934235734024) (lf 778327) (lf 778327)) (node (lf 3219847) (lf 738665111048454152) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 6936741465019331723284) (lf 13221666949)) (node (lf 58827831877675) (lf 8265123208911926280208) (lf 8707773038774536716358) (lf 58827831877675)) (node (lf 44535120437257) (lf 131949449314348) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129722466349) (lf 891817740720455718) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745239183) (lf 3457393) (lf 9002812838871671652388) (lf 11745239183)) (node (lf 64325524299827) (lf 14362001432) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192783) (lf 14630469696) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554908754100) (lf 1004421476508172344) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 48932092846101) (lf 10939367468) (lf 7969822193439333613606) (lf 48932092846101)) (node (lf 31339772715033) (lf 360488) (lf 31339772715033) (lf 31339772715033)) (node (lf 15034163414) (lf 138553095848026) (lf 15034163414) (lf 15034163414)) (node (lf 139104664395965) (lf 118760074313808) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1564815) (lf 123158389522528) (lf 972875381953134642) (lf 1564815)) (node (lf 139100906021021) (lf 1135030259721961512) (lf 139100906021021) (lf 139100906021021)) (node (lf 1013431976714764448) (lf 860285395295158292) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 6789167505832317108232) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 9002839851673342902292) (lf 13356032135)) (node (lf 59927477723179) (lf 123151745089560) (lf 1062970465587003472) (lf 59927477723179)) (node (lf 58829040082955) (lf 6863008549512073887796) (lf 58829040082955) (lf 58829040082955)) (node (lf 7584210991) (lf 1004400584847409194) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187983) (lf 3187075) (lf 8117414159328276348964) (lf 1187983)) (node (lf 101716973740197) (lf 1134992876326158364) (lf 101716973740197) (lf 101716973740197)) (node (lf 101553901350691461164236816) (lf 8265069196502723313736) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 66528305946681) (lf 1004423675799896124) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14698127515) (lf 837769597188259894) (lf 909818389563260966) (lf 14698127515)) (node (lf 12416630964) (lf 1008905279020367912) (lf 12416630964) (lf 12416630964)) (node (lf 138003407790235) (lf 105014501302310) (lf 138003407790235) (lf 138003407790235)) (node (lf 909407) (lf 1099000918718709842) (lf 909407) (lf 909407))) (node (node (lf 123156108116112) (lf 810727101253877776) (lf 7969885253729721565240) (lf 123156108116112)) (node (lf 11806208975238779568160) (lf 1135006070465789996) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925283) (lf 1004421474092253204) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 7453313342881852227592) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 8707754990291166740488) (lf 1138821)) (node (lf 1368103) (lf 9297996761853464100880) (lf 8707755018878469062716) (lf 1368103)) (node (lf 109964384813188) (lf 109956263641132) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781959) (lf 882795691482013732) (lf 16577781959) (lf 16577781959))) (node (node (lf 1138699) (lf 3178841) (lf 9003001981259928535060) (lf 1138699)) (node (lf 16107552912) (lf 963869282075574296) (lf 16107552912) (lf 16107552912)) (node (lf 59928820162629) (lf 927841586850152502) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248952557) (lf 891810589130145842) (lf 17248952557) (lf 17248952557))) (node (node (lf 1220629) (lf 13086588952) (lf 990882084149657636) (lf 1220629)) (node (lf 31339772796967) (lf 10469507100) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804250415315) (lf 16107044940) (lf 135804250415315) (lf 135804250415315)) (node (lf 9298289549712696230074) (lf 1062957271447494724) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12684861589) (lf 138549404860480) (lf 882798990822244394) (lf 12684861589)) (node (lf 9224227824150619963546) (lf 138546787123240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977949) (lf 801715506838388744) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 7231790284410349322248) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 4630585349) (lf 3506491) (lf 7231862348601457147924) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 79172890886160) (lf 8707773037675025088580) (lf 8486322024707295297670)) (node (lf 7896134315035445444742) (lf 1135020364117164076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726059) (lf 1062972118612672548) (lf 15906726059) (lf 15906726059))) (node (node (lf 85771571773572) (lf 3539297) (lf 7305676355290286866468) (lf 85771571773572)) (node (lf 6863008549520194945170) (lf 963880277192015896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1071978770998051014) (lf 9298167921729048674362) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 1099000916571226162) (lf 16846315731) (lf 16846315731))) (node (node (lf 5838675991) (lf 10939367464) (lf 7969759143044550311974) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 131951865233436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348761) (lf 8265123242996786741326) (lf 53332287348761) (lf 53332287348761)) (node (lf 139105067245757) (lf 111057050402890) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319067) (lf 14362894422) (lf 8707691962986127622194) (lf 1319067)) (node (lf 35738221912093) (lf 14630469672) (lf 35738221912093) (lf 35738221912093)) (node (lf 1827031) (lf 1004423672310235144) (lf 1827031) (lf 1827031)) (node (lf 3326211) (lf 8707601867903835865096) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 6789203541226405904404) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 85766202163224) (lf 8707854103567829532742) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 98967723868206) (lf 119310502125765) (lf 119310502125765)) (node (lf 110016382146554406048989228) (lf 91265841102886) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 11745222791) (lf 3178869) (lf 7453313358275015016484) (lf 11745222791)) (node (lf 33538930286629) (lf 983064) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843418185) (lf 16912449600) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023543) (lf 1062950674377728056) (lf 2023543) (lf 2023543))) (node (node (lf 84628054252196339615170568) (lf 117658683621420) (lf 7305757421183091310630) (lf 84628054252196339615170568)) (node (lf 35737953542169) (lf 8053424168) (lf 35737953542169) (lf 35737953542169)) (node (lf 1794139) (lf 16107110512) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345000124) (lf 122610311200848) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214830097) (lf 79167790186512) (lf 9003074055346641010738) (lf 2214830097)) (node (lf 1135011022429913244) (lf 837765192095219756) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 843877) (lf 860290892853379092) (lf 843877) (lf 843877)) (node (lf 3424537) (lf 7453250292487068925960) (lf 3424537) (lf 3424537)))) (node (node (node (lf 22541666230281) (lf 3408207) (lf 846758099175309332) (lf 22541666230281)) (node (lf 1351139265865949220) (lf 98959536521240) (lf 9003074078436385194076) (lf 1351139265865949220)) (node (lf 99740291233316286277107722) (lf 8265042163909842763828) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194319) (lf 891806191083634730) (lf 16175194319) (lf 16175194319))) (node (node (lf 1204243) (lf 3416479) (lf 7453367401470543560740) (lf 1204243)) (node (lf 134702859460787) (lf 85767007600668) (lf 134702859460787) (lf 134702859460787)) (node (lf 12470404365078690807826) (lf 123158724870216) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 13872528070710259286072) (lf 1099000917242314812) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14698373275) (lf 102265520652346) (lf 8707836071577133973542) (lf 14698373275)) (node (lf 1531963) (lf 100059853537320) (lf 1531963) (lf 1531963)) (node (lf 9224371956933029609626) (lf 105015977697340) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105583) (lf 1062968266563772504) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 1008885487810969616) (lf 8707773031077955321912) (lf 417827)) (node (lf 11806492703664705568800) (lf 12214255660) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852630117) (lf 1062930883168428052) (lf 7852630117) (lf 7852630117)) (node (lf 3309861) (lf 8707691939896383438856) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3162419) (lf 972852292208951304) (lf 1138823)) (node (lf 30239724199943) (lf 1134986279256588304) (lf 972880879511273532) (lf 30239724199943)) (node (lf 98530627489893313900199942) (lf 1135017065582231596) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108011720) (lf 1004411579561197604) (lf 16108011720) (lf 16108011720))) (node (node (lf 5033517067) (lf 3391835) (lf 6936723459416915230756) (lf 5033517067)) (node (lf 32439284441139) (lf 12214255640) (lf 32439284441139) (lf 32439284441139)) (node (lf 1695823) (lf 1008906380142968886) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 105015306485810) (lf 1990771) (lf 1990771))) (node (node (lf 10182836929063844724740) (lf 1597464) (lf 8707809048879858073636) (lf 10182836929063844724740)) (node (lf 93696104730989123407855638) (lf 900805692481929244) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164807) (lf 117655797940300) (lf 135804116164807) (lf 135804116164807)) (node (lf 70926889558125) (lf 1004413780866187334) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 8117414157133615939732) (lf 1335372) (lf 891806190077001770) (lf 8117414157133615939732)) (node (lf 35738222026797) (lf 109959216431144) (lf 35738222026797) (lf 35738222026797)) (node (lf 123160135155868) (lf 860290892048072712) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657969217) (lf 6125057697579801018376) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122437) (lf 3350935) (lf 9002749779680795328532) (lf 1122437)) (node (lf 31338833158153) (lf 927820696129224720) (lf 1062957271447371844) (lf 31338833158153)) (node (lf 1646665) (lf 983084) (lf 1646665) (lf 1646665)) (node (lf 16846250155) (lf 860280998456541222) (lf 16846250155) (lf 16846250155))) (node (node (lf 10470162564) (lf 3342691) (lf 8117333094534983532580) (lf 10470162564)) (node (lf 8929061901273685835922) (lf 117653516156952) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8781650092016033906830) (lf 1135017065582231616) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1004411580903374904) (lf 2007157) (lf 2007157))) (node (node (lf 12282159239) (lf 117658683621416) (lf 801731998506172454) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1134992876326813724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769417) (lf 119861129461846) (lf 66526963769417) (lf 66526963769417)) (node (lf 141304224719085) (lf 1004421477716131914) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1826977) (lf 16107724912) (lf 7305793456577180106802) (lf 1826977)) (node (lf 68723570810925) (lf 16912449576) (lf 68723570810925) (lf 68723570810925)) (node (lf 70925010280529) (lf 1098953083654496264) (lf 70925010280529) (lf 70925010280529)) (node (lf 3227913) (lf 7231871349203642138632) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 6936804515414115024916) (lf 9597689991)) (node (lf 129205167055019) (lf 2953117720) (lf 1062960569982255178) (lf 129205167055019)) (node (lf 13490512009) (lf 837765193303277614) (lf 13490512009) (lf 13490512009)) (node (lf 139104396091627) (lf 1004421475300212774) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 3252619) (lf 8707691955289546227748) (lf 1187857)) (node (lf 64325255864357) (lf 123153356161048) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843418129) (lf 1135030259721961536) (lf 62127843418129) (lf 62127843418129)) (node (lf 8121147447) (lf 1004410481660166204) (lf 8121147447) (lf 8121147447))) (node (node (lf 3959660571) (lf 131952334995500) (lf 8117414160427787976742) (lf 3959660571)) (node (lf 66524279119897) (lf 95662612267048) (lf 66524279119897) (lf 66524279119897)) (node (lf 104576584825608357357895706) (lf 8855446079352376918102) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056891) (lf 972892981051457618) (lf 1056891) (lf 1056891))) (node (node (lf 4362346521) (lf 9663873040) (lf 7969840217733447778360) (lf 4362346521)) (node (lf 1564735) (lf 95665565057068) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 909832138022010900) (lf 942183) (lf 942183)) (node (lf 3391773) (lf 8707628889501600137224) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79790579942186610048679940) (lf 3244369) (lf 9002857866071852417044) (lf 79790579942186610048679940)) (node (lf 11142328850567594852366) (lf 109955994976280) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1053962173398212802) (lf 131953475846196) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040911055) (lf 972882534281707562) (lf 16040911055) (lf 16040911055))) (node (node (lf 3422773267) (lf 3408255) (lf 8117450188125295378468) (lf 3422773267)) (node (lf 134702859493557) (lf 6715398554930970476572) (lf 134702859493557) (lf 134702859493557)) (node (lf 133605361377491) (lf 963880279473832008) (lf 133605361377491) (lf 133605361377491)) (node (lf 8389615707) (lf 107757508788287) (lf 8389615707) (lf 8389615707))) (node (node (lf 33537319477269) (lf 13087752250) (lf 6936804527508742930474) (lf 33537319477269)) (node (lf 94905178124558541550665754) (lf 100063611633704) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 122610311200831) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 1099000919121363032) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 79169937834000) (lf 1062950674377605176) (lf 1466531)) (node (lf 680003) (lf 102258876825644) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 860278799299035172) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 7453331357280361742344) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 155653) (lf 3244331) (lf 7305793433487435923464) (lf 155653)) (node (lf 88255274414894044227608610) (lf 810727102059282448) (lf 8707854095871248138296) (lf 88255274414894044227608610)) (node (lf 1613893) (lf 5100797996) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 860285396368900132) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 3277139) (lf 9002902902068126203924) (lf 110510650499207)) (node (lf 11745419407) (lf 131948911886360) (lf 11745419407) (lf 11745419407)) (node (lf 44535388921925) (lf 900819985864589366) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792662171728) (lf 1098983323848310826) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 14161191059) (lf 89619861667856) (lf 8707755005684329529380) (lf 14161191059)) (node (lf 134702322458773) (lf 837755297698627612) (lf 134702322458773) (lf 134702322458773)) (node (lf 8929206034056095482002) (lf 13825065036) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 972885284470063172) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164998020239958036) (lf 10939367488) (lf 7305757423382114566186) (lf 10478164998020239958036)) (node (lf 138001394393259) (lf 109955995140136) (lf 138001394393259) (lf 138001394393259)) (node (lf 68725987057741) (lf 666607518017028104) (lf 68725987057741) (lf 68725987057741)) (node (lf 1958111) (lf 1099000919389798492) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3424565) (lf 9002983960264349253640) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 8265042144118633463824) (lf 8707854098070271393852) (lf 88859811120685952352403462)) (node (lf 127007486189767) (lf 131948912148524) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925227) (lf 945860936114782244) (lf 1925227) (lf 1925227))) (node (node (lf 1663115) (lf 3318163) (lf 7969741127546529169444) (lf 1663115)) (node (lf 92487031319406406334308386) (lf 113254932676632) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535523106831) (lf 1135009369000771642) (lf 44535523106831) (lf 44535523106831)) (node (lf 7718199347) (lf 972875382422962226) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771907383428) (lf 138549404860440) (lf 6567806593440074252326) (lf 85771907383428)) (node (lf 101717107859607) (lf 9298059818845317169180) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191327264458147414166) (lf 123159127523406) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68726792364093) (lf 1004421477447696454) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 221207) (lf 10939727948) (lf 1062942977796210730) (lf 221207)) (node (lf 68723570860085) (lf 131948912148520) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 1004411577682149384) (lf 1826911) (lf 1826911)) (node (lf 141304157569248) (lf 7231862342004387381256) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 1351813) (lf 3506497) (lf 8707610881700160389140) (lf 1351813)) (node (lf 25841543503883) (lf 9664659472) (lf 9003002007648207601732) (lf 25841543503883)) (node (lf 44535120453641) (lf 1080987063388209196) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129722662957) (lf 860290894061338662) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 5301985295) (lf 3285391) (lf 801730898994544676) (lf 5301985295)) (node (lf 64325255864371) (lf 981897974504865816) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 13825065024) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724936101522781798452) (lf 945860937456959544) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 48929945346057) (lf 102265520603180) (lf 7305739406784581795878) (lf 48929945346057)) (node (lf 35737953558569) (lf 109955994976296) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709622509769) (lf 123159932829786) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224522429) (lf 1099000918181838922) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1237135) (lf 1080987066810892384) (lf 8707755013380910923826) (lf 1237135)) (node (lf 95509714816837451367415836) (lf 1080983764853276712) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 141302345474265) (lf 1004393986301149204) (lf 141302345474265) (lf 141302345474265)) (node (lf 3457297) (lf 8707610875103090622472) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 7969822183543728963604) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 5100601368) (lf 990910671452045392) (lf 8633913991695749628042)) (node (lf 972888033719779464) (lf 123156980039726) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16913400045) (lf 1098969576328912934) (lf 16913400045) (lf 16913400045))) (node (node (lf 1225023081257508878) (lf 3473785) (lf 846766895268331556) (lf 1225023081257508878)) (node (lf 64324987297813) (lf 10469310492) (lf 64324987297813) (lf 64324987297813)) (node (lf 101553901350691461298487368) (lf 109959216463944) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16577781943) (lf 1004418178241675324) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537361555) (lf 927840490224205876) (lf 8707745999584586399782) (lf 10537361555)) (node (lf 94300641405253634983526424) (lf 927840484519739432) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 138003542139035) (lf 105012488036360) (lf 138003542139035) (lf 138003542139035)) (node (lf 1007711) (lf 1062972121699680338) (lf 1007711) (lf 1007711))) (node (node (lf 10805813393) (lf 85771570872336) (lf 7969876246530466807864) (lf 10805813393)) (node (lf 1564859) (lf 98961147199532) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 6936804508817045258248) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3457325) (lf 8707745983091911983112) (lf 155659)) (node (lf 11074289796) (lf 819734305072136208) (lf 8117450201319434911804) (lf 11074289796)) (node (lf 11953940559313576148996) (lf 123151745286188) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892519) (lf 846766894127480868) (lf 1892519) (lf 1892519))) (node (node (lf 109960357789828) (lf 3424599) (lf 1062930883168305172) (lf 109960357789828)) (node (lf 1425552) (lf 900818886352863256) (lf 1425552) (lf 1425552)) (node (lf 59928551710789) (lf 100063611715638) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194349) (lf 860290894866645042) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161240211) (lf 1134996725959720976) (lf 8707773020082839044132) (lf 14161240211)) (node (lf 9002857884217955877012) (lf 900805692213428252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 14362001484) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846250203) (lf 990899676537126980) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805813397) (lf 119857706909760) (lf 8707709972986590625834) (lf 10805813397)) (node (lf 7010609527555859234970) (lf 123151745286184) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12839492374438441861196) (lf 860278797419986952) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658067569) (lf 6051198663690790535176) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3359035) (lf 6567779561946705330196) (lf 1089541)) (node (lf 1035927981531652258) (lf 9664299024) (lf 9002902928456405270596) (lf 1035927981531652258)) (node (lf 127008023109831) (lf 1008919572671741996) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 990896932388569124) (lf 16040960235) (lf 16040960235))) (node (node (lf 10537279627) (lf 3473761) (lf 6789167521225479897124) (lf 10537279627)) (node (lf 102816619602099) (lf 8053587992) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532717255) (lf 131953878499386) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662515) (lf 1062954527366152242) (lf 16443662515) (lf 16443662515))) (node (node (lf 98966516703364) (lf 10939105320) (lf 7305676356389798494246) (lf 98966516703364)) (node (lf 135801968418983) (lf 117658213859356) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 8043744299713359953998) (lf 1777753) (lf 1777753)) (node (lf 114852675792886373586534460) (lf 1098987168514957382) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 778263) (lf 14362001443) (lf 6936804531906789441586) (lf 778263)) (node (lf 35738221977645) (lf 1008919572671741992) (lf 35738221977645) (lf 35738221977645)) (node (lf 778319) (lf 945830694914506760) (lf 778319) (lf 778319)) (node (lf 3285391) (lf 7748371176069194350600) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 3195205) (lf 7231889370199221420052) (lf 13221798021)) (node (lf 32438747488267) (lf 8855446040869469945872) (lf 972886377069412422) (lf 32438747488267)) (node (lf 48933166948361) (lf 138546787581996) (lf 48933166948361) (lf 48933166948361)) (node (lf 68726792233005) (lf 909832139229970470) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892722831) (lf 3482023) (lf 6936804524210208047140) (lf 13892722831)) (node (lf 29140480991253) (lf 14630469656) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412305) (lf 15033172032) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443654324) (lf 990896933730746424) (lf 16443654324) (lf 16443654324))) (node (node (lf 31338296188937) (lf 113260637044780) (lf 8707691956389057855526) (lf 31338296188937)) (node (lf 66524279136297) (lf 117653515894824) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564376776) (lf 131956428636256) (lf 14564376776) (lf 14564376776)) (node (lf 139104127525053) (lf 118753631862864) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826959) (lf 1135030262339436640) (lf 1098976173398556722) (lf 1826959)) (node (lf 139100905971869) (lf 131949449314344) (lf 139100905971869) (lf 139100905971869)) (node (lf 9445746397716005191840) (lf 1004400583371014164) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3277077) (lf 6936741458422261956616) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7231970434992514236436) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 131948911853592) (lf 1098999263142838352) (lf 59927477723173)) (node (lf 99740291233317385855918146) (lf 100067638165556) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7449731119) (lf 860288695306485802) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805715081) (lf 3219847) (lf 8707709969688055742500) (lf 10805715081)) (node (lf 101716973740181) (lf 819740897712635932) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728595) (lf 8855365006862502707272) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515448) (lf 1062954528037240892) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550627475) (lf 100066497495094) (lf 8707773021182350671910) (lf 12550627475)) (node (lf 12416630964) (lf 1080962874132037672) (lf 12416630964) (lf 12416630964)) (node (lf 9224371956933029675210) (lf 105014769737770) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 115457138689183988937637950) (lf 990910678095855704) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 303139) (lf 79169937801232) (lf 8707755016679445807160) (lf 303139)) (node (lf 11806492703664705601592) (lf 837769590141796396) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990851) (lf 990896931314827284) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 828737103596027912) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3457327) (lf 909801896888844296) (lf 1204357)) (node (lf 30239724216359) (lf 9664200720) (lf 909830484191166524) (lf 30239724216359)) (node (lf 13222035588) (lf 927851479636181036) (lf 13222035588) (lf 13222035588)) (node (lf 16577781927) (lf 882810541331480612) (lf 16577781927) (lf 16577781927))) (node (node (lf 2885804043) (lf 3211609) (lf 9003074038853966594068) (lf 2885804043)) (node (lf 16107552912) (lf 1008905279020367896) (lf 16107552912) (lf 16107552912)) (node (lf 59929625501773) (lf 123157516910646) (lf 59929625501773) (lf 59929625501773)) (node (lf 1974509) (lf 1004411580500721714) (lf 1974509) (lf 1974509))) (node (node (lf 29138736029715) (lf 102265520603160) (lf 1062939679261327396) (lf 29138736029715)) (node (lf 65424767508531) (lf 1008892084880932892) (lf 65424767508531) (lf 65424767508531)) (node (lf 135804250415303) (lf 983116) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 1098986074036666436) (lf 2072701) (lf 2072701))) (node (node (lf 14832345237) (lf 109962102145096) (lf 8117450191423830261802) (lf 14832345237)) (node (lf 9224227823600260169882) (lf 927851479636181032) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766813) (lf 1004400582565707784) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034785) (lf 666607517010395144) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 738671708118220820) (lf 2483200005)) (node (lf 31338833174565) (lf 113259361976336) (lf 945863679390908484) (lf 31338833174565)) (node (lf 8486430125394151096454) (lf 14362001452) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943819) (lf 1098983323445657636) (lf 16040943819) (lf 16040943819))) (node (node (lf 9664807044) (lf 3162467) (lf 7453250307880231714852) (lf 9664807044)) (node (lf 8929061901273753084066) (lf 1008916274136809496) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 999912930287337614) (lf 109956263641152) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 860290895269298232) (lf 16846315699) (lf 16846315699))) (node (node (lf 5838921751) (lf 113260637044776) (lf 8117333095634495160358) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 10469965852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882121) (lf 981897976518230094) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067180253) (lf 122609103142986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1319063) (lf 14631329882) (lf 9002839868166017318962) (lf 1319063)) (node (lf 68723839311917) (lf 15033172008) (lf 68723839311917) (lf 68723839311917)) (node (lf 1827023) (lf 1062954524547579912) (lf 1827023) (lf 1827023)) (node (lf 3350935) (lf 9002749773083725561864) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3342661) (lf 6936777493816350752788) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 927827290380009496) (lf 9003074066341757288518) (lf 90068884532266470469812234)) (node (lf 13490512069) (lf 100067235512366) (lf 13490512069) (lf 13490512069)) (node (lf 110016824881924623630434348) (lf 945860936248999974) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 13892706439) (lf 3277173) (lf 828752496758816804) (lf 13892706439)) (node (lf 33538930286613) (lf 16912449560) (lf 33538930286613) (lf 33538930286613)) (node (lf 44535388905489) (lf 1008926169741606976) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147507) (lf 1098983324787834936) (lf 8121147507) (lf 8121147507))) (node (node (lf 84628054252200188107210760) (lf 119857706909740) (lf 7453331373773036159014) (lf 84628054252200188107210760)) (node (lf 66524816023605) (lf 138546786959400) (lf 66524816023605) (lf 66524816023605)) (node (lf 51133398278219) (lf 138554572243056) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872513899808129212) (lf 129755190755408) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 4362346525) (lf 810727101253746704) (lf 7231970454783723536440) (lf 4362346525)) (node (lf 138551150198940) (lf 95662612267052) (lf 138551150198940) (lf 138551150198940)) (node (lf 876645) (lf 1004406080929234964) (lf 876645) (lf 876645)) (node (lf 3490073) (lf 765686708812726280) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 7748479269057321205780) (lf 40133852274697)) (node (lf 1433647) (lf 100059182366744) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 927840484519936052) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194287) (lf 105014769614890) (lf 16175194287) (lf 16175194287))) (node (node (lf 3422724115) (lf 3441021) (lf 882795692287361060) (lf 3422724115)) (node (lf 134702322573461) (lf 10469343260) (lf 134702322573461) (lf 134702322573461)) (node (lf 12470512451469747699730) (lf 13422755912) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 13872528070710125068344) (lf 891820484734795844) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 8043618171440365453450) (lf 102265520750650) (lf 8707854085975643488294) (lf 8043618171440365453450)) (node (lf 33539064487979) (lf 900819985864507432) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956382669815962) (lf 107764958093380) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105567) (lf 1062972122102333528) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 810727101253910544) (lf 945857082321141816) (lf 1351843)) (node (lf 565315) (lf 1008906378532012076) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1098983322371915796) (lf 7315693637) (lf 7315693637)) (node (lf 3326245) (lf 9002839845076273135624) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3227955) (lf 990866690986868744) (lf 1204359)) (node (lf 56628540203047) (lf 900799095412162576) (lf 990895278289190972) (lf 56628540203047)) (node (lf 98531217785703672605851654) (lf 113254932774956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1966310) (lf 909832139095752740) (lf 1966310) (lf 1966310))) (node (node (lf 9814001136677396004875) (lf 3440987) (lf 7231871364596804927524) (lf 9814001136677396004875)) (node (lf 63225610018867) (lf 1008906378532012056) (lf 63225610018867) (lf 63225610018867)) (node (lf 44535523139655) (lf 900822184887844922) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 97862910869554) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182836931262867980292) (lf 117658683621400) (lf 8707836070477622345764) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 7600959364060951412764) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 118211661586583) (lf 1080987063388209228) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926889492541) (lf 108858027147334) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 270363) (lf 1597516) (lf 8707755008982864412714) (lf 270363)) (node (lf 35738222026781) (lf 1135017065582231592) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 1004406080123928584) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8657838145) (lf 6272631650169745866760) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000343173) (lf 3375425) (lf 6272640663966070390804) (lf 10000343173)) (node (lf 1333096278779019272) (lf 117657408552976) (lf 1098986069003206724) (lf 1333096278779019272)) (node (lf 44535120453701) (lf 16912449580) (lf 44535120453701) (lf 44535120453701)) (node (lf 15772246187) (lf 860285396503117862) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3178861) (lf 8707628904894762926116) (lf 1171471)) (node (lf 1482805) (lf 123151745384472) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 622656) (lf 44535523156041) (lf 44535523156041)) (node (lf 68727597867123) (lf 909832140437930040) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429642887) (lf 123156241842216) (lf 8707664934791293583398) (lf 14429642887)) (node (lf 1515577) (lf 98959536521256) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 123159664394326) (lf 53332287234073) (lf 53332287234073)) (node (lf 141304224719069) (lf 1004423676739420234) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269911) (lf 1597560) (lf 7453367409167124955186) (lf 1269911)) (node (lf 68723570810909) (lf 1008923970718318632) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332287299617) (lf 860277698713649172) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 7305658325498614562824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 7231952420594004721684) (lf 10134560903)) (node (lf 837765199679471754) (lf 98959536488472) (lf 8707836091368343273546) (lf 837765199679471754)) (node (lf 14564270277) (lf 102266258800686) (lf 14564270277) (lf 14564270277)) (node (lf 138554573168874) (lf 990896932522786854) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 44532435656713) (lf 3375481) (lf 9002839860469435924516) (lf 44532435656713)) (node (lf 64325255864341) (lf 131949449314328) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 927851479636213832) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986667575) (lf 891816086688284732) (lf 7986667575) (lf 7986667575))) (node (node (lf 6107144219) (lf 11678277678) (lf 8707709970787567370278) (lf 6107144219)) (node (lf 35737953443865) (lf 1008901980485435432) (lf 35737953443865) (lf 35737953443865)) (node (lf 121510733439179) (lf 1008923972329013334) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056887) (lf 972892974609006674) (lf 1056887) (lf 1056887))) (node (node (lf 6509830169) (lf 1008885487810838544) (lf 8707709980683172020280) (lf 6509830169)) (node (lf 532543) (lf 819754091852234796) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1004413777510744084) (lf 942187) (lf 942187)) (node (lf 3440925) (lf 6789203534629336137736) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760533807327459983364) (lf 3293521) (lf 7453367392674450538516) (lf 79791760533807327459983364)) (node (lf 11142328850567594819598) (lf 5100634136) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 981897982089117834) (lf 12080578612) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040911023) (lf 1004421475568648234) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 3441023) (lf 8707745998485074772004) (lf 5570453523)) (node (lf 134702591025317) (lf 783712101364776988) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089990970954113218) (lf 8265123239698251857992) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 107758515519556) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569877) (lf 963872585778118714) (lf 828755795293700138) (lf 51131384569877)) (node (lf 94905178124558541550600218) (lf 102258876825640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 120959097626716) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056415) (lf 1062970471157170268) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 9664036880) (lf 1098979471933440056) (lf 1351717)) (node (lf 1614019) (lf 102259682132012) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1004393987374891044) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 846751502105542664) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 286725) (lf 3260715) (lf 7453367386077380771848) (lf 286725)) (node (lf 88255274378863047984037892) (lf 98965710602256) (lf 7305793462074738245692) (lf 88255274378863047984037892)) (node (lf 11953940561512800755778) (lf 113254932676652) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1958119) (lf 1004400584444756004) (lf 1958119) (lf 1958119))) (node (node (lf 79174032212100) (lf 3293523) (lf 909808493958610964) (lf 79174032212100)) (node (lf 16040452263) (lf 8053424152) (lf 16040452263) (lf 16040452263)) (node (lf 51132727140427) (lf 927841584031465526) (lf 51132727140427) (lf 51132727140427)) (node (lf 13577380161132323242064) (lf 1098971775352168490) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013723795) (lf 10939924496) (lf 909817290051633188) (lf 12013723795)) (node (lf 6936804533563976614036) (lf 102265050841116) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1761367) (lf 1008919572671742028) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 972885278027612228) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361557) (lf 113260637044800) (lf 7453331375972059414570) (lf 10537361557)) (node (lf 102816351084699) (lf 5100797992) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 1004384089891045384) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958079) (lf 1099008064269221996) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3359031) (lf 8707854069482969071624) (lf 1335443)) (node (lf 100617059360903) (lf 8855337954478412857360) (lf 891820483728162884) (lf 100617059360903)) (node (lf 113812943986823) (lf 8053686316) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742795) (lf 1004418176631062564) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3375457) (lf 8117315080136474017828) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 524312) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 61028197556295) (lf 9298059835337991585850) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577896691) (lf 1004421476105519154) (lf 16577896691) (lf 16577896691))) (node (node (lf 98966516703378) (lf 89620667170844) (lf 6789167522324991524902) (lf 98966516703378)) (node (lf 135802102669479) (lf 10469605404) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061571222) (lf 131955220676686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419804) (lf 990900776048754758) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221199) (lf 13826023502) (lf 1098971775352045610) (lf 221199)) (node (lf 33539064438813) (lf 8053686312) (lf 33539064438813) (lf 33539064438813)) (node (lf 794719) (lf 74773166686216) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 7305649318299359805448) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1613957) (lf 3522881) (lf 9002758786880050085908) (lf 1613957)) (node (lf 58827026571307) (lf 138548129792016) (lf 9003074065242245660740) (lf 58827026571307)) (node (lf 48933166964745) (lf 123153356161068) (lf 48933166964745) (lf 48933166964745)) (node (lf 68727060930637) (lf 1004406082137194534) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956875) (lf 3375473) (lf 7969795170742057713700) (lf 9731956875)) (node (lf 33538661834789) (lf 1008919572671741976) (lf 33538661834789) (lf 33538661834789)) (node (lf 62127843434569) (lf 113257751363648) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104664576181) (lf 1004418177973239864) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 31337759285257) (lf 102259078152236) (lf 7453313359374526644262) (lf 31337759285257)) (node (lf 35737953558553) (lf 5100634152) (lf 35737953558553) (lf 35737953558553)) (node (lf 123159866687688) (lf 131956025983066) (lf 123159866687688) (lf 123159866687688)) (node (lf 139104664527069) (lf 115461539381328) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564823) (lf 1080987068958376032) (lf 9002902918560800620594) (lf 1564823)) (node (lf 103916399665309) (lf 1080987063388209192) (lf 103916399665309) (lf 103916399665309)) (node (lf 123709890961569) (lf 860280997248581652) (lf 123709890961569) (lf 123709890961569)) (node (lf 3490065) (lf 9002758780282980319240) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 8117396136133673811988) (lf 11208417415)) (node (lf 33538124898341) (lf 327704) (lf 1062968266563715152) (lf 33538124898341)) (node (lf 1663051) (lf 131953073193006) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1099000915765919782) (lf 1957999) (lf 1957999))) (node (node (lf 10035389081661512728584) (lf 3506553) (lf 7748479277853414228004) (lf 10035389081661512728584)) (node (lf 93091568025198314593337364) (lf 1008892084880736284) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 101553310987325458780586000) (lf 113263120072776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577650871) (lf 972882535489667132) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361547) (lf 13087703092) (lf 891803991053746214) (lf 10537361547)) (node (lf 12416630964) (lf 12080021544) (lf 12416630964) (lf 12416630964)) (node (lf 138003407855819) (lf 105013293342740) (lf 138003407855819) (lf 138003407855819)) (node (lf 974959) (lf 1098993770618060882) (lf 974959) (lf 974959))) (node (node (lf 15100813469) (lf 9297861653864642740240) (lf 8117450199120411656248) (lf 15100813469)) (node (lf 1564855) (lf 12080021548) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 972882532805312532) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 7231952413996934955016) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506477) (lf 891787498379329544) (lf 77978150488493595035746308)) (node (lf 98967120789636) (lf 837748699823554576) (lf 8707746011679214305340) (lf 98967120789636)) (node (lf 11953940561512599404548) (lf 8053588012) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911047) (lf 860290893927120932) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960827576454) (lf 3490135) (lf 1098959680724140052) (lf 109960827576454)) (node (lf 1966254) (lf 927840484519739416) (lf 1966254) (lf 1966254)) (node (lf 59929625469003) (lf 900819989085880374) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194349) (lf 1004406082942500914) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161436819) (lf 10939072536) (lf 945846087204864036) (lf 14161436819)) (node (lf 9002857885867424645268) (lf 85767007764508) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103367511432038389123694614) (lf 14630469708) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16846250171) (lf 1004423676336767044) (lf 16846250171) (lf 16846250171))) (node (node (lf 12684894365) (lf 123156241842240) (lf 7305793452179133595690) (lf 12684894365)) (node (lf 9224227824150620029098) (lf 131948912050216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 105181121531399715726917660) (lf 860280996443275272) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658067553) (lf 6789068426640514777096) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 6789140490831622602772) (lf 1409359877)) (node (lf 1035923583015338118) (lf 1008885487811264528) (lf 909834882237677636) (lf 1035923583015338118)) (node (lf 118211393151111) (lf 1080977167783411756) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846266603) (lf 1004423674189283364) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537279621) (lf 3490145) (lf 6936741473815424745508) (lf 10537279621)) (node (lf 100617462112403) (lf 109956263641112) (lf 100617462112403) (lf 100617462112403)) (node (lf 113813078204559) (lf 12483231802) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 1062972119552196658) (lf 16577880275) (lf 16577880275))) (node (node (lf 1237015) (lf 102265520603176) (lf 7453250308979743342630) (lf 1237015)) (node (lf 135801968418967) (lf 119857237147676) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332287348809) (lf 8265105228598277226574) (lf 53332287348809) (lf 53332287348809)) (node (lf 139105067245805) (lf 1099000917913403462) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 778255) (lf 14362632278) (lf 828760193340211250) (lf 778255)) (node (lf 35738221977629) (lf 1080977167783411752) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843423) (lf 972852292678778888) (lf 1843423) (lf 1843423)) (node (lf 3293443) (lf 7969732104954111623176) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3227973) (lf 765693305882492948) (lf 1105927)) (node (lf 58827831894059) (lf 1008885489422041104) (lf 1062958370958999622) (lf 58827831894059)) (node (lf 48933703852041) (lf 6715425586424339398702) (lf 48933703852041) (lf 48933703852041)) (node (lf 110016824881924623630630988) (lf 1004413778718703654) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 11745222795) (lf 3506545) (lf 7231952429390097743908) (lf 11745222795)) (node (lf 64324987412517) (lf 15033171992) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434513) (lf 16107044928) (lf 62127843434513) (lf 62127843434513)) (node (lf 138554908754100) (lf 1004423675531460664) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 48932092846089) (lf 1335340) (lf 9002839861568947552294) (lf 48932092846089)) (node (lf 66524279136281) (lf 123151745122344) (lf 66524279136281) (lf 66524279136281)) (node (lf 123159866687688) (lf 15033368672) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 122610042732624) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8191210140627507527822) (lf 131954482544752) (lf 9002983983354093436978) (lf 8191210140627507527822)) (node (lf 103916332548252) (lf 1135039055815114792) (lf 103916332548252) (lf 103916332548252)) (node (lf 1153045214564941984) (lf 860288693830090772) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293461) (lf 7231889363602151653384) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3342667) (lf 7305757411287486660628) (lf 1122313)) (node (lf 1351112876580225060) (lf 8053391384) (lf 1099008059235991632) (lf 1351112876580225060)) (node (lf 99739700883462732043010058) (lf 102266661453876) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194347) (lf 860290894329774122) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187977) (lf 3375485) (lf 9002857874867945439268) (lf 1187977)) (node (lf 134702591025331) (lf 837755296490553372) (lf 134702591025331) (lf 134702591025331)) (node (lf 63228026183699) (lf 117661166649416) (lf 63228026183699) (lf 63228026183699)) (node (lf 113643749955258445950812216) (lf 1062952873400983612) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111123) (lf 13087719478) (lf 1062940778772955174) (lf 14698111123)) (node (lf 1515702) (lf 1135006070465789992) (lf 1515702) (lf 1515702)) (node (lf 8191345281055680184474) (lf 105015306608690) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105595) (lf 1004423677678944344) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 927820693310341136) (lf 909828285167910968) (lf 319523)) (node (lf 96718788228421268288241696) (lf 100059853537324) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 1004423673115541524) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 7969822176946659196936) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1335429) (lf 3506479) (lf 8707773004689676255240) (lf 1335429)) (node (lf 30239321546759) (lf 1008885487811166224) (lf 8117477222917199183932) (lf 30239321546759)) (node (lf 1630279) (lf 13422362668) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1004410480049553444) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033287691) (lf 3277145) (lf 6272640672762163413028) (lf 5033287691)) (node (lf 1966224) (lf 100059853537304) (lf 1966224) (lf 1966224)) (node (lf 59929625468997) (lf 131953610063926) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952557) (lf 909832140035276850) (lf 17248952557) (lf 17248952557))) (node (node (lf 29139004497941) (lf 10939269144) (lf 1098968476817162276) (lf 29139004497941)) (node (lf 30239992635415) (lf 85769960554524) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311441649815) (lf 16912449612) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 1098986069003329604) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 121508719730837) (lf 1008916278633300040) (lf 8707746001783609655338) (lf 121508719730837)) (node (lf 1548349) (lf 13422362664) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 860288693024784392) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658034753) (lf 8707529810309797806088) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 7969732111551181389844) (lf 4630683653)) (node (lf 22542605918217) (lf 8265069165716397735952) (lf 972885277557784644) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 15033172012) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943787) (lf 1098968476817285156) (lf 16040943787) (lf 16040943787))) (node (node (lf 10470162570) (lf 3260771) (lf 765702101975515172) (lf 10470162570)) (node (lf 8929043885775664726162) (lf 109959216431128) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770998050958) (lf 13422362688) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 1004406083345154104) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159251) (lf 1335336) (lf 8707628905994274553894) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 138548935098396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106505241) (lf 8855446074954330406990) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067180221) (lf 1004418179181199434) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319055) (lf 15033720928) (lf 846774591849726002) (lf 1319055)) (node (lf 68723839311901) (lf 16107044904) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843297) (lf 1062924286098661384) (lf 1843297) (lf 1843297)) (node (lf 3178761) (lf 6272640657369000624136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3162439) (lf 801722102901522452) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 10469212184) (lf 972888576092667978) (lf 90068884532267569981440010)) (node (lf 14564270279) (lf 8043600166933097791534) (lf 14564270279) (lf 14564270279)) (node (lf 110016824868412175078228012) (lf 1004418176765280294) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13892968591) (lf 3309941) (lf 7969822192339821985828) (lf 13892968591)) (node (lf 64325524332597) (lf 1008923970718318616) (lf 64325524332597) (lf 64325524332597)) (node (lf 62128917192781) (lf 1080987063388209216) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147495) (lf 1099000916973879352) (lf 8121147495) (lf 8121147495))) (node (node (lf 84628054252200188107194376) (lf 123156241842220) (lf 846767994779959334) (lf 84628054252200188107194376)) (node (lf 31339638497305) (lf 95661806960680) (lf 31339638497305) (lf 31339638497305)) (node (lf 67626072694859) (lf 16912449656) (lf 67626072694859) (lf 67626072694859)) (node (lf 9335178535360133824700) (lf 129749620613200) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6509830173) (lf 819734300642705424) (lf 7453331383668640809016) (lf 6509830173)) (node (lf 1135011022429913244) (lf 11677319212) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 942181) (lf 882810540257738772) (lf 942181) (lf 942181)) (node (lf 3277083) (lf 7969759126551875895304) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40134926016521) (lf 3178833) (lf 7969840197942238478356) (lf 40134926016521)) (node (lf 25841409253391) (lf 102258474057752) (lf 25841409253391) (lf 25841409253391)) (node (lf 129207314800843) (lf 12080218164) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943823) (lf 93464864358442) (lf 16040943823) (lf 16040943823))) (node (node (lf 5570207763) (lf 3359103) (lf 7748515306650433257508) (lf 5570207763)) (node (lf 103916265447589) (lf 1008892084880769052) (lf 103916265447589) (lf 103916265447589)) (node (lf 12470512453668770955282) (lf 138551887888456) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056315) (lf 909834889686761540) (lf 2056315) (lf 2056315))) (node (node (lf 1286173) (lf 927843788759089210) (lf 9003074048749571244070) (lf 1286173)) (node (lf 67624059232299) (lf 12214255656) (lf 67624059232299) (lf 67624059232299)) (node (lf 1810525) (lf 122608834625599) (lf 1810525) (lf 1810525)) (node (lf 2105535) (lf 1098997069152944216) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 79169132527632) (lf 972878680488017976) (lf 1368227)) (node (lf 581699) (lf 100063611633708) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1098959680724262932) (lf 7315693605) (lf 7315693605)) (node (lf 3162407) (lf 7231970428395444469768) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335431) (lf 3277107) (lf 1062924286098538504) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 7600959357463881646096) (lf 1062952873400860732) (lf 88858040197222780681601030)) (node (lf 98531217821732469624815622) (lf 622636) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16108011720) (lf 1004413778584485924) (lf 16108011720) (lf 16108011720))) (node (node (lf 1171595) (lf 3490139) (lf 7305658340891777351716) (lf 1171595)) (node (lf 32439284424723) (lf 100063611633688) (lf 32439284424723) (lf 32439284424723)) (node (lf 61028331806795) (lf 102259682181178) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 122607492530226) (lf 7852679219) (lf 7852679219))) (node (node (lf 99516339626131) (lf 117660831105048) (lf 9002983975657512042532) (lf 99516339626131)) (node (lf 101717107957927) (lf 109961632350236) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116164759) (lf 123153356161100) (lf 135804116164759) (lf 135804116164759)) (node (lf 68727329366109) (lf 945864779774967878) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 117658683621452) (lf 8707773023381373927466) (lf 270359)) (node (lf 68723839311931) (lf 113254932774952) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 882810539452432392) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050865) (lf 6567779555349635563528) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074084997) (lf 3408193) (lf 6789149498030877360148) (lf 11074084997)) (node (lf 1333096278779002888) (lf 119856431841296) (lf 8117540277710028996676) (lf 1333096278779002888)) (node (lf 48933166964805) (lf 1008923970718318636) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 1004400584578973734) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3154255887) (lf 3195245) (lf 6789203550022498926628) (lf 3154255887)) (node (lf 33538930286643) (lf 8053686296) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750412365) (lf 123151745384512) (lf 53331750412365) (lf 53331750412365)) (node (lf 68727597867061) (lf 1004413779926663224) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429905047) (lf 10939727912) (lf 9002812839971183280166) (lf 14429905047)) (node (lf 35737953558581) (lf 100059182366760) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769369) (lf 131955757547606) (lf 66526963769369) (lf 66526963769369)) (node (lf 141304224719037) (lf 1062960575552520266) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269903) (lf 16913031292) (lf 882803388868755506) (lf 1269903)) (node (lf 68723570745373) (lf 1080981565829988392) (lf 68723570745373) (lf 68723570745373)) (node (lf 106390194929471084095537184) (lf 1004392886789505044) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3293449) (lf 7453232278088559411208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 7305739396888977145876) (lf 11208302727)) (node (lf 1053944579064422562) (lf 100059182333976) (lf 9003002010946742485066) (lf 1053944579064422562)) (node (lf 119310502109321) (lf 11677466670) (lf 119310502109321) (lf 119310502109321)) (node (lf 138554573168874) (lf 1004423674323501094) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1224996691971784712) (lf 3408249) (lf 7231970443788607258660) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 85766202261532) (lf 33538661720085) (lf 33538661720085)) (node (lf 53331750363153) (lf 13422395464) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880279) (lf 1004411581171810364) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107127827) (lf 11677491246) (lf 7453367402570055188518) (lf 6107127827)) (node (lf 66524816023593) (lf 837768490630152232) (lf 66524816023593) (lf 66524816023593)) (node (lf 121510733439131) (lf 8855446081551400173658) (lf 121510733439131) (lf 121510733439131)) (node (lf 1056879) (lf 1004421478253002834) (lf 1056879) (lf 1056879))) (node (node (lf 4362346513) (lf 79172890460176) (lf 9002857885863061717048) (lf 4362346513)) (node (lf 516155) (lf 837768490630152236) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 105013293219860) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 801715505831755784) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605864921497911300) (lf 3342673) (lf 882786896194338836) (lf 79791760605864921497911300)) (node (lf 11745452199) (lf 113254932512792) (lf 11745452199) (lf 11745452199)) (node (lf 1053955576127045770) (lf 138550545711156) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040714415) (lf 990896932791222314) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 3473791) (lf 9002893903664964468772) (lf 10134659219)) (node (lf 134702591025301) (lf 783712105122873372) (lf 134702591025301) (lf 134702591025301)) (node (lf 981902380672499858) (lf 8855419050058031251528) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 122608700489796) (lf 8255135803) (lf 8255135803))) (node (node (lf 10478020867438799962132) (lf 1008908582051905594) (lf 7969822195638356869162) (lf 10478020867438799962132)) (node (lf 103916399648939) (lf 900822184887795752) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718605901) (lf 129755190755423) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056383) (lf 1062970465587028060) (lf 2056383) (lf 2056383))) (node (node (lf 29140078370853) (lf 1008885487811002384) (lf 8707809059874974351416) (lf 29140078370853)) (node (lf 1630403) (lf 12482723884) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 765702100834664484) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 7969840191345168711688) (lf 3424553) (lf 3424553)))))))
set_option maxRecDepth 524288 in
private def p30583 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x172e2d785ca8b9316bc2e445cf8b5e173a380c3ff0e014dbe201936ea6bb07e49ae52c58b664b12969c3e725a519560fb8654a73b012c20a539ba68604729ccc8ab0fa7238c3e953978c1a08c29cac03708194e4e30e85e30d951ffe47187fe911f22c4447482991c620a29c8c6c3081a214c46b538f81ea2dea9c6c7cf11ad05c60b8812c8e0301ac30b843881a707ec38387010575033e06980cf005510361fa840ca717169c3ce85bea647135c99153898e0a16543a94501880614023f0c8490fc14dee0f1937a8b871c1c1c744138b4e170a020c04108254e1e30686208cdf19c433785f0a70b05940154a979156238647188e094bf2a5c9c28a610692297a9c2c361069e2dca54bc363069a0d7c54b53838c1a18729c0c03d010d4dfe40d884a96f70fd401b811b269e1032280c6b70a012a7e5bd8a9e8a03043c280537d97722b4c0398a44a6f7169c3ce85bf26224a3a9bcc4010c7a17c2646c04301210e461f2839096f732341ae834716f532365c8834b19192a7e54f8a6f068a2ab29bbc1050a054dd600e8086a6e716cc2d7854aa6e3017c118536f8b6216cc27e536d8c2a18443c442a783e60a9a9b5cb35195e0e7466853698806041428053678e0e0e42982c79f26094d9620185008f7f22943df5363807a02329b0c1f70c1a08b21c9c3e507254d7e1f2870707254d7631e80ab04c54d6e3c586bf0e5119f633e86790be117463d185d0a6b3150467c4d038a7214cc29b8d028f630fe431587b126af07c404d8254808b07d4022440f8bea103a429c8a510a54d5607b803505ca4b1c961811a8f9f22943e753538d321a443c4421186c61b0a022c04504214d463a586d0a69f21543e8c83b0fa10136026820ca523185c94844b78b5e033425b534d919a232c34443f18f1e0f740f183b507e14d2e3c883ee841f07d4182820ea6930fd424985f508154d1e2f987210cad4d1640187eaa687206c3e553418292046a99fc09b04a5206e475881a841f01241075143a28608ec11c909ca287450c11b90cea48f4cfc2fd85f7248d4cfe87e85f321fd4cf699e923b0bf249ba99ec5f30bea48f299dc10f0a090c6e1f0831aa67300cc205933780fa4cd63dc884ca66714cc55c530d87ba4c32998c03308154cbe1ff806501ae10e2996c53315a94cae91b849724c94ca6052847ca64f05ac0b3847ca64b16cc94b802b02ca073a991c4e3099628aa990c83d102323e440847db915223cc3ed40bb8e061c042f840b7816e004c05d422f83ee08ba98fc0a508fd4a460fb9290a63b18e423f847b00461c242f8531b846e445280ad009203e123480a41a7834e039298cc7050b2a1d52955c5b501ae4aaa98bc0a509014c563188660a627169c0f1930d0b824c4642288af916222ba987c04504194c360f183f2a617010c956802aa6131bfc0b0837aa60f0f9438793058cde1e22981c5b107ca1c443c4530185a203d408e52ff8c0a016420f52fd80fe4bee3f687b991da1ee297cc0ef010d4bde170826d04154bd686b9203057a0b9417082cf20ca476c8d892f382064bc6021819302454bbe3cf874ea5db23043f752eb8f52212a974c71f0d894b9e3138652a5cb00ec971c0ef01694b860f682e104ce082a96fc3f5081d4b760588187031a073a96dc84f1183236c46052d9831e03b405852d785c24b5639086c48f5b1eb446a86c4a5a71b9c09f833690cb2194475884aa5a3006c009808aa59f065409252cd8bf200dc20746938d261a343c452cb8d6a1c4415c52c981ee0472963c5fb05ca082a962c6e7027e149a961c7f10f9b23143e652c182661b6495fc1550de64af63ea88b111cd4aee231808ea5730f8409886db063a1bcc41388f911b904b63828570824f04b400a81268123028c058408f8122004404746598b5e174232ac60d064a019c11845d58cb2175432a52b7a55a048a95ac627091e195a959c3fd08ba104a958c0a304fe0982957c12300424ab407880b0a55b040407f81cea55719fc25b52a98b6a19fc25d475984d642ea3abc7570ede1d62953c06900554a260fd82f525111ff62da84b68f6b1ed43fe485f914a217a952c27f05214a8e3b6868911ee23e4463485791d621923d4c7a910ad10561fe8414a54318a431390b4900723ac40148858f56219a003c007000618a412948598f5a221240fc7ad103d1eae3d5885890db0ff420947b188e21ec440447f991da1fe2095c10302551ec63d8886ca53f40cc86782f921bd1fde47587f6841b07d4106529d903a201646d8804a53707d41085299915a1f1646687c4a52f04e409e802aa52b04ec09b802aa5271c140b58570a52301ac118528f87ba0fc219fc33f251e0d6c1a18a96a51f0cfc646834115590cfe1aa833f06a62a7a1d0c3a119414a3624b901ca513040c35682b69a372afc68f85331a354a1e0b3816b0901081e0f68206a35b4a1c94491aca35f46bc94682bf05a64312946d1b705824392944d28921de0b048dc5287a50e0b5c15f82d321954a2e3bb876f02d20e42944c2c505b643028d6d1ad250f4a1c16582e1217d4a1e86e82c7236946b686691ad059e477a942cce109c62872941c4dd098e341a940cd0109b2289a93fc4d109aa12f451b527d89a6135c2608ceaa35f46bc86a82c723b149ee0318067039d49e60238414a4ef010c095440987ea102293ac1e307dd) (ReplayFast.packedGroup 6 0x504e0309362a8230334a07c673084612e29e8d3d107e5503601e940ba626021a99cd3390b7d50263e9884107e5501e31e87fca80b184c21b5403807a04a2a00c5e70d994ffe21384b8a7fb09a48c453fba16e09b48d253f98d2a19929fbd28f27eb06043ef8844a7e703040725397a7aa1032992c7a1272d059e057932482cb05940b3802a90e7226c43948c7918e1a1a9afc16926bd4fc63b887790ea94fbe3c883b527954fb636f8788a7d711a4254c66d09511ac63588788a7d319b413d53e7908a22bc20953e582b60e740c053e38f1e17029f0c15b0dfa0df29efc7a30b9d4f76319825ea7b71e4494793d98e564f5e462883ea797077c9e553a983c64ea29ccc1e100ea14f4209939902a94f563fa8854a7a71bfc234855aa7a31f540aa53cfa52a0ce236ec7110ae904d636e81350a194f3602180b2a7974a3c9d980e4a79305842ad53c78c1a4f0a9e2c4250be14f0e02f822e834f069c0c053c1833a0df29dfc60d045d4ef60998154a77705ac2b9475fa5da195a345c42309721e0429446858d161d7c34253b983aa4ede3cd928ea76b164c2e753b38f8e21129d8c1e30f3a4a3c41f93af901609ba9cbc597272d4eb69478273101a210a9d5c79d251d1f6e3ed8180a7531e7494793110b814e9e05280b891a3211c46853a583d2173a9d1c8cf08254e5e0f385ce8fab1f544225391a626022a9b8c6690d11233e45788cea6ab19b413e534b8c1a4dc29a0c60b0c414cfe42c8850a6732314454533183ce1962024c04925354c7603980e8a627016c02e81ce8fc71ebc3f15305836222da3e4c0e50d0e1f2446853018ce612e2974c03b01624b8600d8086a5bb17e49c845df91aa177a96cc4230a514b5e06080e6a58f00fc94d52c1821e1adc15c52af80864aba95cc04325b94ac60fb9396a4eb0fd499c4a9f8a724b0252fc02f2681240e1a792b8920317cc97448ff8bf64b5a47ec3dd2625037e0e980de91f71c0c98247b181361ec247cca5f153d23de1ee934a91e707b49aa440f87ea103a478c3f5266123b6315933e91d700d496348e38bf64b8246dc03b25b12336200931c916300dc98048a583f24ac2151c1f30545080e0f6820287e70f741f9427b87c609ea128c1f104a109560f8825484af07c412b425383e2094a23ac3f908e917062d385c088330fdc20c441f87ee107a18ec3e10639088e0f78222844307bc110421f83de087a112c1ef044909f61f1827c88e30fe4238420983da0822102c1ed0409082e0f6820a855707cc15542a983e60aa2152c1f30549227e1ee927487df0f741f743ed87ba0fb21f5c3dd07d5102e1fa840a909300dc204440787ea101a27ac3fb09e9106e1fb841a883b0fdc20e442187ee1082278c3fb09e113e61fd84f889e70fec279455b8b52156a254c5ad09511f0e42487c2908f21244234835909220d240cc8491031200642488008f9321243e441b1916206c23efc8b10fbd21c6458887090eb22c443a483b9162227a3e3c8b10f8d1f5645887d4801f20ec00747f590761fd23e0c83b0f81208e41d88228f5f22943d7487d914a21f2443c8a5110d0276466809c919723344654815919a2052406c8cd101920964718824911b238c446486391c6218a462c8f311e1226e479889a905f23cc417480b91e6202a3f4c8f90fd11ece47c87b2913323e444c488b91f2222a416c8f91059209e47c882682c723140b148d5918a2352451c8c51145225e46288969073231441c482b918a20aa43dc8db10f521a646d8868912b23b444a487991da21e23f3c8eb0fcd1e9e47587a6910323ac440476d91fe1db245dc9030ed922e647d876c916f24043b648b591fa1db23f4c8f70ed9177e45b85de8fcf22d42ef47e59176177a3f1c8b90bbd06c63f381b08faf1f940d847c38fd206c23d9c7e30361058e3eb8162813b1f0c04e400f8f66003a3d7c7af001d1e9e3d3800ea5ef07b42f992f686f70f7c1bd437d87be0df22acc5a90ab1142e2d5850a8a1f16ac287450d8b561432255c5ad09554a0e269928288df0fe4237447387f211ca236c3f908d913de1fd84f68b7f169c2df41718b6205c29c5c1e32715170e1f285c280830ff4020412d8b6204b22e8c5af0ba14dc60fb9370a4f30ff493c537983f24de29b3c3e526cd4dde2019376a7431e7498653578c564d5a993c401264d4ca62009328a6771adc99d531788024c5a966c3f525994b2e0fd92caa6130f7c984531f88024c7a97fc3f725fd4a4e2ca929285130fa414444bb8b6a12ea12ec1f904b909860fc826084bf07e412f539f880249e22b6c5b10ad910461fe841089071004241447d880211f223dc40108f512d62da84b4896716d425944b98b6a12e219ac3e706690ce61f3833886770f9c19d44fd880613f21cac3e507290e3e1f2838e871b0f941c6423183ee08c2116c1f7045908ce0fb823284c707e413142b383f60aca15bc1fb056d1416201850489ff100c27f422b83ee08aa21bc3ff086d14ae2d9852a8a5316cc29445278b66149a199c3e706650cde1f38336857707ec15d42b583f60ad215cc1fb057109960fc826488730ffc21c443587fe10d2218c3ff086110ce1ff843288ff100423f448188021202281c4030a05148e2d985228a4b16cc29245cd8b5e17322bac5b10ae915c62d885708adf16c42b745738b6215ca943c401250d)) (q (ReplayFast.packedGroup 6 0x3942107d30f1bf600e42fe80411b82527410782bd25be215442887f511aa082410594751c8a0be41818e411cc60d7ca4286c29b1b01046e0930f1bf6083c15e8e3b1ca238f472485fd0072082c3f988531c9a363272ac0610119393671e8e491ca201046e084851c9a392e0218195274d38f6020939d1b813636205843b087a112c72594131b1935ae0a78080916b157498b447380c210da18ec09b0c5611ca020d493261e37ec01a820f057a526472e94a10fd61fcc3f8881b0f9e235408e811b29465294731831d1c8a1d2c17d8e410296010472c431da92e524ca4c8e5d29421fac40d87f111aa083c15e930f1bf600d43f987cf023a046ca5194a51cc63954730946d0fde230471d949d1ad60f941ed83e9073a0edc328879b295239041778e3d05461a8c3508131063a20a462e866b116952a6a4994991cba528410782bd261e37ec01a87f30f9e046ca4e83e507ce0d1c6415497a926526472e94a10fd6206c3f888d5041e0af49878dfb006a1fcc3e7811d0236528ca528e631caa3984a3687ef118238eca4e94a91c8a0edc32b9279292e3922a54d49d041e0af417d82f31c8238f41a382a6a94b52740ea820f057a521436286c3076e1e441b08e4507de390442082e9105238f468182a69cab4c3c6fd80352926083c15e94991cba52843f987cf02360474a4e83e50e8e010472c814b1c820bec722839d076e32c2020d4a51b1a528ca49820f057a4c3c6fd803529323974a5087f30f9e04740bb88530fd622040208e4925be16842a98e51090a39342ae86c91caa1a6c27b54a5a61e37ec01a9493041e0af4a4c8e5d29421fcc3e7811b023a1fac40d949d028e390417d82ef1c8a38f4364839d0d360aa2a51d30f1bf600d4a49820f057a526472e94a10fe61f3c08d85fd1c9251942088d8d08ba052472c54a19c764c3c6fd803503da083c15e820b11d617f47318e4928ca528a71dd30f1bf60f94a3a94771c8a38ec1348e6129371d340cc83d4a9334c3c6fd81ed07d252847319499293623aaa4cd4a11cc652149878dfb0bf6524c01a820f057a1fcc3f887cf11aa5262a50d493261e37ec01a820f057a527c6c694a30fe61f3c08e811b02fa051ca5054a39b1a4c3c6fd8035041e0af41f394a3294a515c11d836f1c81529e22e8622a94b4c3c6fd85f71cc251d4722874927f1528e9878dfb041e0af4105820928ea08eca50ce4505f63902a4fc3e928f1526608e86c50e2a5262a44c177291152769878dfb07d23024a4dd4771c7609a4a418e60a93305dc1f2817d07aa3912a4bc4931ca1525635586c8a90b1a7ca428e3ca92703dc07a8e55291e38f2a48c78b1205523e1f283e7291b043c35b82baa91718c432e54898e2a0f52a43c45d082152161f283e70d361a7415d810f1ca9520e34a828ea567012c959546d8c5251b471d548191821942a3fc003000a095494e82a8a8eb4c3c6fd826d04ce51d2a3ec819117551ee40a87d6a8f303bc146547787ca0fa4a3554759cc238ec9eec3e507d24f72a39c69f01ea51cc153882110361f3c46982118422046aa39c34b069a046c9c686c2a8e3064c1e7546f8d5a0ad2a36c3e507d21894313826501563932a30c19524ed4b0e9618208a8bf182c21b4bdd8d4a03f427a445f820a04a2020c45f0081083e5ee8e3d28be083a627c8d50fe12f760228dfb07ce5184107c3e707d2083c62783e518d62f741218e3b28d7028c12e54698d9a519e2f18620a8cb1184020420f87ce0d9c1078e4128ca0d141a58a8aa8cb29741a38b60a8c70f9c1b3420fa8be38f41f3820f1bf651861609460841f517c71e83e7041e398c1629460841f517c71e83e7041e3704161946186ce3902a2fc3e507ce0ad415994270d5a00546e0929b1cc60b946fd450b8a72142aa2ec8271079289e3cd93ca943f289c50f8ceb099e289250fc4e30996287a513ca2719da1334680545ba7aa081a358c6b50d611cae37e872aa8b3418c8fe82e521a9515e01a8202a8ab1e8c9d2545383d21742254c0c509514f1623b93c4a5f7020497d8208a54f073c08692a6818f031c064802aa8a34ecc1f954478dca0cea9f9c1e90cb14d660f084cd27e5142e09986d90a154c2e2fe840c9067056c1d5883327c1357605181f926151f6e0eb815d0afa1f6c2df4d03869e04c436d831c95af14e469e4ab59a062b6c55a853515ad340e68193591ab92b66a238ad295672acc29e8ad88e5b1924396544f827e14aa67dc1dd02a92acea278cfb0a7e2acaa27c5310a662ada56cc53b0a5e2b62a26c6d90ddd512e29f8d1aa6674ccc686410d821a04240e754498a7a33d2a23c53b1561293e2c28587166d28eea238a4f097e28eaa23c4d9098634e2a22c3e502d2073a9ffc0d50ce64ffaa03c2610cee501aa21c67f01ae12e2a20c04b025150fe417883ea87b028c319826084f74c8413d535f87964d7a9d5c1e3275550ee25f84d909a2287aa1cc16926cd50de35686cc906720cc0c048c78fd2231a0d3c1d30f8e1f7c0d35435a5320392a19c03b016150c60298222a85f01d40aa542d8c76098aa15c6fb0e5550a601e8088a84f040c1595425827e14a2a11c403080215baa10c1690335507e0b781cea83b1dbc3b9941b8ae650660df87fc90671f7c4194809837e15ca3d7c7af1011505e34d87e6a70b16d425c81cf084e4e12a0ac1e727bd) (ReplayFast.packedGroup 6 0x7bc1ed83e707d21fac3f987cf10a6047496f817b02f22d7c1ce8c8918be0c5c150821d04361f9c3d3862508d6030ca5b809d1ada1f5a5afc04107ca0f9c1f48b5e98a301041f283e707d23142635c04107ca0f9c1f494771b8e31461ba8b5f9906317410a8b82960f1fcc42992de90470f945838dcb058e31bc1ba8822960f0f9416f8c6f18e20e6c5f34a9b89263a6a46cd4771cd1208ea3b8dc6903b211c474480586ea314440e8c6a80af025c02b8e0f1c0a0f9c402882305360e6464448239c1e0f9465083ad17fd20161f280571c1e025c7028e1515362014a3b8e0106ea0f9c635804107d2314440ec21516bd201670288231b7a367c70482ff1c6a17e402182bd1c1e1dfc1f2877706ea2014079881d024a06543a98cb0903b0f943918e2d032a2c1c1db8ca0900b0dd434f82a91042207440d8887100a234c36287150e421c8c7188e2d032a35a49ab8e1d041e154c2ae84f71c49208e15e8e0f1c0a06e40e08113061a23640bb819b104651dc700826b1c621d1c76248239a361c5478083751d6a1b223f2c2a910461f9275ac03701ea3ad2762c03701ea4f7470086c906ea3ad634d939b0551346e07a8d1b1c624f743a38e010d920dd434d83c50552206c41b4d1b81ea346c75a86250c523b1275ac5f51d6938863cb83f296832f4c10a8b4091b3383c1f294771c020dd446c8b07076632826b4c3e51ad22c2c1da8b009ad30f941d983bf194923661f28bfe91af15746c1850280af025c70a8a9b1c123814a3183e5057a0be417d8dbd1c6a03d401b869f00ae235c3e7811d02ee23641ea40578bf200dc1f286c50e2a0f540bb8199023a38b43e6885100ae4b7a46cce350d3e17e401b80f5057a0e5c1fa8d6900820f6c38a86c528ee234c46b88d91c02206c3e78853054e0aa408e811b25be04c41bc81d1001e1ecc3ec818100af1244710400f83de025402b800ea59f0c0c1e94f6780863c1608281249e033804a5b8ed58bce1b22762d4b71c013b063a38c99a9721b2254dce0500820c4c1f38a9b19120d8464c4a9b80820c4c1f38a9a8f6b1ed442a4eb5806e0f9496f8855109e1f44460811d0cae0edc1d58ca09b3f51dc7004d8d90a64b3204bc097261e504a68dc4931c41156e3fb8220812f523c14c8041012e175c2fe85fb0bee3c0468d8f151e220af417782f305ea4f7475c8ed91bae39c411a80350ab6099ca2b87eb0fe622043e784f50236141c0a581471e0a367c231854c812f025c6c64e7f802a008405a4db98c52194a6d5c01b0169360e00a8b7d804202ca149c3b716f9025e14980968ab703cc7b3429387ce23e204bc55b052636ac6c18039291e0f941f38db91ae23b1476080f7012e3b5435682b5057a0bcc1048eb50fe61f3c429811d25be05f42498ecd28763b4204bc2e5012e08226efcbb1176a14cc5334db987ce0dba6c1c0db008203bc6c18ddf00a6112ca524dab808208dc6d580ef1b0536ae02082371b720b946d54db981de0f9c6cb8db905de0da26d5c041046e00e4a478b57041603bc6b280971b552d5ea3b8041046e0fa4077828f1b1e1a541348db48ab70a4ca478299008235d47808dd7006a2d5c6c692d5259e025c10482371cfd025e34e80f707f601040f783db0fd61fcc3f888810f9e235427a84f72592046c36186c50a721b6409986fb0b0605740e8878b0de62a7c4738053107606c43d380970ab54b3e06d8035259e010296ac0db05322d5c01a80411a363c541778eb9259f08d410487f30f7e2fec73fc0ef1b3d2fee029814700f52d5e15e82e51a351b0634e92d48527523c02083e507ce4a24a4b94270d36179c15e82ed05e239fc7808f151d723b64a5b83fb046a39c413382050fd61fcc3f887ef0f7e2354460949f1b3e00c43608ed904ce3c541f482930d021a549678f108d83010402987f707ca0f9c06d807b16ae2fec1a3836117da0e7c3604bfb808207bc1f283e717de2fec127c21d049e1f9a5abc04107d2087c1a38b56a59f1c8431486509cff0f9c1f2942705da0af41f480391cfe23643fa820928f252ca73fc3e707ca509c17882ed057a525c2f3869b0bc6040c14c8043296e52b436294bb1cde1c8c9678e7ea9770f9ca5d88f91d6952ee01c88e30fe6214c206843b28cd52e62f38662a95b00e402094ad046a08243f9885329621032a5bc3e507d2097aa5ac043259d52ce0208235046e365aa58c43b0c414bb69768652a95f052c08d4885910a11c2a56c3e71daa4a2474454ab84124f5420554a9832602e27b3c0f707ca0f9ca4782bb0d5a3d9aa52c033081a4cd403f54a3869e0d845f754a18bc2198aa4ec5e10cb9526636485e70cb9525e1f283e72927040c15d548582665134a3ad2bd02a151b639186c4a89718c498f543b8e8e1b22a09c3e711f20dbc70452fb8aba13f295ac0550101398e01a814704764bea730c5e70d953976008801d025139669cb82089b83214c2064d1b87ca0f9c78a946f1d2109961f283e90c7a02ac1324abb9a363464a258aba808337040204e518c5611c2726c7a70fd6082268dc5071a3614c429c8abc9c9314fc6ac4e4590b22172720c5fb059e082271ec9d706922762675d43b24fe33ac2618a249b830f9c1f49360841f18c498b404180823704107939d1c9138ee2fb820b25da4ad26fdc01b016536361f4828c841f363472e820f0922))) (q (q (ReplayFast.packedGroup 6 0x4fa244ac543112a21326e7c79d261a09ee062866d04f5371e6e383f29b971e6c1f64dc7a69a210a640c539190137062d985b11b3d36f6355936e9b3f041427f4d9188064cea6c6c03f041935a617282089a3718c423d443380c210ca658c36107e6328642088e10de5322638881730725320e35186fd055131b61e4936698d703d434f82d102364d0c1544c5d821a4d9262ac37304c5221e3e78887023614e427a4c5380b208823f1c60d0fc53146305843497e722043e54bd386fe098a5bbc7050ad915562aa8d0e96bf18cc3314b578c661982577c6e30be12a6e318847e92bf2ae429f8d10928f18f424048d984fe08ba45bc59902d6168a411c37f057120161e582b88ff30b3c82b47e3863e08c23eec6e7289d1ebe01c820a8d4303f416382a902f705ec105424b8d42175c10287eb1006206c12546a1854a51fc40f87f104050f4e17a94368633008405c42a18412088c3fc87ec853f1aac13cc55d26ed092e15282a30bba003412a421787561b1208cc5fd007205e2061c3e52935027604e80c30232375a0bdc81b0fd5046602b80971d2203d4166804107ca05ec1898eb9042e046434f82a11e2a0bec6374217812e3a44020817b06263ae4a3b8e7101ea0b341f283e918a6317417d82a11e2a17ec1f4895f07ca317401a804117ae09e41258249042d04660bd94771ce201041f2821504f23c5417d811918dd09e601a85fb04f208220bdd47702f639c2061c09d00ae025c061421783de085c10c87e2849f0bec9a8421b86160f3a07dc1d527ed030ea3b80c31b8e51dc73480f5059a17f401c804103de086c73680fb1d0a1a7c13c824f11d509e61f287f30fe21f3c46a811d29121b12127d4770bfa00e41f48e75051e0a3434a8b571d0608242498d8d0fe5086e02083e7062608d45bb40fb87ce0bec1b440c38bfa00e402080c301f6372c75882e5293e364411b82090fe63704a4f8d9108963a6a07dc0c3049e03ec1cb8279018603ec10d83e904d2520c7c3427981ea17f401c83f5008207bc1f283e90d3e09e4475820902f6085c10c821518ba092412587e284f31a7c07a87eb0fe61fc440d87cf10a6235415382a91162046c20692df0d8a1b0c189831906f207442a0858b0f16060437988e10fb9093e07d8df50d3e05ec1278ddb043609a46f8824d8d2a4c5210dc17b00820f941f48bff17ae0a7c126821a849f17f401c804107ca18ac12792df091a122c6f8949b1bd9093e2fe803907ea07bc42588550fce1fd410c820881f70b3c1668df4818717f401c83e5018603ec6e58279057a093c6f6848b25be21543fa83d304d20f443a48df084f301041f283e902f60c4c6e782fb18de314c08cc24317cd03ee04d85fd007201041f283e901f6046416680f502f60c4c10d8c5305f63b443a483d502ee066408e8ecd0f9a122c42892de843717f401c83f503de085410d8e4c82f70f941f383e9190631541218bf2823317f401c804107ca3ab43a483d107aa0af417d81991d123aa411a848b160e082207dc5fd007209a424692df10aa1fd410582bd059a093c13c40c3818617f401c8e971bb60b3407a80fb1e7e09a410587f310a64b7c2498f3081f717f401c804107ca1d241e883d505f605dc3508ebc8187029407d817b1be23ab42fe803907d20b343d780c301ea0fd43f587f302321f3c17d83cd02363b440a38db50faf00ec05c47af81ea0b342fe803900820f941e883d505f605dc76886a1823a08d4961417b8e92058a07dc5fd007209a40bd8dcb07a61fac3f9888110a64b7c24b8ded03321d2c2d085530aba378c07e80fa87a717f401c83e704160af416083691b9d05ee13485fd00720fd40bd824f04f20b3410581190fd509e62fe803907ce3aa424b92df10aa1fd410582d906d23a22127c3e503321d2c1e9417b84d217f401c82bd05f6082c3f587f31102214c96f8493092e05ec02083e71d523b341898bf282f706643a585a10aa615747a380f71d3603ee35284f6813b015c04b809d1d1a3b646e980390bfa0b340bc87f310a603ec776840f09263b8207dc0390bfa3a346e982cd02f21fac1fa93dd1cde03ec08cc04103de0f941f383e918da31bc62982a1049d03ee1f3836f060d027602b8097013a03ec04b8e91058e01041f283e707d251dc4028e7081f7375c01a8e91058e35d4183830d0fae1ebc78885f704da05e43f587f30fe21fbc401881b0f9e23042358839067a03d402083db06ea18a40bd82a90546094412a871d0e321a8418b821504f209dc04c88b7023206c40e880fa8f5f03d401a804103de0f941f383e927ba39c4133837502c6251c5f68bd31dee086c04d87af26ad1f5e6eb83e50372070438a87d71e224f743a38e711e16066c133837502fa2bba3ebc035058e35d42fb826d02f21fac3f887ef1006206c41c88c102f611aea3b8e7087830524040417b81ea01041ed83750c52094412a82a907860f14151865104f209dc04c86a10d461e6c0bd83172609027601c85fd10460af418681790fe6214c04e83c125be2a6c7568ec11b9606e40e08ea9033605f457a43c184ce2362149c00d0551058e318866281f70dd441c83c103b61e441f98845107a06c43f480fb01321bec0b14119857a0f94149811882f30fa4061409d857a17f401c83e918d6314404e80c38412082c5ab828c813b03d415e83f50082) (ReplayFast.packedGroup 6 0x552e1d68b7c8a1b1b6428645df8bbe1b12aa4c5910ae5551e47b93d72855055e08b8156aa8b00e496f5299a532407aaa1c387039d550636d834f0de554fe61e8585183d54f629f8c3aaa77141c2a744218c0a1082a9cc155257a1bbaa9bc13f067154d601c8208aa67156c3f55531803a0222a97c3cb0ea9067601c819caa5b00c401c8fcea90352043f75299a476110492740e183c214ec209929901c1314e3028c52aa2b06d4294550d836a1962a2dd193233611047ea4c418a82240a5d2d50d1881067e0859514833b516ca70418589962d3a0c1c4bf1749055e0c1819d0309054e0ab819f02a554ae1728e24aa530004205552780ce08c2a92c535159554260509508aa47344c3248d16aa435484a91844f08923e92a91d0f5089a3eaaa90cfaf2222112c87c5517aa2e354aa8fc17307295476035822eaa07019ca814d0380a64cd2526c79703b6340a51cca39149a12fc518551b83b6546665083eea8bb3eaca2e90f4aa2f2b4429f8d4c8a2f01a428b8436aa2b0e0415c4ad9a8922b62a89c1dd0a7e1b6c0988795082622ac0a8c7d31052238418d815105a21bba3edc53f0fb5544629f8c44aa1f1e540ee853f082537ee0088dfaa9f712fca7d550d8a7e14e461f4c41950e311c2998c40aa170044a805509831202c2a83c48d11e1048e0218122aa0b4b6c207485f8ff6217c97f5503864a08c2881d1032a063e9421f8fa6aa07111c22690f0a77b14e49de4b7d83c62df2a80c0a1031202e2881cfaf21f21104881545d88824402681cd0328ba0fbaa7fc02f1f4953f61c18262a9f7076c29f8b7ca9f3066405b54f7a7164c4444f4b7d8f3a4f9c44f412383262df40914505821a141244ec89d082553d636d86f2a9e753cc87d848f21e553ce246849722154cd60199334a9e3116c0308c50a66b01fc99a88f09193238446454ef8d7e0d548ef54ed814602d2a42c6db104e521299dd33b00fd53ae13a92c2a9d31a7c07a82a895bf2e4c1df8adea9cf09d411054e581ea52baa42c8dd0ddd1a8635286a098bb36f462e547385ba51ca98ec5392909074e0e9931c97f708e45fd46c185c61b02731c2d91cc51cb63c6872ca733137c9cc5457806a515aa31c2ff28c5512629f9448a7d703149f553d382c24f4aa70c5fd29c14ed60f393b491db07c447648eb83da23aa44fc79d113d538e0669300a52716c494954e18072102aa6fc3d107b205a41ca54dd808e4e9a712c5fd1c49536e5cf84cd174553662fc94d7889a1032a6ac55d09014d8e030845926c550963739424a9a7118c9c354d18c0e18243c454cf8d5a0bbc36648d98c1a236218dc6db0635532e2c99414943f532c50f54cd82d615c2914c1e70b95404616c82dd1f69402e805844b088a48a2805d011087a402aa65d4cb299a13242708d36a99b532c51b84c71499532e26f84dd098a28e293fc065039d28ae93f8a2b145e13246834a2b89be131451554c9a992137c26e84d114615326a648a4d09a628baa64c4e109aa3472255c0c50cda12aa916c1e50192073a3fcc7f9059a0b948e647f98ff2423a8ddd22d059e46eaa63c6b1057127262da80cd039d247e0ed8150923b247448f85f09387270c29989c8a98b531424b848d242d5316906848f2411530e33b85f0a983173c0d981b70ae61dec3fe48fd8f3a23f2a5fc6ad0d91389601c8e24a97b028c131541f8b62507aa5dcb4b00e627f29f2c1d527c952e61a4834715b552de4598847274152ce01a82e51a6152be34f82a6a95b0b941688e06a93f4ca479d549b8a122f72a4bc40b11e200e46c5548f81ea0b345bd54898d5a1b2aa41c2d9167951fe0c98c8ca8f34d3c08e430186020112445c88b11b9515e16c82088fb71e543ed544f85f60dc2a1dd43b1c0e0b7c747543b859a0b24708541384fe09729fbc00108194fa62608bac9d1b16cc2da8e8ca7c31d2432f539b83264f329c6c0f7295d315640d81f30fce0aa43128c54a6df0bf49634c4f989e082208dc03502354d9e42788c10c9d4d3617f9343832a049a6edc2ed1bb54cee3fb87b6a61b0bb408192d5808604a272cc0391cb14b0e05182609f0f18cc4524e9b83263a6a7a3cf4705820b4c7474f479d6e0b1c7454c8189161552549ca9319022a52549c5310a7e2a4a798c05f1e0300ec97c4ef7863e0ad2776c27f05193b862d885b526513b461a98ecd82a21f541f74ec58042004c0924ebd8d3a1b0a75ac2bd024d3ab615e81288747127472442178746085a754c81b054937c60bb8df09c03065c2d785b11c013a6e17c83d89d2f18cc1314e8d9bfa1c0470d4e8983c61e741f99311271513be3d384ef0fcd3a162d785b30a913a0e3fb82229cdf16cc2da8e5b0e023c92736c7491dd539a6356810305ea0ae23d7c5fd0f5d208e35688229c9b16bc2d887470b3d392602c8605083934c634e8dd72591320e29f8d3095af077454bc7950b7e227654b86f2894f1b6437988e711ba223c3f484a70a1920d629f8ad6801f1a7c3e885f907ea0b4445880f50d8a1b0c0e8815d19060aa415385830ab20eac098889d114220a441a87c31a06003c9f04e358b5e16cc2d885391c911eb63d688509c5b09d406d828c9c4b4b7c9ea87ae9c3b16c42da8e05815618f42414e018e9616726f8c7150b3937b62d985b11b21378e01c945b25bd376e08181289baf4e343624dd3818a)) (q (ReplayFast.packedGroup 6 0x5bc54d802126ca05c2308c611045957b6af695aeabef45647ff823721d12dd65c28b9b06922dd2531cb8517360d8453155578a7e555aaf4d5e92b5d57d65338bb90a7e2ed2af9cc0311fa3062af8c2ef067557be5a18a5b06c22d4a98dd5ef21b64c6c7d955efabde4c6c11a8fc4abdf3fcc11b914ca63708ec11c90a8975f45bc98d901e83072ebc0c18bc6830b06145a44ca39746132c5cf4af795ee328aaf6c8d12b554edeaf493b6aaf755ec67155eb98123a2461b55e991a21a1a728c09b1ca1579e6048af5073a2ffa8a7c23b046e453a855c239215557966898d11099634129cbc7af0bfa00e49cb55dbabb60dba3c2c6070f0e1dec3c2878126a529965328ba706c22e1aaf1c05300aa427aaf0c0f716f5577e3d793d529c1577618795db863e0c32aecd015090a124c80b55d7890a45b2aead115091a441aae9d14d04d2449a97ec23725f9574634f86c4ab9f124ca7755c38a56152a18cc0150631563e34e86c490cb2194238527d846e570a8a4c7870ef61e143c093532ad927167f790d7046e452a4d1c39d2b1d266693e8ce0932b14d44ca899709ae266229ac53509a213744d145359342134c4e2452f8a5e14d429d8bbc996b57248a44aaf996a0d7455755c9ab9e57247d555cf847208ec8515149a292435411b8fecab9b0dbc174955aab9719dc98b9594ab9308d47e04ced897e33b2ae3d5c70a7614f453755c794d615045e455c586922a6297ec05325f9570e02985f725f9570681b814721ad4bf601892fd0411488e1339222ab7f01540299168943b00dc96e46b78d6e28727c9c0351f2556f62fb8208a8b70c1c3a5830a9c7700d471d524d8bea491a651cca31629459e7e582691f41296602a805322cd14de29b924c94a729645295299a8b64a64134945c9947328c1d38c0cab7715f4687558f82b603ea643c34f190d51d61a79474902b20546e94a5394a6563aadcc39d07662ff2ad3c7972b4e0fcaadbc3a7193d56d636c9518ab67005c01180b8a49b2ac49268cf4a4fb49f468054b983b6248264dd4b919360d8454e55b18bfa340a56ccad928922b3aad7c79b07e556b62fe819caaf7132c66e46878f361a1a9f3d3e727414c46668957b154d23264648682a42f078c584c79d08264c449d54af7a42e2c241cd8af6ab571e6c34155a99a8214cc56955878f361a0c46893b6a42f0ecc1ce8c00906b20d4ac38acea41b0ecc1ce8a76996732cc2488487241132ce90b84852419296652981db03aa296259ccb39073e0edc5844b3999660e7459c4c9ba972326a1bdc9e114350c6e18d81a506f5569e40e86f0941f016411149e193c2278c1d58a0e8e57191c39549e1873e0edc4f055a5898634daad1c2df211d53ee1b094faaa2b078c209489d8f2a1b64298889c9c7b063c0f54a1d821e140a50ccceb14562872506d5150cb1282636d83492a31108602c8420811300ec04449df93be38f41b0834f1411277e50c89df068e2832ad0c6bf148d4e660d985ce81c31e5403a84df273206ac070544995b251242a08cf2ab3f005c01180b2ab3b1c941e2559b8a9a514aab1c77b0f02558a99cc589267156663cb83ee99b72c5465183ab19b52c0e1cf8b02ab2f1ab415b5595819a12d23d8c3750f61335e3ca879719ad54663cb9518ab27032403655258bea124c681551b8f2e546a529c1e303ae0774529524d8a7233ba29bd24d0a6e15046a0524daa4a2b4a805d00b203648dc220924cab2350945595087819204ec0364ab5a10e4234246907e95672acc55a46f5aaca1bd2ac7caab03a22c52a77c5f52669536e1d894ee93df028404f81ce93db536c4f784bf13d90ace08583810565563603284348c6f18dc1304bc18b0e2e82297cbc90a5e2f02ac5c0a9039d56260c380b8ab0f14c456555858022006c05c55838c9a49c2a24d4491a9d54f609f953d0675560602180b900420492abfccc5197a12f465b557d837e0e52abdc53f199955e62cb945491531afc3ca88a8911f223c422415182621b6c0a84ca190ea211247bc797076e328447b489b8b5a4f4c37f889aa8eb04c436d947486a70d4c63e5577866e0cd409d822eaaeb0e7c5f65573aae60cea489c913186d0ef63c581d7077955ce0de8394aae305a41e382ad072155be0fb81fb066922e631b92c2877b0ef42c486bf115322a42df489b913622e2303c6070c3955b6303861aaad718b433054c38cf6530aab4c019004a02e2766d2ad0249045e1a98116875f30ec5408541182d045e0ed8117075e3b329fad3f507dd559e0218124aacb100c1ff8522aa7b07ec20186b70be1244ea9e8a809223244448985f092b3255c4ac85f0a7d7062c05c535b80d20cea3aec53d186d1bd694b85288de31bd43ae86f081b303640e748ab8d7e2eea454c8ab1152238446286ef0ec64d6a09cc5290272148a439d3d310e64faaab1c575037a14aaab0cd15097a34a299cd3390e55304e6099561185a12f4611556189a2131460e555faabe0d841aa8a72aabf29e41ad8be0982b0edc57b4c139832305425f8c12a77716549dd5475a8ea1bbaaaec5450ba1556e09f833aa9b716dc26c94daaab32bd408b8be68ff31fe488b903505a24312aabc533178155562e781b30ae1554e0f289c8a9ef16241db94f6827304e42815551855a31b2aa7c1bd06755536098831a82df15cc2b6816f26c9) (ReplayFast.packedGroup 6 0x104478b403f80d610ec01f8d810b4a112c224843d0922124c2428dbb1ef23cb47c18f891e86182ca7884ad08e618c410785150ac21e2434987410cb901ae01f806b1bee16a42d592791e2e00dc2488493090a3e0c7c48f430c6222d47b480f709e62164428840d0bfa3b32236c09f014a1ff2076c5ad0b52189c236408d80fe1f0443f403f811a3c5c0358df709ce36ec017803f0b5a169c076886110b61f0443d84e50d02188c9c1845d08aa39949878f791e5a38dc0a48237256903b62738dbb011a3c5c01f85ad0b5603b401f85ab270e1884732860b25fe3cb2273c08d28ca3c5a046c03f00d637dc2d685ab0b4e02347bc88491096214442687a9112e21e42a184e7029236ec74380db0076021a046c08d007e16b42d5845708c63cb46dd805508361ea442594e11d9b4c3c71b408d9d9a02347bc4ecd807e01ac6fb85ad0b56169c4248851109a225c43c854309ce052406d808f1b7502360358df7007e02347b480370b5a169c204884b109a1ea443c84e50d0216ac7668f2d0a2233ba766c5ad0b5610642ff861e811b00dc204933f1d5100fe0358df708763b3478b80370896112421e8dbb1ef23cb4305806108e614447b48ea910b2214496f85fd1c6e00fc0464ecd88761042754c5a90b5603dc27940ed88aa03b266ec5a90b4e35122c7c7a30b9103b67968055083501ae035939d1e2d01ae2d685ab261e38dc2fe80ed1b7633740358f2d00aa106c3d4884b0b1e23c2675c193274d01ae035858f890a33ac7a1406ba61e38dc0768dbb0b1e399403583ff03ee33742d685a929c2212c42b888100863aa40158093014a11bc7a14ea98b5216ac079810509e63da2675c4911c963e0a076cceb01da00f49878e370b5a169ca70884b109a1ea443c84e701b6021c743c5ad0b56013c030841b1e5903b601e8d810b4a124424984851f063e247a181950c62029498f80b3019a03b47664ceb889210f47bc93631e59163e66e82370bfa33ac06d858f1d0e06722c7ccdd1d0e52ac15e858e9d0f124475480b68b1f17f401985a90b4e102c42888a302463bc41dc826707763a1c2c78c8d1d5306547c14ceb8bfa337411b805325fa4cd415e849126863e0a66ec44b089e3c5c9598f788ca31a94153424b8e4217cc3284203846a0c4c101824b0fd617747544a19943233ac67084cd19b9200640088e8ac331504aa049478156251a30bc06b0c2d585eb0b8d1109be137451694e31a25585eb0a8d1309c228b49d280cd0ee612e2b0ac7a30ce6173c0db84b8a4f7005c01180b4846749ec11946178c2e10d2b09c6e30a5150b61c2942cac231784310560f8d620ad2b06c9bf137a1afc4b346b38d661abc3c4560b9a2e31dc35f8d14ac130bdc022560790f6213ab02c6a90d4e1e221c9c70f0c7a0e4ab01c3b5251d4d5608f8121019d3b2e06293549d933b2c76481ceac031e740f183f31082238436c86f2a7cf1e6c0f184dd27cd57fe1f981ab10821f4ca0347d586ba1f52073c1df01cd514636c85390de54b6621192d9285f071425c40e7a8a2039a3eac07319f61f549d0450d826614e4286540783b250ba532c79914c94e1621194428d131d9c3444a6583c2138c209493b86c24e82287c50f019a19cc3fe94e3015e299410685b50ce657fc3cf8695082224ea532c6130c41143e06694e307fe19cc3fe85b50f3e55e40f28423084a1a5422d845508ae0a2c64780ad015e4c3ca03935f127657fc28785e70bd61ba494a93848a1f1b4c9878417250e4c5c0e79293025e13b43578c850a1e1ba4194931b196a24744e28a650926248aaffc79f11f61e24382931692771dfc04e819503261d52287c92d126224bc1cd850e911f07fc139450f926224ec49e93ab111e143aad4c51d00d210da6ebc5f911621a7c6eb554d88761044805547da9a2186a455c8ab17713286650928e87c716b41f1866d28fa09f2072d45101c955260ef95a698e31aac27e4c6f8bc6186a1d0c3a118de2f9c1cc8bfe98df0eb41cd8c6e874330241d08c70944f133c513553780c2022aa8ec35f2b4d536631c847a898f19a4263868890eb186405d481786e24b4a254cdd3095221d440b54d784f64eaa8e0c5e10c39336e07b80f52381183e1ff860e96732ce466d54b3805e535aa1cc5fb29652fee0178bfa8d8317cc3604f67832a3d9a926c6412499335e3c98cd6a7771c14aa452a7869e55328f0c03329b1458e38293ba99831b9ca9b4c8f8c2e5472277c3cb28710fee1fd84ee990b0ffc95347e583e61f92443c0f7110d2dd60ea95a6868b2dd41a2834d06be3212297c52f172d0d16647834519712e961ae835f15a529968b1823521f1183e30785f0924729945d2892319812e961af836315452afe32789c3a5b6101a4e0c64f10f222fa4acc48923c1248e1ae8abe924320d4ad48d4e923b24744e18922923b247449085391381247629f853112391d76540875d182d254e5d28a80922317c448889590a66254aadccc1d1846132c612553d847a1ffc4205283980a56e45794d37aa7a4b1225ecd37250612f42628d08abfb132c694853f158157ee0ed95ecabf3108ca124d398a7234e269bd2831a3a12f694184d1097a34daae3c5810b0e3512a55c5fd007252aa0c2c18516a14fa665e83b3164d328e01b80392069060e0c18ca309ae4fa256dd5c7172d05c61af8ada82df)))) (q (q (q (ReplayFast.packedGroup 6 0x3c0e2168620948706fc25785748d73149429181c50f0212e2294ccdd1f1214a435c43efa7b20fba35cc0011486149c0da86590f46148c35c84231e0514a600087710b924cc42d0800114861e8432c81b51f1214a429386e30d72108c3104a439f12000466e8a430b5a16a429484231a4514a62d685a91e5a06d40db85290f0212e46914f2d8cb21dc43b98529285e1ae278fc3b701f5290e79685a9000233745218f1f147e13546874f2d8b5233c278fc5a527e607a43b987770f42172c08686b90b4213fc28184b70972179c28e9287039d3c0e216861a948700042d481b70cb21e8c67886b9019a290a6f9c4b3096a1e046d6c1c50a5536063828574901319ccab64787896612d43bd88088adf15b42b7877b28311b760b986dc80031e1c2d485a71a8a1e1c2d685a71a4a00043c38d810b4e36b425983ff136e359a6d6c67300021e1c6c08dad0b4e33cc6a684d31a2136b62d685a90b4e34944db8d451372108c6b3956309f6530a6c0c78711ef16ac2d38d3c8f0f23dc2d587871a1935e63d08d788f0f1e1c47b885d000216ac22b84b32b2a35f63398a3d09b634fa3c3c8f7000216b42d58d7d0b8a343469085c70f0e12da6bec8f71f1200046be941d298135f647b885c9af316449cc93ba9acf12cc3fe8511085a06fc38485749963558c25948f78a8a14b447b8cb09997356c5d94a43947e13846a349e59ab62e82384c7090e1a17c247bca43000214b43b485ad0346332c2c885931ace35e44f28cc5158234ac47b8b289af31da40d18ab9197a345c47b8b2693cb16b40008a431996359c2a285930b2217142968769034613543c384b7142a276c52389e511ef0d8447b47878b4a1dec3c3867328f9359e6948d1509a613546a98f431489290e2968545196200046bc85ad09a613546c08d7d0b9e4e940db8a43153719cc3fe40018a5a00046b38a9b0a8a35e46d68cb1996233d26d6c5ad09a613546b28d81946a51546934d7d8ee61e8c521861b019a37ca658c76903461d845588cb1196d35e62d68d0519be345455c8cbd2c2e0d842168d790c3601d4a2a8a2c95372a6c2d38d109537359c6be8491092a521c78980a51536083c3188d75080236026d1c5fb0e460b84ac74d7da90e00046b384011e1a124c7bf8631041e4c7c6be8d818b4a169c4db8f2c9acf14b43b481a30ec216ac6a08cc919622b2a6b2c6230c42182cb0a4ccb8a5a1da42d481a30ec235245668cb11995356e03c8d5a8d271da40d1876106c21bcc40e95ae8a8f033425c404b809621b2000c6930a8e115c42e800129c614b42d58a3d1a822ec456580731ab70d8c6bc485d8b5a16ac69040018a8e356c2ae8463290e115c21d85ad0b5600047818dad1e3e00cc02a841b0f52212c9a493151ec5000601f854708ae118ca43843b1aca000442e885910fd359677a8d651b4500062d685ab0832106c2e9800100aa36046d04d65806617e46c04d5b8d263e22524c5ad0b56169c68c8d2f19f2134c26a8d5b29c629222a3c6930b5a16ac69086930a8e37dc2d58d650ce633bc2698d3e9acb16ac25c80cd0b8f33bc26a8a3c8a8f1a4c95d85470ac61574349803f0b4a171c20892bf095e182c28b8473039e35d46b380331ac94afe3058430a577584498b4df38c1612e26bcc769034606b43b092be895b1e04256852a8d271a4c95d93168d7316b42d48d228d274aec2ae85610ac64d8cb0d84792c3a15142e385c50b22164c200803f0b4a1a4c0138aef0d7200b401e8d6728fa19cc3c44d678bf235e46b2844b1b011ae60138aef252e049429581030c161ae2349c03f0bf210042d28df309263c5c3498037081a13546b386631afd359ea3e86730f12146457789c9120d1a4e2d28d670d2651f278bc84b110221fc3318f629be7100401f85a51be64b3466f899b109610f4577888110fe35e478f84ad0f1137ce2d28d6728fa266c3398f168d27359c2d284931be61a4c28a8aef29c6567ab0ed363080a169c68884932c3a169c1f28d7f27ba025c6b68d6f1956030c1ba8d72ac3b100495d85a7136e4d8c68884932c3615742d2961d1e5a3d8ab0ec4012576169c9b1803f1a22124c2b0887f11121f44b0e961f0b4605dc0cc81951dde37cc01b82e32591587e43f888111a617e42ae87152526563c15e961f08761542b0fc5f90b4e33cc6c08463006600dc0938d84ac3b169c4db8aef0b4a1a4c32e874129a21872b0dd2bb263d1ae635c85f0804f005c01381248a6b14d44cb53638aba4d8c2d685a71a4a14b401f87611a9e154421d8423159e1f7464a8903290e16ac7818ef510fe391497f53638ac216942a285c5082235d4a688620a5774d8c23b92bb29ab16b42d38d24a6c7337495dc5452c214ad6288855d29aa179c27e4f898b5216ac69d446f8b5a16a42374f8390f6216a7bcc5ad0b52026c31584749a6716b42d485ab0b4e35642118d329ed31e849f94f438ce612da796c6610cc619cc3cf87051e2f1e24577c6df15dd3bc63d085c890cf21e44334ecd814a4b92743c01d02493996211846499d7010c6754e37814a02d26fbc5ab1a1911be42d87a910d2212c2378003081536ee0ca93cc9b03103499f887f8b5216ac34e84f090c303bc95d484980be2362272c5a90b4e1392273c0a5005501ae2d485ab0d3a01ac20744e58e3e1632035d33f09e100fe035843b007e) (ReplayFast.packedGroup 6 0x14d42f884770ffa0334a6489968acf00fc0d48567000115be22988f689c3000401f852d08a606a42d384e11a3e1b243cf8cbf1a3a1a4c55e44e1800200fc0d484e10acf1e7c36444e1800200fc0d484e10e7a1b22270c4ad007e0004a0e84e109f61ceca4544e1807e12b49cf941c895b00fc27085a70b5212b42b38cd506be2f0a2b3c453095a16a42d38cd500021aec3b481a30ec22072270c7a1035212c63648000895b114c2d485a71ac1114e0d4803f00021e84364426583d2172a0d4c1a904ca3e22216c72927ae5662132c03f085a1e8c00086ab0bc61dcc3b882650846186a216ccdd03530004355803f0ede1dc42d585a7085a15c40de84ad0352149c69e41a9835200fc3b7877300021aac2168571037e12e42f3845309f61cec34b865c835312b401f876f0ee60004355842d0ae206f40df84b90ee216ac2d38d190352149a256c03f0ede1dcc00086ab096210b42b881b3037e12e43d187a10b96522c22984fb1bee108c637445388a61042216c42d095a23da258c4b314861ff2256c03f00021cf43d1842d0bce19742c980010da216ac6a18d411a7e33246868b2d1596191c1db83611dde0bec769442d807e000435585ef0bda178c3b9876f0ee209942118a430ffa11e42168527252e1ae4000873d0b4605dc01686ab0d5a1a6c2d586d115b20af40908ea51eba37a407a84f517e60472216c5c5035109966d684b88353108c2a8403f800206a4270803f0d521aac1328df3084633745218f2c84cb06a42d485a71a8a000401f842d03521e1435386ad0b4a169cb02930307ce01041328d6d1ade32ac64a8375062635cc1278d70807f13840d485a7095a15bc25889b72986359c23b85f10dc6159c01f44b189c212b42b781a90b4a169c4db84b08adf100c20083ff196112c6a6184b714921c242f884770ffa072c4858788895b06a466e442d835216a42d38d4509c206a400085a7095a15bc3c384030d5610b44db84b10e12506a258c6770c1d12b627081a9000216942d384ad037e072c25884af2c0a159c3bc85710a2626dc68044ad88ee13840d480010b4e00fc25687790ef61aa438284b90846171c00b89a110da198c6be45c7880217c2256c5a500021384256803f08ee10042f881a90b4e26da256c6ab0ae206f40e084ad2c09138647b81a98352171c2bb80010d761da43b285a90ec216ac69d85911a1a350c2708d3f0c8e136c3938a3d11ea4fcc4708acb1a8214b43778363176114a622b934089c3000433985ab035216a469d8d0d0b8e16442d286c90d521aac3539605038215d493c8c991af906a62948659036a06dc34584e12662171c2bb85a9163e33c465b8591035233da270c659036e00fc0dc88df0b4a13542708907133a266c4d78d12920f237c26a85a91a1d237e2d485a50a5219649f981b5036e06e44838a3e8a5316a429685450a522b346788ccb1a9114a62a2852d0b8e15dc00086bb0ed21d943b093b50b2214a458f8ab119ea33dc46f8363172d237e37788df118a1ca41df8c168a5314b42948ab913ca3452294c0010a8a10442e385910b4a20243648c990a52581264ccc990001171e2e485c70a8a35924d7c6731de906b600086bb0ed2068c0d6876109aa2ae465e8d1500ea3c0a2e3c5a90b5634ec9d289af0b8e37da781c3612a7126be2d58a3c8b8f173c0d99423274a06e40db80010b4a16ac26d89af1a7e171c33996152c0a4f143fe4db78d521aaca664d7f82e61c441c8481d87e620743764d01880229224cbcce1144a136c680490b8ef2146c5214567819a072c0e285a50f12159c1ff842d0846169c48587088acf14ac2b384b2921726844cb84d5121521762f786c889f713ec42e4d7d8b4a13ec29487890ac2217678684931efd14a66ba84931afd13ee24884951e2511ce99286c8807f19ec21684b8800335f4239800110ba19640dc81b7036a14a49f9803f0b4a241c6db899d133613ea483c909120e13ee25b8ef50f02530c27d85269deb1c243c487fd0dbe11dc2f84db79afa11cc000885d0cb206dc29485c90b2215dc998803f09b613546db8ef503523554a078cf69deb32dca078cce9b6f2c7ca078b32835306a43b08f1e9afb11cc294800110ba17242c88577266216b40d48761198a34ac78f8b2899f31154208485d88e600042d687a310ba33e42e581e91a4e28d426d8d0499f314a4239885d0f421e8c3b585ad0346164c6628d2b1a4e2ca46828647076e561a42ec001007e2174677c7730ee24b6242ec0010a5200fc3b89565096e11cc35cc7a30c3512de2f185e5085a292201fc5ab1a8216b42d58d210a5211cc35c8001007e16ac686885d0f461e8469f8d4309a6136c3238cef147a03340f484b70972172c23b855d29163dcc22a845b1e2636dc78b91e090bb16ac66481a903461d842e493310aee16445968d4315960edc1b093f48d7311cc00085ab0ee64fcc6868d7d10b911cea6a84730b56169c67c8ef529aa00042d585a70d713bd6a6a8529000216ac2d384031dea535423985ab0b4e33e277acd3d09f626dc52446b98d7234f267cc4231a7911cea6a85a708e633ca524d4c3096612e423b81c52c2617c2239c00108e610445248f07087a3c8a524c44308923bd2239cf030b56169c67c8a490c16000421b8473002221b47a18f07089636ba7a1c44f08923682796c8090ff9)) (q (ReplayFast.packedGroup 6 0x487a2e2c0fd0ca116962f586628afb15f4614839f17f915f61da839b195114d6325864d1aa913ee24e85a4896f179430e44b18bd21972235c5e10c350f6ea128c8f19810de61f487a30cea1e2213bc2af066503e613b80f90a6a4c3c1f28097013a51dc7488e7106ea13ea13bc535261e38543bf8777037207041f383e9096e3b6404e819328ee1714738826904863c4457d84b101863c2c2b985cf18ae15f462c40f9857a14d49878e151aea01041ed83e707d2025c748846b17a22fbc04e9477022639c41ba837904ee3b6417c830303263ae478a8aed046a17ec34f81d5040a05fc3f587d910361ecc07c82a688d7025c748930f00820c4c75c846b1db20be404e446b8a6a0dd42354535a61e027429a804107ca0fa45a085c580820f9425b8ed9012e064c74883cf06260be475c4535a61e02741f383e517da12dc76c930f1c2a010429a82f91d7208d45b8453587ce0f945f684b709f751c476c44b7a61e385413682671e224f7473844b199d60272253c1db03be2772107c84111c20d843ca9450833b18a432b4163964e345c2c48d108237052499b408181024c3c717408b89ae30b2040c08b1e1e046c0408f28823716cc2da8455257d02067a98ee11e7a127404085b51855022e04085fd011636cc25381630d02046c478819d109e08dc4608e5f0d2a3e046dc86531d021894452416382c6046e08d8f5282c7022c6d984a70bfa02040ce82372706397a08dc5b10b6a121408d408b8b6a16c4045811ba6523cf2045c11b1ea616d4a78860f1e5102067a9808b041e36cc04084b71f0213ec1368eeb02c63cf493c8f0f091a16cc2da84b103fe08dc11d8e5f1d9e1c0417d8f29093a31d227dc04f00a6236472f44b1a4f23c3c0b18f3d096e3e0424684b129560af41078db304da3bac040808b29de036c0918e7f1bde0b344118eaa896f0204a1e827502c63cf41078db3096249e478785fd04fe397c7a9823700a61214478884b0fee08842ff81158d2a1872040c1631e7a083c6d984b124f23c3c2fe803907ea07b42d985b51d0209a4133809b0c563e047758f53090a1694478849d1096215479487c10e02397c27d80530a6a4cd404087a7057a036c08a81231bdd058e0458e1d1d0209a425b81631f01083e2da820f29e23ca2107c4b124f23c3c2d88f530b8a3e041078f3d0c1f121424e94e110961ea442b8e491cbe183402f822f1ca209fc74045c5807609a474080a325c512c693c811b1e1d129e21d85b30b6a110495f8f28823716d47a9843d08963ca4a788db281173e1408d8e8104d2099c7c08eeb01160af417282cf1bde4bcc755408b9d0216c41078f3d0c56026c7a98f850b6616d42538e5f0e023ca424e84b1007603bc02f808b087616942308f0e8b4b121443294e089633d4c2d8820f1e7a12742fd81fd1b66111493c8f0f090a2194a4b44a79d0216c41078f3d0c560fe47a98f85096217ec0f684fb0a6a3c3c20884611b6600c410487eb0fce17fc25345358b6616d424294ab087610f42258f29086636ca27dc2371b6613de34a842d81de0a5a08dcf850b8a0b9421684fb1c3a3cf41fc84b10bf6028c08d84f71d5614d440d8c55055217fc25383732826397a29ac2e5006a17ec3f582090b4a14d44528e5e8b4b17ec17280350fd608243e5842d0bc214d472f827f278636cc52f8f6f0aaf11749c34535846e51946d944f781460b9401a8e1d1e7a0fe425885fb03da37b41bf8f6104c6097431285e104fe397c25387e70f961fac964820902ee08dc29a44a78b6616d43028f2908aa10c208dc0a31f0a17141728035085a13ec1cb8e1d1e7a12c42fd8d7b0b5e16942da8f0f0c1e3aac6f6837f1ec23a5c12e8f81091a103c13f884b10aa214472f88810fa21fd446a84f509ee4b2408d82090d8a1b0c09985390aae1f6c11a878b094e3492307c5c51f0a0b9401a842d09f6387479e84b10efa1dd43078f810e9e1234207884b10aa206c3e882a911620dcc0bb83d48c1f0b9401a85fb1d2e0dcc15488211036214c469840d0d8a10ec38a94a10c41172631986950cc1171e2fd8c4f2b1d171627d8def0adf028c2b3c043295114d63eb8db289f71df43ba8eeb0ea609b45af8f8089cf1a5432f44b784d2099c7368f80885b03dc07a842c89631a7c34e842d9d5637b47b0441581ee1a7427b431b808e02ca0d6d533040d00fe1a1829b0db61bf43c586bf007e06a646e86ec82df079c2e8403f904e20b418d40018b5a000401f85a9096206a42d58d2d0a8a33a42968d35158a356c5d54001885a06a4258803f000216b425b87a10e0a173c9d281b30ae21aac682841509f605bc2a281ac882b1aac20a8411002a15149b244b7885a06a4258803f000216b42d584b70822139c27d8d0489cf526436487a30d521aacaaa442d835216ac2d6803f0962164c25b852d085a2c7452a8b2b1ab62b8a216c5ad007e2b0400081a90b2216ac3b081a30b5a1d9435d803f096212dc2bb8d2b19ce55fcab083b706c210b20d6c4b10a5a00fc2d68ce7035a28d225bc5451a4112c601f85ad0b52348c01f85ad0b5612c425b8d2089c3164c91444b780021a9c35586a90bce00fc29381bd263e15d2258c1a909621e842c885c8895b164409643d387a64b4a229c03b09cd06a6a6a803f89c200fc3b8856f2aca33bc22984ad03521dcc2d384b70ace) (ReplayFast.packedGroup 6 0x1b6e4e3896f121226f41ff84031366132c37f83418db21b6c1a046ff8dfe16a41ef891b0fd2229ca8a8988936727744d3496f8dfe16a41ef89bd12362994453896f0db22b2a4b7c91b14ca229c2d489bd07fe100c4d987dd12de1b6c565c7e90cd219ac56589a6960f12fc4394afba96e54520abc3b902ad2bb61ab836318f92b161e3942094ab1a9452a4a3d8f22039a48dca3d123626f251eca3d0a5a2b144d94ae1876a254248dc53912352b2e25d8960947b26e451e891a958b55943b883ff080654342924ac18f220fb2546c1c30f112a162fe953494ab03f41ba82a9253a4d5a524c169071913e62d585a909f11f0e2fe8de28ddf1f0c8f24335806217dc976820686670ab419a83330ef21bba521c1db2b4d28fe2fa9506944f17f41034a0fa5d610324fcc605141d21ce2bc887293bb0ffc2009594939f10042018d808b830784a1a85c083730ffc200816082f306e40bc49cb864e08c24e3c9c713961e644e749c78f261e544e34967891a496244fc40108062dda2c4c9290b1226e23eac59307311d663e380e2897719fc1ff840101ae12ea3a9c1bd036a066a25ac4b50eb2448225ac26704da46aa1ccc16b284502fe05f892885370ea44a840bf805205ac4da816912f60ff420080bf137226244ce89510af20e6c659921c82c319cc25940bf805205a44bd85e9017e51544ce89510cc226241fe84010736183a05fc02902d225ec0df8909131202fc1ff8401264a505425a89bf1376269c1cf8a26817f0ffc20080bf01820a6a014c989133a508c4da8029137e15fc3ea402980524c944dc40298052259c48d889f147a05844bd955118da25bc4c483990ea61e744ee47538e0e17a43ab87530f3e19824eec6bb137a52144ee41619312508c4da816113cb15e44ce41618f3a508c4da86ff02c20f7c48d8a3d03ba27e42d485bf114e22643d993c90f0a279251ec53f137927e61ff8403026204cc1a049e587fe100405e84bb134e11a44ce489f913e26224eec299055a4a9c4b7489fa84626d44df857b0fab26fc2f48951133a198c1da864d24490e661ae8938868325bc3ee89b28537269c954896080530a6c4df802907762542014c2bd005200641a089b903ce04a40cd4341857a0a6c4df9423136a15ec022895121d607fc49c429b857a508c4da85ed005200643ea896f056e13bc4bd829b123604a41a0819b03ce26244dc8399113e50fc98447d5857a26241ff84030fba26cc0148019123604a40cd8939026607940f38909137214cc3ea49d396862d545a994db167926de8fe911705a648824d7c9af05c205e24d7c9af20760b2c81649af85920b8c865499794e614f45f1453b932e150429d8a94932f31cc29f8a8c9217581c2744907a9ee2b8247bc2ad06e123d62bc8587165d18be2c28bba8c5b18b4317878891bf14fc098834f19f503664f780d891bb0d6c5b04429885221b63738d3690cb0ecc4f3482d8656550a413c1952451208e41090fd090a4432410c493091243ca087c10f2589207e24691ee903b1aac2814807aa222a123edc6e706d91f2e2618bac8f8747dc249920085270dd414982548f0f17f472c477f819a2a6a3bbd0e504763ff23b4c7690eee27a403c89d28eef01dc03a8a5a8ed32d144fc807314f51d96373955a8d43157435b45618846151a17ec2391ad50a7e31c85610901080e055863d04c1071e359850283730b3c17082e520a905e60bc82cd05be46e20bcd07b058e416208cd3b301c5030e1ce93b8812f025c93c80f8812f4c3c20280c3012e0274181829e812f046471487691d463b9c16380971ee2030c01c85fd080a01040e381cb037207041f4809d287a39ec1ba82670d42080c7ad8ec90d560bfc36741199c521da47518ee7058e030c01c85fd012e3dc42028041038e072c0dc81c107d21c5404e943d02f239ec3f8837504ce20e43508203078a3d6c7648177020a0bfc93b40c39eee38a43b48ea3059e00e42fe80971ee2101404e82fd1dce030c6758f6d1e7204642458b0685fb025c7b883e9287a39ec3b48ea30d3e0b3c01c85fd04ce238c1ba87eb0fe21a8440188d51eb64d5c79c8631116a51b47b6429f87ca51c204bc405053e025c751429f8eca3ddca3b8e7b053e201c40f87771c520bf4182c2bd00890bf61808ee706ea01040e381cb03720704022830505fa379c76480f506260a8a3bbc29f10061faca3b8e7b0bea00e4134878704150a7e3bb94771cf617d420281fd007209a404e878704161fc441c829f02ee064c0ca8ee71eda0dd4ace429fa8ee39ec13485f500721e1c10587ef118210140fe809d0eca3ddc14f877f03390a7e13487150f863b9c1ba87250d424d5c7b68f5b053e3ce23e1c3e5259d1e1e20281fd013a1d947bb81c7039606e40e082c128c63b223b2c76528ee39ea3b2c7650eff124c7a547658eca1dde9878e288ed3101404b476587ca0f9c1348e25057a0b941678de7284e3a8a395c5b327d91ca635882ba8343148421c40e98c961a1a071c0e3034203a2344c7931082210c47088cb0d121bca393c3e102621f0a377c1bd07210ac6370833906760ac41b846c384721bca35cc78d0e550e966df94ad1c7100fe1d2803e8d27136455c40a784ba029cac5468b8a8a188a33bc2151881197635b87dc8caf178c30e465182a6076ca0446338dce1532307ccb3298a))) (q (q (ReplayFast.packedGroup 6 0x4b94ae48cb51136139c5be85e50bde09a489882371fa917be3d881fb03ea07e48629035216e3eac88b8149048600bc63545e5871a17bc17d86ca89cf264c2c2898488270e341cb87b109ce49ecabc850f0eb6090c4a48957129a078c9d5879d0cda0314422890d115e08544a185e5082612fc4a545e5803207ec0fb87650bde17ac2f289108eb749ec287957903f613bc1c683970f6207dc4b9897f12ee078c33680c5121a08544b5876512fa1d6c584853312291d6e0fd84ef0a1e55e44a045c38bea193a273c7b104ea0a340fd84ef071a0f341cb87b12af2143c273875b0b862524a6b894c8b870e340fd84ef2af2143c1e684e70eb607fc2e1475b871a0e5c3d8897f131e26a41a88dd310262044417883d12360fac3ad93c08b87143c1c683970f62170c4c38dd3275e204a2e1c38d072e4ec2273c38d072e1ec44b4896329ae25921c6c7b1003e005c2e1838d096e21cc12184e711a223bc48444e7ab66139c992893d124e1ec41c68873048607e42e19189126612fc48284b72b66139c2878934924f1ec41c68873048607e42e1918909b224ca439c4e7096e56cc439850f24f521ce27395b30bd6008c23f9163071a1ec44a5894d12aa2c1c49345c3ab6607ec0fc84e70b8649ec4399325127224a41cd892b0a1e2502494d27b2b66139c43993251252263c4c2850f128b12fc4c3494192fe25dc25f89749273252cad984e710e64c944ab927b09ae12fc4ad850f129921ce4a788730d021ec40fa85eb03f22504439868103f607e427385c30bd619844ba864b03ea07e488a8267234921ce0fd81f909ce170c49c88730f6207d42f581f913022506330824327f521ce49c95b309ce4c9493d81fb03f2170c01185eb0a1e11fc8b1887312f124e6ad984e7264a49ec0fd81f90b861ec401185eb128a256c4a589570a1e11fc4a69163127121ce3d8839b130a263c4c38873131924e643989548ffb03343fe492b930225d426b897e925326444c284d7131d249e9928956924b000473b491780023a72486d3ab264209f2468c1f912511f56121897889cf1ec44a7838d04861f540fc85a509ce46321c6c38d12f1139e3d88275051a253c3ea87b10486139c32680ef11a223bc499438d83f607e41c681692b651f56273894f03f607e41da83bf0faa292449344e7929e07ec0fc899309ce0e6c1d98983149224aa273c925121a253c3d881f91282139c10a8971122e260c121892991de03bc7e644e7929e07d42f581f703f2426c894826909ce4572492ce2d0f6124760008ee292374a3c9d594b8922f07ec0fb81f9071e0e343bc954e9213021c0fa81f91f9a3e8c1348695200523be0fa81f703f244a411b90ae91a31ec40fc83a904863f32463c239214922a63b2854a914f249429f89d0914307ec0fb87650bde17ac2f2891c913f07d40fc926b222609a48d1489b83ea07dc5d74899931e245c299898a9117030407347e1ab5623446e547d98eca15323eac94913260ea44b947b18f6225723d9c5e50c411ec693d828b096d1a1e33484cb0d0d1d1e0f193b68dff1e142b046798cf20a2237ec53f11511b7600c80af02c91b6e11185db0549198e2fe844b25f917b601b85f928e517a61c8838d0c764b0a1ffc1e3099619a41ff4589a8a2222c286456d84fe0a3a25dc195014a4f32234c4e309ae27ea201d00b08d2100c224843f201d12c613387b088d3100c80284432011100e223844f089a489a200c55128490ffe3cd8dc687fb4344869849d21a90f7e2fc840c87bb435c900826922fd0e663e2884307d50d063ce8afa8537459c7f941b98e8e198a0bfc7b30fb205fa059c2130665006600c899c80532384aa0401992a226f44c48797016626fc2018401003225ec36e89b5123602fc4948169079600a42bb8597137224e41af8e88817f05742c083b301f502ce4c4801912f60d044de878b0db602cc05f829b0372269c1cc8909098603049f7895087330f740dc89a70806100436e89b50afe1bec2d4828b12c219b43f488ef15c250aa14dc9290e2a0ff420084b1033226244a883b5241e487c2429218817f17b438a86c90806100400c897b0dba26d42bf8929017e16241e3960c803315b44ce86db133a15b41ff8399068226f43c5801912521f544da857f05360f7c0cc85e907fa198c4a883a9241d0f7e2f483fd0cc6490a14dc9290faa26d42bf86fd07be4f2444c88ef053650aa1efc9290faa26d42d486fd07be121423489a7097606e44b089bb0cd6231a36dc64d12a116262f483fd0802497c922848d0cc649ca1ccc39907fe24a21ccc9b90db60e642b689b50af6162236dc5770b1315b448d89b913120e7c9bd456d803226fa1ffc019137e05dc200840307fe15dc2c48583136a508c2b681b30ede173a1ffc3ab137a1e2c0ad80fb131102ce0bb9568803326f400c89cf02b2227c2bb80b313121e5c1ce80fa816700642019293125100960ed95ae80331b6c3d0802500324c941ff93a501650ffe1ff85770db64c944da89bb133a24a40dc89a727a622843f093e513110ffe2bb86db264a26d44de83ff08021e4c1a086ff0cce19a425989a6868326f41ff840306811bfe4ce83df004a00641ff84011136269caca80b28db726d436d89b91312279448d938b114e22644ce93d30372269a36dc9bb136a26e44e3896f1212277436d8669134d) (ReplayFast.packedGroup 6 0xd5c75d49ab857a26f44c1c01125350d5e22389ae858b0b0cb04811305320e94162808085870a6415f83a501020b0c0cb8dd12c120b161278982832f0e9404081971d690b0e9b9897f1dd10afe18282bf26e60b0c4d542bf858a0cf415e83a5010207243c182bf13a20cda161c3a501020b146de82c3067a07242d987830b6a0d5c4fd89e513ba0b4c15f8e011dca0ce428487011dbd27761628dbd06ae0b0c4fd89e505b216cc2da89dd0e0237942848dd893f716d411c82351c4e362c28494f11c350d5e161835106ae16cc55449e59c4e142474642c385860b164f282c51373040c15e83a528c20202162c2c513723aca161d373074a020419e82bd03921e0c16183370d5a27ec08989bf0e961b3a4fdc33d0f0607241618337074a020415e89fb13a236fa4fdc5b30b6a0cf43c181c905860ce438083370d5a0af416986cf074a02046de85b30e963ba476f8ee50a122ec2161c2c31b7a16cc2da82bf13ba1c049a589fb1bd637946ec8d870a12053c53449fb85860afc4ee934b067a36f42d982d91c56389c746897d0a1229a24eecdc505b237f2161c33d057a0e9404089dd137e27943a582c305b20b04a448dcc85870cf44ee89bf074a02044f2874b057a36fc16194891c0d27964f28e3905ba36fa4f2c2d905b637e24eec33d0f0607241098339074a02042d785b1057e277416d82d31de6065c2cd49dd857e0b141d28081057a381c4e8c10328c1273e3a693f8857f0cf41d28081251238047a38e07057e38424e6c2f125e5271e168938e833b09a40ce49bf937e271c6e882d31ba9271e16c82df1d6d26fe7058dbf05aa38424dec5b30b6a26ca4ddc14b16f526e616d8e06858b0b141608e38936b08eca5549b38c1610e24d7c509133e39145ee49ab9c560b646f54443888636c42228f4e9353364479049a78c1a187a221c447088636a24d2c5b30b6a4afa4d0ce47046e367208ec037023a4d3c204499f8a124bfa3f2c5af0b661f94afa499d88c63a124c2c5b10b66260c6c889851bc9266e2fd82cf2ba126464c88e26933316cc2d88e991b223cda3ebc7d71b49264e2d985b11d5e36447b249919bda381a4c7c2d11bad25d64ba8b24931b2484715498b950a17f49ea95449313152c232497f8b5e16cc490497d8292052c6cc49778b5e16cc6ef49659d323a7c24e8e948efb1334662477583b625921d2c9770aee06ec0e183a513161dd44be43a58b6225fc63b85b50efa49e402283a5265226221d2c5b30b6237046f68c7107491df63be8c1e931725fc2d785b1130e34424c4c5b11c4e385c6408e1e8efb07fc5d0477592fe15dc3be87750b5e16cc2d885b5079a1d546e08d1b273a2aec9b98f091ebe320479d49879a2e15ec68749859ed60b947134983930637e46df82cf1b99260ea568eb3059a38e24bbc97f0b6225dcadd8b269303179c330497f9dc225fc243848b24f23bfa4bfd2791df2124479a497d879a066a4bdcbcb0d7e2f224bcc0111b5525de2d78b310b5e16c4ae38d108b2316449d247e186be1f824bacb03161921b64368973991e5092298c97312ea2b242988ac292eb14cc64149739a5e34e45634971831e0242094c10305ea04a227ac0f709e925be2fc84970e3e1eb4207496d85760adc1748c8892d714b42e8496985ca414a4b2c1331da1258e32395e8925b005c496496180d249fa49dc6690c964eda459c8b3108e24ea4aec3270dd1256e87782d12181255e06a802a92ab1e4432683b52a8d24c600b893092a31c240ba485f81425622229c85f13f10f0601783c080330064229470980321c224a7c01915dd059e00c816682cb00640b2494d80324d524a5c019279d21d600c887492930064a6140c78032031a4a2c0191ab919f600c867c8cdf006433740bb803202ea4a1c0192529250600c92968057006401545f1803217c23f2c95303fe2a4c63e421185ba23543e6821083eb03d434f87e4802f1ec413a828d0f6209d40118017051e07d405c493990f213a20fac0ef03e924ae3b2836e92531a94155434383822a320fac1f50f65075e0eb8342924f0ed4560491b872e26ba48cca2b1431184e01c8a268343184c0d044a783c6129a18dc0a506350de62d7837884ef04dc13b4915814650b2488c0011bc124260008efc920b00046d348ef80023d42468c0011ca5229e0008ec291430004711489f80023d5a44dc0011e6522660008f4890e700047ac482f80023c72409c0011e99033e00c82750f62033a007c5a9001d0d0e3c7933882a30d0c0a8475b880a57622f7c4bd13311796ae585468b4b0d84a8d44e78d563172209c34714990d6e1ad9512878f09a47eb41f5878e16dc2f2894f08260e341cb81f503ee1d6c27393ab108223842d288130bde229c326931b11420dba2f7c38d072e4dec2f78491092a538c22a92409027078c3ce838d072e07ec0fb8919134a248c29f8a0928a225b43b2899e89cf26142db838d097e16944c386730ac2066444c84e72b06264a3adc45729c61d6c4a289848eb714b41c6839726f6266c2f7c4bf0b0a26aa1e3c94f08260e340cc94551342273432683c7101a210c4c7838d072e1e4448d43c7871a0e5c3d88271111e090c4b483c712fd17964a78413071a008c2f2819928aa16944d089cd0c9a4b9444d45e5929e104c1c68193033216941c6839703ea008c0fb81f9113e)) (q (ReplayFast.packedGroup 6 0x13d20e4c97d006e10cc204884b10ae1ea49b985b5088653c44bf8f25093a0e8c7288e5b109239f20ddc00f0b6a110ca78843312fa00dc4bf819703ae07242fa934910961ea442b8ee1037636f47908f37093a0e8c31383e108e2395c10b800d2696534c750831f135626ec76341bb9dc225f401b843312fe07249a4884b001e075c7a28f6b042206ea0e4c00f0392003c0eb843312fa110c1628f6b1bda3acc108884b29c2363471c421181ea25fc00785b5088653c4797849d0866065c3d4881b10ae0e8c1f08e6704220a9a162c00f03ae16d422194f1086625fc6de8f21093a0b1442587a910ae0f8418282171d410f862ee85db0f050b166de800f03ae10cc4be94e1261e389a10bc0f50b6a110ca788f21086625fc0cb87a910360e8c1538e5704230c449a541d792fe25f4249848503933b844d78dbd1e6d003e4bf897d03ae072424984851dc2003c4cc41d792fa17e42198037134210320e4c21112fa17e42198037081a212c42b87a90b6a110ca78897f0b620c1400789931d2a346c4cc8833074607244248e3e801f25f42fc8433006e103442888d510aa1f44425881b058a110c03781970b5e16cc2d8869f058603d42f694af11620aa450e86c507c2085c0e8878b001e2a7c71a81d71ab10c1642b87a90b6a110ca78843312fe16cc2d882991b22264c7908d1b133220cc1d181c91092395a108c97d0bf210cc01b840d1096215c2da844329e2084418281f10c521f5c770883392fe16cc2d889991ca2259424e89a88faf25f42fc8433006e103442888d51096206c42a82c507ea065c34f82c301ea52bc50e86c50fce0f843c58219001e38d4481430592fa17e42198037081a214446a88550fa2212c40d8197074a0c1434f82c301ea22c415486c503a220ca182c21112fa17e42198037081a213c460885111aa212c42b87a90b6a110ca78897f032e072470e89990c4e0c1432786c50d02176c3118463130612743c1c47100121072182c21112fa17e42198037081a0e940408721060a06640e4884d10f221543fa897d032e26443d786490b6a110ca78843312fe01bc70e89990076028c04887d701b61e0a4c8d30f132108464be85f9086600dc206885111aa21543e8884b11020b14221806f032e03dc34e92c92b1e578410884f5143a074438d8a9e8393072473c49af8b6216d47c58d1b1e8926ae7bd8dbd1ebd25de4bf897d090a124c2d885b51c66346c70f444986c25802162c4431b1a11244bb82c4934b386c6c68442930735dc4be85f910a2235442a87d11096206c2198037032e3c944d28f211bda3a5434f82c3001e38d450e443392fa25fc22185b30b6a10ca224c97f12fa110c2d985b5130610ce21d843d089210cc9b98f249307065c3c3897c92ff25fc4c18f4e9343215442887d111aa26924c1c983134126964be8037032e0e9404085af0b624b246f8958e934325fc7428f4e933b28ec6858a33099a347a4c6c03b01de261697080b49307118c221497da4f24dcc4bf8f0888874dcc2214783893a13a2367c1dd0db22a5a221c97f0d9e110c93c8f0888873d3c2218db1261e38ac0cb840508ca105c737823712fa52aa367d30f1c5636c42d785b51e9e1e0c3f98983143e1b3c0cb8a850f5e08dc72d86951eea09a47768e7c93073d3c9878e2b1b62065c06d84111e12198c9c38e5a92fb16c42da8485293d1e0e9878e2b1b62110c018885308224c2c78446cf88223c22221c43b134a110c7924367874e1a94154435788ca182c30e43059dca37b474742c7803636ea161c5f9138d093e9c1833a839b178c36641c99bda39aa0cbc197039258249b9897f05860af41d280811d4e07344e88dea839b07347bd82e51c5507360e483a50102093c0cb41c98392065c0e6899d058616bc2d994cf12423a9a0e6c1c905860af40e694371b2907360e48305032e0b0c0e694cf1c0d07360e481cd058e08dc296819705860af42d985b5299e1b3471f94670e020cde93c8464858f25dc0e6c1c9032e0b0ca6793731d4d072618282c3057a0e9404081c91c723acc77982df13a237e20e4c5af0b6607240e6854b1dd107360e482c31d1e0c1470882e51baa040c15e940303990afe02f87e2839b07240e692791db507360e483051c22367422691e110961fdc2fd82c31d1e065c0e68311063e391c4d08053043e38b4a5241cd832e0af41b341c9860a0b840e68e1705c636fc1618e07032e0b14163884b0f5207246fe87e300220afa163c2c31c0e0af41d2808123c2362c01e81950255072618282e105c60b140e481cd1b7e0afc2968011007a26f470d9103133d0b162d785b30a9638aa15fc30505c20b8c6df82c31c0e040c75641cd85c20b8c6df82c31c0e040c15e944083930c140e48e271ed60b8477241c989da36f46e08984837737b47594197857e0af40dd8ed7032e3adc17082e31c1601246e84197857e06ec76b83051c160b940cb8dd08387008413141bb857e16cc1618e8b058a37440e181cd039206ec9b98ec90d5a0af41d280810b5e1b3c3a58eb7137e4b1c4be8aa7075a254a162c2bf058626e474542c3857a0b0c1639373008a16bc2d9898c85870a6415e82c3058a0114a1d42c585860b341688299057e0af40e681c90376070c3c182c5066e3b5c70593731d920d5c721898325610d5e15f82bd258e36646de8ec71356) (q (ReplayFast.packedGroup 6 0x3f541348faa96034a645808b0b163211148788269231d2c667e782691f492c2e806844524552c06225843d20263e9c1348fd08753584414592c2874f0e9c5858b0107522c625adc49d14552c1e5c38ba3173e373c5ad4b038c3207e434c869111b20c9c00d870b04b921b61f386e710da18ec0e74a6fa04608ec88e417182e22aaa30bd01f0476445208ecc512a1604721c2c0a707ce0e141c18b0687170f9c09f86e703920e2c0e7425f8eca185ca1240a787ce097c053863b1605298652e8a6106aa29ba374c6090dd12c2e1cd83b516152f0e2be8c9f0752330a1d3c3b3077e0e9c6524bab8f3e1d42504c5b308860c3227dc09b0c5613ea4d4ca0913520b6c8474b9d9d8a4e6a054c0a929f92e661bf82b50bce52f25bec53f18f12dee554833a94771c2c1ea45af83ca062405785af14752dde284861c96e3183447d8a3a96bf1e4c3794b558bf217f49269122968316cc366485f8086217a597c2ad07a92cae2fe9334821f043c969470b87ca073c10bc2170e152c9631f894e963b1de458e44f5a0c647d48fe91e3259a4cfc27a4167815a059a1c2c63b07092c7631f8aa8961b1c44a8f465f9cc2197a584c5db01712c1e0e48b038652073a290c00f08710e161c2825e895f148425781c895f7003c21b47458e721d1239bc73715df2aa40e74aeb80c608c2570d0dd217e0b448174adf815e28ea54bc339067629161748370920f178c9b2452f8a5e2e145ce89071731284686d8a9720d1282e29695908e570afc118470b8e1617c2371c72b0dc617c21a7cc8b069e336201fca47140e2914505803f142127660ee89d8959714640e44ac7821a4d923a2c745039d2b0ea218e0495830e0c0c483d495531b9437085f0953f4c8c54f46398c72073a54fc4d914712a5e16691b29527073c1ca84430dd12a36ad08a068e871cdc3a181ce937f26fc5468ff9087a3fda546c4450896481a1a7c34f155529a68ec8fe508964752290c0690a4129560f385508bd3028c2f4825c949b53949bf83de93c70e343cf88750ea1272e30a89ca90cb21944f1447f88da1c02119c0a508fe02e42f093270465292605093ea8467084c02081c9128608ca51dc23102ca250c0e44a33ac22098a515c5f50926289e48588f0943f06fc0db819a943706440c581c8943328641da83b3166d21961da88648ab700cc029855a9433334c1df8b1293c7278c1df8a1a941326a481a49fbabb60dc24f7c9bb0a61279656f83b3076a2baa2adc07f266a1edc2e9855a93bb3e0c27449d185ca1e1a4e3d1df05ca416a49cc84d093a24e24ccc999244126fe9088ffd0882482a4dec73b0b6526ee871849d21c10b7616e90ee9373176c05a49af820600aa2acc0f101d607220d2c1a50ab126ae05d874e93271c244c9453b8a7631f24d4c2d905ba445a1a3ccc7068e324a391c7250e4649ba4d2c62106e20dbc30495f0934317ec01a8d68933717dc2fd909493330b9483949938c72120a4c8d2612396468490d8a5524ad260ea9e83f28ae71c242b9497f859a0b648d8497d82da00aa290c5212809052e8f1814b20fd25de2d79584822304dc08848b39166543a4adc17912b640c24b2c5fd2a8925860678288928b09fc10148fb80ce018c0e442a7806a0f7c42888d51096206c07a869f11f6266ca4882a689eb1a7427a408580ba021402d82c691f717f4a47408b8982022a46fc5f9272922c616894e4909322c49a783de9067061c0e4482d81ae4c023f2c53f0f2a550495e88de8faf0b949cb478b8f161ebe3d7814f029240ba3d7cfa102963e323c5d5c11f5d08162fb8204801f003c4b04789801e502a3c1c00f2c1d036600780d88c5b003c31641c7801e071a394c00f1059029e00780a68d67003c39446b1801e531a2f6c00f28f9176e00789ee8b6b003c35945b3801e5812119c00f046516c600793908b5f003c9164509801e5342282c00f26a5110e00786b0886b003c6424433801e51121d2c00f12890436007810c86cf003ca064305801e4c4a163c00f25710b1600788fa857f003c9b64217801e4c1a108c00f2559075e00792ae839f003c3c441c9801e073a0ddc00f0d6614120cbc00f030e4ada046c445093a015404684e8823b003c4b0843481031b3463686c8801f3b8408e800f088600ec1d2808101de0b1c97c400f92fa17f4007897f088616d46ee94f1090a3764aa2843d093a212c3d48857074639446e288491b910476007897d023a17d42fc8197261e36fa0cbc3a50102065498783a5010238cc7268e38823b25fc4be84430b6a53c408e843d134904762da844329e23b844bf897d023a017c98789771c36387c203849d1096215c72888d91c0504762da844329e2065c08e89a4832f4c3c6fe411d9dc24c3c4bf897d12ee387c20392eb0745003e770897d001e16d422194f1086625fc08e8f451e5e121424e81d71ef6118c673411d837603dc4be8433006e25fc0cb83a50102047424984851e824c3c726897702ee51e4985411da6e625f40dd85b5088653c42198037032e102442588550f5222043e8811d1e763c6c9c6899f29363afc72782bf1d3104760cb897d006e06ec07b8433081221543e887f51096206c08e85b5088653c40e4938d03ae3aec9b78e1b0f5e1f9417d82ef1dbe0d9c74a41d792fa06ec01b84330812212c44088570f5225fc284849d07c2) (ReplayFast.packedGroup 6 0x10ec06d884d109e21e446084eb0c9e1c545608fff0b72167c80043f981e20fe249cc26d05164b0c31d85e7040622e4a3b843b0d02036c232893901d61a640788505152e2d6402c8b0a96b3212c43b94e109d212748034b0b8c0a080c3d487f70746107c5578ffb0a0e08d437483851fd52a5e07880eb2586179c45c946b28ee3fe41c185590a321ba41c289231fd124e67dd8fbd1f7e00e449c9348853b1274298411b823a10ec98780db053a03bc5858a9721ea428c85b85f50066014c13590e516b2123424b9107222602940cc80b9008640d45bf84572222046ca594b7f80ae029414f85052146014c87a80ef0876036ca718465263e11f42f385630ab21464a5286e9065232d25acd0a300a617d447894ef109632d440d944f06de0dc488b8311057a0ba417c90c529ca40d254bc26904da464c898918924fa08dc02982bd29de125c8d1934326a2413c17291a6853b0a2c08e843b261e036ca3b92c328d622e4101863b01de0a7487a90a31f56441c02980eb0d3203c4282848d147e53bc4258cb510360dbc1b8832306221d941c282bd0bd243142e281730376443a14ec11d051651ac10192c30efe03bc31d85e728ee10ec06d85f704da0a7480a803101e2141454b823716b2014ca52920b07060fe25acca5900fe1edc3e087a90fee21545579227147e4922557c605083e27e428383110dd12a5e8b0848d22d50a76136828b04061dfc961863b28d651dc120843b01b60a7422b9453155e2a5c58cd27d046e2c065c38ba706aa2c1a54bd477051651ac961863b04061dfc1368aaf22ae2a5c1c18505009e06842ac4aaf9ffa0e0c273c0f10a0a0fe62ac800f03410a7613685f703da0a2c961863b0c4a080ca3594770876036c23284e70062296454b927d046e53bc03f922f2416489c3db83f906fe18143fb87e7237e0a744fc4a9784da0a2c45c930f01b645848ab94ef01d61a640788cb5150b0e141b744e783da40247fe8fc1201e0fd4a70838306fe03ac07885050c0a212c2ac8fdf0fce146434f86a52042139c80c490b806207b4adf83f901361e9c3db887700fe13a411b849d22d11ece0189137233a467c11b808c8a2b09ec7e290130c56405a08ec41102390ea67d38fab1f3a3e6c3d98fa8823b4e1c08e425f86c60d7465c411da682097c987890b21fa42a41d490bd023a1454b0894e3220a2a1498f910c950b1214315c62b0f65282e74187b692174d0448549c1938213a2485c25f0a2a0ea408e890b261e42c4314909d29c643c450590f309121eca505d611263d25b61ec83d505d22c32485d3410bea124c0779611261e1a0406d94e3121628ac47895e32b9e212c42687a9103621e427585b712da0dbc1b88a0b150a2abc1358a97289e2c0254bca0b152e2c0698f89ba955f42cc85c953b25fd2a5e15e831105d20be43b2854f223e40dca7290c6950b293485282e90eca153a4b6d611261e25b2526d09704d6426a4b6c96d04724c7c1fe496d89262abc84c490b892658449878fa71f3a3e6c31487b3263e3ea2442c5f50e3e2afa3d9c09b093a22141d1425fa70e097a1a4c34904ce46748cf848509f7127448594e08693463490984fb24310a868c0826723b9097e9a080db261e14541d4825f054200c40f6811d05165844a3394e32b7e0d243d9922b232e45941fb823716b201fc5ca824504861edc24e87a716fe1fdc91980f313f20294241831112da2c323d9d6110bfa0a9c35e82370cc62e1499a83ad090a4c7c90c46bda26e099c8ae42a7a89e0dc415e82e905f2198c89e904522ee1a7c1538a1c869356fc018806f26362e6c03f8b850f6e1f043dc87f710aa1fb435e922b22ca47a41a489f88d7b17f44788a85090a0d5498f91f285434e1c12f80ef201a14541d4827b04ce400c9a085fd00724c3c80982a1068b0dbc188944f06e240a415e82e905f23f845268f9685433f1430280591fe64c6c1a28b9b170a0c441aa82a084f703bc7ed425fa70e4d04134826d0d02584428a83a905160474077952d04be036ca7186bd225649f411b8b9b170a2d645ca879706aa09ec1f646bd84d2036c5158431225a127498f912e8863014c21844a984d244b4ae980550476573a218c2372b9d097e08e83a90a2a1a0406d8fcf1f9a4d24249884b109a1ea443c84e909364e1cb08930f0952182c21886bd08622a5c1b8836f05d2097a35ed16719820d12254cfb71fa20e8c98f8fd2823b0ea428a930f0952015c85b911521ea07c4314826b21ca4e1c077930f0d3258443d991170d7a4c3c06d80ef0d323eac85180530f66445c0199611023a514c88891e110aa1f04a24807c8d7b428c34094e32202181435e47b3a8ce188428487330d911af67d585f507ea4c7c883848d147e3394425884f0fce230435e864e895303bc1458515095248ec80f87b3009e014c9df916e8f674c3c06d93870bfa407c5d794a489530ea498780ef051614543d980db161609a42fb91930952323c8988053046e5292254c26904da46248c98e750bee4c3c0778b0b01e203ac14580db29c6466c02a84a9047608dc8be91310caa18349df85db0b5e56122b5c74507a912a65ca8b59266a123425442a785860524153451588224c3c1d480ef26822c0208ec60b0a2e15640c480f10bb61a64348811d2b0a1dfc21b84810a2a15ac0e74a978a2e0dbc3198a969617)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8762fa840683534c3c0778f9d04d63e8c31480a50352015c30c843b29c611947d3821d070317ac0fd87b1002e120c1218b0d125d0876a7186990d22029434089930a0a0c5c10e835584de156428c8220862f02940578189263e15642f385190553250c374421d8bea036c1ea87150c9e22f446187a910fa4bfc27585070b6e152a0d8c5f5261e05b40d480570106047430c843b254203bc34886991f3a0ea41358fa303620874152c017126508761b980ef1f3a3ea404d877f07ea07bc385877907f218fc1c085f11f3e1a6c2da8fad01fa101c425880310361f9c12b821d055506c698780ef1f3a06c43ea87b08363015c3bf802301de3ea4078869101d618640d8850510ea1c241ea80af0312066421a8fb10aaa3eb20d8c77907f218fc0c4894f2b0a10e2011c0f10036008c05685db07aa068443a8504835303bc7cd416d8106046c08e843b01b609a4136816d092a124c24491952256460c8c8819901de4e9c7e7804324fa413415e82e507b21d2c8cc416d84d2020c08d828b023a10ec34080db02da44ac077952d1f9e49f411b805300fe1eec43d84e909d6126c2db8b0082db09a4041811b023a186421d868101b600e4a708855109a213c3fa8879118213a4275849b02da10c402081a9014a06c422b91330b720aa489a41b184da09a4218912900821a04a70884d10f213a424d884b103644b425480552b9e005c0ff899306de513c1b8850506220c8c89c82f9224a539481e41a984da09a489485b70bee1a048978627093a193c896871508ae44cc2dc913503320f6415e95bd047606c4ae9416d8236036c340811d08765384426887909d616dc274849b109e230442a87f5007209b41348083261e05b40d4845b08ae363c7e68fd70b723f640cc82a5014a0aa614f847d0a0a158c1fc42a584d209b47e685f70d023f4c313864f0e2a0f6415e95bd046a0a6c0d8c96d0b3906a6041826902da036c08e843b02361a04a70884d10f213a424d84eb109e230442587a90c3203bc6c78fd108ca1a4434c89dd25fe14b47e98507014a06c44c981a90a0a0884137c173265108862ac8395065e2a4a0d8d4e110aa1fd401c81fb002e24c449f8fc9295639041aa81e32b4d06a6134826d1f9a363c2fb930f0d0206c42ac8189035106c605281b1015e250c491836f053506c6134826d1f9a17dc0d4c3d50e2a193c312931e82db03bc7db408382360a2c98782031272208449c811b03f251dc051828b28d622e410180ef0efe0dcc961863b0bce1894120811d0c3210ec987868101b61db4542845728a606c487c8e13213a43cc34c85050da60fe40ac838302da0e1c0b490df218606a42eb85d3248e17cc041914304720aa42dc822121f613a415288772066206c164826e855313ac43b881b04de0eb41dc8b14844343e42dd822126210a9617f946084df0a94154831101fa1ba428d90f684430ecc9d08841107a238440886ed1ba62bfa041c22101062e241d98ae2810712840414221971a0ecc573408380a6000421d85bd04421fec3df807f04de020a110c0532862088418b947b1ba506a684e8053040643cc22b90f903f210ec4079143047206a424f89c1076a0efc58841a98da6384c000843b085613ac43c88bf0c9e1c740d4442b8da6384c22b90f903f200042dd81a90c9e22f42158881029214cc1b7903317ba21b49b490f683531c8438c83b5077e1fa40d48b16885710ec45e88c310361efc03e802d000a00bc015903308564da437490f7062224a2407c43b13ca1c5432788c30f7e21f403f808309d609be0169557085600aa0d8c11d08ae51dc145946b04061dfc961863b0c4a090421d930f0d02036c2fa8a2b11e221344278879118213ac327878f0a0a1b4c1fc8159070605a454b80532b9e49d411c81dd03621c941da83bf162e14fc56b41b1800209bc8718e0d21d2203c250814503612a5e850909b09421c641da83bf07c62bf2542c28b04064c3c34080db01d61a640788a8521e242744ee90f2950b578c14592c30c76189410188b928d61a0406d85f5145623c4ae7884f1182193c40a823907fa0dbc1b883852ae226ec1da83bf161d205684f849d21411db614582030efe4b0c31d862528d651dc120800108764c3c34080db1f4a3e6c6c48fa90bea141436989dd1f4e0fe41c181691f46101c426884f10f2230427484eb0c9e127c3c78719076a0efc3b6881515f927761d1849d13b924e608d80a3051651ac10180ef023a10ec06d826d1272125424984892462401c8af9209033249f41bf80b9237a010c166907c927309b42fb811b28ee0a2ca35820301de1dfc961863b0c4a090408e843b0d02036c49c8a8508ae514c28283f9070605cc0b48b190876036c8ac915111e221344278879118213ac32785b90e2a16748ad4a85806209b42fb828b258618ec2f3862528d651dc21d868101b6119434c8505150a10c493e823700a60af403f87b70f761ea43fb88c1155e193c903871506fe39848dd4a8581e203ac018820311724c3c06d8a971616457c8a8808d150a450a585c055040628ac24e95cf22aa08ec5429146952f03c407592c30bce22e4a35947722a60e0c2ac85190dd20e144919144927309b42fb811b28ee0a2ca35820301de1dfc961863b0c4a047421d86811272115ca29850507f205cc0b48a97070653847fb4a9788ae) (ReplayFast.packedGroup 6 0x18146298aaf048e505a110cfc5068a4c6c7f98223062223e210ec5fd266a080698d8237054e1af20fac1f5006256fc100807f0f822154a70922b246627748b24201840208dc8b2916922da127451341f59f8a404c4ee901680c748ec9278baf22de407c2fe8059266900b6016806303530a2c6474063805a084c02081f7023a4c3ca7181f503520a2c9b093bf0022006c00e806700c6087422e86910d3203c42ac822504425404524826f09121254885426fa16e09ac872422583ee08ca110d42528a6538c30c930f163a0d0c38588750e1205d40c48bc321d227bc872421d805a0a2c9df806300ce00440fa94e3042601040fb930f01e2156410e8233149253ca10ec02d03520a2c9df811d03ea03c4031801129c607dc119828b277e019c10980410ab21a6434880110c324d849e381f708764c3c34080db163a0d0c38588752a022f0c8728fa321be26ec51541f5a9c600b4109804103ee09a413681f502da0a2c9df801100ce018c4bb80f1046654048c48489230d07d61368269005a084c02081f7023a18640d4828b26c24efc00d801d00ce07d422e9453284a1a4434c8559043a537458e83430e16254210ec1891576462a0fac02d03520a2c9df806300ce004408e93c704da09a4a718213008207dc21d868103ea03c42ac823301b654047e69183230a2d6c8c341f585164efc033801104da09a41098041231254042ac41a9805a05b605180eb051603c446c946b0022019c21980b88237005c49b409ba8a618642f8863f0ef221d4387809a805b49e4016409b87aa02b437a8aba810708dcafa407d8d321a4414581f928ee028c961946b0bce1c2c02b85592b2625f202bc941055100b608e861908764c3c06d811b010605b402b81a900de026c24a8493091243ec858909d21e61a4434c826b00a6029486f829f03321414ad980b9063200b402190330362115ca2990f9029201f43de87cd03ea108cafa9143043a158c2cd421d8ab2088419483cf0dd21acc15e85b519b6297a0fac1f1077106c605281992b660a7c28286990d221864a71846508fa07c41aa855d0ab20ea425685190a95026e987816d023a06c422b9453013643e40fa8423157507d6041930f02da015c0d480db0d02047408d81b10136115c87c90b104d6437ca2982a502be119c3148417051610ec1dc818903e243ec2dc84eb10f222fc0fa9143043a193ca279246843b1c5438f83d905f643fa0facb8d15ce2eb45e48b5d0f2e075465084aa83e302942b1847c82bf1dfc08e845728a61a643488619028a1414385887500460f5405781890ab2250455d4145a61e2c74afa836f2285026e08e81b108ae036c340930f0236020c0b681a900ae10ec2fa8a2b11e2126c426884f10f22304275809b028a18a4135864f044a1c541dc815f149a43a402992750292217c818415f831209bc1ea414581b61a0421d85f51456126c22b930f212e42e402995cf24ea005c0a483b910be40aa04dc11b01b61a0408e843b0bea06a4478884d10f213ac42788c11096215c515803307ea06c422b930f010605b434c869100021864950864f0f1e07d40f8826b044a087452690e31c1a43a4029809b093e128418e85bd0b7249d43d386fb21d605240a2815f20624c147b3860307f6439a112c7b11262005c062866d2a4a243210ec0db261e047421d86190236020c0b681a90d021a4434c81b108ae07d42fa88f1109e2304950864f0e2a213443c84eb1096215c4018a2b093600cc0378057043a014cae7927504720894385802307aa02bc0c981890f160bce2ac825792860dba112d30f0ef20fe458e863f03120dbc2f883d921ae1a6c2d982bd0a7e4b7486e421d8f1e1c5485090a50136128418e85b90df6429c0cc83d506e61c2c12b86d307c507d62fa88f1109e230434092a10c9e1c54426887909d621543e08033212e42e402982fd0b72573c93a90ad2176005c0a4837106de40ac58e82f9032a1c2c1d390ae83634c3c08e811b010605b421d94e3036242c484e90f10c5643cc052838102da06c4987811b010642c484e811d087643c431590f3014a09ac86f8605035201bc23295e329c6036c34086990d22015c30c89930a0a0d5418b83a9079e1c540fa924705e60c0c17d90c32066450c867831314162fea0fac2bd04d6437c84e860507ee18a40f8864f117a1ea43fb87e725fe1a6c28386e9155e0c448a18239044a513c174929f048643fc0fa90c2836304740d4806f08ca05b498795e329c6036c340811b01061a6434880570002186421d83f50bea28ac47895cf24ea212c426884f002e1ea43fb8879118213ac0ee81b1014a264c28286d3043a07c4314826b0c9e1c543c783550752293470690e10472181425284a325fe43343f3813306de1be4194930502b215621d4c31707a90876af180011bfe425c85982390c0a129497f90ad02660dbc1888329044a15646e9815928f506c634085f511e2213443c84eb0b6e578cae78a2b102a08e41fe837106de06c413589bb05d222a20d8d0b513ba42ca0d4c16d02364c3c0d88493035106c60778fa483534c3c0b680570106046c08e843b0d02036c0d880ef1f3a18a41358fa30352115ca298faf07520874426887909d2126c1dc85eb263d0ee605286191326139a1d4c5f503120874426884f10f22304275864f0b721c547d885630b3d)) (q (ReplayFast.packedGroup 6 0x9ec13390032bea0d1498d4063809e33e4016807d00c603e479f84851ea9018e016811d009e116c67c807d00c6023411b877f08ae514c0a2838d126224fc49e8935072e53ec487414582be00b408e804f08b633e403e8063011a08dc018843b01b6014c03f87c110aa1a64348845728a618640b6923b246649048cb848704ce490c9078199028a1c2c2b5416d805a0474027845b19f2018c018843b26150236046916e82bf1dfc0278cf90d321a44145811d08ae116c016861908764c3c0fc946b0e160fe442f8169070e561421c886d11f20dbc98d91e914221e1a03ec11d009e116c67c802d0876036c03e804101f2015c6da4083a2ca020c920407d81b64c3c08e843b005a013c67c845b00fa05b43bf845701ee06c4152892303de057c92041ef80ae0a9c8a641b18362099c35e8057241d008e07886192a02148434c86910c3254041fc85590e16008c4a041b1a32e015c89b416da4762ebcad8916e81ef1a64348828b023a013c22b945308b600b430c930f03f20904a35870b07f205a4ac2892308722c1c436836f263501f6145811d009e116c01684572046407c06d8681087633e480694e1109a21e427585b9204e212c42b90170d221dfca29861900fa09ec133831d20060a942a981990b3e56143a28739164a10e203ec11d009e116c01684572046407c06d8681087633e480694e1109a21e427585b9204e1a6434894530c3207e4a35870b07f2062c0b9859a80af17f411b8d02809f00b408e843b261e1a0406d94e301de03ac14580f1009e44547188fb3220a015402b81f726c24efc00888fb00fa08cc886407d80fa121c524912080fb12741888e3109d221dc3d4881b10ae10741f08e510bb242f4238946b0e5200341b982ab2191015e01680ef261e013c7d98e31222a538c08e861900fa03dc88680a5119a4c7c23e85050bce17ac02b8011002a011c02190fd08ca40e4248912103e205b498d90db028e299a07bc48524f243f203ec02d261e013c85491051c624454a71811d0c3210ec34080db13ba4434052807d008e233498f847d023614142f3805680fb00b4077930f009e3ecc87e8033023a119414580db0d0210ec88a9105215227748868203217a02940f7805507ee38c434c869129c61864466931f08fa14142f385eb06aa015c0088015008640e403e931b02da15a488d840901ee212c3d38249048a316a0b6c5590a320ca40a0407d8ab6090c5c040578172015c0b58558809f03c414580eb29c600b408e930f009e01f40fb821302da4d849df8041002223ec1199501149251540d8845d284a06ec0f6853103ea121c24e925283eb467c133921883db488c8d441bba34a099c90f41b18c1e099c25a91a50922465a03ed27900f9026e4d0908c80fb013c0f686990d220a2c07794e3005a047430c843b261e036c03e8203119a026c01895bf043a08dc03f87b7036203e4915919703ea14120d8c02d0136047421d80db043a4c3c077828b009e01f4101861929c623340dd84910cc60af40d8809d26863df20d8c11d087600b404d95bf0062036c10e823700fe013ca71930f01de01f498f85e70516080c30c88cd0376198c15e86cd09221ee43f687b70fee1ea42828aaf233a494c92a826703624d0c4d09078843b036c987811d087600b4077828b009e01f4101861929c6233404d81bb0082459435e8491036245d20ddd5bf006207b491d924f175e45bc7aa91a50bfa01fc28282230f6d026e14580db261e047421d802d01de013c03e8203203e40346da827b0922099c81381b1200501f603180312b7e01f4046823700fe1edc3d487f701360e8c4fc92330622198c19f82bd06d247ca04dd22b090a492a046d5d722c901f603195bf24762ebc2fe94a480c71d6c806404f81e20a2c07580ef29c600b408e843b0d02036c027804708ba514c0319361044a509403e80311242499c928925d093a0234274823b10ee480442b8b031ca246a203ed01f2026405c14e902280c7013c9cf811d0c3203bc027804700fa00b421d868101b6018c0dd87b3043a08dc04d8f2b0c563cfa10ed16922da127427488671ca1026e06d8681023a10ec01680ef0c32013c023807d00c606ec3d9826700621174a2986990d220874110921324964944485811b0136110c9ce91c501ea420a110c43b0c5657d492e421da2d202348b641bb805a047421d80ef0c32013c023807d00c656fc018845d0d321a4498780db249e2ebc8b791a51eaa499c03f826702361edc90f809b0f5216d44cf926280c7145480f404f81e20a2c07594e300c607dc9df8011046603c4031821300820a2c9df88fb009e00449b081f70d321a4407580ef005a047430c843b261e1a0406d821d03762c74282870b2a0221d45e1921f0692483a0ddc0310622084c02086990d2210ec340946b07162c0c394838302e606ec1108247245648cc8f4823b0119091e2fe94e1266a212c0ff823b103646cc2e291fe844348ec8fd91af1369087680f9013201a13ec80b41f581f21fdc3d48223155e16cc9234063805a0884adf80310516036c340811d087603bc987806303ea080c10e91652456181411b807f0f6e1fdca18831111f20dbc8f4422181b61a0408e843b005a03bc987806303ea0a2c101827b1f8a404c80682670c0a016401c94e12006212c3fb822084471fdc3d483f700b2) (ReplayFast.packedGroup 6 0x1061f38041042a2fd2064ca7f040229d2011c017169603bc06480230516005c34082391fca1a548ee8175009a33e4866823722824d849c3845d048505d68ec8fe514d2475401985f509264d2442788c11b724b9c0ba4243a84a091c8ed4175a2f6080c8eb40c981924e1c06481b106de0f9c0778023261e57dc319850506de0f9c1b885510a9a51540f48765027e0abc15685db0ab215940c581748363005c29694530eb903260d88017125a0a2c109804126c20c9c282887500460dc414593bf00220834064801d0036084c02093610d321a4400b892d0352577409281e510be2dc20d8d30f004603bc0d882430c32005c496836f04f61b9c3b287dd0a0a1c2435b427b81de090c01181b104f60dbc843852d002e152ca2a829f01d603c430c8017125a141411088750e121682155cf91208208dc81842a98f2e0fb214fc6d3150230ec2d28c0884f7008c07782432bee005ca29827a853b1de4592427b86de50944a94243a61e115c1458c8f01de008cafb9453002e244a0b6c57702d906c60208d9b046e383a011c24904f6104401140f7888a43c2011c69500460a2c00b80ef01ee0f9c121860d0361090e00b828b00461a5407780f704724c3c660825f196a4c6c12384930486309c36c8c2081ef4d8407b427b853a1174a299465009a18640118017051608e413d829f07b6091c0d889c4853f08e422e9465009a4d8414f42a78bea270c32942a59186214c47894e11f410a7600b829d07ce03bc30c869500460a2c15281b181e206c2152c239261e32d498d825f0926307a14fc91313890a76145936101de1a54011801701ed09ee0208d97046e382207bc23901ee4c3c65a931b0926097e8a18fe68493005c5a542398472303c1ae8a8684730d7c1b18a7883df2f6c7658c3081ef2f546028c2717e203dc53e4145a902082a09dc23b046a3f0a053c041057d008e1b880230f0a005c496836f028a0f9c1e4813b289e07bc05386e70a0a1d1443a94550aa1029e2a6879f06de0f9c296833d002e24b4145887508ae073ca71823903d216440539329163908e65298238827707bca298a5300461e7c38a833d002e24b4145837106de513c15e878505f20bdc17483e7028a04ec12382390ef221d438187390e0a0924a718c1308f6422c888926724ca38ec92b4249991e182c9ad843684731d3c0e785770da608e4a8c8e89188d07be011817b879a0dc20b6cc031d123062011c1ef06de0f9c1b880ef00460a2c0bd824928aa07a43d1854d0dce57340d8867102d9092601180ef03de15440bdc36f06220dc417482f705f20af4a27828b002e514c09d8ab302f60a2c3bf94e3040625b498b95850bc210da0f7c37105d20bdc17c82bd289e0dbc077802303de092437395cd051607941f3860d036107be145945302762acca298311002e07bc0bdcc13222249a480d908b239617eca72803102f507be0f283e7002e24b414580cd0efe538c64781ef031212bc1104249ab36153a09dc9730ec9008e1b783e70046005c49686910d32186467c813b07aa1c2c19480f1008e2c22121ca7d180a1694613413b86de0f9c09d8017125a0a2c0f281b1210e1b74075824306521562123c0170a5a514c4a9413ba8ca008e1b8869501de1864011845702750916384850482771a643488017125a0a2c1b783e701e203ac1c28245003604ecac983270b5e28ea122c0eb07ce538c34c8691002e24b414593bf04861de458e83550751008e14580ef08ca323c30c86990d220ba400b892d06de0f9c3b282450022109c0114245802e514c4a9836f07ce0a2c647892d087203343bf80f104862aa419484771392062460f8c37181223d49bd424381e2005c496870b04420f5211cc953181a302c60786cf14f108ce12f8aa106be2ada112c06306dd066e1c686dd0335088e1cd83b31609088605680af07ce250c01581c902160cea10ec36f05760c1a100c2151d9507d65e08ae483e31e5c4d141ef8022540400741b1845e0044a8088fa835316cc364416d87aa4c0c2d0415f95da057c1a883591559057e63e836306be2a2a0a2c3e70d2e1a3c32d8736802f1a5400b411d87ca072207cd17b219a09a48ee40f7842a104a041c95f1a2901f61ea83d9055a0e52031c33911ee0cea027c4010a9d00b62f186c8802f0474016804f08ae514c031807d071a24c400b893d072e1e740f193ac80fb01f4016811d009e4c3c0318457223a514c49080a51c62186421189930a0a1b9c47c836f21b501f6016811d009e4c3c031845728a601f400b811d009e00b4987806308ae514c88e892101060474027845b005a4c3c031828b191e115ca29911519f243f43488699221a01f498d84851c62186407b90ed06de2c74214870b058a2f0a07bc02d00c60e5c139880d10864c3c027828b191e42a408e845b1f66115ca29911519f243f4886807d047212143bf911d1c62008c05780432072052452983eb1545020e0278cf9005a4c3c03190fd222a4434242877f0516323c71880f680fb57d488e4063809e06a408e804f08ae514c22d8cf9005a018c041900c80c7036c987811d087600b4027845b08ae514c03e80f90516018c101820101b6047421d802d009e115c2fe807d028a014ca524145a8a657d48b940f9975e57d4933407d80724c3c08e804f08b60a2c031820308ae514c016843b2046))) (q (q (ReplayFast.packedGroup 6 0x9b48bf891523b50106020815f01c22b64257422b87b608ac647822d027a584a257c045270e2712070cadb24062b6c02290d70906048c83282e518fa2dac5b18a5d01c227aa256c60b0c3d12ae4638fae893f192424ec1e30cd2561a020c04502be120c020849d0a76127c311449d82be2b6424e44a99f423f941368ff2894b271c86644a194e62cf403c8be2893f435c8ed826d0d2a480224ed0d723b60b849014487842a0ae2020c7691f423f947f78ff505c201021f4d5af07e6335c6b1428f87d20a36147828c8907005c311448181de023a23dc201170e0d045d1447185c2568a234c99921c9112626d95a488630ab438587791552096cabe8678885f28543be8ccc885713046924429997a345c1d88c76851f005c147441d9236256a209ca19187a30241db8af4881335449968d42880f251c9554401871a064c01343fd807626120c4c18f031207221fdc78116390d2ea51834b17ed0ad625f8c2e842b041c10a411d8e12073a085c10b020e047415a43f989020f9631a8638874f0f941d343f79a26137466f43ef8aba13fa1f2d32314621334684439b897a0e6a1a9cb6b16ca132c5b6415f82be29841f2836106a50f9646e8b9087c70f9c5774139827224821e4c3c90f490f868e08660877f2ae429e8d108773195c36443a9861e2cbc18543a7945e341c2678d1c873f30942348c22873755ec670439197062e2c1cf8bba87170edc64e4387929212e2119c23314c50e16156839100c71de403143839552091a1c0c01526e90d564038c4a86a330dc4fe84cd1855021600d8084869f0ecc9e54349898224ea1a2c57f12a90d0e01b8848833b17dc0ce433f8f36131a18ec7a10b21068601c930a80d301a40d040a78426029a18bc79326e10c0e29c8448840327b45d1419b8336080459842fd85be0b848354239847257ba17bc2f70926207a17bd1f3090a47ea179cd111a0a1334516424389260a9a110c24304410a7e9209237092a48fa124c9a928b105c60b882488487090c248849523d10a2e5dc8b8b06c2299a13dc9bf0a5d05c60b8835d06c63362124cb8d17920d845354247aade252a121d1fb23c6125c8fc422599360d3a110d20523ce124c8fc421582160722100c58b1aa107be3c883ee8363250429341a5873a329a0cdc5b7149e058a0bec5851a5505d6aaf8a8706a6303a0b4c6e3039d05563cf87548263455c87282371ff904be47d822e81931c8481040c5815a02bc01540b38912401a020c99717d1005e00b824880472be41db8c4c802f005c604804128a614b4a2a869500460e5c00b80b30b2e08e406281db1876569c35d8bab0e0e579a062c397053e05f45288b75150d02ce02094530a5a008c1cb801704720afc05980c502ea080403c81db0ca20fcc08988410fa61ffc4708155047e08f409781fd042630ecaac95e70de21bcc35d86d3044a0c3a062c041002e08e405982bf28a614b4a2a85770d32008c0bb93b51502076c1f98841108a1f4c3ff88e11076031460d8c4d188601e437886f30ca2055411f876328720692062c1db07e621043e9839f182e01e40aa812f17fe0f940b485588167005ca298545057e2a040ed83f31082238461d94511869010610a86990d2a008c1cb8017018a010411c80b314a606c409885771d12032457b817d8d7605b63838baa82630e5c3aa87570e0e1aecad3936a8167010428786990d2a008c1cb9319018a005c14581b10336076c0b68bd91832311c12180790f2e19dcad38bf50d762eac20094d919f2304c61194f1202901060628023002e01040ba82f7040201e429e879d06ba1944744834102fa091c5794041802e08e40f280c500460e5c00b892d051606c415f81ef03b60fcc42087ff11c204c45ec8c1900823124623831d00f258641d8839f047a2fd45f48c0105e602ca098c017057e008c06281b103de076c1f988410fa60794496828b1d1205b41a080cd29c6091c647860b04f604c4217836f0dce088213dc0cd03ca10dc03484330af9091e26885851835031634c869500460e5c00b892d0472031443a8755175615dc35d891301933a245418a43188d031600b8239019203144898302818b186434c86910046005c49680c518920dbc1cf86e70e163002064c017057e08e406481db07e6210447083170486091c1a08e8904f6309ca288c2081930c5c00b82390c321a643488023125a0a2c54182fd03de1c2c4a986e701910c5e00b82390d2215841218247062d0cee1ae834083372a0c53d8a7f098a0d020b6cc13068104c60ed81e500460e5c1458017019a538c2178c8f198204c40aa891f00f2044c0b6819a826304bc09884332aea2fe218ecc19189201e41d88791073e19445f48c0102262b120f7ca8303de3a2210ac0171811031600b82390516311c5ec8a8304861e5c0ed941107e630b441e866d018a204413e8213042a33045fa4317802e0c0a0f7ca890b0a29f2064d3a1107a20440f7853f019229c20f7cbdb17ee08540f74303aa7e3a2217eca89073e29da17bcc151891048608f812100550bce05680af03160bca15fc7970f223132121c2470516005c6238bd9150630fc121879703b61b641f98841107a223447088110a1a1b0c20b8ecb29c630b214fd20d14a109ee25f85851865090e6238a83187e1e5c0ed813327a1080654483b714a105d660d83b715e1) (ReplayFast.packedGroup 6 0x75a04bd1c1012e435c90080e107ba187413694bd0a120f248ed406da61e02a49c3806c815301b4146810f002e041c34a83dd02e202a40f68cf9105a27b4888926704d246820f6c017008201b4083810f0d2a049471e828d07ba23e41138699050a19d404b8465048a0d6c1e68189065606a41854125824a07b413682692315091600b80b6824b131488e40a9808201b4083810f0d2a0f7447c828d050a005c93d809714de0f1c88890b904d643a471e80a9008e54240e48943014a4424244892281530a3447c82270c321a6414286750876005c93d8097057a119487c835b0bea1e2c81b95e1223216d408685f1048a0492036c06d082202a20ebc0d7051102a6146867500da005c083809700820af4b0882b3046623e40eb8403198209dc71e860b051202a457d42b38d2a1bbc15941d7846623e4201833304ee075a159cfef21ae27148f294ab089647da13bccc1038a4cbc372833880db041c02082bd0566005c348830719f249ec023828d11f209dc0678289014600ac4a1806c860f1864348869900820af408382b3002e49ec232828d11f23304218932f05124d749558439002253b2159cfef21ae452c4e2803108761a5490091f72b7a1fac3f987a910a64d248f28cf9273e47ac1d191f0820f4c3c08342458d221a6400b927b038e146c1224139802e49ec2f386df0e16098a083c107124104963808c8f08da035c95583e5065a0cc405b82c703120c1a087c27f0519041e0838699021e0a3c34885b30d2a005c93d8ad90352186443a85f10a0a1b9c09282b3252218fc9cf8464824b041c147801724f62b643488699021e06a443a85050dce16cc30c85f10c4a57d434a868111f24c6c38a9279196a10ec12f85f509262afa08ec363069a2a744eb84cd1531043e56c81070d221a64147813900821864490812508861a4434c828f002e49ec47c810f258a1b9c08e850287a7330447c4139851e041c00b927b00821a643488ad91242186409c81690be21ad4092c30b024a0c2209ccad9020e1a543488699051e005c02085e707a6073c386813908aa02dc23f830f0332114a23fc695032a114e110808287a7041c56c89212bea1a54373927908ca4a4465a931b04be124c04143bd80223a1a1adc1f705e2010c10892d308fe00aa1acc26b04da42b21aac61d0c160cda080c28d052e03ac14440ffaace3b1408080ff0ab24f32150c2a121b50d4e147812485cf0c2408194b4824b064c0218b9d024a03ac078821085bf01341ab42b384fe08aa0ebd4bd0511041e30e860b066e188a024c275051901060248017008205d40838fef03ae47dc15982df00e6136453e42df802e27f2159ca8300e627fa0ebc04102ea041c0248b4f0307005c4f491f709b22d1a083c9130083057c16f80450566041c02480170082060c4e281d70d2a275454a920123ee09a4266917f151e4ffc46c42df8566041c0248a5d02be075e00b81830d321a4434a920104da476c09181d68567057c0838049008a57d415982e70d260b7a173d0d503fe2a4216fc01713b50ace54a81ff21aa1a5486d8abd09261224867939f21a50aa617091d8820f057c0838097008a012400b8fef03061a6434886952402038413681cf23b61b4c09181d7055231f403985a514090aa65dc85a516c1075e832809705ca25fc90184430d99041e0af8049008a57d4083853f18f214fc00b81ff1f4201cc5204107abea0124022801718fa07fc9be8fa0809301240ba810703fa244c0c14107809205d408381d714b5041e0248175020e0d541548b50820f01240ba80410876041c0ebc2a90092244a083cb53167a2d3c0ee853f0c3a181c9c1860b229647ac083835b113a114a083cb4f030a138c2a389e8809301245488045020e2bb40eb82a9a70627120ebc04916fa31f2024c1070092075c576835915b9075e024810703fe545c0c1404982be011408381ff0306012402081d7051a2b3c86a8835270a57f20ebc10703fe060c0248ad28307011486b4049808a0124083853f03fe0f8486d864b1a21054607581d68093041c0ff8151020e07fc02483e121b6192c68a4151808a1eba083c15f00820a340838c7d16d629745b088b306060d4c9c28b68820f57d414b804521ae05441598bcd14da2e3c1de8795075a0aa4083884125ea209447086bb030613a41738bbf05324b4a159ca672bea0a5c0a884eb0f320114257810725ea1aec0c1906507a60aca0c1c28d04ea1ec402290d7012e0b7c4bf91db0d5a1cfc399867d039e1b940c142b383ba1e6498e8bb0820f077486b92f50d76041c832947525122dcc27383ad0326476a083c09705be25fc8ed95970566041c2ac44eb9722552c26b8ba6895f22ac9c9920282a30a3402290d7012e2f245358bc7171a12bc3c983ad0552076c8ed884111c205445bc84e9177a1b9c660856d050e45fc3a18269240113a63ba82e528990ef65e681dd179e0eec1de86bf0dfa2ba490185770af61b2c6db8bc489cf25fc0939064895f2f1c5b5897b1796480c324865f2401060e14682750f620a5c02290d70e924804134917f26f212bc0c191f6899f19245dd4283850618da263d17d23f609a486a43c784760f1a262d0b904d643a2255ca7300e627d209dc13b095512d68a790dc895f25243fe43dba58a4a4429185250c2a549a020d4690081038686b920104d2)) (q (ReplayFast.packedGroup 6 0x52541534449889229042618d24889312fc26c8a34873f0e7c4c34431936611921c3c425070d0e7e2bc85851a950d1e4bb897883830e7c1a341978382065a07bc0f728b90e2e25e838a803337ec00c44298f22580a203c1fb135d0f760f28ade87b707dc5b8429d8f020a720cbc1b3032d0a0e24b888483870a0c0e1439f86c2321a1c1c42707050e7614181ce8447088c94142bb9cfe02dc9af82ba8387070c0e7436b880e02a216ec39f05ba136426b8a0085fb205c1b542e38d6e13f42818765050a043216ec9ff09b6311216bc5e30dc255da16ac2e3073a0b5416e903085ab0b5c16a903a85c7129417e90dd05c640ba154c2a9136e0b5c16d90e4855326dc15490d4873b0b6416982db20f50dee1bd89e114260e744f343c9884a19ec2594359a9920d62165cd9f02d60b2a1e3c0152a610e0e1c184b883633b1478281b0875706dc32c4019a4f6360c00c438f8f424e92031c2ad00c60e3a1a6c6d906990e9e397873b0bd90b26164907324420b448db435986b24a0426d84d714490e6e01980371f190e2e2f7839b09ae33b2165d3691b3e178c2b942c98592415c17191cc85930b24165908e87130e9c54f8388834b25d40d2838b06e60eac4ba43a187b625721c4c449146e130451c438381a2255a1add021046e45c21acd4c9250a338a1abd0f522c208dc804434d8f2623245af434b8fb20dba199c689004906960d28cba849f2aa41274307a596533216fc6691a550ade5588b9700e628820cdc8a906dd058e0cd81628217042c15b42c7a8864a4405442b388d211c488b82e3206907b60f68652838718ec1c481c30d650a9e38485748543124c24492088447088cadb8b0e853f1934362425f81761d42123d5050ba9075e134904e81ef075c07b8fa483af10f42258fa6800f1a54003409da0e6124c83c40078516001c04e87a3002e02dc9da826b05be251c33981d7051902769878017016e001c3d18691264a5054a7c8195013a06a4187960b0852477a10ed20b242a123490f42158c520c1a08ec11d081d0806339846c80830a7c248849324e1001e0038551008107b696d840a82d305a45c983ad16dd05a61dd83b516c1001e00380b907a6152a08ed2db0b8500fe1538200800f4c3c05c84570c3210ec00b927b007e0a34416800710ea1a5400386910172152c34c801724f60a3c0b48333023a53e43a7411d8d021c54312811d002e1d2c0f6411da636097c65a84930696037601980391f41001e34a80b90a960a3c34c8691035203745a580b90a960a3413a86812636097c65a85f50926047410a8db9117a230c4018853000e102a06ec28d051e1a5405c8333002e037409c81ed844211ea09cc01729f1037634a80170d024c6c12f8cb50926037400b82811c7a24545608acb0a0902ae31e80ab132605a206ec29b042a12d4134862929f2221486c403f8172152c34a80b908ae186434c843b0666005c93d868119820a34416803f01ba1c5443a8751048e1aec5a98b432a9227a206ec333198200fc14786950d321a4400b927b0d0206a406e89d3263607b43128629129e085438594bc81bb0a3c0d4830908860a8201fc28d0a0e0a3c34a80b90d321a4400b927b095203e40518281027217c49bc825b0c7609ac28286d30a32144c163803f0ea22d0473f821c807f1b2415984f5007e4df41d0842f01ba5462123d31b04be32d424982468543005c93d85f10c4a1a040f68b4a81f30a841ac80f886974c6c12f8cb50bea4d9c9a443338a5a02e2183c5f725da082a17bcff505ca3e3a145c28b174a2a9c1b18cd085bf4ca413542b38612524c18742a793da1f2c4f942a58e4234c213bd481040d09ae17b91e912b2478a123d31b04be17542fa82a4842b42b489382371f9504ee34a83e081c3147c56340b981c2010405c8623002e53e42c740b9808204ec00b93f304ca1dcc0cc80b906ad04ee02094f9027506160ca80b681c30614020828d019607a400b828f071a470432b93f30ee21dcc3d085cb261e038441380af015a062c3648b71061e040412382632516085415b40e1830a010400b93f30ee6038405cc047270602e4051810081c3061400b80e0830b010405b816f052d04ee2c78296820f19cc00b846d279901b63058afa8083010414b80410c3a182c30393830c46041c0368547047211948fb804d02760612020c6950081090e34a829680830104311810700da010400b876904723fba0c1cc1d2a1e233c18b4041a61e060c306861d0082060c087810700da0af400b824304720a347f7920121ae45fc13a80310bee082c31487eb1006011c12980930169090e21d823921ae479437795de8307060c036810702762d4c5a78a5b169a0c0c5a1422ba8860a320c1c10700da010415e8183021e08ac13a843b04723fbc90090d722fe47dc01885f704161fac3f9880310a623b49a491f1273e47920c1c43b020e01b402082bd027633045a98b4f14b62cfc3ca94a329ea240c3f2920121ae239c93e88af14ca060c5a840d5897203549df41eda63632d4121825e823b005c340892d021e028c6608cb5027217c49bc862503da0d2c08e8a8683db4c6c12f82f7054d05c628485f0827704ec4e24097832602da036c06d0c460b7c03683e100da05c43039383096e47040838041008e025c08080a3070623e20b8c06d01c30d5c31140a98cfe) (q (ReplayFast.packedGroup 6 0xe8c274904701b64a9228cc04d0c4513d693c908100661552256c3d5212a49e4840908f0926156c4c68f99261e13d481d431b809a0c6c193c45709590c6e8479085064e26347cc83d5212a49e484084930ab617d40bc95ad04d20c6c828853d128a411a27ad5ad02f308dc11d817889d30f5484a92792102124c2ad898d1f320154987903b00ae13d40bcd04702f241aa24ac44118a61ed447843e18cca260473f8805016d0f5602683e0866b104422e898d01710c6e134853b20a101368478327131a3e64026908100661a5484a855b269221543fa84930bea0f5410385630ac9013600b804d20a2011ca76404da11e0f5434a90950c5226347cc80170d02013481d8031133609a419a820713d2122426c87f309aa42245a78853168a0c6c3d1856726610f564c68f9907aa41ac11d832687ab26347cc8179208e08dc193d30f207505e64c68f9903ee1834146827f050e4e0c82886990d2a423c84a930f207600c41ea81790e160c9c1b743cf8c1a04520bcc27f20a20a1414386550c1a09d46fa8569261e40ec1e7907b061a05e428c43cf931a3e64987903b006237d40c48115079e42544cd82bd0c5209a4105934504a10f5613486290caa37d41b9828d050e0a142b4812306ea41ec1ea8189092a124c05b909309d242022b4c31f0fc60074359869927050f562fb8df520f606241e783d5057a1c543af820a87cb0f948e04567887611748479349210114ee018810f051a411c13a823718a61fdc3f5853a8acb3e642029047000e08dc29cc5392955158e134810f20a1156e2258555931a3e622a9d325016d1536249908e8a7b41ac01c85fd0816212c3fb81fd046a56b4a5589f904d20af416a82c1062241445cc8122811f00ec71b4087832a1d5a042c03d01de023c043828f01090f1e14b828d0cea0a221e1c78d0f360f0a1d3c3bf074d02261e380890aa2559c02e805b03ce20ca299c2810519113e2c586b884b30a342278259055a1e043bd957289eb08ec59540a78ef21dc405384f48937288466f84d919e511c64ce842f06be00fa227c021002609644b042eb85d60112222c44d0f0d094e3118243a70e001a0a8c5fb00620b6c11d82088247094c09180db08e2470c0a8804b238d054698790cb131a3f8c0188151227e08dc09180db00a64734129847123864acc8e7844f088a01fa091c1230486471a238d30f2196054489f91cd131a3f8c22585fd00a608dc1298663266a0af4248934323a1048e0919279238511163db87a907464e7c8e44123931a3f8c8e6844502a244fc98790cb046e094c758847129565384ad682bd10961ea40918e49074646e424d91c904da512c8e9424382a244fc4c68fe3261e432c11b8253239a3ac429991c3089611c4a5595ad057a048c8dc826d0486474a299c2530097115402544bb81de116ca9b4471a39a124424291d109764722129c25308e23f8c2998cf9238514ce0a8913f261e432c11b91cd08961e1c15e853288e3094c1e0c0ef0613116c01d953684a7054489f91c700b24c3c8659059239a0c2434a91d308e246d44c68fe3046e111412991c30a7a1fcc3df83c1290e473a29ed30f21961a548e985f720b200d429dc2090a730af41b84471a61e432c2fb8151227e471c02c8035239a08d4a2b87f310a611c47f19465238610f49a44471888a398a184d1c70612470c23891c728ca3f8c8e6844502a244fc02c930f2196416401a828d04ea0a5c62980db267511c60a8913f261e432c11b94651fc50c2698790cb20b247340a8913f087a094c11b842d1fc5094e01a85fd081a212c3fb804918a505460a88f311fc505469c18eb1051a18340a8811523a64c3c865803104fe45e431482690caa1a0400b91cd0a62470c0238cf90c4211748e7836f284a254c238858e82a31834146827f22f209d47988fe302a204548e94151a61e432c8da823b02a200c42fb82690c52081c3f5880304a6024c2b390590616520a0a8d30f219646e418491ad04ce2cf2091c19302a2048a299c37102be46d2298c5f50926112c0f6452f8076542496888db0b61149e47d92b08a4b05c43644523a87240821edc28507b5148639e873116ed05c639e87310b6605c228fca2d09be344213bc5f704ed146e383952e8a33099c5ef451581c207221dfc79f0e5e196c34689bd02e10eae1df83aa8997005c047442386ba0fca1d5c545084633bc1d584b8866719a4260896283b30d8419940e783b201d42a0879706c257fc073445f8f32132c9d18316877f108c3b987810a8a28321b6c45f258a0db207fc19501fd098613081ce83070efc66f408b802e309c6128a7d1846022c0c1439da85a0e72247d23b245e123c91c450f892e259a281d32b24cd13fe24b898a89fb073c191878289f70b44a7444f5864e08b2275cb4316a6296c4598b4e84c318ec13044e9808e29242ac44e78cae1b32271c9532bd512fe69384bf1a9910e63b294470871136eaea90f4898b197496944bd96aa491a257d1a704d2445a254cb231642135c58d44a7a8be100a252c4970f850f661d483d888ff17e43d6402380460ed41d98b3a856b0a3c584408bab72022c15a8c4488d3129c234447b894e11ec0ec8a1687cb1a641f2447b894e11a455540b381664032238c0b7032226e2234c1e113b107be1da81ee88a7004400e8382854f5714552402d805a) (ReplayFast.packedGroup 6 0x232c1538c1709660cfc03c8c2b047e510c1d78c3b082e0764228815309a654aa153c01718721e6c5408b4b04be210c46588450fbe210447081db06ba032c18181e91876514461a9385074e15142748c2b0f42172c1b786690aee04fcad584fb08be0a9c209815903010c0e540835d186e2a0400b83ff270a30d41818c3a87ff30dc61c83ff185512ce54081db075e547461d43b18c96020a1d6c3b1075a0ed463f43b1987a0ec45f3444f995e2cd42278d56890311ac240431799a2317c2418017199e1e4c55384b319920a2ca28858911ca105c4659443198a0c5c2608cbc8967032c9c284fd06de04fc25981e9074e15142e581c90f424b140c5855f0b4112ce00b8ccf198a12cc55344fd802e333c9c28cc5154e13a4259d31109663332274c0ef0a8a02e2273cbb107562ea21d3c54527e50d8e273879f06c505fe3a4838d074d048e1bf84fc809b2b840bf804d059a048a0bfc2cf12d1050e0a1814702fd0a3e14784e888f70a3c23d4515851e554a1f2c28f07c902261478088874f0a3c1d34511851e14520b8c28f02e1143e1478524877f0a3c1df4509851e14821edc28f07b5141e1478526873b0a3c1ce44fd851e13f2097c28f025d070e14781c28a0b0a3c5bb41a9851e06a227dc28f143502ae14780aa81c30a3c0704487851e121a036c28f00d90fe614783f882cf0a3c0b34189851e062225fc28f0e8512561478a0883f30a3c0fc4481851e1caa235c28f11f50d1e147834688bf0a3c2ac400f851e003a22ac28f0f11036614780d8838f0a3c0e34443851e1ac221ac28f0bd9107e14785da883b0a3c2d943ef851e507a1efc28f0a110e8e147850487170a3c221437d851e10d2086c28f02190d9e1478366860b0a3c18242c5851e0b12108c28f0421073e14781ce83930a3c0e44361851e1e7c382850886870a3c0c38121031a003a186c2db009908a6114828c842f1de410b43098716005c48c42f985f20dc2155c6c70be106fe24b8e2481ab0a3c297409d837e496c245926a80ff4c3c18640598ce6510c06a405780fe02747c88f31013a3e446c6904100ae41bc3028059068640c4155884b0f52107c2839073074641c4184809d10c23e42184d077133e41d409d907920e6124c28083092bbe0d8415e86ab0d990c2609d907904d212fc82542ab807204ec155907880af02747c8805706110d0e04e8f9108761202155d34920e5027604e8342852301bc05c409d813a015c14b409d813a41dc22681fd006601bc09d90790bea1a04348869920e602e42499349109e2304130904b014e0aac29c409d83fa00cc037813b20f217d404e907308964d2442788c105221a04348869906fa08ec155905b014e412c130c2691b71029e14788d904fe006c053826086fb1a64348809d027641e4a5595ad057a09a482580a306c6013445589e302da28ca1b1c28f16810a460fe806f05224e0c1554291827641e4839844b00664d2442587f7013a17d402b95ad04d2412c1b1845720de0a449528275092a41021b1c9a70c3611ac82085ff2586014ca73409d827602721b0c1fd083a4e5a02bc13b20f2015c839849300ff49e48364057a0e6036c24180ef1f2210ec987903100fe41b402b8363208101fe24180ef1f224c3c81880310876036c22a906f00aa0d8c82082ab00fe1edc3d483a306c10d8e00b938286c34e7c8384343a61e40c20eec01716662cd45728a5706c61e4c58981db04be21044709451165a077459883430de61d9caf6868b054f005c5998f69054e2cda1a1ca5715ca0d8c00b8b330f26097c42088e128a22cb40ed852d0a824fcc7b48b1f19de2cdc59486692bda0a9e3248af483bb2cd452b8ae506c6005c59987931626097c42088e128a22cb452b83610a7e077400b8b3308be4f9c59486ff163d07060e082a715910b0e02f805181de4e02017c51100a100a634f802f07be237c50e871b0e2e212c42a87d1005107ce188836e83a300dc1ef415b8aba251a028c3ef00424ad2014c3430586074440d84fb02b622c407a81f3006e0fd452f802906fa143c02880950f4d00a601488308a333ffc81287212045143e39388e92a8111fe0ea8e2087bf11fc1ef44bfa6ba080c6bf8ac28973200c40d869f052506ee0dd911483af42340eb903486370c6c81a802f1f5512ce0ee845e88f717c405d862d0ea911a646a88fe884717dc44488810fea234c105864d2b1d0fa62ca86b6853f0b942f9869d082a222444087f511a60a7c47543e78fe223543f9803505ca1a744438ebc81ff0a3c07f425f83b6108a0dfc4930a1d007e00f825e81c306d40704197837e065a1d2c28f07490f7623d85b708d102c602180b107430634147883283f307dc1ee40ab83f202aa171d3a107d106c61f382e2804f009c0d843838c2a0e820f6c5f503d9059e0f2816684bf00441c141cb871a097a070c1c501c1034633987a3096612e4b0a81b7039603442e885b507f2144c97d442b897e135c21544f5827e0dba274c509022912be21680b8895b30ac3248d2a87ab12bc937431b806200d47ca417986f62ce426f81a4809b4c3c81d831b21220f5484a9279210201344c68f99089a05e425695ad0ac6411c14b80db00ad12b693c908107aa153484a431b895a423c1ea909524f242042ad84f52692212c3d4831b21120134987903b04d2414428c8457210a))))) (q (q (q (ReplayFast.packedGroup 6 0x215c20d884b2a510216068890502a6216c4348085000a226493c8909003203bca4a817f113e03a404440d1810a0064002889924f2242420b85a90b4e00cc22080550f52212ca4a817f113e17d451f840b1136125c05288ef0e621cf42ae843519fa034423e408588c60212044c08f1135021621d8019000a226435592791212241401980550f5252544258085113e17d451f840b1136125c05288ef0aba03ec97d40858032002e39d872f051d001601785ad0b5216ac042843f011213cc2788005001502262d685ab110621643d588510832106c2e993f6810b021442587a911023aa40444085803216a42d581571d5203f427984f1000a175c34d840d088202146c28d9305ea1b32042c085122102264098141026a118ca6980ef0112370a0abc8830f560154409890511061eac0a9c14129a62342005c00b0bae283c20d404b8096242207ec6a501fa13e207dc5130e7a0fe2035c05d00b60e8200cc019005f49e4484401982ae21cc07d889f0be616a498788a1007201ac44c801925be212c42b80e902a6226a00cc06b1132123444d855d02b622d449285e704d24ddc48887d711d610ec3f9885300320564246889b116a179c46b4019891a226c45a85e10aba4ca42f280cd005e56a440984fb23c20064482406b807216a443f806b053e108c48882cf05c2245c4e6891c82b305dc0ca819912222474390898f122e0fa43508d17091a226a00cc48d113603bc00c415790e603ec44f88ef24f2242424b84e5114621444b280ec82a7157468741418b5a16ac210413580aa2412084c5fb07cd03ee1269279113624242e489251ef221ac451885910de1fd443986950cca1c5443f889901f623bc4e78f67123a244401b88e301d903ee2d485a709161632000c0010ed616a40d181af0ec2169c99291631abe1f2452540eda61e228202ac5ad0b560154220841a81d3123407640e586260b0436d40cbac22519c1c686c9229205c205fc3630da102be0ef80e480fb09d4012407188ae117402c8463000d009618b8017004a2edc5338071176a2e8426b88b3177101c618b802500e22e5c53381db002e2edc5dc828b0a8256bc34484d3174101c618b802514ce076c00b8bb70f36054c5dc828b2b5e210442188e1119651445d884e7074e19a43d084cf2b5500960a983170f62120c084807d017e02bc6328acf1aa20d7401286491086232c0388d250cd256aa038cacf06ba009441f880b108222346a88649076a032c077843b270a510c955867f1a7a105c212842708ce14340388b31015a07e41388241051101c6567835d004a20fc462884510e21f7c6a88649076a08fc00b81770cca058c68885a3204e4f6c396815700e21be496e8498815f02fc3d8831702a6120c084807d015e03ec074814081f731a463183b5093d02be05f81090906054c18b87b1051a04d403e823f0f3603ec0a0938508a6135c99980ae826b1e6c12f83f115a902bea21841725564e140658841108a223445785bf02c60e7c68681e5018a11e409a80af07de250c648414182b208fc0a0938502ba0ed49d492170b0a4cca0aecad508120cea0a0c15d076a0b7c0a0415da75212740be8d0482b3005c0ac40fb847e005c333867f01d203ec0a087470692548a0a0c017076a2b541ae81592bd103ee2568d2b076a1d1a074c01709ae579205fc715062e1ec40a98483021201f411f80ef002e0a2c17188411086238446580e9017e03ec0a084d708564e146324141802e31849c295e481f7210c465868507621a22074c017047e0b8c42188cb1a9e345426b864b01d20d0434386671242158469440bf851608fc3cd88350a9654745af80b90ece1b6436a86d706e21a0c4d689b1057a191432185de80fb1e6c145807d1ed24c941c7831d0a8a07742bb83b3277203ec420815d11c2352456694511a7501f614580ef03d2005c33280eb051a056403e80ad015e02fc0a0854502e606041b78257039205941138457210d060629691fb08ba115c110944323da343468284a3069905ce0ca819909f6095c8ee83ad0cae1b24106830e828348a405c825709f502fe5698d151aae076c19983451a523524a2193b502d6164c1be876f0ae101f600b8159051a1e6c0ee841303aa4ee4420883f11c2202c4628271048206041a480bf0282113c6948d4902e61c44644807d058d05060778413002e07749dc883f10160564138824104e607f442088e103aa5604075828d05161e6c0a087e104ca02e43b386670b4225b437682890d7627ea0c0c28b0f362ae468a94512bda343433493851a0905663259522828314b4ada852d0a8a54646a187670c921f82084c48302a6005c18b87b118ce0a9c6898017060635541da8ad106ba076c0ec883f101621143ef88411052032c0f48d530a6a0d1444782711a8e31ec120815916664ed405680af02d6164c270876f0ee607242b885450512250c084846b028105661da81db0b1606040f881ef02b232b437b839505320ab49538c968607005c6a98797264a0c7468981dd017e351a153c017062e2b441ae8d4d054e545c1a042a7802e319c18b8483002e2b441ae8d4d2742210444682a70856344a153c01715a24e14a218d3f082e14346a9423f83c6076c56741d987d610a41d98d55264a2cca0a9c017062e2f5c61c8b4b15021e6c12f835d1082210c3e988630ffe) (ReplayFast.packedGroup 6 0x2e40da86990a9603fc2e7404d88ae145a022c60d00ce08c419593bf057a195414380bf026e011402641378c1a019c1188137057a4b520a9c0390735053e01b803529fd04563ee854a82230acc88b9035222a4394152910e821718bc5da407d80fa0a32075c0b701d649ec208846108ba011c14680cf03120a5c30c80b92a06095c05183c681d703ac023950929f249ec208846108ba00846c1939b031e0a3414b80210c3202e41ed836f0ae60ba412b82b103620442078c3c902c21872075c0471c6d03a690f871f243902466c1809112c1015640c80548067418c019833520b90226a4380b880674c3c81780e920d213dc7c780890d021014085803320b6099c5ab904881d3124c0758f8f0896022434080e9261e40ba074c5f51f1e23c442a87f5080a00cc82d826d01d203c2075c0890d0210b2044c115011241a4987810a811303ac824811509264c3c817803901123e3c22585312b5a189411b88a5207d02260759049261e40bc01c8493022a00ec25d905f087a055caef884f057a022446085d50e2a1b4208ac0eb2092028c202811520d24c3c817826d20b600cc7c7803b01de236ca848454822b13dc20280eb20923e1c0038b5681d71014987902f01d609a4133906920b613dc0198f8e81d74c3c8178039021641a4249862901d607b2085d02f09ee3e3c225810b2b5a08dc1e7903e821713dc7c7844b205e1214248906120ce18c44e781b905aa4e5a075c43b087a4d0482f403382c600cc82481fd20ba03ac8348153029d03ae0ae905d01d6199498a874d20c2122c83340eb82ba03ac11b80f1a70640fa075d05d02ba04540fe94ab057a0134332956b13020f8425f819f01d603c422f832f021500ce0ae811520ba00cc087903f046e058c0ac8b5720d1058e82e844b20c505660fe905d02ae21543fa815302b1057682e85fd006601bc3408695000e41a4831844b2692124c42788c104c2057208ad05d006601bc08a8681002e1a5400386990d2249ec834860d20c6001422584930c4a07b4134815d821e412208ac6570c0e470425b850f20ce01bc05c905d060240bc2fe803304a6418c21d84570922102c82f884b10aa213c3fb87f51182057482481630c1a4e0c08a868104c241a20b1d05d0bfa01bc81f800701d2470413493e120d10576037810f207e001c11b91c102b753ac6294159a05e417430994ab04d2022482441578bea10320a9c49320c5053e8178269183d022616a804d057a00561bf94bd01462e642f380890572067c2438015026e117c4b840c7829e031c17b414f9f4240447c64149899a07020a1d26b0e4249b20a0c0b908ba001a09ec79f2712002c98c41359b1a02e2094c2e9125503f60e7870907f103ee44e8c0a81e700c47c940ed802e49ec1e8821729bd034601a80d081a7408438f901e81a326843f987cf0fd6220417285c7082a160c96440c785b20c3204ec09d091d02860519432813f4b6c0ce40878d5a021c1e683cb1cfe0ae2044c28104b9021e14b879f264a021c9f881550a3639a43a98a1f011251bca4680d305de00840e18381078e02e494895c28113021c14b879f0a3639a43a986ad03f64fc423d86cd05de08a419c40878d5a07ec14b866f0f3e1cc40c89279299e1b340e78087065e0abc19684fb083e001c02d803b0055021e0c8818b0f3e1204003803b29da0aea042c72f0e761412032c72f0e760efc28240018002050a014c0010051018600092a280ab000445d404b8e7e1ccc0e7402f8326021a013c49b0a3e134426a8a40803319d416b8611000d001620e85f0800300144098529000100160768019120a0014017844d0292015200cc3c100010016488800500960006000882e800b14b40008019000a1aac488804326d2009c0328061083e021428e8edd03263c12030c0190d564da4030927b020a010c0158e5d00ca3d9c78285cd06861dc437a408580321aac9b4930f008600042d680a5014604a420f851d1ece38647498f271ce63c6424584b080cb079c782402780860194013818d1e09019600c86ab26d2018493d81050086000404f802b00ca20ba013c0190d564da40308027037a0284058402780321aac9b4930f008614b400085a70392144409e851d004e0e9470c81931ce63b741338c3680c304140218f050802061c0c680c5018e04f40e44005922214b4076800500c211340a781a1109622040428017003200042d485ab113220bc45384f301fa182c17f934d01e6245c30d826524ee0c1c699408580c2113407681a11096220442b8019000a053c02180010b5a16a42d5927b113220bc45384f309e203f430582ff001a03cc2ee869b122e065c97884750be239a41c9889a80c324140428001105e116c030408581de2412030c905000250a4030882e800b010c0008005087611344178e55120900160768039000a226202ac5ab0b4e22540d040058b56169c2a185a90b56224c44b888110a213c42eb840c8003021493c84170032001444f869500aa119407793150002199202ac17f293a186a000c001016d0016002808524f22424409843f01123b3444d400581a2021493c8005003224244098899120a17d404486ab00aa226c3d4884b11e252cc24b891104f223ba074c031046e081a068c08524f2034478384471b4103460428441087e36ba044c5ad0b5617d424680e908de)) (q (ReplayFast.packedGroup 6 0x50040024065803201f493d800f08ae117403291c1052a510c1c4931f0139006603e85530216151403e927b00320ee436494bf1daa0dbc08293df0d521a9c6fd81b506f204da085c07d24f6033c30c8553011503ce946901e817f40240a3907e8033118c22e83b90d9252fc3d180190839022e76a8004810b4fc4162404babbe52ac1368130807f02e402586910d32107400b8fed0a5a1aec01f81a9290e03cc05f807108e60f740b0842e807f005c7f6852d0d760cd412980bf000e01c4a0a8213007e267411e88010de1012e32b86c9010a02e4a5380cf0c3a182419382210c0e3fcc0258fe5051a510c9878fa1052e09b41c7808a810b1a5404293f8807300e430694b0809f0a2c0224039822e10ec0858695002e584401c94bd0152154c027836e816740543ad80b28217045c430843b0215045e08b843b08224d0420140a98c16005c14680a9078d045e21d84ca821b2184085c411000d03ce3a580ca81bf52ec540402780fa0a5a012c02f024d001634c80048043110c77b8021285a0f1a007ccbd183e2e841468275004a28b40ef802701be2ae40078b2727d20e640e9400f81a6037c0078ab9004e2e8466f828d04ea00945168077052e307c99281e71a2e249c51e884103561f4c4b5940681bf037c5d040279742009c06fc35d1571009e14680d319be09d40128a2d03be2e8403b80270426037c4c14027851a034c66f8275004a28b42648d05052e009c1b594cb016d037e3cb8d14801f34440c18341001e3a22069cab9174232f4146835d04ea0094516829700e6034c68a81db1c42210442287d30f8e4ef4686955d0756079c6828b270182037a069cba1157209d40128a2d00e632f41ae81db1a224e8442287c701a64e1468a820f1a19034e5168d0502b24b5a03cc0d3203901d615b807500f201dc4ed407593e201d4533403b8076055c97c40e9853a0fec37440e7805e3232070c1a7108900b645b802d0b31033e28483b8819b244c07640c3924203b205ec21d05424864242920e816302c40619325176a15e45d99325176a01f44f884d925261c145c5879d052e0a343cf8675027a073c1cb80cd279602f40c440c38162042c061857701e5030e00b8bbb004a2edc5338b8b051619ac32395fa816302c4572858b177502c60fa8bb50aee1e849d28ae501622e2c4f88b9709aa299c5cb80e7177102c62c0857717660c74533927b0e0a1e84778852d0a8a2ec45dc8133019e2ea46bc85cf171611dc0d981b70f2e045c09680b116ce13b428082ab0a1631b40cb889117062edc42380c2819f27c426180c117722e2c3cb834f169503160e58199135502b616482eb056502968e0824e80cf03a4910402f86e2064c1c681870086047c01780ad018a095c1a3402f852e033c021802f06da033c017836f03260e340c69425027e107c1a1402f86e2005c0c3818d06ce010c6ed80cf05fe1a544138921005e0af400b930f104e064c1c68195008605c40708343014a028c03382cb1321038600b954d066e306c3b48518819f065406780e1020b50542a540e1852e064c1c68187031a02b4077837102420d0c1b7846b210d033e27a8187031a072402180e1020a033c14640e1830e06340e48193071a03844a6828c81c303843ed852a81c3038422b855081c3010c6ed82fd032a038405680f3a82a0a5a070c193071a061c0218941068e048201cc0390489021e14185dd12dd004e009817c80730f2c0bf400b8016021a00fc03901e5007600e801e819b1abc070402d90ba00b2058c5e3070d017607780d480b7277c0a482248037016c02e801b0161003e0c78017030216dc18485b9033a05ac086819f0a8e26540f2800f0aee104400b80cd0a9210dca4e804101de129c66f40cd819a059a0cfc5b710120c22086c16b061214540f280cd252604340cf88090a8d067e28e89072b5106760c780170b6e06742c384d1095106760c7801707ed063e0c085b7061215dc93d83590ce6063c382879f283611dc0cb841d06c217c20cbc79f0d2a1d3a0c7c18f09be136466f418f945a16142688a288303063c00b818109a21374689418f8302134426f8a2c8303337c26c84d70af2288c00b8cfe82ff13bc00b808702d905f601080a312c105ce2318140814306ec137826d27f901ae07780b6805700ec050947f00d600aa0b8d4ed012e04920b2d16113f2489a0b1c6190be10016348800482c3005c23895a713390106020850281ff3f9c07f8ff109223fb207fcfe701fe05747f940ff81fe273c3328fe5000e099c7c38fca82bb124c7f640bf8d2a3fcc00b8fe7000e3fb40ae8fcb09261a443408d83261e3e8414d8039042a0af405f9277018d05766fd88d882b3112417941578036004446d80ef2a120c12014c2d1005104de2f1822f16f500ae1c68c8d0146061c0c68407005617a4140821080bf017c97c404d8c16013205fc2bd017d02a6054958c826b154456c80ec81ff1a543a087350a0903b61488fef01da51948f240ed85223fbc07782970d020a447f7813521ae00e407692010bea101437780ef23ee00ec25d91eb087a4d2442788c104c253b48bf40ed852213dc7f7406786a2080416e4045a61e1834310860d00ce4e0c118833107461a6434a88d9065619549df867501fe01140fb887503520c2c07680f917cd03fe9c180670c1a08c409f82c30caa) (ReplayFast.packedGroup 6 0x1e7c01a85b7002e49ec19e95f30c32278ca7c89aa806b00d400b80810aa600e43cf801724f61a546068b4f13fe01a460c861913c6311c062839706be56640708af480f7445c39090e4806b0a34145803500f6303201ac017006a01ec5a789ff18921e440498073150501ee34c8081261e19d400b86950062015405b8017282a53e406f8094806b00c4011801701bd008e15f869500aa0e5c34c8081261e19d400b8023012a312403d80350782510a011caf5004611fc1db88450eb2280a04ac695002e05dca0a81950b264cc473f8ca3038e218480c81111f2a00d42914093981a27fc08c83ec80f730344ff888b185900de0179580802b445c08980370506021c31482bd049202b43fc8015216d00b697b802d0fe2177423440618a96030a016c26d0e4200b202fc2351f8d015620280812679014e08a836e805703bc01540498276039c050403d8e46050a01ad01f01923ff2018d279000100861c582e906fe008409140038102000a012cf95206a08dc821400d8eee4762004c61723f5000e88b9021047647f2000c98d000648ec98790f5010248f42fd9009006200042f085ff0c1618349138a5922c20d5c006800904ea478c0d68c5304da1fdc90587eb05f2268483f4001a61e43d48048031000648ec040923d0c3a1a043488699004a00048b0800700a60a3413a803524160be483f89a10fd61fdc0f9821e806b17ec1368721035a176413b40018002043c8c94025a01200048c9930f21ea08ec1ab80a723c5003600092c3232500268b09009261e43d40a887eb0fee00048c9815b244d000e00085c923250006000813b2475000698790f5006a012400090090012482c077800d23c60b4c086862904d217dc390802510060954001809304161fc441c83c502ee4f32012c721106e0f140bb806a801b00048048049005e00f2004c3530091000602480350c524c3c87a82690bee3bec018805f23c608ec10387eb0fe6200c3df82550012024c04a8099001a482c0c9939b15ea036c000807a801b4c3c87a8269006a00c42fb805f23c608ec10387eb1006009431482510cd61fc441c881b0fee012477d82d3078600348df810323c64c3c87a82d3006217dc11d82070fe220e4040923d00c21c841e2817724ed00361698255012a0034004825105260a8c07283150d46015413e4061a3c64c3c87a82d3072e00c42fb823b040e1fc441c88d5247a1c841e281770161017e98790f50062012431482690bee0be4905805f057a0bb417f820b237e48f425c87ea80bf043402482f9241600bc021930f21ea00c431488e305c21fac074812b237d009698790f500620124314826900be08ec8f18081247a4c3c87a8061005a0af401240618e2a1c8474d920a80bf4c3c87a8031009200d431482690bee081c13b87eb10060954049805f002e2eda02fc0971b76482c3929238809341fc01a8629261e43d41348081247a23ac3f588030092094201ad30f21ea09a41b98117010200d48f1805f00c248d4960948d017e08ec11a90091e62458205fc311261e0c3c87a923d20fe23ac3f8882b0fd61fdc8f182db01a20d940a580bf023e48dc07780d508b20592068d30f061e48f48f186eb246e034405f8a5a81a3118c02e4061a61e43d491e907f11d604248f1405f808600d48f1930f21ea018411d82352012017c8b040b1a416010c91e930f21ea0b9c78292391b4648d2030d30f21ea09a4040923d006a478c16d82050fde230408b862900c20bc4905934701620b9c91c4061a61e43d41348081247a00d48f182db167900d608b930d010248f498790f504d241fc475803506de1fac40d930f020a26341ab4035a0fe020491e811706e64c3c87a8269006a48d4a468bb906224c3c87a8269010248f447587ef118218a408b8373006a48d496082e92416092c3c983770fd6206ca46810522c2263480487f71df650c430086d700c100d698790f511d61fc446a87f30f9e0b9401a85f70d8203449648ebd241607c41748be0823f3cc405f411781024c3c87a91bf022e41fc01a82690bee0b3410587f111aa1fac40d837524160dcc91e869f120222c491c83110332047c1b791e2823f0cf410d411786ea0d4c905410d810248f2084c10911e648dc43080be820b0c4418f88b1237d00060a68000820301cc54440e984ce12e201ec03d077a4be206cd0ab0969033e2558b3c819718f433c40b5a5860282045c047016902060458080814b00ec07c408b80160014042c0b9002e0ff2040c00b000a12ba034c1df03c627fa002c005002e181c8e086572706533ca27838d06de02940de801702020204a5e4065a8d60492002c005016d00b62fb8144800b0dc417d8005019600149c382ff05f61d4c4d24005801600142168354800b186400b82fb071a04ec00580050bce00b4042813d058a49e44c689791cfe062c0c8881d07061194032932900d203a427d828101b101961b5828c805b186417d838d011500660a790328017002c311800b0c420734306801905de0d2a00cc00b0c421834086400b88ae08ac0328105019e019400c802d00fa3b0405b87310e7a0f7c93d800b032a4c3c348800506c618fca2d810f033504169948105021701f405b410580ca033c30c807d24f61654045406580ca0ee430c806500fa49ec045406580fa019493d83bf10ea055430c80b7079a))) (q (q (ReplayFast.packedGroup 6 0xdc1b7930f0056007c339801d0b4600ea00fc67308da1864012858f02de1e8c2e881b71536019c2d0800908ee007a015c6190ce600743cf802b007a073c14689cb2556035c065403b81a601044908f011cc900e601b8673003a3c0405c40378d2a002c03840258ce6006400e8051006e02e200fc06b007212541b4400b8016186400c801f06e200ec2a580250a2601fc025c6b7006b00d41d1403b86e2007c00580190a8a1404004807e804b0dc417484570002066c02c8054803f007c1b8402380e6009401d802303fe0eec877401f8012115c005845d009600649878691092a01ac00f886100fe0dbc19183e50166034a00fc69106de006498780090d321254035800b00fe117425e82bd08ae10ec00095dd06460f9407880d31046007c04684930912457a025c7a300a5007e97e823709862ea200cc0370032186443092b3000e56040278043031a061c20f83db025d006601b88612566090a009c153003e0062004c027051a015c1b882e906de012c4c6810b0d3249e400981c5050a035c094800908722622009c027051a19d40c483250652004a02bc02702160664a0a401380ae004c1ce407780fa039a03ac07d019d01be03e80de80b701f402d406b8236058a034c07d0121019e08d80fc80bf01f403a405d80fa05e202bc07d078d015603e8158809b01f41a8404b80fa25e2024c07d06f500f608d83e2807701f4546403982362aa201ac11b0e1100c603e94f88057046c05d402980fa07aa012c07d140d008e03e8a468043046c12b401b8102006c7fa805f1f69006e8a780d8802f33042a74015903603d4458869f04323152007d2791fee04ec7fe90030926003a001c017016e1e7c00181990d2a4c64992828d0102278c0049611262e4aaa001c695002a005c05b817b0006005c05b80b9051a521c0038285009e062200ac0810ead003604f840e8007132c006800308c60a2c066400d802a3cc41e9800c802b005479884cb02e603b200ac4cb001a1864001869508c2116c6c6828b051a20b434c8691014a02ac1358082801b132c00184630516030a004c3090001000e26584630f464cc400b92e88003000c9878695002e005405080a3011600240018017261e0054024898d0636020405686950142028c34c8691014e1a0400080210502006c131816d0046009488b8fab21ca40d43908029001a07442ee869d023a443c45a84da805310ec07b9521009a00a44f2807710c900a652a8432804b0004040826d1ffa4884098805713a2111427f89bf2436487402684fb016d008e5d7921f02d201fc156836e80371a54001930f002a02840108281131a02040048017009202b434c8691014e18942f0825b019658440e5843b003602f426d839104da2eba010c001131a000c00a80810012005c9878049015a1a6434886950142029c05a82030c4a584421d801b017a136c55a826d24de2ebc4e8401b8d2a12f4000831b0d02102c42a884f0fea230400d864f009601ea00ac98d00120a3400b80150caa0a140c480b6802b1a540108055002900860048017000203ac1b840158006002400a869505f24c3c0eb808107aa10140118a450041008e001930f0d2a10ec05492988043008c46f401580120be4987831b0d321a440408695002e14cc087802124f2000425e801508761034011d30f00120be43fc831b072e1a5400b868110aa1fd400d8023041200941ad8087005253e480e4029846e00a489d4023a22e3eac81a80292189006e88a926f175e026a00ac0170012043c00a801b00ea406a00dc371025214da00ac6910012005c34c85330042043c1a5400d802a444a004c00900064c3c34a808100460284154800d00560c3c5b3400d801a006a011c00d0076006e003814108210036001930f0d2a043c006400980064c3c34a8009001b0a2c2634009801200c4202810f0076001a004c69500064c3c00d800d001209b414590d48037000c987808105521a5405080310d0200ac651828b21aa47ec8fe802d23b1000e34a8017261e0204049801b004600e401e80350552000c4fa830f032a01aa01ac03d003615dc01a8017067a23f44fb403d803615dc01c803503c24f8c45687c50046024c987869526b2038c037807700060cf400d8577006a23f42db828d2be6301c9c280fb181d000e00680030e42002201cc023003615dc034803501024c3c00b8a0318221e7447e85c1067a05d4060830f1866065408340238272006e040801724f61a5400d802325de21d43b44023803600f404980170202280a00dc03d01021a5400d833d00721d5c01880171406038c3e28843051a30440ef93a100460faa01cc01b067a00f400b83970072280c60880e303be0e6201cc031261e019c040801724f61a54977803910ea01747d590210fae3e5200dd30f006200f404080170036019c12480b700f230a41e68be480f3101434a8017013a023c079401ba61e024c01e80810d2a005c3ab82a917d630441878a8906ba3fb400d8f0080cf005c04b403d802e1a54040803d0076037c03c403d807a019a049c28d002e27a45a181df17721e5c11c83f3015e210442280c1111a1f1c5a480e32886105c2758a5b0ed214341d58b4c80d301a434a80390102005c93d809325de47e443a8232812701a4987803901021a5400b94f9030a0aa44f1830f17c501a634a80390102) (ReplayFast.packedGroup 4 0x3e0078011017250540f3948703160052007c8f9001d005628380068023000c05c930f2b02561400a800d00220a3434a808102e609fc95883d901f201ba008c28d002a0034ac29581261e000c34a8011000e09fc04092b107b20ea407c82d509410056ac0930f000623e40af80810751004614686750172011c2ab8068801f04d40088060801b00340448fe6801b003409d8ff2801b007c7f88497261e3e8406e8015001e09b439284a5001a06fc1238fcb05c21a042b6801a802b0d4c00a401f802a19040198feb091a4c3c0ca801f1f4203747fa89651096215440187f525ee003c2b78fcb053600349ab8e250e2a0dcc15e83d68067392c00ac405261e190401a829b021e190401a829b1f4209b400780a301fe00cc7f385f507ea001c7dc801f1fea031c966898b109600548e08bd31fb900d67d0801f1fea3f9c019815d2a5500ae111804909aa0692012c05f001d007e002803e8023007400086950c32021422e84630a8a001c00f8045004a2bac1168231002209fc106804d01f20624ac2402588ae1864012401f810a151422b8619003a007c012c4c50dce00d200fc05b0001007601b80250d2a19cc00e8039067a00141b8930f06de57e493c802b003e248401e803b0aee066403f8321055a13ec27180d700c900f601c92790d2a)) (q (ReplayFast.packedGroup 3 0xdc41b78005001a0964156807f008601dc0108062801b001c002837124f20034000930f0006004403f800f008600bc0d981bd0569004615e800505da2b6400986950d02017c01290231f5e00b4812400f800a0dc493c836f261e0cf43b2807f156600bc014805d00da57dc13d400d8002001c00187a30cb24cc40d981b506de0dc41c2802b0049001e00180b9261e0044003941501020064145803105aa0c3c0068c7d17ce2d9c0118a90800f003c14680b9000e005c13f82850029005e22e8016802b19d405c85570511001e008800f051a4c3c05c8695000e09fc142808100320a2c027800d0312577416a80f900e9) (q (ReplayFast.packedGroup 2 0x740008695000a002c0b78054800b003c0038009000a000c93c8619003a1a5418c958500160dbcab3843100fe4b14373804a80070044003800d0032000c009961128ce0004002837106de01fc156832307461c4c01294cb0055004e2a8800c80230024003400da70e001c004800c801f0dc4003400d800e) (ReplayFast.packedGroup 0 0x9c4c680070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30583 : (runProg 6 (evenMask 217) (s30583,get4 s30583 0) p30583).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 17] [30] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6189 := (m.poolC false [17, 29] [30] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h42 h70 h76 h84 h86 h88 h96 h102 h104 h106 h114 h116 h124
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30583 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,Z6835,(R u1 Z3 1)⟩,⟨Z877,(R Z4796 u86 86),Z7680,Z877⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5359 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2607 49),Z6174,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z165,Z3697,Z7136,Z165⟩,⟨(R u88 Z1158 88),(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1922 u102 102),Z5573,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2859,Z6336,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R Z7258 u104 104),(R u65 Z437 65)⟩,⟨Z1332,(R Z5127 u96 96),Z1332,Z1332⟩,⟨(R Z2133 u106 106),Z5783,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),Z6546,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4502,Z7432,(R Z695 u6 6)⟩,⟨Z1479,(R (R Z5249 u84 84) u102 102),Z1479,Z1479⟩,⟨Z2357,Z5951,Z2357,Z2357⟩,⟨(R u127 Z3257 127),Z6696,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3560,(R Z6868 u104 104),(R u65 Z28 65)⟩,⟨Z940,(R (R Z4861 u42 42) u106 106),(R Z7717 u104 104),Z940⟩,⟨Z1791,(R (R Z5384 u86 86) u102 102),Z1791,Z1791⟩,⟨(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),(R Z6206 u104 104),(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3741,Z7180,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1248,(R (R Z5002 u76 76) u96 96),Z1248,Z1248⟩,⟨Z1981,(R (R (R Z5656 u42 42) u96 96) u106 106),Z1981,Z1981⟩,⟨(R u49 Z2927 49),Z6428,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z502,(R Z4106 u76 76),Z7288,Z502⟩,⟨Z1370,Z5153,Z1370,Z1370⟩,⟨Z2235,(R (R Z5817 u42 42) u106 106),Z2235,Z2235⟩,⟨Z3195,Z6580,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z728 15),(R Z4606 u102 102),(R Z7469 u104 104),(R u15 Z728 15)⟩,⟨Z1505,(R (R (R (R Z5278 u42 42) u84 84) u102 102) u106 106),Z1505,Z1505⟩,⟨(R (R Z2399 u102 102) u106 106),Z5991,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3293 127),Z6752,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7057,(R u65 Z65 65)⟩,⟨Z1023,(R (R Z4885 u42 42) u106 106),Z7761,Z1023⟩,⟨Z1822,(R (R Z5406 u86 86) u124 124),Z1822,Z1822⟩,⟨Z2753,Z6246,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z309 15),Z3813,Z7216,(R u15 Z309 15)⟩,⟨Z1290,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1290,Z1290⟩,⟨Z2033,(R (R (R Z5723 u96 96) u102 102) u124 124),Z2033,Z2033⟩,⟨Z2987,(R Z6466 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R Z562 u76 76),(R Z4250 u84 84),Z7332,(R Z562 u76 76)⟩,⟨Z1397,(R (R Z5196 u84 84) u86 86),Z1397,Z1397⟩,⟨Z2262,(R (R (R Z5841 u42 42) u106 106) u124 124),Z2262,Z2262⟩,⟨Z3217,Z6624,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z749 79),Z4678,Z7591,(R u79 Z749 79)⟩,⟨Z1521,(R (R Z5301 u84 84) u124 124),Z1521,Z1521⟩,⟨Z2478,Z6106,Z2478,Z2478⟩,⟨Z3359,(R Z6772 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7110,(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z7818 u104 104),(R Z1072 u86 86)⟩,⟨(R u116 Z1860 116),(R (R (R Z5474 u42 42) u102 102) u106 106),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u114 114),Z6286,(R (R (R Z2802 u86 86) u102 102) u114 114),(R (R (R Z2802 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R Z375 u6 6),Z3860,Z7239,(R Z375 u6 6)⟩,⟨Z1306,(R Z5063 u84 84),Z1306,Z1306⟩,⟨Z2049,(R Z5757 u102 102),Z2049,Z2049⟩,⟨(R u127 Z3057 127),(R Z6506 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4344 u42 42) u106 106),(R Z7355 u104 104),(R u15 Z634 15)⟩,⟨Z1413,(R (R Z5224 u84 84) u96 96),Z1413,Z1413⟩,⟨Z2329,(R Z5864 u124 124),Z2329,Z2329⟩,⟨(R u63 Z3235 63),Z6660,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z767 15),Z4756,Z7644,(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5329 u86 86) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R Z6143 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,Z6816,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3524,(R Z6841 u104 104),(R u1 Z8 1)⟩,⟨Z888,(R Z4827 u96 96),Z7689,Z888⟩,⟨(R Z1734 u42 42),(R (R (R (R Z5366 u42 42) u86 86) u96 96) u106 106),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6186,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3706,Z7151,(R Z189 u76 76)⟩,⟨Z1181,(R (R Z4951 u76 76) u86 86),Z1181,Z1181⟩,⟨Z1927,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1927,Z1927⟩,⟨(R (R Z2884 u24 24) u52 52),Z6402,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4024 u42 42) u106 106),Z7267,(R u65 Z447 65)⟩,⟨Z1336,Z5134,Z1336,Z1336⟩,⟨Z2191,(R Z5793 u102 102),Z2191,Z2191⟩,⟨(R u127 Z3162 127),Z6552,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u70 Z705 70),(R (R (R Z4528 u42 42) u96 96) u106 106),(R Z7437 u104 104),(R u70 Z705 70)⟩,⟨Z1491,(R (R Z5260 u84 84) u96 96),Z1491,Z1491⟩,⟨Z2364,Z5961,Z2364,Z2364⟩,⟨(R u127 Z3263 127),Z6711,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,Z6883,(R u65 Z32 65)⟩,⟨Z961,Z4867,Z7736,Z961⟩,⟨Z1799,(R (R Z5389 u86 86) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2707 49),Z6214,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,Z7186,(R u65 Z237 65)⟩,⟨Z1260,(R (R Z5006 u76 76) u96 96),Z1260,Z1260⟩,⟨Z2001,(R Z5679 u102 102),Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z6434,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4164 u42 42) u106 106),Z7296,(R (R Z509 u76 76) u106 106)⟩,⟨Z1377,(R (R Z5165 u42 42) u106 106),Z1377,Z1377⟩,⟨Z2240,(R (R (R Z5821 u42 42) u106 106) u124 124),Z2240,Z2240⟩,⟨Z3200,Z6588,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z734 15),Z4634,Z7481,(R u15 Z734 15)⟩,⟨Z1509,(R (R (R Z5285 u42 42) u84 84) u106 106),Z1509,Z1509⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,Z7070,(R u65 Z69 65)⟩,⟨Z1031,Z4890,(R Z7769 u104 104),Z1031⟩,⟨Z1829,(R Z5414 u86 86),Z1829,Z1829⟩,⟨Z2768,Z6254,Z2768,Z2768⟩⟩,⟨⟨(R u79 Z331 79),Z3828,Z7225,(R u79 Z331 79)⟩,⟨Z1294,(R (R Z5034 u76 76) u124 124),Z1294,Z1294⟩,⟨Z2037,(R (R (R Z5732 u42 42) u96 96) u106 106),Z2037,Z2037⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),Z6474,(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z580,(R (R Z4270 u86 86) u96 96),(R Z7336 u104 104),Z580⟩,⟨Z1401,(R (R Z5200 u84 84) u86 86),Z1401,Z1401⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R (R Z5845 u42 42) u106 106) u124 124),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3221,(R Z6631 u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z753 79),(R Z4714 u124 124),Z7611,(R u79 Z753 79)⟩,⟨Z1533,(R (R Z5308 u84 84) u124 124),Z1533,Z1533⟩,⟨(R Z2501 u104 104),Z6112,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3399,Z6780,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,Z7116,(R u65 Z129 65)⟩,⟨Z1083,(R (R Z4931 u76 76) u84 84),(R Z7826 u104 104),Z1083⟩,⟨Z1873,(R (R Z5493 u42 42) u106 106),Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z6298,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z3864,Z7243,(R (R Z379 u6 6) u24 24)⟩,⟨Z1315,(R Z5070 u84 84),Z1315,Z1315⟩,⟨Z2053,Z5763,Z2053,Z2053⟩,⟨(R Z3068 u124 124),Z6516,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u79 Z647 79),Z4406,Z7368,(R u79 Z647 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5229 u84 84),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨Z2339,Z5887,Z2339,Z2339⟩,⟨(R u63 Z3242 63),Z6671,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4768 u84 84) u86 86),Z7650,(R u79 Z793 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5336 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),Z6151,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,Z6820,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3536,Z6851,(R u65 Z19 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z4842 u42 42) u106 106),(R Z7698 u104 104),(R (R Z915 u86 86) u114 114)⟩,⟨(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R Z5372 u86 86) u96 96),(R (R (R Z1759 u102 102) u106 106) u114 114),(R (R (R Z1759 u102 102) u106 106) u114 114)⟩,⟨(R u113 Z2633 113),Z6192,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3724,Z7166,(R (R Z193 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R (R Z4972 u42 42) u76 76) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1935,(R (R (R Z5618 u42 42) u102 102) u106 106),Z1935,Z1935⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6410,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z455,(R (R Z4058 u76 76) u86 86),(R Z7273 u104 104),Z455⟩,⟨Z1341,(R Z5140 u96 96),Z1341,Z1341⟩,⟨Z2217,(R (R (R Z5798 u42 42) u102 102) u106 106),Z2217,Z2217⟩,⟨(R u127 Z3166 127),Z6562,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4542 u96 96),Z7445,(R u70 Z712 70)⟩,⟨Z1496,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1496,Z1496⟩,⟨Z2377,Z5978,Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z6737,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,Z7042,(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z4873 u102 102),Z7744,(R Z967 u84 84)⟩,⟨Z1812,(R (R Z5395 u86 86) u124 124),Z1812,Z1812⟩,⟨(R u113 Z2732 113),Z6226,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),Z3763,Z7192,(R (R u70 Z294 70) u86 86)⟩,⟨Z1265,(R (R (R Z5014 u42 42) u76 76) u106 106),Z1265,Z1265⟩,⟨Z2019,(R (R Z5692 u42 42) u106 106),Z2019,Z2019⟩,⟨(R u113 Z2953 113),Z6446,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4210 u84 84) u96 96),(R Z7300 u104 104),(R u15 Z518 15)⟩,⟨Z1387,(R (R Z5174 u42 42) u106 106),Z1387,Z1387⟩,⟨Z2248,(R Z5826 u124 124),Z2248,Z2248⟩,⟨Z3209,(R Z6602 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4651 u42 42) u106 106),Z7573,(R u15 Z741 15)⟩,⟨Z1513,(R (R (R Z5292 u42 42) u84 84) u106 106),Z1513,Z1513⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6012,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3326,Z6760,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,Z7081,(R u1 Z89 1)⟩,⟨Z1045,(R (R Z4905 u76 76) u86 86),Z7789,Z1045⟩,⟨(R Z1842 u52 52),Z5419,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2775,(R Z6266 u104 104),Z2775,Z2775⟩⟩,⟨⟨(R u79 Z341 79),Z3832,Z7229,(R u79 Z341 79)⟩,⟨Z1298,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1298,Z1298⟩,⟨Z2041,(R (R (R (R Z5736 u42 42) u96 96) u106 106) u124 124),Z2041,Z2041⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),Z6486,(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z588,(R (R (R Z4288 u42 42) u86 86) u106 106),Z7343,Z588⟩,⟨Z1405,(R (R Z5205 u84 84) u86 86),Z1405,Z1405⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5849 u42 42) u106 106),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3225,(R Z6639 u104 104),Z3225,Z3225⟩⟩,⟨⟨(R u15 Z759 15),(R Z4730 u124 124),Z7629,(R u15 Z759 15)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5314 u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R Z2505 u104 104),Z6124,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3420,Z6784,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z155,Z3677,Z7120,Z155⟩,⟨(R (R Z1100 u6 6) u24 24),(R (R Z4937 u76 76) u86 86),Z7844,(R (R Z1100 u6 6) u24 24)⟩,⟨Z1894,(R (R (R Z5535 u42 42) u96 96) u106 106),Z1894,Z1894⟩,⟨(R u127 Z2837 127),Z6310,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z3874,Z7248,(R u88 (R u70 Z393 70) 88)⟩,⟨Z1320,(R Z5078 u86 86),Z1320,Z1320⟩,⟨(R Z2104 u42 42),(R (R Z5769 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3095 u52 52),Z6531,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u79 Z659 79),Z4466,(R Z7382 u104 104),(R u79 Z659 79)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z5235 u84 84),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2344,Z5907,Z2344,Z2344⟩,⟨(R u127 Z3249 127),Z6682,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4777 u42 42) u84 84) u106 106),Z7662,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1630 u24 24),(R (R Z5343 u86 86) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R u113 Z2540 113) u114 114),Z6162,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3493,Z6825,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3543,(R Z6863 u104 104),(R u65 Z23 65)⟩,⟨Z926,(R (R Z4857 u96 96) u124 124),Z7710,Z926⟩,⟨Z1786,(R Z5378 u86 86),Z1786,Z1786⟩,⟨(R u116 Z2679 116),Z6199,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R u1 Z211 1),Z3733,Z7176,(R u1 Z211 1)⟩,⟨Z1235,(R Z4983 u76 76),Z1235,Z1235⟩,⟨(R Z1949 u6 6),(R (R (R Z5636 u42 42) u106 106) u124 124),(R Z1949 u6 6),(R Z1949 u6 6)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6420,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨Z480,(R (R Z4086 u76 76) u102 102),Z7278,Z480⟩,⟨Z1356,(R Z5147 u96 96),Z1356,Z1356⟩,⟨Z2225,(R Z5803 u102 102),Z2225,Z2225⟩,⟨Z3186,Z6571,Z3186,Z3186⟩⟩,⟨⟨(R u70 Z717 70),Z4578,Z7452,(R u70 Z717 70)⟩,⟨Z1501,(R Z5273 u84 84),Z1501,Z1501⟩,⟨(R (R Z2395 u102 102) u106 106),Z5984,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3272 63),Z6747,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3602,Z7051,(R u1 Z45 1)⟩,⟨Z978,Z4880,(R Z7750 u104 104),Z978⟩,⟨Z1817,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2743 113),Z6232,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R (R u70 Z298 70) u86 86) u102 102),Z3773,Z7197,(R (R (R u70 Z298 70) u86 86) u102 102)⟩,⟨Z1286,(R (R (R (R Z5022 u42 42) u76 76) u102 102) u106 106),Z1286,Z1286⟩,⟨(R Z2028 u104 104),(R (R Z5715 u96 96) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,Z6454,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4228 u42 42) u84 84) u106 106),Z7306,(R u79 Z551 79)⟩,⟨Z1392,Z5189,Z1392,Z1392⟩,⟨Z2252,(R Z5833 u124 124),Z2252,Z2252⟩,⟨Z3213,Z6610,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4660 u42 42) u106 106),Z7587,(R u79 Z745 79)⟩,⟨Z1517,(R (R (R (R Z5296 u42 42) u84 84) u106 106) u124 124),Z1517,Z1517⟩,⟨Z2465,Z6026,Z2465,Z2465⟩,⟨Z3352,Z6767,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,Z7106,(R u1 Z104 1)⟩,⟨Z1063,(R Z4917 u76 76),(R Z7799 u104 104),Z1063⟩,⟨Z1853,Z5439,Z1853,Z1853⟩,⟨Z2779,Z6274,Z2779,Z2779⟩⟩,⟨⟨Z349,Z3849,Z7234,Z349⟩,⟨Z1302,(R (R Z5045 u76 76) u124 124),Z1302,Z1302⟩,⟨Z2045,(R (R Z5748 u96 96) u124 124),Z2045,Z2045⟩,⟨(R u63 Z3024 63),Z6494,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z618,(R Z4300 u86 86),Z7348,Z618⟩,⟨Z1409,(R Z5212 u84 84),Z1409,Z1409⟩,⟨Z2318,Z5853,Z2318,Z2318⟩,⟨Z3229,(R Z6651 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4740 u76 76) u96 96),(R Z7636 u104 104),(R u15 Z763 15)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5323 u86 86),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2514 49),Z6136,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3451,Z6789,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z161,Z3690,Z7126,Z161⟩,⟨Z1142,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1142,Z1142⟩,⟨Z1912,(R (R Z5568 u42 42) u106 106),Z1912,Z1912⟩,⟨(R u127 Z2847 127),Z6328,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3881,Z7252,(R u1 Z420 1)⟩,⟨Z1326,(R (R Z5086 u86 86) u124 124),Z1326,Z1326⟩,⟨Z2109,Z5775,Z2109,Z2109⟩,⟨(R u63 Z3125 63),Z6540,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z677,(R (R Z4486 u42 42) u106 106),Z7422,Z677⟩,⟨Z1464,(R Z5243 u84 84),Z1464,Z1464⟩,⟨Z2350,Z5931,Z2350,Z2350⟩,⟨(R u127 Z3253 127),Z6687,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4789 u86 86),(R Z7669 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5351 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),Z6168,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3500,Z6830,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3517,Z6837,(R u1 Z4 1)⟩,⟨Z885,(R Z4798 u86 86),Z7681,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5363 u86 86) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2609 49),Z6176,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨Z166,Z3699,Z7143,Z166⟩,⟨(R u88 Z1159 88),(R (R Z4948 u76 76) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1923,(R (R Z5591 u42 42) u106 106),Z1923,Z1923⟩,⟨(R (R Z2881 u24 24) u52 52),Z6342,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,Z7260,(R u65 Z440 65)⟩,⟨Z1333,Z5128,Z1333,Z1333⟩,⟨(R Z2134 u106 106),(R Z5784 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),Z6547,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4510,Z7434,(R Z696 u6 6)⟩,⟨Z1481,(R (R (R Z5251 u42 42) u84 84) u106 106),Z1481,Z1481⟩,⟨Z2358,Z5958,Z2358,Z2358⟩,⟨(R u127 Z3258 127),Z6699,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3561,Z6876,(R u65 Z29 65)⟩,⟨Z941,Z4863,Z7725,Z941⟩,⟨Z1796,(R (R Z5386 u86 86) u102 102),Z1796,Z1796⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),(R Z6207 u104 104),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3746,(R Z7181 u104 104),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1256,(R (R (R Z5003 u76 76) u96 96) u102 102),Z1256,Z1256⟩,⟨Z1983,(R Z5659 u96 96),Z1983,Z1983⟩,⟨(R u49 Z2930 49),Z6430,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4114 u76 76) u124 124),Z7292,(R Z506 u76 76)⟩,⟨Z1371,Z5154,Z1371,Z1371⟩,⟨Z2236,(R (R Z5818 u42 42) u106 106),Z2236,Z2236⟩,⟨Z3196,Z6583,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z730 15),(R Z4610 u102 102),(R Z7470 u104 104),(R u15 Z730 15)⟩,⟨Z1506,(R (R Z5281 u84 84) u102 102),Z1506,Z1506⟩,⟨(R (R Z2400 u102 102) u106 106),Z5995,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3298 127),Z6753,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3617,(R Z7061 u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1025,(R (R Z4886 u42 42) u106 106),Z7764,Z1025⟩,⟨Z1823,(R Z5411 u86 86),Z1823,Z1823⟩,⟨Z2757,Z6248,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z314 15),Z3816,Z7217,(R u15 Z314 15)⟩,⟨Z1291,(R Z5030 u76 76),Z1291,Z1291⟩,⟨Z2034,(R (R Z5724 u96 96) u102 102),Z2034,Z2034⟩,⟨(R Z2989 u42 42),(R Z6467 u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z573,(R Z4262 u86 86),Z7333,Z573⟩,⟨Z1398,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1398,Z1398⟩,⟨(R Z2264 u42 42),(R (R Z5842 u42 42) u106 106),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3218,Z6627,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z750 79),(R Z4686 u124 124),Z7596,(R u79 Z750 79)⟩,⟨Z1522,(R Z5303 u84 84),Z1522,Z1522⟩,⟨Z2479,Z6107,Z2479,Z2479⟩,⟨Z3366,Z6774,Z3366,Z3366⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R Z7111 u104 104),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),(R (R Z4927 u76 76) u84 84),(R Z7821 u104 104),(R Z1074 u86 86)⟩,⟨(R u116 Z1864 116),(R (R Z5481 u42 42) u106 106),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u114 114),Z6290,(R (R (R Z2804 u86 86) u102 102) u114 114),(R (R (R Z2804 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),Z3861,Z7240,(R (R Z376 u6 6) u24 24)⟩,⟨Z1307,(R Z5065 u84 84),Z1307,Z1307⟩,⟨Z2050,(R Z5758 u102 102),Z2050,Z2050⟩,⟨(R u127 Z3061 127),(R Z6507 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z643,(R Z4378 u96 96),Z7357,Z643⟩,⟨Z1414,(R Z5225 u84 84),Z1414,Z1414⟩,⟨Z2330,(R Z5869 u124 124),Z2330,Z2330⟩,⟨(R u63 Z3237 63),Z6667,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4757 u96 96),(R Z7645 u104 104),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5330 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),Z6146,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,Z6817,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3528,Z6843,(R u1 Z9 1)⟩,⟨Z889,(R (R Z4831 u42 42) u106 106),(R Z7690 u104 104),Z889⟩,⟨Z1735,(R (R Z5367 u86 86) u96 96),Z1735,Z1735⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6188,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R Z190 u84 84),Z3716,(R Z7153 u104 104),(R Z190 u84 84)⟩,⟨(R u88 Z1218 88),(R (R Z4968 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1929,(R Z5604 u96 96),Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u52 52),Z6404,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z449 65),Z4034,Z7268,(R u65 Z449 65)⟩,⟨Z1338,Z5137,Z1338,Z1338⟩,⟨Z2212,(R (R Z5794 u102 102) u124 124),Z2212,Z2212⟩,⟨(R u127 Z3163 127),Z6554,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4530 u96 96),Z7439,(R u70 Z706 70)⟩,⟨Z1493,(R (R (R (R Z5261 u42 42) u84 84) u96 96) u106 106),Z1493,Z1493⟩,⟨Z2368,Z5964,Z2368,Z2368⟩,⟨(R u63 Z3265 63),Z6712,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3585,Z7038,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z4868 u102 102),Z7739,(R Z964 u84 84)⟩,⟨Z1800,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2719 49),Z6216,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,Z7187,(R u65 Z239 65)⟩,⟨Z1261,(R (R Z5008 u76 76) u96 96),Z1261,Z1261⟩,⟨Z2003,(R (R Z5689 u42 42) u106 106),Z2003,Z2003⟩,⟨(R u113 Z2946 113),Z6436,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z510 u106 106),Z4186,Z7297,(R Z510 u106 106)⟩,⟨Z1381,(R Z5170 u124 124),Z1381,Z1381⟩,⟨Z2241,(R (R Z5822 u42 42) u106 106),Z2241,Z2241⟩,⟨Z3201,Z6594,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z735 15),Z4646,Z7484,(R u15 Z735 15)⟩,⟨Z1510,(R Z5287 u84 84),Z1510,Z1510⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6006,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3320,(R Z6757 u104 104),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,Z7071,(R u65 Z70 65)⟩,⟨Z1032,Z4894,Z7774,Z1032⟩,⟨Z1831,(R (R Z5415 u86 86) u124 124),Z1831,Z1831⟩,⟨Z2769,Z6258,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z334 79),Z3829,Z7226,(R u79 Z334 79)⟩,⟨Z1295,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1295,Z1295⟩,⟨Z2038,(R (R (R Z5733 u42 42) u96 96) u106 106),Z2038,Z2038⟩,⟨(R (R Z3013 u114 114) u124 124),Z6476,(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩⟩,⟨⟨Z581,(R (R Z4278 u86 86) u102 102),Z7338,Z581⟩,⟨Z1402,(R (R (R (R Z5201 u42 42) u84 84) u86 86) u106 106),Z1402,Z1402⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R Z5846 u42 42) u106 106),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3222,(R Z6634 u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z754 79),(R Z4716 u124 124),(R Z7613 u104 104),(R u79 Z754 79)⟩,⟨Z1536,(R Z5309 u84 84),Z1536,Z1536⟩,⟨(R Z2502 u104 104),Z6118,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3412,Z6781,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z7117,(R u65 Z130 65)⟩,⟨Z1085,(R (R Z4933 u76 76) u84 84),(R Z7828 u104 104),Z1085⟩,⟨Z1881,Z5509,Z1881,Z1881⟩,⟨(R u63 Z2815 63),Z6300,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z3866,Z7244,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1316,(R Z5072 u84 84),Z1316,Z1316⟩,⟨Z2056,Z5764,Z2056,Z2056⟩,⟨Z3087,Z6520,Z3087,Z3087⟩⟩,⟨⟨(R u79 Z648 79),Z4422,(R Z7370 u104 104),(R u79 Z648 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5231 u84 84),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2341,Z5891,Z2341,Z2341⟩,⟨(R u63 Z3244 63),Z6672,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4770 u84 84),Z7655,(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1627 u24 24),(R Z5339 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2536 113),Z6152,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,Z6821,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z6854,(R u65 Z20 65)⟩,⟨Z917,Z4848,Z7703,Z917⟩,⟨(R (R Z1762 u106 106) u114 114),(R (R Z5373 u86 86) u102 102),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2634 113),Z6193,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z194,Z3725,Z7169,Z194⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4973 u76 76),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1936,(R Z5630 u124 124),Z1936,Z1936⟩,⟨(R u116 Z2896 116),Z6415,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z459,(R (R Z4060 u76 76) u86 86),(R Z7274 u104 104),Z459⟩,⟨Z1343,(R (R (R Z5141 u42 42) u96 96) u106 106),Z1343,Z1343⟩,⟨Z2218,(R (R (R Z5799 u42 42) u102 102) u106 106),Z2218,Z2218⟩,⟨Z3175,Z6563,Z3175,Z3175⟩⟩,⟨⟨(R u70 Z714 70),(R Z4550 u96 96),(R Z7446 u104 104),(R u70 Z714 70)⟩,⟨Z1497,(R (R Z5267 u84 84) u96 96),Z1497,Z1497⟩,⟨Z2378,Z5979,Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z6738,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3595,Z7043,(R u1 Z39 1)⟩,⟨Z969,(R (R Z4874 u102 102) u124 124),Z7746,Z969⟩,⟨Z1813,(R Z5396 u86 86),Z1813,Z1813⟩,⟨(R u113 Z2733 113),Z6228,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z3764,Z7193,(R (R u70 Z295 70) u102 102)⟩,⟨Z1282,(R Z5015 u76 76),Z1282,Z1282⟩,⟨(R Z2024 u104 104),Z5704,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),Z6448,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4218 u84 84) u102 102),Z7302,(R u15 Z519 15)⟩,⟨Z1388,(R (R Z5175 u42 42) u106 106),Z1388,Z1388⟩,⟨Z2249,Z5828,Z2249,Z2249⟩,⟨Z3210,(R Z6603 u104 104),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4652 u42 42) u106 106),Z7576,(R u79 Z742 79)⟩,⟨Z1514,(R (R (R Z5293 u42 42) u84 84) u106 106),Z1514,Z1514⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6016,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3327,Z6762,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7095,(R u1 Z91 1)⟩,⟨Z1046,(R (R Z4910 u76 76) u96 96),Z7792,Z1046⟩,⟨Z1846,(R (R Z5424 u42 42) u106 106),Z1846,Z1846⟩,⟨Z2776,(R Z6267 u104 104),Z2776,Z2776⟩⟩,⟨⟨(R u79 Z343 79),Z3842,Z7230,(R u79 Z343 79)⟩,⟨Z1299,(R (R (R (R Z5040 u42 42) u76 76) u106 106) u124 124),Z1299,Z1299⟩,⟨Z2042,(R (R (R Z5737 u42 42) u96 96) u106 106),Z2042,Z2042⟩,⟨Z3018,Z6487,Z3018,Z3018⟩⟩,⟨⟨Z589,(R Z4290 u86 86),Z7344,Z589⟩,⟨Z1406,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1406,Z1406⟩,⟨Z2295,(R (R (R Z5850 u42 42) u106 106) u124 124),Z2295,Z2295⟩,⟨Z3226,(R Z6640 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4735 u76 76) u86 86),Z7632,(R u15 Z760 15)⟩,⟨(R Z1549 u96 96),(R Z5315 u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2509 49),Z6126,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3434,Z6785,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,Z3682,(R Z7121 u104 104),Z158⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4938 u76 76) u86 86),Z7851,(R (R Z1102 u6 6) u24 24)⟩,⟨Z1896,Z5547,Z1896,Z1896⟩,⟨(R u127 Z2840 127),Z6315,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z406,Z3875,Z7249,Z406⟩,⟨Z1321,(R (R Z5079 u86 86) u102 102),Z1321,Z1321⟩,⟨(R Z2105 u42 42),(R (R Z5770 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R Z3096 u52 52),Z6532,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4470 u96 96),Z7390,(R u79 Z660 79)⟩,⟨Z1447,(R (R Z5236 u84 84) u96 96),Z1447,Z1447⟩,⟨Z2345,Z5911,Z2345,Z2345⟩,⟨(R u127 Z3250 127),Z6683,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4780 u84 84),Z7665,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1631 u24 24),(R (R (R Z5345 u42 42) u86 86) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2546 49),Z6163,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3495,Z6827,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3553,(R Z6864 u104 104),(R u65 Z24 65)⟩,⟨Z934,(R Z4858 u96 96),(R Z7713 u104 104),Z934⟩,⟨Z1787,(R Z5381 u86 86),Z1787,Z1787⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u124 124),Z6200,(R (R u116 (R Z2694 u114 114) 116) u124 124),(R (R u116 (R Z2694 u114 114) 116) u124 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3735,Z7177,(R u1 Z213 1)⟩,⟨Z1236,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1236,Z1236⟩,⟨Z1977,(R Z5648 u124 124),Z1977,Z1977⟩,⟨Z2912,(R Z6422 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z483 u42 42),(R (R (R Z4096 u42 42) u76 76) u106 106),Z7281,(R Z483 u42 42)⟩,⟨Z1364,(R Z5148 u102 102),Z1364,Z1364⟩,⟨Z2229,(R (R Z5805 u102 102) u124 124),Z2229,Z2229⟩,⟨Z3188,Z6572,Z3188,Z3188⟩⟩,⟨⟨Z720,(R (R (R Z4594 u42 42) u102 102) u106 106),(R Z7454 u104 104),Z720⟩,⟨Z1502,(R (R Z5275 u84 84) u124 124),Z1502,Z1502⟩,⟨(R (R Z2396 u102 102) u106 106),Z5986,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3273 63),Z6748,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3613,Z7052,(R u70 (R u65 Z62 65) 70)⟩,⟨Z984,(R Z4881 u124 124),(R Z7752 u104 104),Z984⟩,⟨Z1818,(R (R (R (R Z5401 u42 42) u86 86) u106 106) u124 124),Z1818,Z1818⟩,⟨(R u113 Z2744 113),Z6234,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u86 86) u102 102),Z3774,Z7198,(R (R (R u70 Z299 70) u86 86) u102 102)⟩,⟨Z1287,(R (R Z5023 u76 76) u102 102),Z1287,Z1287⟩,⟨Z2029,(R Z5716 u96 96),Z2029,Z2029⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z555 79),(R Z4230 u84 84),(R Z7325 u104 104),(R u79 Z555 79)⟩,⟨Z1393,(R Z5192 u124 124),Z1393,Z1393⟩,⟨Z2259,(R (R Z5838 u42 42) u106 106),Z2259,Z2259⟩,⟨Z3214,Z6612,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4664 u42 42) u106 106),Z7588,(R u79 Z746 79)⟩,⟨Z1518,(R (R (R Z5297 u42 42) u84 84) u106 106),Z1518,Z1518⟩,⟨Z2471,Z6027,Z2471,Z2471⟩,⟨Z3353,Z6769,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z7107,(R u65 Z115 65)⟩,⟨Z1064,(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z7801 u104 104),Z1064⟩,⟨(R u116 Z1854 116),(R Z5445 u102 102),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2781,Z6276,Z2781,Z2781⟩⟩,⟨⟨Z353,Z3854,Z7236,Z353⟩,⟨Z1303,(R (R Z5052 u76 76) u124 124),Z1303,Z1303⟩,⟨Z2046,(R Z5749 u96 96),Z2046,Z2046⟩,⟨(R u63 Z3025 63),Z6496,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4302 u86 86),Z7349,(R u15 Z621 15)⟩,⟨Z1410,(R (R Z5213 u84 84) u102 102),Z1410,Z1410⟩,⟨Z2319,Z5857,Z2319,Z2319⟩,⟨(R u63 Z3232 63),Z6654,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4744 u42 42) u76 76) u106 106),Z7638,(R u15 Z764 15)⟩,⟨Z1553,(R (R Z5325 u86 86) u124 124),Z1553,Z1553⟩,⟨(R u49 Z2515 49),Z6138,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3452,Z6791,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z162,Z3691,Z7127,Z162⟩,⟨(R Z1153 u24 24),(R (R Z4942 u76 76) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1918 u102 102),(R (R Z5569 u42 42) u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2849 127),Z6330,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z423 1),Z3882,Z7253,(R u1 Z423 1)⟩,⟨Z1327,Z5089,Z1327,Z1327⟩,⟨Z2121,(R Z5777 u124 124),Z2121,Z2121⟩,⟨(R u63 Z3127 63),(R Z6541 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z683,(R (R Z4488 u42 42) u106 106),Z7423,Z683⟩,⟨Z1470,(R (R Z5245 u84 84) u124 124),Z1470,Z1470⟩,⟨Z2351,Z5938,Z2351,Z2351⟩,⟨(R u127 Z3254 127),Z6688,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4790 u86 86) u102 102),(R Z7671 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5352 u86 86) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2550 49),Z6170,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3505,Z6831,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3521,Z6839,(R u1 Z5 1)⟩,⟨Z886,(R Z4815 u96 96),Z7683,Z886⟩,⟨Z1712,(R (R (R Z5364 u86 86) u96 96) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2610 49),Z6182,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z174,Z3703,Z7144,Z174⟩,⟨(R u88 Z1161 88),(R (R Z4949 u76 76) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1925,(R Z5598 u96 96),Z1925,Z1925⟩,⟨(R (R Z2882 u24 24) u52 52),Z6346,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z441 65),(R Z3982 u84 84),Z7263,(R u65 Z441 65)⟩,⟨Z1334,(R Z5129 u102 102),Z1334,Z1334⟩,⟨Z2135,(R (R (R Z5789 u42 42) u102 102) u106 106),Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z6550,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z697 u6 6),(R (R Z4518 u96 96) u102 102),Z7435,(R Z697 u6 6)⟩,⟨Z1482,(R (R Z5258 u84 84) u96 96),Z1482,Z1482⟩,⟨Z2362,Z5959,Z2362,Z2362⟩,⟨(R u127 Z3260 127),Z6700,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3566,Z6877,(R u65 Z30 65)⟩,⟨Z943,Z4864,Z7728,Z943⟩,⟨Z1797,(R (R Z5387 u86 86) u102 102),Z1797,Z1797⟩,⟨Z2700,Z6210,Z2700,Z2700⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3756,Z7183,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1257,(R (R Z5004 u76 76) u96 96),Z1257,Z1257⟩,⟨Z1984,(R Z5662 u96 96),Z1984,Z1984⟩,⟨(R u49 Z2932 49),Z6431,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4118 u76 76),Z7294,(R (R Z507 u76 76) u106 106)⟩,⟨Z1375,Z5156,Z1375,Z1375⟩,⟨Z2237,(R (R Z5819 u42 42) u106 106),Z2237,Z2237⟩,⟨Z3197,Z6584,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4614 u102 102) u124 124),(R Z7472 u104 104),(R u15 Z731 15)⟩,⟨Z1507,(R (R Z5282 u84 84) u102 102),Z1507,Z1507⟩,⟨Z2401,Z5996,Z2401,Z2401⟩,⟨(R (R Z3316 u96 96) u124 124),Z6754,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3618,Z7066,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1026,(R (R (R Z4887 u42 42) u106 106) u124 124),Z7765,Z1026⟩,⟨Z1825,(R Z5412 u86 86),Z1825,Z1825⟩,⟨Z2766,Z6250,Z2766,Z2766⟩⟩,⟨⟨(R u15 Z320 15),Z3823,(R Z7220 u104 104),(R u15 Z320 15)⟩,⟨Z1292,(R Z5031 u76 76),Z1292,Z1292⟩,⟨Z2035,(R (R (R Z5725 u42 42) u96 96) u106 106),Z2035,Z2035⟩,⟨(R Z2990 u42 42),Z6470,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z574,(R Z4266 u86 86),Z7334,Z574⟩,⟨Z1399,(R (R Z5198 u84 84) u86 86),Z1399,Z1399⟩,⟨Z2273,(R (R Z5843 u42 42) u106 106),Z2273,Z2273⟩,⟨Z3219,Z6628,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z751 79),Z4710,Z7603,(R u79 Z751 79)⟩,⟨Z1525,(R Z5304 u84 84),Z1525,Z1525⟩,⟨Z2492,Z6108,Z2492,Z2492⟩,⟨Z3395,Z6777,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7113,(R u65 Z127 65)⟩,⟨Z1075,(R (R (R Z4928 u76 76) u84 84) u102 102),(R Z7823 u104 104),Z1075⟩,⟨(R Z1866 u104 104),(R (R Z5490 u42 42) u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2805 u86 86) u102 102) u114 114),Z6291,(R (R (R Z2805 u86 86) u102 102) u114 114),(R (R (R Z2805 u86 86) u102 102) u114 114)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),Z3862,(R Z7241 u104 104),(R (R Z377 u6 6) u24 24)⟩,⟨Z1308,(R (R (R Z5066 u42 42) u84 84) u106 106),Z1308,Z1308⟩,⟨Z2051,(R (R Z5759 u102 102) u124 124),Z2051,Z2051⟩,⟨(R u127 Z3062 127),Z6512,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4390,Z7360,(R u79 Z645 79)⟩,⟨Z1418,(R Z5227 u84 84),Z1418,Z1418⟩,⟨Z2331,Z5875,Z2331,Z2331⟩,⟨(R u63 Z3239 63),Z6668,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4761 u42 42) u106 106),Z7647,(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5331 u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,Z6818,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3531,Z6846,(R u1 Z12 1)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z4836 u124 124),Z7693,(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨(R Z1736 u42 42),(R (R Z5369 u86 86) u96 96),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6189,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3719,(R Z7156 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z4969 u76 76),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1930,(R (R Z5606 u96 96) u124 124),Z1930,Z1930⟩,⟨(R u116 Z2886 116),Z6406,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4046,Z7270,(R u65 Z450 65)⟩,⟨Z1339,(R Z5138 u96 96),Z1339,Z1339⟩,⟨Z2214,(R (R (R Z5796 u42 42) u102 102) u106 106),Z2214,Z2214⟩,⟨(R u127 Z3164 127),Z6555,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4534 u96 96),Z7442,(R u70 Z708 70)⟩,⟨Z1494,(R (R Z5264 u84 84) u96 96),Z1494,Z1494⟩,⟨(R Z2369 u42 42),Z5966,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3266 63),Z6731,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3589,Z7040,Z35⟩,⟨(R Z965 u84 84),(R (R (R Z4869 u42 42) u102 102) u106 106),Z7740,(R Z965 u84 84)⟩,⟨Z1808,(R Z5393 u86 86),Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z6218,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u70 Z275 70),Z3761,Z7190,(R u70 Z275 70)⟩,⟨Z1262,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1262,Z1262⟩,⟨Z2015,(R (R Z5690 u42 42) u106 106),Z2015,Z2015⟩,⟨(R u113 Z2947 113),Z6442,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4190 u84 84) u86 86),Z7298,(R (R Z511 u76 76) u106 106)⟩,⟨Z1382,(R (R Z5172 u42 42) u106 106),Z1382,Z1382⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨Z3203,Z6599,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4649 u42 42) u106 106),Z7567,(R u15 Z737 15)⟩,⟨Z1511,(R Z5288 u84 84),Z1511,Z1511⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6007,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3324,Z6758,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3633,Z7072,(R u65 Z71 65)⟩,⟨Z1037,Z4898,(R Z7777 u104 104),Z1037⟩,⟨Z1833,(R (R Z5417 u86 86) u124 124),Z1833,Z1833⟩,⟨Z2773,Z6262,Z2773,Z2773⟩⟩,⟨⟨(R u79 Z335 79),Z3830,Z7227,(R u79 Z335 79)⟩,⟨Z1296,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1296,Z1296⟩,⟨Z2039,(R (R (R Z5734 u42 42) u96 96) u106 106),Z2039,Z2039⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),Z6478,(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z582,(R Z4282 u86 86),Z7341,Z582⟩,⟨Z1403,(R (R Z5202 u84 84) u86 86),Z1403,Z1403⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5847 u42 42) u106 106),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3223,(R Z6635 u104 104),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z755 79),Z4718,(R Z7617 u104 104),(R u79 Z755 79)⟩,⟨Z1545,(R (R Z5310 u84 84) u124 124),Z1545,Z1545⟩,⟨Z2503,Z6120,Z2503,Z2503⟩,⟨Z3417,Z6782,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3668,Z7118,Z139⟩,⟨Z1094,(R (R Z4934 u76 76) u84 84),(R Z7829 u104 104),Z1094⟩,⟨Z1892,(R (R Z5514 u42 42) u106 106),Z1892,Z1892⟩,⟨(R u63 Z2826 63),Z6302,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u70 Z390 70),Z3868,Z7246,(R u70 Z390 70)⟩,⟨Z1317,(R Z5075 u86 86),Z1317,Z1317⟩,⟨Z2083,Z5765,Z2083,Z2083⟩,⟨(R Z3093 u52 52),Z6526,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4434 u102 102),Z7375,(R u79 Z656 79)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5232 u84 84),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2342,Z5895,Z2342,Z2342⟩,⟨(R u63 Z3247 63),Z6674,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4775 u84 84) u102 102),Z7658,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1628 u24 24),(R Z5340 u86 86),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2537 113),Z6154,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z6822 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3540,(R Z6856 u104 104),(R u65 Z21 65)⟩,⟨Z922,(R (R (R Z4852 u42 42) u96 96) u106 106),(R Z7705 u104 104),Z922⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5374 u86 86),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u113 Z2635 113),Z6194,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3726,Z7172,(R u1 Z206 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R Z4975 u76 76),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z1938,(R (R Z5634 u42 42) u106 106),Z1938,Z1938⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6416,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨Z462,(R Z4074 u76 76),(R Z7276 u104 104),Z462⟩,⟨Z1345,(R Z5144 u96 96),Z1345,Z1345⟩,⟨Z2223,(R (R (R (R Z5800 u42 42) u102 102) u106 106) u124 124),Z2223,Z2223⟩,⟨Z3177,Z6566,Z3177,Z3177⟩⟩,⟨⟨(R u70 Z715 70),(R Z4554 u102 102),Z7449,(R u70 Z715 70)⟩,⟨Z1499,(R Z5269 u84 84),Z1499,Z1499⟩,⟨Z2384,Z5980,Z2384,Z2384⟩,⟨(R u63 Z3270 63),(R Z6741 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R Z7046 u104 104),(R u1 Z43 1)⟩,⟨Z972,(R (R Z4876 u42 42) u106 106),(R Z7748 u104 104),Z972⟩,⟨Z1814,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1814,Z1814⟩,⟨(R u113 Z2738 113),Z6230,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u86 86) u102 102),Z3765,Z7194,(R (R (R u70 Z296 70) u86 86) u102 102)⟩,⟨Z1283,(R Z5017 u76 76),Z1283,Z1283⟩,⟨(R Z2025 u104 104),(R (R Z5708 u96 96) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),Z6450,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4222 u84 84),Z7303,(R u15 Z531 15)⟩,⟨Z1389,(R (R (R Z5176 u42 42) u106 106) u124 124),Z1389,Z1389⟩,⟨Z2250,(R Z5830 u124 124),Z2250,Z2250⟩,⟨Z3211,(R Z6604 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4656 u42 42) u106 106),Z7577,(R u79 Z743 79)⟩,⟨Z1515,(R (R (R Z5294 u42 42) u84 84) u106 106),Z1515,Z1515⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6022,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3328,Z6763,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3641,Z7096,(R u1 Z92 1)⟩,⟨Z1048,(R Z4913 u76 76),Z7796,Z1048⟩,⟨(R u116 Z1847 116),(R (R Z5436 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2777,Z6270,Z2777,Z2777⟩⟩,⟨⟨(R u79 Z344 79),Z3847,(R Z7231 u104 104),(R u79 Z344 79)⟩,⟨Z1300,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1300,Z1300⟩,⟨Z2043,(R Z5743 u96 96),Z2043,Z2043⟩,⟨(R u63 Z3019 63),Z6490,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z590,(R Z4294 u86 86),Z7345,Z590⟩,⟨Z1407,(R (R Z5207 u84 84) u86 86),Z1407,Z1407⟩,⟨Z2300,(R (R Z5851 u42 42) u106 106),Z2300,Z2300⟩,⟨Z3227,(R Z6646 u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z761 15),(R Z4737 u76 76),Z7633,(R u15 Z761 15)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5318 u86 86) u102 102),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2510 49),Z6128,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3437,(R Z6786 u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z159,Z3686,Z7122,Z159⟩,⟨Z1129,(R (R Z4939 u76 76) u86 86),Z1129,Z1129⟩,⟨Z1897,(R Z5551 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2841 127),(R Z6322 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R Z7250 u104 104),(R u1 Z414 1)⟩,⟨Z1324,(R (R (R Z5081 u42 42) u86 86) u106 106),Z1324,Z1324⟩,⟨(R Z2107 u42 42),(R (R (R Z5772 u42 42) u106 106) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z3097 u52 52),Z6535,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z669,(R Z4478 u102 102),Z7393,Z669⟩,⟨Z1452,(R Z5237 u84 84),Z1452,Z1452⟩,⟨Z2347,Z5915,Z2347,Z2347⟩,⟨(R u127 Z3251 127),Z6684,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4785 u86 86),(R Z7667 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5348 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2547 49),Z6166,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3496,Z6828,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3557,(R Z6865 u104 104),(R u65 Z25 65)⟩,⟨Z935,(R Z4859 u102 102),(R Z7714 u104 104),Z935⟩,⟨Z1788,(R (R Z5382 u86 86) u102 102),Z1788,Z1788⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),Z6202,(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨(R Z218 u6 6),Z3737,Z7178,(R Z218 u6 6)⟩,⟨Z1239,(R Z4987 u76 76),Z1239,Z1239⟩,⟨Z1978,(R Z5653 u96 96),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R Z6423 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4098 u76 76),Z7285,(R Z484 u42 42)⟩,⟨Z1366,Z5149,Z1366,Z1366⟩,⟨Z2230,(R Z5811 u102 102),Z2230,Z2230⟩,⟨Z3192,(R Z6575 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4596 u42 42) u102 102) u106 106),Z7459,(R u15 Z726 15)⟩,⟨Z1503,(R Z5276 u84 84),Z1503,Z1503⟩,⟨(R Z2397 u106 106),Z5988,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3274 63),Z6749,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3614,Z7053,(R u65 Z63 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z4883 u42 42) u106 106),(R Z7753 u104 104),(R (R Z995 u24 24) u52 52)⟩,⟨Z1819,(R (R (R Z5402 u42 42) u86 86) u106 106),Z1819,Z1819⟩,⟨(R u113 Z2745 113),Z6242,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3810,Z7200,Z300⟩,⟨Z1288,(R (R Z5025 u76 76) u102 102),Z1288,Z1288⟩,⟨Z2031,(R (R (R (R Z5718 u42 42) u96 96) u102 102) u106 106),Z2031,Z2031⟩,⟨Z2966,Z6462,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z556 79),(R Z4238 u84 84),Z7330,(R u79 Z556 79)⟩,⟨Z1394,(R (R Z5194 u84 84) u86 86),Z1394,Z1394⟩,⟨Z2260,(R (R Z5839 u42 42) u106 106),Z2260,Z2260⟩,⟨Z3215,Z6616,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4668 u42 42) u106 106) u124 124),Z7589,(R u79 Z747 79)⟩,⟨Z1519,(R Z5299 u84 84),Z1519,Z1519⟩,⟨Z2472,Z6102,Z2472,Z2472⟩,⟨Z3355,Z6770,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z7108,(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R (R Z4923 u76 76) u84 84),Z7810,(R Z1070 u86 86)⟩,⟨(R u116 Z1858 116),(R (R Z5447 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6278,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨Z371,Z3858,Z7237,Z371⟩,⟨Z1304,(R (R Z5054 u76 76) u124 124),Z1304,Z1304⟩,⟨Z2047,(R Z5753 u102 102),Z2047,Z2047⟩,⟨(R u63 Z3037 63),Z6499,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4342 u42 42) u106 106),Z7351,(R u15 Z622 15)⟩,⟨Z1411,(R Z5218 u84 84),Z1411,Z1411⟩,⟨Z2326,(R Z5858 u124 124),Z2326,Z2326⟩,⟨(R u63 Z3233 63),Z6655,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4747 u76 76),Z7641,(R u15 Z765 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5327 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6140,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3454,Z6806,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z163,Z3694,Z7129,Z163⟩,⟨(R Z1154 u24 24),(R (R (R Z4943 u76 76) u86 86) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z1919 u102 102),(R (R (R Z5570 u42 42) u106 106) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2850 127),Z6332,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3883,Z7255,(R u1 Z426 1)⟩,⟨Z1329,(R Z5091 u96 96),Z1329,Z1329⟩,⟨(R Z2130 u106 106),Z5779,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6543 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z690,Z4490,(R Z7427 u104 104),Z690⟩,⟨Z1471,(R (R Z5247 u84 84) u96 96),Z1471,Z1471⟩,⟨Z2352,Z5939,Z2352,Z2352⟩,⟨(R u127 Z3255 127),Z6694,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,(R (R (R Z4792 u42 42) u86 86) u106 106),(R Z7672 u104 104),Z864⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5354 u86 86) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2551 49),Z6172,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3506,(R Z6832 u104 104),Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3522,Z6840,(R u1 Z6 1)⟩,⟨Z887,(R (R Z4819 u42 42) u106 106),Z7688,Z887⟩,⟨(R Z1733 u42 42),(R (R Z5365 u86 86) u96 96),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6184,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3704,(R Z7145 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1926,(R Z5600 u96 96),Z1926,Z1926⟩,⟨(R Z2883 u24 24),Z6347,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4022 u42 42) u106 106),(R Z7265 u104 104),(R u65 Z446 65)⟩,⟨Z1335,(R (R Z5131 u42 42) u106 106),Z1335,Z1335⟩,⟨Z2189,(R Z5792 u102 102),Z2189,Z2189⟩,⟨(R u127 Z3154 127),Z6551,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4522 u96 96),Z7436,(R u70 Z702 70)⟩,⟨Z1490,(R (R (R Z5259 u84 84) u96 96) u102 102),Z1490,Z1490⟩,⟨Z2363,Z5960,Z2363,Z2363⟩,⟨(R u127 Z3261 127),Z6710,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3572,Z6879,(R u65 Z31 65)⟩,⟨Z960,Z4865,(R Z7734 u104 104),Z960⟩,⟨Z1798,(R (R (R Z5388 u86 86) u102 102) u124 124),Z1798,Z1798⟩,⟨(R u49 Z2706 49),Z6212,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3758,Z7184,(R u65 Z232 65)⟩,⟨Z1259,(R (R (R (R Z5005 u42 42) u76 76) u96 96) u106 106),Z1259,Z1259⟩,⟨Z1989,Z5671,Z1989,Z1989⟩,⟨(R u113 Z2940 113),Z6432,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4146 u96 96),Z7295,(R (R Z508 u76 76) u106 106)⟩,⟨Z1376,(R (R (R Z5158 u42 42) u102 102) u106 106),Z1376,Z1376⟩,⟨Z2238,(R (R Z5820 u42 42) u106 106),Z2238,Z2238⟩,⟨Z3198,Z6587,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4624 u42 42) u106 106),(R Z7473 u104 104),(R u15 Z732 15)⟩,⟨Z1508,(R (R (R Z5283 u84 84) u102 102) u124 124),Z1508,Z1508⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6003 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3619,Z7067,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1027,(R (R Z4888 u42 42) u106 106),Z7768,Z1027⟩,⟨Z1827,(R (R Z5413 u86 86) u124 124),Z1827,Z1827⟩,⟨Z2767,Z6252,Z2767,Z2767⟩⟩,⟨⟨(R u79 Z328 79),Z3826,Z7222,(R u79 Z328 79)⟩,⟨Z1293,(R Z5032 u76 76),Z1293,Z1293⟩,⟨Z2036,(R (R Z5730 u96 96) u124 124),Z2036,Z2036⟩,⟨Z2998,Z6472,Z2998,Z2998⟩⟩,⟨⟨Z579,(R Z4267 u86 86),Z7335,Z579⟩,⟨Z1400,(R (R (R Z5199 u84 84) u86 86) u102 102),Z1400,Z1400⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R Z5844 u42 42) u106 106),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3220,(R Z6630 u104 104),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z752 79),Z4712,Z7604,(R u79 Z752 79)⟩,⟨Z1532,(R Z5307 u84 84),Z1532,Z1532⟩,⟨Z2493,Z6110,Z2493,Z2493⟩,⟨Z3397,Z6778,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,Z7114,(R u65 Z128 65)⟩,⟨Z1081,(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R Z7825 u104 104),Z1081⟩,⟨Z1871,(R (R Z5491 u42 42) u106 106),Z1871,Z1871⟩,⟨Z2806,Z6292,Z2806,Z2806⟩⟩,⟨⟨(R Z378 u24 24),Z3863,Z7242,(R Z378 u24 24)⟩,⟨Z1311,(R Z5069 u84 84),Z1311,Z1311⟩,⟨Z2052,(R (R Z5761 u42 42) u106 106),Z2052,Z2052⟩,⟨(R u127 Z3063 127),Z6514,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4396 u42 42) u106 106),(R Z7363 u104 104),(R u79 Z646 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z5228 u42 42) u84 84) u106 106),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨Z2338,Z5883,Z2338,Z2338⟩,⟨(R u63 Z3241 63),Z6670,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4767,Z7648,(R u79 Z788 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5333 u42 42) u86 86) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),Z6150,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,Z6819,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3533,(R Z6849 u104 104),(R u1 Z18 1)⟩,⟨(R (R Z914 u84 84) u114 114),(R Z4838 u96 96),Z7695,(R (R Z914 u84 84) u114 114)⟩,⟨(R Z1737 u42 42),(R (R (R Z5371 u86 86) u96 96) u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2632 113),Z6190,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3722,(R Z7157 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z4971 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1932,(R Z5615 u124 124),Z1932,Z1932⟩,⟨(R u88 Z2889 88),Z6408,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4054 u76 76) u84 84),(R Z7272 u104 104),(R u65 Z452 65)⟩,⟨Z1340,(R (R Z5139 u96 96) u102 102),Z1340,Z1340⟩,⟨Z2215,(R (R (R Z5797 u42 42) u102 102) u106 106),Z2215,Z2215⟩,⟨(R u127 Z3165 127),Z6556,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u70 Z711 70),(R Z4538 u96 96),Z7444,(R u70 Z711 70)⟩,⟨Z1495,(R (R Z5265 u84 84) u96 96),Z1495,Z1495⟩,⟨Z2372,Z5970,Z2372,Z2372⟩,⟨(R u63 Z3267 63),Z6736,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,Z7041,(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4872 u102 102),(R Z7741 u104 104),(R Z966 u84 84)⟩,⟨Z1809,(R Z5394 u86 86),Z1809,Z1809⟩,⟨(R u113 Z2731 113),Z6220,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u70 Z284 70),Z3762,Z7191,(R u70 Z284 70)⟩,⟨Z1264,(R (R Z5012 u76 76) u102 102),Z1264,Z1264⟩,⟨Z2016,(R (R (R Z5691 u42 42) u106 106) u124 124),Z2016,Z2016⟩,⟨(R u113 Z2952 113),Z6444,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z512,(R Z4206 u84 84),Z7299,Z512⟩,⟨Z1383,(R (R Z5173 u42 42) u106 106),Z1383,Z1383⟩,⟨Z2247,Z5824,Z2247,Z2247⟩,⟨Z3208,Z6600,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4650 u42 42) u106 106),(R Z7571 u104 104),(R u15 Z739 15)⟩,⟨Z1512,(R Z5289 u84 84),Z1512,Z1512⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6011,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3325,Z6759,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3635,(R Z7075 u104 104),Z88⟩,⟨Z1038,(R Z4899 u124 124),(R Z7780 u104 104),Z1038⟩,⟨Z1836,Z5418,Z1836,Z1836⟩,⟨Z2774,Z6264,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z340 79),Z3831,Z7228,(R u79 Z340 79)⟩,⟨Z1297,(R (R (R Z5038 u42 42) u76 76) u106 106),Z1297,Z1297⟩,⟨Z2040,(R (R (R Z5735 u42 42) u96 96) u106 106),Z2040,Z2040⟩,⟨(R (R Z3016 u106 106) u114 114),Z6480,(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z585,(R (R (R Z4286 u42 42) u86 86) u106 106),Z7342,Z585⟩,⟨Z1404,(R (R Z5204 u84 84) u86 86),Z1404,Z1404⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R (R Z5848 u42 42) u106 106) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3224,(R Z6636 u104 104),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z757 79),(R Z4724 u124 124),Z7626,(R u79 Z757 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5311 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R Z2504 u104 104),Z6122,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3418,Z6783,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z7119,Z141⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z7832 u104 104),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1893,(R (R Z5525 u42 42) u106 106),Z1893,Z1893⟩,⟨(R u127 Z2834 127),Z6306,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),Z3873,Z7247,(R u88 (R u70 Z391 70) 88)⟩,⟨Z1318,(R Z5076 u86 86),Z1318,Z1318⟩,⟨Z2102,(R (R Z5768 u42 42) u106 106),Z2102,Z2102⟩,⟨Z3094,Z6527,Z3094,Z3094⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4444 u42 42) u106 106),(R Z7381 u104 104),(R u79 Z657 79)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5234 u84 84),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2343,Z5903,Z2343,Z2343⟩,⟨(R u127 Z3248 127),Z6676,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4776 u84 84),(R Z7660 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,(R (R Z5341 u86 86) u96 96),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6156,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,Z6824,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3542,Z6861,(R u65 Z22 65)⟩,⟨Z925,(R Z4855 u96 96),Z7708,Z925⟩,⟨Z1765,(R (R (R Z5375 u42 42) u86 86) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2636 113),Z6196,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3729,Z7173,(R u1 Z207 1)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4980 u76 76) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z1941,(R (R Z5635 u42 42) u106 106),Z1941,Z1941⟩,⟨(R u88 Z2900 88),Z6418,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z471,(R (R Z4078 u76 76) u96 96),(R Z7277 u104 104),Z471⟩,⟨Z1355,(R (R Z5146 u96 96) u124 124),Z1355,Z1355⟩,⟨Z2224,(R (R (R Z5801 u42 42) u102 102) u106 106),Z2224,Z2224⟩,⟨Z3182,Z6567,Z3182,Z3182⟩⟩,⟨⟨Z716,Z4574,Z7451,Z716⟩,⟨Z1500,(R (R (R Z5270 u42 42) u84 84) u106 106),Z1500,Z1500⟩,⟨Z2390,Z5982,Z2390,Z2390⟩,⟨(R u63 Z3271 63),Z6746,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,Z7048,(R u1 Z44 1)⟩,⟨Z973,Z4879,(R Z7749 u104 104),Z973⟩,⟨Z1815,(R (R (R Z5399 u42 42) u86 86) u106 106),Z1815,Z1815⟩,⟨(R u113 Z2739 113),Z6231,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u86 86) u102 102),Z3771,(R Z7195 u104 104),(R (R (R u70 Z297 70) u86 86) u102 102)⟩,⟨Z1285,(R (R Z5019 u76 76) u124 124),Z1285,Z1285⟩,⟨(R Z2027 u104 104),(R (R (R Z5710 u42 42) u96 96) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),Z6452,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4226 u42 42) u84 84) u106 106),Z7305,(R u79 Z550 79)⟩,⟨Z1390,(R (R Z5177 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2251,Z5832,Z2251,Z2251⟩,⟨Z3212,Z6608,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4658 u42 42) u106 106),(R Z7581 u104 104),(R u79 Z744 79)⟩,⟨Z1516,(R (R (R Z5295 u42 42) u84 84) u106 106),Z1516,Z1516⟩,⟨Z2454,Z6023,Z2454,Z2454⟩,⟨Z3351,Z6764,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3642,(R Z7100 u104 104),(R u1 Z100 1)⟩,⟨Z1049,(R (R (R Z4914 u42 42) u76 76) u106 106),(R Z7798 u104 104),Z1049⟩,⟨(R u116 Z1852 116),Z5438,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2778,Z6272,Z2778,Z2778⟩⟩,⟨⟨(R u79 Z346 79),Z3848,Z7233,(R u79 Z346 79)⟩,⟨Z1301,(R Z5043 u76 76),Z1301,Z1301⟩,⟨Z2044,(R Z5747 u96 96),Z2044,Z2044⟩,⟨(R u63 Z3023 63),Z6492,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z591,(R Z4298 u86 86),(R Z7346 u104 104),Z591⟩,⟨Z1408,(R (R Z5211 u84 84) u96 96),Z1408,Z1408⟩,⟨Z2312,(R (R (R Z5852 u42 42) u106 106) u124 124),Z2312,Z2312⟩,⟨Z3228,(R Z6647 u104 104),Z3228,Z3228⟩⟩,⟨⟨(R u15 Z762 15),(R Z4738 u76 76),Z7635,(R u15 Z762 15)⟩,⟨(R Z1551 u86 86),(R (R (R Z5320 u42 42) u86 86) u106 106),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u49 Z2511 49),Z6130,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3446,Z6788,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z160,Z3689,Z7123,Z160⟩,⟨Z1141,(R (R Z4940 u76 76) u86 86),Z1141,Z1141⟩,⟨Z1911,(R (R (R Z5552 u42 42) u102 102) u106 106),Z1911,Z1911⟩,⟨(R u127 Z2846 127),(R Z6323 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,Z7251,(R u1 Z415 1)⟩,⟨Z1325,(R Z5084 u86 86),Z1325,Z1325⟩,⟨(R Z2108 u42 42),(R (R Z5773 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3124,Z6538,Z3124,Z3124⟩⟩,⟨⟨Z671,Z4482,Z7397,Z671⟩,⟨Z1456,(R (R (R Z5240 u42 42) u84 84) u106 106),Z1456,Z1456⟩,⟨Z2348,Z5918,Z2348,Z2348⟩,⟨(R u127 Z3252 127),Z6686,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4788 u86 86) u96 96),(R Z7668 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5350 u86 86) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2548 49),Z6167,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3498,Z6829,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3559,(R Z6867 u104 104),(R u65 Z26 65)⟩,⟨Z938,Z4860,(R Z7716 u104 104),Z938⟩,⟨Z1789,(R (R (R (R Z5383 u42 42) u86 86) u102 102) u106 106),Z1789,Z1789⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),Z6204,(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3739,Z7179,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1247,(R (R Z4989 u76 76) u124 124),Z1247,Z1247⟩,⟨Z1980,(R (R Z5654 u96 96) u102 102),Z1980,Z1980⟩,⟨(R u49 Z2921 49),(R Z6424 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z491,(R Z4100 u76 76),Z7286,Z491⟩,⟨Z1369,(R (R Z5150 u42 42) u106 106),Z1369,Z1369⟩,⟨Z2231,(R (R Z5812 u102 102) u124 124),Z2231,Z2231⟩,⟨Z3194,Z6579,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),(R Z4598 u102 102),Z7466,(R u15 Z727 15)⟩,⟨Z1504,(R (R Z5277 u84 84) u102 102),Z1504,Z1504⟩,⟨(R Z2398 u102 102),Z5990,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3292 127),Z6751,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3615,Z7056,(R u65 Z64 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z4884 u42 42) u106 106),Z7759,(R (R Z996 u24 24) u52 52)⟩,⟨Z1820,(R Z5404 u86 86),Z1820,Z1820⟩,⟨Z2750,Z6244,Z2750,Z2750⟩⟩,⟨⟨(R u15 Z308 15),Z3811,Z7215,(R u15 Z308 15)⟩,⟨Z1289,(R (R (R Z5027 u76 76) u102 102) u124 124),Z1289,Z1289⟩,⟨Z2032,(R (R Z5721 u96 96) u102 102),Z2032,Z2032⟩,⟨Z2978,Z6464,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4246 u84 84) u124 124),Z7331,(R u79 Z557 79)⟩,⟨Z1395,(R (R Z5195 u84 84) u86 86),Z1395,Z1395⟩,⟨Z2261,(R (R Z5840 u42 42) u106 106),Z2261,Z2261⟩,⟨Z3216,Z6622,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4672 u42 42) u106 106),(R Z7590 u104 104),(R u79 Z748 79)⟩,⟨Z1520,(R Z5300 u84 84),Z1520,Z1520⟩,⟨Z2477,Z6104,Z2477,Z2477⟩,⟨Z3357,Z6771,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7109,(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),(R (R Z4924 u76 76) u84 84),Z7814,(R Z1071 u86 86)⟩,⟨Z1859,(R (R (R Z5457 u42 42) u96 96) u106 106),Z1859,Z1859⟩,⟨(R (R Z2801 u86 86) u114 114),Z6280,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z3859,Z7238,(R (R Z374 u6 6) u24 24)⟩,⟨Z1305,(R (R Z5062 u84 84) u96 96),Z1305,Z1305⟩,⟨Z2048,(R (R (R Z5754 u42 42) u102 102) u106 106),Z2048,Z2048⟩,⟨(R u127 Z3056 127),Z6500,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4343 u42 42) u106 106),Z7354,(R u15 Z631 15)⟩,⟨Z1412,(R Z5223 u84 84),Z1412,Z1412⟩,⟨Z2328,Z5863,Z2328,Z2328⟩,⟨(R u63 Z3234 63),Z6656,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4749 u76 76) u124 124),Z7642,(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5328 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),(R Z6142 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,(R Z6811 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z164,Z3696,(R Z7130 u104 104),Z164⟩,⟨(R u88 Z1156 88),(R (R Z4944 u76 76) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z1920 u102 102),(R (R Z5571 u42 42) u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2852 127),Z6334,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3884,Z7256,(R u65 Z434 65)⟩,⟨Z1330,(R Z5100 u124 124),Z1330,Z1330⟩,⟨(R Z2131 u106 106),Z5780,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),(R Z6544 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z692 u6 6),Z4498,Z7429,(R Z692 u6 6)⟩,⟨Z1478,(R Z5248 u84 84),Z1478,Z1478⟩,⟨Z2356,Z5947,Z2356,Z2356⟩,⟨(R u127 Z3256 127),Z6695,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z875,(R Z4795 u86 86),Z7676,Z875⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5356 u42 42) u86 86) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2594,Z6173,Z2594,Z2594⟩,⟨Z3510,Z6834,Z3510,Z3510⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30583 ok30583)
