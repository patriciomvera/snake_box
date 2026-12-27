import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s28382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178861) (lf 8707908145663846449220) (lf 57349)) (node (lf 7046897701) (lf 105558753935384) (lf 7046897701) (lf 7046897701)) (node (lf 7315431437) (lf 131949717749844) (lf 7315431437) (lf 7315431437)) (node (lf 16175194347) (lf 9932603412) (lf 16175194347) (lf 16175194347))) (node (node (lf 109960827576454) (lf 1080971123422527516) (lf 109960827576454) (lf 109960827576454)) (node (lf 33538661834789) (lf 900805693018800156) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 6124985639985762959368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577880279) (lf 127550328635428) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371454885892) (lf 119859854639194) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105565532897460) (lf 864790090139303988) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369941) (lf 9002902895471056437256) (lf 8389369941) (lf 8389369941)) (node (lf 8658067521) (lf 9003056034351061729318) (lf 8658067521) (lf 8658067521))) (node (node (lf 120956816408724) (lf 900799098364952592) (lf 120956816408724) (lf 120956816408724)) (node (lf 1026930679425286276) (lf 8043681241621995257920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443613413) (lf 129749620326412) (lf 16443613413) (lf 16443613413)) (node (lf 3424567) (lf 9003002001051137835064) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3375481) (lf 8707836091368343273546) (lf 1597579)) (node (lf 1933482) (lf 113258019799064) (lf 1933482) (lf 1933482)) (node (lf 50033618231379) (lf 1044940126038065160) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200706664) (lf 127553281785876) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1171471) (lf 95668451344430) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337364) (lf 85770229448732) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769429) (lf 891787497707962376) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955257345633878072) (lf 14093533220) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12282159251) (lf 79170474541072) (lf 12282159251) (lf 12282159251)) (node (lf 1126004372998078618) (lf 963869282075836468) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827023) (lf 9003001974662858768392) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1044932977064640562) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 837755296490422296) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 105561438453824) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1062960569982205964) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 990902974870536252) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221666949) (lf 3359103) (lf 134155183489116) (lf 13221666949)) (node (lf 1581231) (lf 131949717749784) (lf 1581231) (lf 1581231)) (node (lf 48933972369429) (lf 12819300408) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 801731996492808228) (lf 16443662547) (lf 16443662547))) (node (node (lf 10035172900632860393480) (lf 900827140743299136) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 135802102669491) (lf 900815591039369262) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 8560054936911655288840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 1099008059235991588) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252200188107194376) (lf 7600842263873569800208) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 532543) (lf 8265006136212335362102) (lf 532543) (lf 532543)) (node (lf 942183) (lf 101158828146700) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 909828284765143096) (lf 3326229) (lf 3326229))) (node (node (lf 6510092321) (lf 1008901980485435416) (lf 6510092321) (lf 6510092321)) (node (lf 110514274869385) (lf 981894675970031688) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 1062977062656868364) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457359) (lf 1099005860212703292) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1122313) (lf 107215269134360) (lf 9003056061838852423768) (lf 1122313)) (node (lf 100617462112403) (lf 7084387479601361141788) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327135043605) (lf 15838576735) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 11945787428) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161191059) (lf 963883583041880142) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 1008901982096457774) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555817045) (lf 972852292208787464) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105591) (lf 7969876236634862157862) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 810727106085814288) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 864793391358541882) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 882806686598234124) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 8560181064089500958776) (lf 3211559) (lf 3211559))) (node (node (lf 3691372583) (lf 837769590141796376) (lf 3691372583) (lf 3691372583)) (node (lf 7181295691) (lf 1080977167783460942) (lf 7181295691) (lf 7181295691)) (node (lf 16846250187) (lf 8707610881700160389140) (lf 16846250187) (lf 16846250187)) (node (lf 3440987) (lf 120959433146436) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 155659) (lf 3408241) (lf 127556637229126) (lf 155659)) (node (lf 1333122668064702472) (lf 1080969471201902616) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 12322920488879339945998) (lf 1008923972597448790) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040943791) (lf 1098959680723976212) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 819750800632234030) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412517) (lf 981870486714220572) (lf 64324987412517) (lf 64324987412517)) (node (lf 1777753) (lf 7748299118475156291592) (lf 1777753) (lf 1777753)) (node (lf 16577650871) (lf 13153894436) (lf 16577650871) (lf 16577650871))) (node (node (lf 810733704834072708) (lf 123158389555296) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12886417588) (lf 864790092555223092) (lf 12886417588) (lf 12886417588)) (node (lf 123709890977949) (lf 118756383326216) (lf 123709890977949) (lf 123709890977949)) (node (lf 8657969249) (lf 8560172049193664806954) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 79172890951696) (lf 270351) (lf 270351)) (node (lf 98530627489893313900199942) (lf 900825486912454720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 945863679390810124) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 909834881834975292) (lf 3359035) (lf 3359035)))) (node (node (node (lf 872488965) (lf 3473785) (lf 8707908148962381332554) (lf 872488965)) (node (lf 11142328850567594852366) (lf 8053751832) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102158438020455122562727954) (lf 105015306240036) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 8117513229723985657876) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301985295) (lf 107214061666350) (lf 5301985295) (lf 5301985295)) (node (lf 134702591025301) (lf 810743598491795502) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865689) (lf 1044909887320260616) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 15838576676) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 1080943082922508304) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026781) (lf 98964368687156) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095537184) (lf 747678904554258444) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3244301) (lf 8117450195821876772914) (lf 3244301) (lf 3244301))) (node (node (lf 1564815) (lf 981870486713761816) (lf 1564815) (lf 1564815)) (node (lf 57729259987013) (lf 963875881427320896) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 14764703756) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 14764703804) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 3506559) (lf 8117540285406610391122) (lf 4765048839)) (node (lf 16174669969) (lf 6862999529118679597084) (lf 16174669969) (lf 16174669969)) (node (lf 64327135158341) (lf 13154115652) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 11140382756) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224996691971768328) (lf 963877535526600768) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 927837188803641390) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 828737102253850632) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658288700) (lf 7231952430489609371686) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107144219) (lf 8855220860888101011472) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 900819989085880374) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 294924) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 1044936275599523896) (lf 3522841) (lf 3522841))) (node (node (lf 15100813457) (lf 819754091852234776) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906181) (lf 109959484964936) (lf 128107668906181) (lf 128107668906181)) (node (lf 131957033582792) (lf 882786895388770324) (lf 131957033582792) (lf 131957033582792)) (node (lf 3293523) (lf 8117459212916736180292) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13745036271621) (lf 123158389325848) (lf 9003074078436385194076) (lf 13745036271621)) (node (lf 102816619585683) (lf 8264979100320919928860) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426781003847) (lf 747672307484426248) (lf 65426781003847) (lf 65426781003847)) (node (lf 112434676543674628493180980) (lf 101159096746020) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161240211) (lf 117660831105108) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136281) (lf 95665834098734) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869909) (lf 7305793433487435923464) (lf 6241869909) (lf 6241869909)) (node (lf 2056439) (lf 108862791794726) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 8264979093723850162192) (lf 51129237020685) (lf 51129237020685)) (node (lf 680003) (lf 900822188377571386) (lf 680003) (lf 680003)) (node (lf 7852597349) (lf 972878680487821324) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 115461069619256) (lf 3162411) (lf 3162411))) (node (node (lf 819750800901554310) (lf 1008906378532012056) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 981897982089117834) (lf 1008919574282502222) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501035) (lf 7969795161945964691476) (lf 8389501035) (lf 8389501035)) (node (lf 3375457) (lf 7969939303522319876164) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 9003056051943247773766) (lf 1204357)) (node (lf 10994736881380117200906) (lf 963880277192015896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 119855089909850) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 8117450179329202356244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 95668451049518) (lf 13624369291) (lf 13624369291)) (node (lf 31339638464533) (lf 85770229153820) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106603545) (lf 8707529810309797806088) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528306077753) (lf 1044942872669356068) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 810733704834072708) (lf 702640708586242064) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550665754) (lf 8043681235024925491252) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15034196124) (lf 134149546344456) (lf 15034196124) (lf 15034196124)) (node (lf 17248952513) (lf 8117540263416377835562) (lf 17248952513) (lf 17248952513))) (node (node (lf 188431) (lf 963849493148254224) (lf 188431) (lf 188431)) (node (lf 127007486189767) (lf 8855365002464456196160) (lf 127007486189767) (lf 127007486189767)) (node (lf 7986798663) (lf 1062957271447273484) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 990899676335603772) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409392645) (lf 3219847) (lf 127557442535506) (lf 1409392645)) (node (lf 16040452267) (lf 117655797940248) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970954113218) (lf 778276) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8255348851) (lf 8117540251321749930004) (lf 8255348851) (lf 8255348851))) (node (node (lf 13892722831) (lf 927848737836482614) (lf 13892722831) (lf 13892722831)) (node (lf 134152566751380) (lf 819750798014988334) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426767385) (lf 747672308961034248) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250203) (lf 990910671452045348) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 6862891436130552741904) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860061) (lf 981883682867068980) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890961569) (lf 882786895388639244) (lf 123709890961569) (lf 123709890961569)) (node (lf 3440913) (lf 127555295051826) (lf 3440913) (lf 3440913))) (node (node (lf 2214830097) (lf 810743593928343576) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 8855446067257749012544) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161893) (lf 1098993765584617484) (lf 7584161893) (lf 7584161893)) (node (lf 3260743) (lf 990907372917112892) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208302727) (lf 878307490117713936) (lf 8707854110164899299410) (lf 11208302727)) (node (lf 16174817425) (lf 810733700471226396) (lf 16174817425) (lf 16174817425)) (node (lf 64327672078421) (lf 1044943972181205062) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867123) (lf 1044926379994693668) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422724115) (lf 1080969471201927232) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 1080959575597416494) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 7969822176946659196936) (lf 120410684874907) (lf 120410684874907)) (node (lf 1056887) (lf 9002839861568947552294) (lf 1056887) (lf 1056887))) (node (node (lf 10537361555) (lf 6862999522521609830416) (lf 10537361555) (lf 10537361555)) (node (lf 1581121) (lf 1008906380411404342) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 91263491948556) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 7453367412465659838520) (lf 3359007) (lf 3359007))) (node (node (lf 319523) (lf 927840484519739416) (lf 319523) (lf 319523)) (node (lf 1044953874296258756) (lf 8855419050058031251528) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7449960523) (lf 990873288056274964) (lf 7449960523) (lf 7449960523)) (node (lf 3539285) (lf 111063828348996) (lf 3539285) (lf 3539285)))) (node (node (node (lf 4899151881) (lf 878297595318222876) (lf 4899151881) (lf 4899151881)) (node (lf 8929043885775664726162) (lf 7379562406379015110684) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 891787497707765768) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443654324) (lf 990893079265738788) (lf 16443654324) (lf 16443654324))) (node (node (lf 29139004497941) (lf 131948912214083) (lf 29139004497941) (lf 29139004497941)) (node (lf 3825639449) (lf 7379535397975390371892) (lf 3825639449) (lf 3825639449)) (node (lf 6241869853) (lf 8117450172732132589576) (lf 6241869853) (lf 6241869853)) (node (lf 2023615) (lf 129753513033766) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 864770298930003984) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 102262635135034) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 1098979471933243404) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 129754720993336) (lf 3359023) (lf 3359023))) (node (node (lf 8486322024707295297670) (lf 864793387331960856) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241738821) (lf 117656066375764) (lf 6241738821) (lf 6241738821)) (node (lf 16175177957) (lf 828743699323617300) (lf 16175177957) (lf 16175177957)) (node (lf 3490145) (lf 9002956971651933814852) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 127556905664586) (lf 1204359)) (node (lf 12550758539) (lf 109959484866584) (lf 12550758539) (lf 12550758539)) (node (lf 1071978770998050958) (lf 131949717815408) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 111060607123476) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946263563) (lf 981891932828155950) (lf 1946263563) (lf 1946263563)) (node (lf 64325524299813) (lf 1008892086491807772) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426882121) (lf 801715503818375176) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 1044943972181000228) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1677910023) (lf 837748699420622864) (lf 1677910023) (lf 1677910023)) (node (lf 138001260109979) (lf 927840484922605620) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 8560262102494514708488) (lf 778319) (lf 778319)) (node (lf 3187075) (lf 9002839868166017318962) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 1080943083460100112) (lf 1319063) (lf 1319063)) (node (lf 118211393151111) (lf 981890277923520576) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 13556596748) (lf 15638257863) (lf 15638257863)) (node (lf 3408193) (lf 13288128572) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630683653) (lf 3441021) (lf 129756868477016) (lf 4630683653)) (node (lf 96218744414351) (lf 1080987063388209176) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056095482002) (lf 1044940128319766570) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 8560280123490093989908) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 107214598537270) (lf 13892706439) (lf 13892706439)) (node (lf 93696104730989123407855638) (lf 864786794020339758) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564376776) (lf 8560036922513145774088) (lf 14564376776) (lf 14564376776)) (node (lf 68727732084797) (lf 1044956066809085988) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 84628054144109948558278664) (lf 702640715028725776) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723570810909) (lf 1080962874669400116) (lf 68723570810909) (lf 68723570810909)) (node (lf 9445746397716005191840) (lf 1098959680723648524) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178773) (lf 9002983983354093436978) (lf 3178773) (lf 3178773))) (node (node (lf 4362346521) (lf 927837185984806936) (lf 4362346521) (lf 4362346521)) (node (lf 57730333745161) (lf 1080969472007602240) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584161865) (lf 1098997064119549964) (lf 7584161865) (lf 7584161865)) (node (lf 3162443) (lf 1098997064119550012) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208417415) (lf 107212048400400) (lf 8560280160873489334360) (lf 11208417415)) (node (lf 92487031319406406334308386) (lf 8855247889082935050268) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327403610133) (lf 14496292952) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867061) (lf 11408850980) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570453523) (lf 109956800512035) (lf 5570453523) (lf 5570453523)) (node (lf 35737953558581) (lf 8855401021365870575662) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 9002839845076273135624) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 974959) (lf 1044926379994873894) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 7896017190651223769104) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 864793388674187322) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 1044926379994693644) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 8560172056890246201400) (lf 3227941) (lf 3227941))) (node (node (lf 1400995) (lf 1008905279020367896) (lf 1400995) (lf 1400995)) (node (lf 1044953874296258696) (lf 1008916276016054344) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16846266603) (lf 7231871355800711905300) (lf 16846266603) (lf 16846266603)) (node (lf 3178841) (lf 8707773037675025088580) (lf 3178841) (lf 3178841)))) (node (node (node (lf 79174032212100) (lf 927848736091652124) (lf 79174032212100) (lf 79174032212100)) (node (lf 33538930286643) (lf 8265006121918684200988) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804250415303) (lf 990866690986311688) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 107756703416356) (lf 2023543) (lf 2023543))) (node (node (lf 83417800140907063963435012) (lf 981902379597906006) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120705081) (lf 837768494790950964) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 108860778528776) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105473) (lf 8560262118987189125158) (lf 2105473) (lf 2105473))) (node (node (lf 121506840682645) (lf 864770301345923088) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907571875973) (lf 1080966173204283450) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 115454224334860) (lf 6778560549) (lf 6778560549)) (node (lf 3326259) (lf 8560262128882793775160) (lf 3326259) (lf 3326259))) (node (node (lf 3825524745) (lf 102262634922008) (lf 3825524745) (lf 3825524745)) (node (lf 6241738765) (lf 1080987063388209236) (lf 6241738765) (lf 6241738765)) (node (lf 7584211047) (lf 7969822183543728963604) (lf 7584211047) (lf 7584211047)) (node (lf 3195235) (lf 9002983993249698086980) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 9003056050843736145988) (lf 90117)) (node (lf 7046733833) (lf 963875879145439256) (lf 7046733833) (lf 7046733833)) (node (lf 7315628045) (lf 8322482260) (lf 7315628045) (lf 7315628045)) (node (lf 16175194343) (lf 972858889278554132) (lf 16175194343) (lf 16175194343))) (node (node (lf 109960827576452) (lf 107212853674012) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661834773) (lf 8855337961075482624028) (lf 33538661834773) (lf 33538661834773)) (node (lf 9076798002144061571222) (lf 666607515668217864) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577880247) (lf 134148203708452) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237060) (lf 119859854671962) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565532897460) (lf 7896071253637961613364) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241820701) (lf 111059801817096) (lf 6241820701) (lf 6241820701)) (node (lf 8658034801) (lf 828755793951522858) (lf 8658034801) (lf 8658034801))) (node (node (lf 120957017759892) (lf 900799098633388048) (lf 120957017759892) (lf 120957017759892)) (node (lf 125357547602052) (lf 8265042170506912530496) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676933) (lf 891820483057057804) (lf 15906676933) (lf 15906676933)) (node (lf 3473719) (lf 8707908139066776682552) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1597587) (lf 3408249) (lf 9002983996548232970314) (lf 1597587)) (node (lf 1433647) (lf 117653516222488) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222141603906) (lf 1044909887320743944) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194349) (lf 129752305074196) (lf 16175194349) (lf 16175194349))) (node (node (lf 1140973575) (lf 95665565229102) (lf 1140973575) (lf 1140973575)) (node (lf 101716973740181) (lf 7084360467899201519662) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287332377) (lf 9127100424) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 14496235556) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 963849490866044944) (lf 14429642899) (lf 14429642899)) (node (lf 1126004372998013082) (lf 1008905279020630068) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1843297) (lf 8707908112678497615880) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 1098976173398392882) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 864776894657298456) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 8043744292016778559552) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 1098989367538040844) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 1062960569982206012) (lf 3547567) (lf 3547567)))) (node (node (node (lf 107762072748165) (lf 3383707) (lf 129757942218856) (lf 107762072748165)) (node (lf 1433745) (lf 8322482200) (lf 1433745) (lf 1433745)) (node (lf 51132995625029) (lf 12348809272) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 828753594659684388) (lf 16443662515) (lf 16443662515))) (node (node (lf 1224988445433233416) (lf 927848738507571264) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107859607) (lf 900815591307804718) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 97865662087176) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 93469628776486) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 783705505637187600) (lf 1269787) (lf 1269787)) (node (lf 516155) (lf 864791192066850870) (lf 516155) (lf 516155)) (node (lf 942187) (lf 4026826764) (lf 942187) (lf 942187)) (node (lf 3375385) (lf 12348522552) (lf 3375385) (lf 3375385))) (node (node (lf 10805813393) (lf 1080959575597105176) (lf 10805813393) (lf 10805813393)) (node (lf 128107668906183) (lf 1008916274136907848) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957033582820) (lf 1099005860212703244) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490127) (lf 1099008059235991612) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1140924423) (lf 13086916632) (lf 9003074076237361938520) (lf 1140924423)) (node (lf 133602945179827) (lf 7379535384781250838556) (lf 133602945179827) (lf 133602945179827)) (node (lf 102762974726248130400632852) (lf 16375513183) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389300) (lf 972875381952888868) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 12013723795) (lf 981897981551394894) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 1008901982364893230) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510321755) (lf 990866690986704904) (lf 6510321755) (lf 6510321755)) (node (lf 2105583) (lf 8560172046994641551398) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 819734305072136208) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 900822185693216826) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 909828284765110284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375401) (lf 111063023042616) (lf 3375401) (lf 3375401))) (node (node (lf 88859811120685952352403462) (lf 864791188308672536) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 113257751412814) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 9002758786880050085908) (lf 16846250155) (lf 16846250155)) (node (lf 3473755) (lf 127556503011396) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 8560262136579375169606) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 105561169854488) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 1080981566367072342) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911055) (lf 107762072190996) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 837765199141748782) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 1008892084881096732) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348821) (lf 7969660047360073564168) (lf 53332287348821) (lf 53332287348821)) (node (lf 1112522164304265398) (lf 945863679390810148) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85771907383428) (lf 131954482544752) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 864790092823658548) (lf 1531963) (lf 1531963)) (node (lf 15034196186) (lf 120955406614536) (lf 15034196186) (lf 15034196186)) (node (lf 8657969217) (lf 8707746001783609655338) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 79173159387152) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 927847081992372288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449944167) (lf 972885277557686284) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 13153894460) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1409359877) (lf 3506553) (lf 9003074068540780544074) (lf 1409359877)) (node (lf 11142328850567594819598) (lf 8322187288) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102158438020456222074355730) (lf 105015708942372) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17248952553) (lf 8560235087493820203028) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731956875) (lf 107214463991860) (lf 9731956875) (lf 9731956875)) (node (lf 101167217918100) (lf 810743598760230958) (lf 101167217918100) (lf 101167217918100)) (node (lf 66526963769417) (lf 1062924286098178056) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 16375513124) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870385950048390) (lf 79172890460176) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723839311931) (lf 8265105214304626065460) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695200) (lf 801722100888010764) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 8560172053591711318066) (lf 3293453) (lf 3293453))) (node (node (lf 8191210140627507527822) (lf 1008892084880637976) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 40136939708425) (lf 963875881695756352) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642343) (lf 15570108428) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 15570108476) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79187223900077411688054791) (lf 3539327) (lf 8707836095766389784658) (lf 79187223900077411688054791)) (node (lf 1581201) (lf 7084360458003596869660) (lf 1581201) (lf 1581201)) (node (lf 46734814781461) (lf 1044942878508122180) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 945847186716147748) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956873) (lf 981891934036115520) (lf 9731956873) (lf 9731956873)) (node (lf 135801968418983) (lf 927837189072076846) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003542139083) (lf 7231952413996934955016) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 101166210285606) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 3959644179) (lf 783705508053106704) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 900819989354315830) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 127550328438796) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 1062950674377441336) (lf 3391773) (lf 3391773))) (node (node (lf 15101075617) (lf 837768490630152216) (lf 15101075617) (lf 15101075617)) (node (lf 119310502109321) (lf 8265105225299742343240) (lf 119310502109321) (lf 119310502109321)) (node (lf 131957033566408) (lf 9932406804) (lf 131957033566408) (lf 131957033566408)) (node (lf 3342675) (lf 8560181070686570725444) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1677860873) (lf 13087211544) (lf 9003074085033454960744) (lf 1677860873)) (node (lf 133603213631667) (lf 8855274910680699322396) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215151174) (lf 828737101985054728) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 112434676557187076642734132) (lf 882806686598234148) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161436819) (lf 119859854393428) (lf 14161436819) (lf 14161436819)) (node (lf 4362543157) (lf 7084369478396991160372) (lf 4362543157) (lf 4362543157)) (node (lf 68725718605909) (lf 107761266884616) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 111061815083046) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 837748703850086416) (lf 51131384569877) (lf 51131384569877)) (node (lf 1614019) (lf 981886979388637242) (lf 1614019) (lf 1614019)) (node (lf 7047258181) (lf 990893079265738764) (lf 7047258181) (lf 7047258181)) (node (lf 3244331) (lf 118759604551736) (lf 3244331) (lf 3244331))) (node (node (lf 1035927981531652258) (lf 1080963973643681816) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053955576127045770) (lf 1008923970718318676) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 8560090972305744085012) (lf 8389533805) (lf 8389533805)) (node (lf 3408225) (lf 8117513256112264724548) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335429) (lf 3539313) (lf 115462277578826) (lf 1335429)) (node (lf 12550791339) (lf 1008916274136809496) (lf 12550791339) (lf 12550791339)) (node (lf 131405532684431) (lf 1080987063925211232) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 8560172037099036901396) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 107214061338670) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 963856090486456348) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287348809) (lf 9002677715489687502856) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 1062957271447273508) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 98966516703364) (lf 783705503086870544) (lf 98966516703364) (lf 98966516703364)) (node (lf 94905178124558541550600218) (lf 8265042163909842763828) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 794719) (lf 8117513223126915891208) (lf 794719) (lf 794719)) (node (lf 17248821441) (lf 9003056036550084984874) (lf 17248821441) (lf 17248821441))) (node (node (lf 516119) (lf 963849493416689680) (lf 516119) (lf 516119)) (node (lf 113812943986823) (lf 927847084408291392) (lf 113812943986823) (lf 113812943986823)) (node (lf 6912794663) (lf 1098986069003108364) (lf 6912794663) (lf 6912794663)) (node (lf 3277117) (lf 1044942872669356092) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483134469) (lf 3375485) (lf 129756465823826) (lf 2483134469)) (node (lf 11745419407) (lf 117656066375704) (lf 11745419407) (lf 11745419407)) (node (lf 981902380672499858) (lf 127556167467044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852679251) (lf 8560262109091584475156) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 107214598209590) (lf 11745222795) (lf 11745222795)) (node (lf 134152768102548) (lf 837765193840148526) (lf 134152768102548) (lf 134152768102548)) (node (lf 103971162662587912732344344) (lf 91268592222216) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846250171) (lf 1044953867785797668) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846101) (lf 7084252365015470014480) (lf 48932092846101) (lf 48932092846101)) (node (lf 35738221977629) (lf 8855446060660679245876) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474209) (lf 9932275724) (lf 141302345474209) (lf 141302345474209)) (node (lf 3457297) (lf 134152364916786) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 819750793317302296) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 1008911877701107776) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121032805) (lf 990910671452045324) (lf 8121032805) (lf 8121032805)) (node (lf 3293511) (lf 1044950569250865212) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355786375) (lf 107212048072720) (lf 9003002015344788996178) (lf 13355786375)) (node (lf 131954281660560) (lf 7896017197248293535772) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133264076821) (lf 13556768842) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727329415253) (lf 1062940778772611108) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5570207763) (lf 1080971125838446656) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651826838) (lf 95665565368366) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407855771) (lf 8117396129536604045320) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056879) (lf 882796790993616934) (lf 1056879) (lf 1056879))) (node (node (lf 10537361547) (lf 7084360451406527102992) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 1080963974181027894) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 882796790993436684) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 107764488110136) (lf 3490079) (lf 3490079))) (node (node (lf 352291) (lf 98961684070424) (lf 352291) (lf 352291)) (node (lf 972888033719779464) (lf 981894678251782216) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7449960491) (lf 1044916484390027284) (lf 7449960491) (lf 7449960491)) (node (lf 3359063) (lf 7748542345840383574084) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 878301993364799516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8929061900174174208146) (lf 7600923335263932383260) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 119311441748167) (lf 909801896485683208) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615604) (lf 1044936275599491108) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46731190542357) (lf 131954482479188) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120639541) (lf 837768492375031860) (lf 8120639541) (lf 8120639541)) (node (lf 68725718605853) (lf 8560172030501967134728) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 134151559610406) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 8043645186436697161744) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1613893) (lf 102262903570490) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 107756703416332) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 134152767569976) (lf 3162419) (lf 3162419))) (node (node (lf 3825524773) (lf 900822184887795736) (lf 3825524773) (lf 3825524773)) (node (lf 7315480645) (lf 1008926169741606996) (lf 7315480645) (lf 7315480645)) (node (lf 131957302051044) (lf 7231952420594004721684) (lf 131957302051044) (lf 131957302051044)) (node (lf 3514795) (lf 8117540277710028996676) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 129755928952906) (lf 1335431)) (node (lf 15772115115) (lf 113255335444504) (lf 15772115115) (lf 15772115115)) (node (lf 1071978770998018190) (lf 860285394489851912) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657386792662171752) (lf 8560199058696801173524) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140957189) (lf 1008901984982138926) (lf 1140957189) (lf 1140957189)) (node (lf 64325524299797) (lf 1008892086760243228) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106505241) (lf 828737101985251336) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950812216) (lf 13556596772) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 3691192343) (lf 864770297587499024) (lf 3691192343) (lf 3691192343)) (node (lf 138001260044443) (lf 8855364995867386429492) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843423) (lf 9002983960264349253640) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 882803388063383602) (lf 3219847) (lf 3219847))) (node (node (lf 1319055) (lf 79173159682064) (lf 1319055) (lf 1319055)) (node (lf 8486466157489772093634) (lf 1008911876090396736) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15638257831) (lf 945866977925742604) (lf 15638257831) (lf 15638257831)) (node (lf 3440961) (lf 1044943972181000252) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3473789) (lf 134154915053656) (lf 4630814725)) (node (lf 131403384971431) (lf 123153356161048) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133264076883) (lf 11946156082) (lf 51133264076883) (lf 51133264076883)) (node (lf 111830139851395719213236274) (lf 9003001981259928535060) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892968591) (lf 878307492936286266) (lf 13892968591) (lf 13892968591)) (node (lf 93696104730989123407757334) (lf 900815588623450158) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034163400) (lf 8707610875103090622472) (lf 15034163400) (lf 15034163400)) (node (lf 68727732019261) (lf 1098999263142838308) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054252200188107210772) (lf 6641611572038928285712) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11658630518499585720348) (lf 1080962874937835572) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1153045214564941984) (lf 91262015537164) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195157) (lf 9003001997752602951730) (lf 3195157) (lf 3195157))) (node (node (lf 6509830169) (lf 95663149137944) (lf 6509830169) (lf 6509830169)) (node (lf 12101532535098123517960) (lf 105561438748736) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8121032777) (lf 1044956066809085964) (lf 8121032777) (lf 8121032777)) (node (lf 3391821) (lf 1044956066809086012) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13355901063) (lf 95660598911000) (lf 8707854113463434182744) (lf 13355901063)) (node (lf 92487031301390908245950482) (lf 810733702887145500) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045637) (lf 14967046232) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306045013) (lf 828760191729549348) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10134659219) (lf 109964249989192) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813337) (lf 963865985822670894) (lf 31339772813337) (lf 31339772813337)) (node (lf 9224371956933029609626) (lf 882780298319200264) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 909375) (lf 1098969576328626214) (lf 909375) (lf 909375))) (node (node (lf 14698111123) (lf 8264952072126085890064) (lf 14698111123) (lf 14698111123)) (node (lf 12953526433) (lf 8265006138411358617658) (lf 12953526433) (lf 12953526433)) (node (lf 1925315) (lf 1098969576328445964) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 8707746009480191049784) (lf 3260709) (lf 3260709))) (node (node (lf 1466531) (lf 1080962874132037656) (lf 1466531) (lf 1466531)) (node (lf 1044953874296242312) (lf 1080973869785677896) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15906726091) (lf 91269397528596) (lf 15906726091) (lf 15906726091)) (node (lf 3211609) (lf 9002920942854914785348) (lf 3211609) (lf 3211609)))) (node (node (node (lf 900799099506311300) (lf 107212853379100) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579237) (lf 8855301932278463594524) (lf 31339638579237) (lf 31339638579237)) (node (lf 119311441649815) (lf 1044909887320064008) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 491556) (lf 8121147479) (lf 8121147479))) (node (node (lf 83418980732527781374738436) (lf 1008923977362178134) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 66524816023577) (lf 837768495059386420) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389402717) (lf 7969885227341442498568) (lf 8389402717) (lf 8389402717)) (node (lf 8658067577) (lf 8707836071577133973542) (lf 8658067577) (lf 8658067577))) (node (node (lf 87971467575444) (lf 864770301614358544) (lf 87971467575444) (lf 87971467575444)) (node (lf 125357748953282) (lf 1080966173472718906) (lf 125357748953282) (lf 125357748953282)) (node (lf 15906709733) (lf 118753161871372) (lf 15906709733) (lf 15906709733)) (node (lf 3375413) (lf 9002983986652628320312) (lf 3375413) (lf 3375413))) (node (node (lf 7046897703) (lf 102262903357464) (lf 7046897703) (lf 7046897703)) (node (lf 7315480589) (lf 123153356161108) (lf 7315480589) (lf 7315480589)) (node (lf 7584211023) (lf 8117396136133673811988) (lf 7584211023) (lf 7584211023)) (node (lf 3260771) (lf 8560280149878373056580) (lf 3260771) (lf 3260771)))))) (node (node (node (node (node (lf 155653) (lf 3285391) (lf 9003074065242245660740) (lf 155653)) (node (lf 7046897673) (lf 981890277923356696) (lf 7046897673) (lf 7046897673)) (node (lf 1495254456089526340) (lf 8855446079352376918102) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16175194319) (lf 990873288056471572) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 107212853706780) (lf 1138699) (lf 1138699)) (node (lf 64325524299827) (lf 900805695703154716) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002144061472918) (lf 7231790284410349322248) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 891820483057057828) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626131) (lf 1080987068958376032) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416630964) (lf 8265006135112823734324) (lf 12416630964) (lf 12416630964)) (node (lf 68725718556701) (lf 8560199052099731406856) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034785) (lf 101166478721066) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 1008885487811330064) (lf 270363) (lf 270363)) (node (lf 1630279) (lf 8855337980866691924032) (lf 1630279) (lf 1630279)) (node (lf 16443547845) (lf 909834881834975244) (lf 16443547845) (lf 16443547845)) (node (lf 3506487) (lf 9003074058645175894072) (lf 3506487) (lf 3506487)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 8707854105766852788298) (lf 7158066364012550996100)) (node (lf 11142112669538808283150) (lf 123151745450008) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102157552558725185994768402) (lf 778252) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194345) (lf 134150351650836) (lf 16175194345) (lf 16175194345))) (node (node (lf 3154255887) (lf 107214061633582) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025331) (lf 810743596075876398) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426865737) (lf 972852292208590856) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615723) (lf 14764703780) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 981863889643962384) (lf 12282159239) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 1080962874132299828) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12987084341976450695256) (lf 9003056017858387312648) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3457287) (lf 7453367409167124955186) (lf 3457287) (lf 3457287))) (node (node (lf 1826971) (lf 900805692213133336) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 8265105220901695832128) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 14093533196) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 1098989367538040892) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 134155988795496) (lf 2617319431)) (node (lf 1974447) (lf 6641611578635998052380) (lf 1974447) (lf 1974447)) (node (lf 64327672045651) (lf 778300) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 91263491948580) (lf 16577880275) (lf 16577880275))) (node (node (lf 1224996691971784716) (lf 105558753935395) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669479) (lf 927837186387722286) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 8560090965708674318344) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658419804) (lf 801731997163995174) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378251) (lf 7895990169053459496976) (lf 1946378251) (lf 1946378251)) (node (lf 516151) (lf 864791192335286326) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 107756703219724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 972878680487854136) (lf 3424537) (lf 3424537))) (node (node (lf 12953329821) (lf 95665565057048) (lf 12953329821) (lf 12953329821)) (node (lf 119310502125705) (lf 1080973869248577608) (lf 119310502125705) (lf 119310502125705)) (node (lf 1080992019110461640) (lf 1099008059235991564) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162451) (lf 108864805060676) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40133315338247) (lf 117658683621400) (lf 8707908158857985982556) (lf 40133315338247)) (node (lf 102816485367955) (lf 837755298235498524) (lf 102816485367955) (lf 102816485367955)) (node (lf 1761367) (lf 666607512983797768) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582258228) (lf 1044932977064558628) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161207443) (lf 113262784872526) (lf 14161207443) (lf 14161207443)) (node (lf 3825655833) (lf 1080959576134516782) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 1044909887320457224) (lf 68725987057755) (lf 68725987057755)) (node (lf 2105567) (lf 8707745999584586399782) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 7084387473004291375120) (lf 1286173) (lf 1286173)) (node (lf 581699) (lf 8265042167208377647162) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 12348489740) (lf 1876069) (lf 1876069)) (node (lf 3424553) (lf 8117477220718175928376) (lf 3424553) (lf 3424553))) (node (node (lf 100617059360903) (lf 900819985864507416) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 113258019848270) (lf 120410416439435) (lf 120410416439435)) (node (lf 15772246187) (lf 801722101559345172) (lf 15772246187) (lf 15772246187)) (node (lf 3490139) (lf 129755526299716) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 8707836089169320017990) (lf 1106053)) (node (lf 10994736881380318601250) (lf 105561438289944) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 131405532717255) (lf 117656066654294) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 7748515297854340235284) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624270987) (lf 864786796906020910) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 1080949679992766492) (lf 33538930286629) (lf 33538930286629)) (node (lf 48934106603593) (lf 8117233999950018412552) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528440295481) (lf 972885277557686308) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 98966516703378) (lf 131954482577520) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064487979) (lf 7600959377255090946100) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155868) (lf 127552476479496) (lf 123160135155868) (lf 123160135155868)) (node (lf 8657838145) (lf 120957688315946) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 8265105194513416765456) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 8043708263219759530048) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 990899676335603724) (lf 7047274567) (lf 7047274567)) (node (lf 3440955) (lf 945863679390810172) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 118761349382226) (lf 2483101701)) (node (lf 11745452199) (lf 1008923970718318616) (lf 11745452199) (lf 11745452199)) (node (lf 133605361377491) (lf 12818284580) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153054011731837160) (lf 8707809040083765051412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 107214464319540) (lf 9731956871) (lf 9731956871)) (node (lf 134152768102578) (lf 8264961095818015064110) (lf 134152768102578) (lf 134152768102578)) (node (lf 53332287234073) (lf 1098953083654012936) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846315739) (lf 990907372917112868) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945346069) (lf 79173158895632) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064504349) (lf 8855401024664405458996) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450662432) (lf 828743699054886924) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326221) (lf 8707746006181656166450) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 85769960259608) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 8855419045659984740416) (lf 57730333745223) (lf 57730333745223)) (node (lf 7584161895) (lf 15838576652) (lf 7584161895) (lf 7584161895)) (node (lf 3162439) (lf 15838576700) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 107215269134371) (lf 9002984000946279481426) (lf 9597689991)) (node (lf 1974465) (lf 7379508363183486566428) (lf 1974465) (lf 1974465)) (node (lf 64327135158293) (lf 13288333382) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 972868784883023908) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715081) (lf 1008911876090257472) (lf 10805715081) (lf 10805715081)) (node (lf 7010591510958326464662) (lf 963865983540953134) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 7305739390291907379208) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792886373586534460) (lf 8560118003799113007142) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959644171) (lf 783705508321542160) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 1080963973643927606) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 129749620129804) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 1098979471933276216) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 864790088797028376) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128106595131529) (lf 8855401035659521736776) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742795) (lf 945837291111481364) (lf 7315742795) (lf 7315742795)) (node (lf 3391829) (lf 8707755023276515573828) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40133852274697) (lf 13087244312) (lf 40133852274697) (lf 40133852274697)) (node (lf 6863008549520194945170) (lf 837755300651417628) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103366625961301253300994070) (lf 74770817318920) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443654372) (lf 12348489764) (lf 16443654372) (lf 16443654372))) (node (node (lf 1220629) (lf 123158389325908) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 819754096281436212) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398294557) (lf 7748515291257270468616) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 118758396592166) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 7379562399781945344016) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630403) (lf 1008908577555513402) (lf 1630403) (lf 1630403)) (node (lf 7047258149) (lf 1044936275599491084) (lf 7047258149) (lf 7047258149)) (node (lf 3309867) (lf 120958627840056) (lf 3309867) (lf 3309867))) (node (node (lf 1035923583015338118) (lf 100063611633688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1053962173196812426) (lf 1080981565829988436) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13429788193594314408036) (lf 8707664924895688933396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440993) (lf 8560235113882099269700) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1597573) (lf 3539315) (lf 118760812511306) (lf 1597573)) (node (lf 11745452171) (lf 1080973869248479256) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770998051014) (lf 1080987064193646688) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 8707745989688981749780) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 909820593553129611) (lf 963877534318641198) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 64325255864341) (lf 8265123215508996046876) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769431) (lf 747672307484622856) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 1098986069003108388) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 810727101253746704) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 8855337974269622157364) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 9002956938666584981512) (lf 778331) (lf 778331)) (node (lf 141303352131776) (lf 828760191998033970) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 86441664369572614215221262) (lf 1008885489422041104) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 127008023060679) (lf 927847084676726848) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040927463) (lf 13288128524) (lf 16040927463) (lf 16040927463)) (node (lf 3350935) (lf 1062957271447273532) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3391869) (lf 120960775323736) (lf 4630618117)) (node (lf 16040452263) (lf 1008926169741606936) (lf 16040452263) (lf 16040452263)) (node (lf 1089988771729391762) (lf 12819152934) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852679219) (lf 8707836061681529323540) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 981891933365026870) (lf 13892706443) (lf 13892706443)) (node (lf 1499191) (lf 864786791604420654) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 7969741112153366380552) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846119099) (lf 1062968266563715108) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846089) (lf 7379400270195359711248) (lf 48932092846089) (lf 48932092846089)) (node (lf 68723839311925) (lf 1008905280631341108) (lf 68723839311925) (lf 68723839311925)) (node (lf 1153045214564942040) (lf 945837291111350284) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3490065) (lf 8117513246216660074546) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 864786790262095896) (lf 6509830173) (lf 6509830173)) (node (lf 48933166948361) (lf 1008911877969543232) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 1044953867785797644) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342663) (lf 990910671452045372) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 981891930814890000) (lf 9003056058540317540434) (lf 11208351879)) (node (lf 1466419) (lf 8043591149838238384156) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 1044946177043005514) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867109) (lf 1098969576328445988) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570224147) (lf 107215269593152) (lf 5570224147) (lf 5570224147)) (node (lf 9076653868811560468630) (lf 95665833803822) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 8560117987306438590472) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1007735) (lf 11140562982) (lf 1007735) (lf 1007735))) (node (node (lf 12550643867) (lf 7379508356586416799760) (lf 12550643867) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 100063880609846) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 11140382732) (lf 1892547) (lf 1892547)) (node (lf 3178789) (lf 7748515317645549535288) (lf 3178789) (lf 3178789))) (node (node (lf 417827) (lf 963869282075574296) (lf 417827) (lf 417827)) (node (lf 1044945627757707400) (lf 8855446071655795523656) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7181262891) (lf 1098959680723779604) (lf 7181262891) (lf 7181262891)) (node (lf 3424599) (lf 7969903274725300846660) (lf 3424599) (lf 3424599)))) (node (node (node (lf 110510650499207) (lf 864776894858919964) (lf 110510650499207) (lf 110510650499207)) (node (lf 8929061901273685835922) (lf 864776895999770652) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415315) (lf 9126903816) (lf 135804250415315) (lf 135804250415315)) (node (lf 134706416615604) (lf 1062950674377408548) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 46732801155093) (lf 13087211604) (lf 46732801155093) (lf 46732801155093)) (node (lf 66524279119897) (lf 8264979113515059462196) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321749) (lf 8707745983091911983112) (lf 6510321749) (lf 6510321749)) (node (lf 1958079) (lf 9002956955159259398182) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 8265006115321614434320) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 5704851525) (lf 963872583160873018) (lf 5704851525) (lf 5704851525)) (node (lf 7852564549) (lf 111055640952844) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 8117513249515194957880) (lf 3227955) (lf 3227955))) (node (node (lf 2617548809) (lf 102260219002904) (lf 2617548809) (lf 2617548809)) (node (lf 5033730061) (lf 1080983764853276756) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 101165002326036) (lf 1957999) (lf 1957999)) (node (lf 3539297) (lf 8560262135479863541828) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1597575) (lf 3342709) (lf 134153975529546) (lf 1597575)) (node (lf 8633913991695749628042) (lf 963883575726948376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 860288693024784392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 118757188632596) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1946296333) (lf 1080959579020197934) (lf 1946296333) (lf 1946296333)) (node (lf 64324987297813) (lf 1080949680529866780) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882073) (lf 74770817515528) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 972888576092618788) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5838675991) (lf 900799095143333904) (lf 5838675991) (lf 5838675991)) (node (lf 855786745484361882) (lf 927840487338524724) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1827035) (lf 8560280116893024223240) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 11945869362) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 783712100156669976) (lf 1564833) (lf 1564833)) (node (lf 7896134315035445444742) (lf 1080969471202066496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 972888576092618764) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 13556596796) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 127558113624156) (lf 10000343173)) (node (lf 131403384938639) (lf 123153624596504) (lf 131403384938639) (lf 131403384938639)) (node (lf 48933972369477) (lf 1044940128856637490) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 8707908119275567382548) (lf 16577896691) (lf 16577896691))) (node (node (lf 7600842263877932630150) (lf 107214866645050) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101717107957927) (lf 8265042160611307880494) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 9002758780282980319240) (lf 1794139) (lf 1794139)) (node (lf 68727329366109) (lf 1062977062656868388) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252196339615170568) (lf 6715398548333900709904) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11658900736126696767540) (lf 98964368982068) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1153045214564909216) (lf 93461307228172) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3277077) (lf 9003056040948131495986) (lf 3277077) (lf 3277077))) (node (node (lf 4362346513) (lf 963865983540641816) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125765) (lf 927851480038883400) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 1062970465587003404) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359055) (lf 1062970465587003452) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 95668450738200) (lf 9003002018643323879512) (lf 13356032135)) (node (lf 92487031319405306755432466) (lf 810733703155580956) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51132995510293) (lf 14764728412) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528305913909) (lf 97860561813540) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10403094675) (lf 109964250021960) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136309) (lf 963865986091106350) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 891787497708158984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457138689183988937637950) (lf 107763280150566) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 8855247882485865283600) (lf 12550627467) (lf 12550627467)) (node (lf 17248559289) (lf 8855301948771138011194) (lf 17248559289) (lf 17248559289)) (node (lf 1925283) (lf 11408850956) (lf 1925283) (lf 1925283)) (node (lf 3309861) (lf 9002893914660080746552) (lf 3309861) (lf 3309861))) (node (node (lf 10773348927598900822020) (lf 98964099989528) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1080973870054113352) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 7748380189865518874644) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 115461874925636) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 963877533110681628) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638579221) (lf 864776898415689756) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1062924286097981448) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 118753161871396) (lf 8121147447) (lf 8121147447))) (node (node (lf 83418980840616371656237074) (lf 117660831383638) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639513) (lf 7379562419573154644020) (lf 8120639513) (lf 8120639513)) (node (lf 6510321693) (lf 8560181037701221892104) (lf 6510321693) (lf 6510321693)) (node (lf 8658067569) (lf 8560280133385698639910) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084564) (lf 900799095949033488) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 109964384813188) (lf 102262903865402) (lf 109964384813188) (lf 109964384813188)) (node (lf 16443580645) (lf 120952453562380) (lf 16443580645) (lf 16443580645)) (node (lf 3359031) (lf 8560280143281303289912) (lf 3359031) (lf 3359031))) (node (node (lf 7046750217) (lf 900825483422728216) (lf 7046750217) (lf 7046750217)) (node (lf 7315628101) (lf 123153624596564) (lf 7315628101) (lf 7315628101)) (node (lf 7584210991) (lf 9002839851673342902292) (lf 7584210991) (lf 7584210991)) (node (lf 3309923) (lf 8707854102468317904964) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155655) (lf 3375473) (lf 118760544075846) (lf 155655)) (node (lf 1333122668064718856) (lf 1008911876090232856) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 1695823) (lf 1008923972329013334) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1044916484390223892) (lf 16040943823) (lf 16040943823))) (node (node (lf 2885787659) (lf 810743601377476654) (lf 2885787659) (lf 2885787659)) (node (lf 29140480991253) (lf 963856087936303132) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 81372987424776) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 909834881834975268) (lf 16577781943) (lf 16577781943))) (node (node (lf 99516339626117) (lf 123158389522528) (lf 99516339626117) (lf 99516339626117)) (node (lf 12886417590) (lf 8855301945472603127860) (lf 12886417590) (lf 12886417590)) (node (lf 8389369885) (lf 115457848393736) (lf 8389369885) (lf 8389369885)) (node (lf 8658034753) (lf 107763548586026) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 1080943082922999824) (lf 270359) (lf 270359)) (node (lf 98531217821735768226848834) (lf 900825486644019264) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008067021611204) (lf 13153894412) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522871) (lf 891820483057057852) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1089541) (lf 3449251) (lf 9003002010946742485066) (lf 1089541)) (node (lf 11142328850567594852390) (lf 131948912214040) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438002440724053245970) (lf 9932890132) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175177961) (lf 7969939277134040809492) (lf 16175177961) (lf 16175177961))) (node (node (lf 5301739535) (lf 95668451377198) (lf 5301739535) (lf 5301739535)) (node (lf 134702322573461) (lf 8264952088618760306734) (lf 134702322573461) (lf 134702322573461)) (node (lf 48933972287513) (lf 990866690986508296) (lf 48933972287513) (lf 48933972287513)) (node (lf 8389615707) (lf 15570108452) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 1008885487810838544) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 98964100251700) (lf 35738222026805) (lf 35738222026805)) (node (lf 12986944728738600517664) (lf 81366276538380) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211529) (lf 107764085456946) (lf 3211529) (lf 3211529))) (node (node (lf 1237135) (lf 85767544340504) (lf 1237135) (lf 1237135)) (node (lf 48933166964805) (lf 8855401031261475225664) (lf 48933166964805) (lf 48933166964805)) (node (lf 9076870068535266164902) (lf 14496235532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260741) (lf 14496235580) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 3441023) (lf 134156257230956) (lf 4764803079)) (node (lf 12953444497) (lf 783712102706954268) (lf 12953444497) (lf 12953444497)) (node (lf 51132995624981) (lf 127556167467068) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 882796790993436708) (lf 16577880243) (lf 16577880243))) (node (node (lf 1224996691971784712) (lf 107215269298240) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135802102669463) (lf 8265069182209072152622) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139091) (lf 9002812823478508863496) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419772) (lf 828753594928267302) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3959660571) (lf 8264925050528321617936) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 8855337975369133785142) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 111055640756236) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 990893079265771576) (lf 3490073) (lf 3490073))) (node (node (lf 15100813469) (lf 95665833492504) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147913) (lf 109959216529480) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541542600) (lf 747678904554389524) (lf 128108541542600) (lf 128108541542600)) (node (lf 3277139) (lf 7969885260326791331908) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1677795335) (lf 117660831105048) (lf 9003056064037875679324) (lf 1677795335)) (node (lf 133603213615283) (lf 7896044218846057807900) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106587207) (lf 74769206706184) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 1098976173398310948) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013756563) (lf 113262784905294) (lf 12013756563) (lf 12013756563)) (node (lf 8120639543) (lf 1080959576402952238) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 1098953083654209544) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 9002893904764476096550) (lf 2105535) (lf 2105535))) (node (node (lf 33537050976269) (lf 7379535378184181071888) (lf 33537050976269) (lf 33537050976269)) (node (lf 614467) (lf 8855337977568157040698) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 945857082320945164) (lf 7315726437) (lf 7315726437)) (node (lf 3522857) (lf 8707773031077955321912) (lf 3522857) (lf 3522857))) (node (node (lf 127005875364007) (lf 100061195714584) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 963883578008715342) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1941613) (lf 97866467393556) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 134153572876356) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 8707908146763358076998) (lf 1138821)) (node (lf 10994736874783047434250) (lf 109956800512024) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 113813078204559) (lf 1008926171620704346) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 7969876226739257507860) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 878307492130979886) (lf 11476885643) (lf 11476885643)) (node (lf 64325524332597) (lf 85769960718364) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882133) (lf 8559955857719852957704) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528306077785) (lf 990899676335603748) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 98966046916740) (lf 13087244408) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665770) (lf 900818887158333492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832844956) (lf 129751499767816) (lf 14832844956) (lf 14832844956)) (node (lf 17248952545) (lf 127554758180906) (lf 17248952545) (lf 17248952545))) (node (node (lf 778267) (lf 8855401004873196158992) (lf 778267) (lf 778267)) (node (lf 118211393167559) (lf 8265069192104676802624) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927719) (lf 1044942872669356044) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 972885277557686332) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630585349) (lf 3187075) (lf 120960372670546) (lf 4630585349)) (node (lf 11745452175) (lf 1080981565829988376) (lf 11745452175) (lf 11745452175)) (node (lf 120410953375891) (lf 107764957872164) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986913395) (lf 9002956945263654748180) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745239183) (lf 878307492667850806) (lf 11745239183) (lf 11745239183)) (node (lf 1098979476296319124) (lf 8855256906177794457646) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769369) (lf 6789149491433807593480) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846315707) (lf 1098993765584617508) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 6641530507245635469328) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 963869284625989684) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474265) (lf 81367887151116) (lf 141302345474265) (lf 141302345474265)) (node (lf 3375377) (lf 111062620389426) (lf 3375377) (lf 3375377))) (node (node (lf 2214830105) (lf 85770228695064) (lf 2214830105) (lf 2214830105)) (node (lf 48933166964745) (lf 981890279936835648) (lf 48933166964745) (lf 48933166964745)) (node (lf 8121032807) (lf 16375513100) (lf 8121032807) (lf 8121032807)) (node (lf 3211591) (lf 16375513148) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 783715955024183312) (lf 8560280157574954451026) (lf 10134560903)) (node (lf 1974417) (lf 7600869292068403839004) (lf 1974417) (lf 1974417)) (node (lf 51133264076869) (lf 1044943978019749958) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007157) (lf 990883183660941348) (lf 2007157) (lf 2007157))) (node (node (lf 87970662170760) (lf 1008913531800387648) (lf 87970662170760) (lf 87970662170760)) (node (lf 9076653869361651925158) (lf 1008901980485746734) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 101164197019656) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056891) (lf 8707691956389057855526) (lf 1056891) (lf 1056891))) (node (node (lf 6107389979) (lf 6715425569931664982032) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 1008906380142968886) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 134148203511820) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 7305793459875714990136) (lf 3522845) (lf 3522845))) (node (node (lf 303139) (lf 900818886352863256) (lf 303139) (lf 303139)) (node (lf 128107668906121) (lf 963880279473832008) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742763) (lf 972858889278357524) (lf 7315742763) (lf 7315742763)) (node (lf 3424597) (lf 9002902928456405270596) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4899086345) (lf 783715955829489692) (lf 4899086345) (lf 4899086345)) (node (lf 8929061901273753084066) (lf 837755300919853084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103367511432038939215151126) (lf 882780298318807048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 134706416615604) (lf 972878680487821348) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 15944596496389) (lf 131948912214051) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524816023605) (lf 7084387492795500675124) (lf 66524816023605) (lf 66524816023605)) (node (lf 8389369947) (lf 7969876220142187741192) (lf 8389369947) (lf 8389369947)) (node (lf 2023663) (lf 127554489745446) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 7600923328666862616592) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1663171) (lf 1080966172667183162) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1062950674377408524) (lf 7852630117) (lf 7852630117)) (node (lf 3326251) (lf 127555697705016) (lf 3326251) (lf 3326251))) (node (node (lf 1035927981061849222) (lf 100063880069144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8634058124478159274122) (lf 117655797940308) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177963) (lf 9002812830075578630164) (lf 16175177963) (lf 16175177963)) (node (lf 3473761) (lf 8707809066472044118084) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1138823) (lf 3178869) (lf 120959835799626) (lf 1138823)) (node (lf 15772016811) (lf 109959216431128) (lf 15772016811) (lf 15772016811)) (node (lf 999912930287337614) (lf 123153624793184) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 9002893894868871446548) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140957195) (lf 981880387217866798) (lf 1140957195) (lf 1140957195)) (node (lf 33538661720085) (lf 981870488995971100) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348761) (lf 765686706262540296) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 13288128548) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1677910035) (lf 819734300642705424) (lf 1677910035) (lf 1677910035)) (node (lf 138001260109995) (lf 900818889842688052) (lf 138001260109995) (lf 138001260109995)) (node (lf 778327) (lf 8117540244724680163336) (lf 778327) (lf 778327)) (node (lf 3162371) (lf 101167015591986) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 1008885489690476560) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 963875879145603136) (lf 118210990497927) (lf 118210990497927)) (node (lf 16577798375) (lf 1044943972181000204) (lf 16577798375) (lf 16577798375)) (node (lf 3375425) (lf 1098986069003108412) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483200005) (lf 3416479) (lf 127557845188696) (lf 2483200005)) (node (lf 16040452239) (lf 119855089664024) (lf 16040452239) (lf 16040452239)) (node (lf 1089990970752647314) (lf 11409285162) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986896947) (lf 9002983966861419020308) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222791) (lf 1008913531129298998) (lf 11745222791) (lf 11745222791)) (node (lf 93696104730989123407855654) (lf 8855301942174068244526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15034163414) (lf 8117315064743311228936) (lf 15034163414) (lf 15034163414)) (node (lf 1130536563082215610) (lf 1098997064119549988) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 84626873552489231146975240) (lf 702640712344371216) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311901) (lf 1008905280899776564) (lf 68723839311901) (lf 68723839311901)) (node (lf 1013431976714764448) (lf 1044916484389896204) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522833) (lf 8117540267814424346674) (lf 3522833) (lf 3522833))) (node (node (lf 2214797329) (lf 900815587817930776) (lf 2214797329) (lf 2214797329)) (node (lf 57729259970569) (lf 1080969471739166784) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121098345) (lf 1062968266563715084) (lf 8121098345) (lf 8121098345)) (node (lf 3424585) (lf 1044953867785797692) (lf 3424585) (lf 3424585)))) (node (node (node (lf 13355835527) (lf 107212048367632) (lf 9003074072938827055186) (lf 13355835527)) (node (lf 32439284441139) (lf 8264952078723155656732) (lf 32439284441139) (lf 32439284441139)) (node (lf 48933972254741) (lf 14093639762) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867093) (lf 882798990016725028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5570256915) (lf 107215269625920) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 8265105211006091182126) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 8707691939896383438856) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007727) (lf 972868784883204134) (lf 1007727) (lf 1007727))) (node (node (lf 14698127515) (lf 810727103401459728) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 7379562422871689527354) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 972868784883023884) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 8117450199120411656248) (lf 3195173) (lf 3195173))) (node (node (lf 1368227) (lf 981883680853491736) (lf 1368227) (lf 1368227)) (node (lf 8560262138234951729288) (lf 1008916275747618888) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 6567788569145960087572) (lf 16040960235) (lf 16040960235)) (node (lf 3490135) (lf 8117477227315245695044) (lf 3490135) (lf 3490135)))) (node (node (node (lf 110510650499205) (lf 878307490923020316) (lf 110510650499205) (lf 110510650499205)) (node (lf 1482805) (lf 7896071240443822080028) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 972852292208394248) (lf 119311441748119) (lf 119311441748119)) (node (lf 16443539636) (lf 1098979471933243428) (lf 16443539636) (lf 16443539636))) (node (node (lf 46732801187861) (lf 13087244372) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543129) (lf 8855274923874838855732) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 9002893888271801679880) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445859000902036996286) (lf 8117540261217354580006) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506572230805) (lf 8855301925681393827856) (lf 121506572230805) (lf 121506572230805)) (node (lf 97926681115941660810297348) (lf 1008908579434659898) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852564517) (lf 491532) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 9002956965054864048184) (lf 3277107) (lf 3277107))) (node (node (lf 7046750245) (lf 1008908577555300376) (lf 7046750245) (lf 7046750245)) (node (lf 7315628107) (lf 119855089664084) (lf 7315628107) (lf 7315628107)) (node (lf 7584211051) (lf 7748461254658811691028) (lf 7584211051) (lf 7584211051)) (node (lf 3162467) (lf 8707836088069808390212) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 9002956974950468698186) (lf 1204363)) (node (lf 1941675) (lf 113257751363608) (lf 1941675) (lf 1941675)) (node (lf 1728595) (lf 9127583752) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 120956211920916) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 95665565057059) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 93091568025198314593337380) (lf 1080949680798302236) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287332425) (lf 882780298319003656) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445145505848) (lf 1062960569982205988) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838921751) (lf 927820693310210064) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078634) (lf 927840487606960180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827031) (lf 8707854069482969071624) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 972875381952970802) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 810733698323546136) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 105561170018368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 990902974870536204) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 972888576092618812) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 129757136912476) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 131949449314328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610195) (lf 105015708975160) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 9003056024455457079316) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187857) (lf 107214866939962) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 8855337970971087274030) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 93467615510536) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366077) (lf 1099005860212703268) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210760) (lf 7379481334988652527632) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11658900736126696718364) (lf 7084387493895012302902) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 942181) (lf 97859890610188) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 882806686598266936) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 981880382318559256) (lf 6509830161) (lf 6509830161)) (node (lf 128106595147973) (lf 963880277192114248) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 1098999263142838284) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408207) (lf 1098999263142838332) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 107214597963800) (lf 8707908156658962727000) (lf 7305658333200028598407)) (node (lf 102816619602099) (lf 819740899725983772) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672045589) (lf 15570108511) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329300565) (lf 882803388063301668) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12013707411) (lf 113262784577614) (lf 12013707411) (lf 12013707411)) (node (lf 4362543159) (lf 8855446057362144362542) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 9127297032) (lf 1810525) (lf 1810525)) (node (lf 2105595) (lf 7748515307749944885286) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 810727105817378832) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231119008) (lf 864793391090106426) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 11945787404) (lf 1990851) (lf 1990851)) (node (lf 3326245) (lf 108863999754296) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 98964368424984) (lf 1368103) (lf 1368103)) (node (lf 6107553867) (lf 109959485259848) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 8560036929110215540756) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 118760409858116) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960357789828) (lf 1008892084880957468) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864371) (lf 864776898684125212) (lf 64325255864371) (lf 64325255864371)) (node (lf 9076798002144061571270) (lf 666607514057605128) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986667575) (lf 120952453562404) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840614172431630340) (lf 117660831416406) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115288719541) (lf 7600923348458071916596) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725987057693) (lf 8707754990291166740488) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067553) (lf 8707908129171172032550) (lf 8658067553) (lf 8658067553))) (node (node (lf 120957017759898) (lf 8855337954478412857360) (lf 120957017759898) (lf 120957017759898)) (node (lf 1026930679425286276) (lf 900825484228100160) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 127550328635404) (lf 15638241477) (lf 15638241477)) (node (lf 3408183) (lf 8707854095871248138296) (lf 3408183) (lf 3408183))) (node (node (lf 3825508361) (lf 927847081589604376) (lf 3825508361) (lf 3825508361)) (node (lf 6241689613) (lf 131949449314388) (lf 6241689613) (lf 6241689613)) (node (lf 7449731119) (lf 882786895388966932) (lf 7449731119) (lf 7449731119)) (node (lf 3342691) (lf 9003002007648207601732) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p28382 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11246ec515983660ca48abc14702dd45562268feaa2a711842268feca2a3057c05581aaa29f15ec2e3474f8f461d3a89dc1c1227545360a786ab084213026e8cdd11d1637242238e8e8a5b144c2964381807e0e028a5c59b0b8d180e25484a1091e28b2300c6030c02158a646c7ed104b209c4124c6d85fa0b9c17c89e282d731b4646816b02da3192646cc8d02ce31e28a4c59b0b8531b66418c6d02d2338a8a3c051228b00f403c514387e610046d151419c2e3fe42208ff09a4338ec7ff844b20a52d0e1b1803901fe34841bb44358c9a10d24f6cb4313d944fe0a9817aa27b147c342839509093bd66f18ef508963b9a21ac0eb086935e6435806b10ad260650b806b130134be6bc8d2f089635ca89dc5130e1a14a48638356a2730dbc2f2856286430d2c190476f8f2a1dba5a1c2f705ca2d0a4f6c9ed05be282a89bc0e1086d007600a801d00f144d601e810b2267006403c51318a3e146c25b512f8b46167c37b425b83aa096a896ca8f16e20ca45cf512b86e2038421a4dd1a25637342218dd0a25711742258eaca2530dc421a5127807a01fa3e3c1d70b3607aa3b8c7c70ee14496052822a86470d2c191500b82aa05fa7e3c6fb0cb21b226dec60d0c12158a6d0c1d3010e084229ec70f0a7936466c88ff507623f1a6c8c3b70756402a5e5c4b11795363624e849709362f5a576cb391662443c59e4aeb95d62bb46c683f31b792bb65758aed07e236426c2c3b70ad60dda576c3f715d736846cf83fd1b090b6616c9125224e2bac17d8aeca24f0b841748b08a24b0b644ee89c905c62732891c6fd0d913ff61fc83f51ff944860e9808904211ea63f387a8a23f034c01b829d089a429c850d0a101fd1cfe3f3873ea23b18ac31286f69a431eac3a0c7950e81344e6898d21089233c288dc3fd07fe31f288cc5510aa61ada88bc5490a961ada83cc5a520f11bb637686eb0dd2079c16a81a7047d445625085288833146c058841886bf0d2438981cb06bd444e389853aa22317f41a380a50451443e37e86a70bd613bc365861d106a20dc404510d8e020d52885c5130e1214aa884c56f005a42d2883c5730b9e074c04381dd041e44163b48754a20718d422c80d101fe096c880c7730e7143ee38990faa1ff08fc04680bb07d543f6044820e8ee720bc3b950fb8a36072c29e50f98162033a87bd0f70aee15cc80250f79d2615bc74a50f5a1ea3f942ba9046a1eb15bc2b88fe6a1e703ac21c42b9868a0ae2862c341218943c61b6805701760e8a0f6c1d700ba08d40f650ef857a41e2245c48b092e28aa876cfdf0802369a875c51f20fe00940a881aaa1d3210c3b841a9833a06a406750e7906e1d2a861c67d218543963e387bca1c7075c0f6507983ae41e286ad01b1fca43547e8501ba0360fd41f98daca037406c2008d98a1c307d475450df99d6343c1f98d02a1bb0d241af50db8afa170a86cc18d0189435e0a484c2a1ab0fec1f98d86a1a717f430f50d18bfa0784115508b8a4202ec84550cf99d64336687840118e9432e8658fe507fe36b2865c3fd0806361a81fcda9207e10047f050c98a260704862852b218f1e7c3f8c7f30fe143160e08358a1870d140f085fd0456064415d50c18d56053c18850bf8a3a0d2c35a86f686ff01041bf50bd8c9a03ac13841838c7a19ca0c0c181032e060a1c6c59300920e3285dc08f0aae15542a8821d02b20092393c75710621c9a85cc7d310861d0a85bc6bd08be19a20eec1cf0066077285ac1cf21670a640ee4803903e200a858c299215f1afc33450ad8d1204a416850ab839e077203ec017001e01f2854c44d01a60402853c577053a0772852c6890252120a851c10121431d6c39ec8050e79427e08e867b213b04fc84dc69f21331d1c3f9882a82270f3c040410d868a046c33e82bb0d3e1df442188208107044c008810c8103020c0068080a12f146c29e509186de424284ac59b058601640f7509381b60422848c5e501260faa847c36b07920e02846c6b3063d036e06e80db0355422e3078418a1131484307841c86fb0dac1be50878a4210623d9c7e70f651f1e42188068f7320bc3dc47ad86d60e0a38cc7190f591dd61b587748ed320bc3b4471f8e3e1f1a3d7c58d07151dde38f87768e371c6c3d7508586d60e023b0c8310ec11dd62c283828ed71dd440f876aa1070324840c7ef0e67203c399507f8246049c012507d824a0484012507b814a031a83cc05d03dd0d5e1a08356a0ef022c117821c8cef0a8c06f82708ce319dc2a5867085b30b6483b82f505ba278a83bc2d916860b6c50542d985de0b6417689eca0eb128c250848b14613d960cc819f02fd3d467a88f5707ea3d927a8c3f907fe3d427b3c15302ae0fb27adcf5b1ece10047a84f5b87f60fd47ad4fbd86de0dac7de8fa320e310047c44fbd87f60fd47ca46e58dce1b940bb817903553c660cd81a102fd397672e8d8107fe3ef272ec40107fa35f267dc3a9076e0ecc67d4e5b9cb6397478c4e67a0e2399c13c828d1cc1399e78e827b1cf5397672e8e8304f63c8a72dce5b051e09e41468e66a0e71b9c36f81550641397613f82931cb93c668398e5b9e320a1414c8e5a9e3339dc1408f18a0e739a478a82891e9941c678b8e6d05023d0a837d06f20e200a40168d26a0e341bc63f803318c941be0158031006e319a836c1c106a9) (ReplayFast.packedGroup 6 0x474e296916b027d46f60c691bca3a3095418851cf8ebe1eaa8e6c6ab07be130a8e5c355230e04fa8e4d07d05a5471e86b80c4a38b1ad426e51c38be2158a26dc51109b5470608f8470a37f051c27f81b50fd6439c04e8170a32717ec8c951bd86ae4664062519f8bfa467a8a6d19f0f321b5c8a6519fa33e46ee8c6861c8e9f1b2c3a7883ea373053c26151b78b3646d602890e2a1b343640b851b38b36438a8d8c58306f546be08e813ea35b1c041ab51ab889a3f728d4c5a50741469e0d080cea34b052427991a38d4e130a8d0c2031a1d430e86191968da7064409b46218dde121230dc6210da6186a8cfc1b30e160d5a8cec06b13b9466e284853aa3331cd43cf51978e1a0d5c8cad0c7070d464e0538408a3231ccc063518f901a187a8c6c7a11025462e0e4853aa313460429651878e8e1e7a8c2c5fb0c3d460e1c391818fe220428bfc7bd0e5d45f61258080845717fc115517b818e435c30f44c18d4e13028bcc3f51d1145de40a87eaa2cb45cc8a8d081018d453640a86caa283071c84b512582ae2cc288fc7230fd14456026804f0355444e26f853aa21b1c8439251038b3243fe2bd85c2a107420c8b950fd818a187486bc7371025432e302841a9deb15d477a50c98af64522861c4f7164d42de302862ca16b0e3c24247f38d4e1fca858c0a7018d429e37f909f89fe14a283dc0eb0c9a09ca088c00d0032044211ec34f047941b60ea9102a07f0dbc87f4ffd85ce430a6c2c49d213d31b6713914093db1c1488a410d85d20432425c56f216d21262bb90b0908f0d048644845a19640fa421c34b22c9147628e9150908314548a6483787f63ff241ac02f1b0920c61a39124905f31b44f648278a36444a40fc341221920660e7911e901f175487e47f38a2a435a3d7c3650f5d1f9e01b90a68fcb15dc85a435986820d62114c347045108360e9820c8423074c108420f83a6083a1f1c36707c514ae0de907a870f144c29542bb86ca0e1a0f1c345057507460e881e284570d1c1154225868e089215bc345056d0c3e1a1830e844f0d1c113425d83aa097212cc1d504b11e8e1a0906c86ab0d041aa435386820d4a213c369084d0e261b2838887170d941c5442386d2108a215c369085510961b484248987145426144098a3210223d0c7a30f411e463d187908f0f1e8c3c347678f461d9a3a4c7a30e911cde3d18736832b1fcc0ca474d8fe61d323e1c7f30f851e563f987e48e6b1fcc39a47478fe61d1a005c79500151d7e3ca875e8e5b1e5439647798f2a1de2390c7e70e411cae3f3872a8f931f9c3e4404b901e012a406c80f10191f0640787c08f9f209c3e747d5904e1f523dbc8270f6d205641b88348fbf20dc3ef47cd906e1f323ddc8370f751e2e41b878a8ff3210c3fc472390861c8a3eec8430fb91f4e42187d28f7b210c3de478990861e223bec8430ef9201640288188f2720143c94729903e1ca23edc8310fb51d4e41787528e2f20bc38b47c5905e1f1236ec84b0db91ffe42286dc8ffb212436e47fb908e1b723fcc8410db918ee40a863a8a8b1fec2a247f78ff215123a9c7f70a891d463ff85448e4b1ff42a241958ea60652391c7510329012e392804a80171c8c00547218e42002a38ec71d00151c5e38b800a8e9706d4289852b0fd620dc3a5814702de20d435486c90fd2210c3c4828b062142ce0e7856f216545d602087ac86230d0c188431386860c4a260c515098111ae28b846a88df145c237446d8a2e11b2238c51708e1102e28c840a88530da421445298a2614a2292c5130a49149e289852687070dac1c1515b8382456a1c0c36b070114f628d853ca273076489c513786e244da877c5a521dd45ce0df910aa18b1c3486251218baa4482879c64d21e543062b981dca11f0d0c860438d86ca0e321bfc36b06fd42362bf908e8a430d2c846423f869e08fa20ec5210839135628e84d486f70dac1bd43ef86de0fba1f4c36f07d10f9e1b783e68cef076c33b44178a42105a20ac5210829106e290841a859f0d3416742d3869a0b4a16ac34d05a910c61b88430864b0d2c192431f86960c7a18ec34b063907be0eb81ee83d7075c0f541f183ae07c283bc1d920ed09b60ed826c84e3076c138443986e210e2219c371086507a60eb81e887430db41d044878a3e121a242c51f0909120e28f8482859b0d3416642d1869a0b4213ac1db04e909be0ed826e84e7076c139421d83b208721d1c36d07450e7e1b6839e87370db41cd439d86da0e721f5c36f07d50fb61b783ec886f0dc421b447f8a3e11fa240c51f090114e628d853889bb147426e44d98a3a136226bc51d09ad136e28e84da9ecf0dbc7b345378a3614da29ac51b0a6914ee28d853aa2bb0db48ae50a58a3e429285ec1db217942b61a690aca12b075c84a517180821dd2084c03d226604228b7c57d0cdd45b609d916b8fda1d16413874483db16940f6516980720dda8b3c5530cdd1d9641387648faf1fcc3eb4781904e1e028b2c2130639458e0aa817a9deb199c1bb87a910353b7e76f8ef48ec743a43b1516182f6055c285515f8e7e206a1c1c583070508f637b823d0355457602e85a5074502de05b80b300490dde1b18376a2b7144c38685289c4f389c21f845908aa3832713ce27089a11247074e279c4e11847f4443586e210d276fd15b1bba118476f515b889a)) (q (ReplayFast.packedGroup 6 0x4afe3e4875ca57b0d341a787ad001a07a295dc34d069e4ae62d2805d03e14ade1a6834f0f8d4ad62bf9174a56715b401d843d07664ac68e790aaa55f014c1d04b7386520cdc5b952ad87921722955c03f0f594aa634784590ccd4a9e3ad88050cc54a96320866ca5470f242bf837aa5430d341a48306a53f03ac3268274a11b176c2f94803808242323b5c8030bd9000e001800504221dac12e4afb86522bea6d0c30d0b9e3682394c7290eb129265258a490656297294ec68f015d4a6e2c28380a53311cc89552978c7203642135295900a1d6a948c3cd25214a4e333881d0ebe42aa948c57f07014a3e3209136a51b0d341a48300a5170d341a7928980a207a2943c5fd0c39499624e9264a50b0d0c35487f895e34a1457e832b15e14a16197833516ad4a0e5268b1706622bc2323c64b0c8d4a0635486caa4ff37d47b9829d1cd949f6387918aa4f7072429e520181524802261c18d098549e62d483d4a3ff1bfc8ff5277837601b49055275815602b40124171a3320d620a2c099028a05c2939c14724e31aa418848278396209a937c68705a949b627183df202d49ae0e38538a4d3072484b5267837e14b2932c11d0cf611ba3a7c5070e9d498e3af8750a4c3095432782b0a4bf15e41bb474f86621d3a92ec7ed0fde2094406869f0db2185a92ac7870fe9303625784971819493e83e802504c20b426c6c26506412fae174811b0cfa078a5e5c49d09522faa516cbcb1476284c24c8a2c979736345e58c06893f493c514849f142d124e2499254a30b16dc8c24493895a124a92dc129090d474e0dd91d2a4b313944d75257837604fa92ad255179e12bc5085255892a125c50b44938956124c51850258cf61a6a810c15102f53f5e57588371fae100481240e581d203940d54db7a04236dc1fa8ff6a4a713ec27e89aea4a312b42518bc6a49f12ac2508a0ea49b00f4085524b89f613f427a8a90a4931c140dd84af23a5491e0dc83350e020bb41aa52458e021a9c27791dea4870d2c0aa81aaa40f02e43029206a4830554191521980da486291fc4f7094644ea91ec60f0176106a8f2c11f23c948ee020810ea4731e2c3cc520f8c8619ca3bbc1b10dfa02743bb45cb8ff2483a2e4c5c90a8e172a86cc1b10e6a1d3486c5081a102031291bc213064548d60df8513018e1cbc39987230fde04b4296466f8b0219ba919c1a705a948c6036813ea45f03c40d7816ea3d306d48f4522d8d4e1b2a54cc4fb0a0e2a6226cc6e90d061a2489584d8a45700f403d47c18f821fba913c129090947fe29491f1a2ee1b2226bc37106de135a8f2c67f05711d3e0a386a90e9e05c23a5c4ff0e95430e0ef8206967b060478c817f167a033a701c1c723c92cf601e807524392ce601e810e8d671acc10d8322966b0d2c8ff4b09807a44540124af99f72380c2308f8e95db00f4554d11500f127768bb852892bf00fc1be471d8e8a1e6c1ac40af8e3a02bc065824f1672090c55485fd04962c244ee81c3167a257c59a851b14b62bb41958af9069605540bd8b27807a2c7606d810e94b7055c284817e92bf1c741258b0913ba070c8f8895e815f1c741258b0913ba070c0678f1909be430c38e89dd038643e458e80cf0142092c584824f16721c2c05749dd8e3a092c5938b0914b62774184808305ee03cc6fa521b8a92156433952138faa1fb2903c393083546761058322a29b343465181f71965449625a8430a227203430d50c3966a257e386914c8e3b257c9138b09037a2cf4380871d16720914554919d0a561ccc3ce921b06b12cc63ca84c28e3b489c584870112be06f438e861321862cd428d81c7224a17ac57c834b02aa402c0bd85091662444c10988430646037c37586af04e2485405080bb24262c72861d22716121c044af81bd0e3a481c861832b15f2055410983230d6a2cc4272914ca45308cc1695227967a093459c8241155217f44af80a50dfa17ac30e88110e6a2774912c1b700d6031a911c35702e248863a6879ea423029c062471d8e3a2cf28a6d21b108d444e30982528e3b444c5848a5b12be0cdc38e5113967a257c1208aa9049a2ce452d81b10dfa479c8f48b350e26072c889914ca39f473c1bb47778bd643f238ec09d1aed04660f28269004902be78c80af24222aa208bc119022e096c3bb871c8627051c189521f8bfa43443b8861ca43b05440a9802486270cc4189521b85ee277290cc11b027d485e0ab817ea42b06ac164823ea42717ec1ef861d21ca10223dfc7df0f7d48462fe850916622cf490185eb0f7a483e403861ca41b16e4037917aa41714b48b58140a413087411052079672257c55482530e1206fc0e291f123ce45ca892c70b0bd61aa419591df09be13bc89252058d021bda901c3df240317fc20451ff8d5e0c84323c6470ded47f62ff8228a3f7071480551f98f3e47de3f8852ca3eb178c10e51f38d660c8a8f8c4df09ca4496892817ea3df1d54855514d9672257c52d809d03621bf42f590fd155209045848337229a46b287ec0a50bfa43f28d6c337235946fe19891bea3db079416991eb8dde08fa8f4c4ff0dfe0e1a8f3c7ef101a1ccc3f490e9014a17f4869883103fa031a189c6a906254796387853aa3c70dd47e851e18e02477e1ab91dd8d96476e40a8798a3b301b406351978382465a8ebd1890c3947560df806d095a) (ReplayFast.packedGroup 6 0x41d42488c068543095c15046078c0e158a840c0a5210245ca423c70d108d4c1605385fb0815072e0e587130a714c0e321866ca603024426683eca5ff138c8b94b3189de1a9c9169245107a061459852fd838a4372170c2e305c228ea8b4c3a922d14bee1528270968703441438b42a20b1f4c41047e7839e1f9c882880e9843034c2208c2096574bec59589d8a5f7125425789d4a5f3451c1ea52f78d1e119c21f8beea10706fc84152f58276461c1aa4c1189c63042950c0d90c724a82979c65d18014bc615e81e8a5df09dc04152ed807a44cc087466f8c860a9c33752e983821c341ac90c722b54b9e3a1813ea58700f4954c05100fd496606f8272a447460430e41dd8ada07723fdc697104a1fea8fec0490b260e2a5f3c4af17cd2f2e2578bcaa3bf059404151bd823a06ec24b86ff22da14a28d4c2fd1b09469e2c19174a2bf024c2f283ee946f190c1394a3581fe457c33449a99352469c51a84ff146d469e27384f31479463e05491fca21b428c1c3510181a618cc88650f38e1617ec0de906ba0d60d62851d1810c3d42863858352a0d7463c3ce4b2b893a2caa789c37121e53a762ed83e69c37014c1ce4d3f8a0e02740d886fd066e46f49114d3d8d6a05841914c91866e0cc44f84c838e021a9c8ef4c7d80ba46a2639c51309ee195c4f68c8d0d3526a64d4925913550976880825c98cb065c8d3498d931a4b0a3c5c78b0621212e2cc839e8853040421487c50e71206e377862c8f670a5c0b390a321551cf62ed83ea8bd3073c3f343798bca0fb204cc03f008216142c183790afe02642f4844d0e7a34423a0c22d21c51cf62f4844d1d5617a422682030a8e41ac75f8dc31a4a386c00681f51e02438c111822d220e3c4a2f4ce210bd2321a333c50b02ae14422a0c50b0a2212fe0ab84dc8133150404c84bf0bd3080c6e545458512379a25fcc9118fe324c6328633097e43043ad88051092320a25fc299190502662a485650a8e009c007800d21420264651863301a60da40e7829d0bd231f43d984270852119425e83a107da31c4639858d0b9a12fc2a28c790e7a42a40b2850e8bd3343c14e863301a61d0486087550eba1d6c3e2873f100a10a485492a9109612f40b2850f1a2d02662b285471a7a34fc101863301a615242b2854706d239840ea828b0bd21cfc3e490a925ce011c04c87208bd3206c31986671d5219a495480d306d23a7438f8e6103aa16bc2f485449a7f151c101820503fa4ba473a8d3f1ca54ba60fe82050aca4bac974854703de3912975c29b186a059c40d873f21514ba672282bd1cd14b9e213846507423a5a75ac1671cf53a76213842908ca12f41f684b91d6a0fec74e4d3d9a7a080c10281fd1a8234ec69fc2bd03dd34f669e828b053a34fa69ec63301a60da40fe82031a7634fc6a681ef21c6075415a822d04b634f43b987790b9e205c3a885af0ccd428668882031d55236615e82708a83152c2a48547004e0044007800d1c42150446c90449c370a5c7e048d981a6009c31988d920be3acc0e7829d0f661f9c214875d0eb612f439f88052152212c0b2850f20b11ece0e787b291b33a9c3a0c63301a6073c3f387550f8a109c23284b88a83122420f8541074211948528e1b11b2348c3a0906a9c37370c63d874182621d0246cc0d31c3604c446c4e1b81a61d0475f8e1b2142430270dc277050e09c479e474181a618cc21387cb0e8203fc13b828b053a09c473245418a823a648088cfd103304c440c454181a6119c2a083af11b334946548633039e109c3d9d2bf0fcd15062338489083e23645df8a0f0262348c6928ca918f60fec2a0875d0fcd1506233847f09021bbc0d3854107d6283c70d81311a0915063e487b3080e10741c482bb07da001c2a084bd0855496e344925aa5cb0e6c1d1805307b54b8e019802d18dd4b6e10c815d06391d8606c828104ba4b6c85547578ec21d5a970c4c5226d4b7e2bc803b21554b76383835525761a6a96dc7730ea94b660d99222a57b002412e52bb8f4220b2950c25d0ef21d42857c7070d3620b43d0835898ab1c1c1ac4c4f8a9215643364c4b86622d62623c3a5010130f696592a1188130e632182a504dd30d62268633215d30ce2248666985f0d3c1a48252984304cc07f4003861a000a60ec641225107c661a92b703e1306e2ac821c8b131ecc39241f1a57a07c42c4856d0ad630ba2c4cc4b0af230ca0f8d2bd186a07c460d8c1d25164aec6278c4b18420eac023803b069a0d3c0f481eb259e005c2a88589187a0d2c1a7821d187242ac6238755061a1da438c91210716315420383eaa5af15442f952d385664b4c1564c1d986a306c1a683490402080c945830718394b562c0866d0ab217ca969c34b069a4a3606f8274987f04748128c2da13204ea615d2870ee220c2614c5810cd9306e1a68349105e0c1c6154279898a10c20f8cc1b04ee07c46148279251a30aa13cc2791859306e13b8c1b050209ec61f52d1801a00640874c3fa51a30fa60dc1f1187a080c9458c1aa59f0d2c1a6834f03d2006413a855303d507c61a5834d069e09bc1368553003207c2966c5e50126087295ecc35069a0d3c95e854703d54b2e1a68349105d4b2600887aca58f15441f551f7a3ee1e1295ed2bd18694b1638f87b0931b1274257898ca5872644495849713294b0628c80a90329))) (q (q (ReplayFast.packedGroup 6 0x38667a68df105163c52516ce191c460fcc7054493892628b2368d3bb0da129be1938333066a29ba9f3ca07035e29e297ac11d25e94f9680a8fdf07e240d29f1c5490c212aae59d833714b12916522833715554f862ee83eaa7bf003400780bca7bb015c1cf4a23892a288a9edc561086d480e0cf82d097af480c5fd84a717ad4f6609493b905a931de1db8c76a7af007c08553d5895e12a45cd4c2d85d230b29e9c7d70f3d30b637d81af095203cc32b8c2ca7a3218417488ae8c1b1bbc094860d24b60db46de81d703b60b52306c6090c1a1bbc1b893b91b7a075c16a53cfa5ca0f429e6c7c30f3d11b6225846c8fff1bec32b87fea797154c2ac86108fbf14640a786ab0fbd258e0d7896306a94f2607981b9066e141440f89638f361e7c3a2874d12c530b608d867d18594f1e17680aea4a3051c928412585a20b3c09290e2a66b1c0c32c85eb266a1a62950c1d5254145ae8b58528a78b05549e1c25f06414f060eb81db059d258e4b1813a8fff4a14354833110661b223efc7df0ffd4efe2ca85c28c0f182c303426784ce0c827d1c6fb0cae1a6a6c0cfa31b023e5270ace2d087a385297ac1b901e20ccc97a53bd890611fc093839ea7770dc41b6847ea773076c1b8864d0ac54ede13182d09d333a641d58e90a76703d49d953b581ea16dc38184a9276719740a046d1a0fe1212350c6410ce51a7635086d10d394ec60ab8436a75f1bfc9d353ad86561aa49d5c6570d914ea602e83d4a74f13ec292537f890a4dfc23f53a5a25213729d1cbdf1792197458b53a1a06e3f7c1d490068f7f1efc8e6539f8cae19644e9539d8cc202ba4eec9dd25014e6e094851c9ebf3dbc7af83a91ea51b3637d86570d9905ce0798172985b30b434d53998e0a14b29cbc01f003202f29cac4b50a794e4e12f90aca7233c3c1db8f06a71f04a416a538d823e11ba9c5d38d271629629c6c0f101e62c9261fc0f30cae30fa9c5c0f5151915162a28eab1b960a2c730507581e241d29c4c6ff09ee14a29c3c25f05614e169c18bdb094e2ffa9c1c4b109522f1285cd0b9027d4cce27f833726654cc608d82e91eb64cc29c0c4b5244d4dfe0918436a6fb046c98f51958e1a46543d1537b8cf611c29bcc815104536460dd8d90a6ef1c242965375823604ea8fbc7090a4936465f584af23ed33ee6c88cfaa6e70edc1d88e84a6e3328c74483b71d4d4dbe33e82e90d3d1b3628086cca6db0e3c308509d8cfa046c84e4f5ba13204fa6b7cf5b1ade35841f98d62a6d71b0c35f8f809a0b348c68283fb18f54da60b08159086d4d9e257870526cb04fc84c869aa01f04a4169407b803201ea3b5cd2320020eac80747598ed61d629b1c19909094d860cc9096821b12c40865029a05237041fa9000a6bf06cc9aec337103d20ae82f8db508023fd20bac7df0f3105ce0b9818502e90506350882b0e8e04f60a081870279258e0c5816e8e971bfc3a5494f982628fc24b8c0a85b70b6c4a7891505ba245a4a7c2e905ea253a16dc963015e0b6c495535b85fa28229acc05903dd126624c84a51445472e0dc91ca9d3f41ec16a4d4d9d2635341fa8e9ea6af013c243534da69a28fc5ff84a318254d565058bb309462e7a9a9c16106494cfe02e90e2a433016499f509b8cfa426c90c535183720d5495d869ea69f197407a84a91c6d4d369a68a390942289a9a6c4af09522fe2979c65925e531ce33e8c7299f7346467d8cee9a03340469283a919ed4d2e02d847b0741127e901849ea693384c9878e3ea68f1bec32c869aa68b003c00b807ea687014402782d4a6831c140dd84af0a594cfe16181eea67b0fec204533b893a46ba99cc02b193d45b68b6852ca66f037c1385335a65e20a27e6c3b1076e3f32999d15b218e1e8a998c67d0d3d212e1e3805310954cbe4068616a65b08ec30853279aea0fcc6b94d479a8e3a1c1fd8d449a8f10041f98d469b030fd46c04dc5a00a40ac1fa8dc4a62b070c0bd52eb80a60e7a971c01904e92cc63808b30a5430da495047618c721d8261fc49d187d482e0dd920a8233076c08c43978d020e5a61ac29b18691ece01987b298e71bec63952778ade4baa256c4ad24ed30ae2fe8c2aa43306dc90c519f8e16467a3a5c32f0e9541b6145906ca07f0d3c81f52c188aa4c9a603c5952629139e0da84e68c07180c6035081837e42028b4c56b22d149461a392c0a40712bc92851cd8152480a0a7c14f239927b628989eca1a30d1c868527380764b8a8d6c33124e5466e0e3919a94b706cc8d64835838e296a1b1c3631069203e0e9880e8f471c343d1532b8162432a994c0870b9e083a993c575076a0dda992c4c507d90e5e2b0855f20fe00941cb8484967b070c59e52278d12489a991c5950b2e1bda990c643054a19ca3a0c59b0e8131ce2508c72a63f19f415c531d842634f298dc5091c05102e1c387c108154c660e38536a62f016c1ce53158bae15ec2b1531380ae06aa6f4d3131bd20a046e75313852e0a0c731530f88b6118471c530da6264c3498783b11fc54c369868ceaa6274c4c9868ce8a6274c3c7e25311997e31d46879107194515162a28287053a3cca2a2c5451c494c3e1db83ab20114c3668683a919f14c2e323827290cf06e409d44e789ce14a2432c86510ce158a984c1b3037a06e44885307837228ea83ac9ad01ea2a3a603d0751476) (ReplayFast.packedGroup 6 0x7dc73e547988a2113c7f34a4782ce291aa3bcdab07ea4062a3aced51cf651ce0fb8faaa8e3167420692eaa8df01447bb546d87e2366252fc4f109fa2fca268c4d102c5291e52f81e1148d51a66a981671b8537562268d8895672acc55a8329148d373676f94691b9a51ac0fb8dd4a8d741542258e3ea56300ec9584dcd889211846e681f71c5551a676f94531b8607dc8a99002a8b737346ead45b1ba9373622484611b9951867698e7903ee3e4aa27c1f71c7d376680181f71dcd370e6e48dd903ee384a6adcd5b1a9e07dc6e153f59d124cb676e81f71fc5354e6a98d4503ee363a911c2f914753bf60e490f89c9f1c2491191f6996f32dc727820303ea3bf22cfc59f03d5460ea34945099c33b5c67081f51cf94386a278bb29dff1c248c1861c9d9f4d345eb8e53a8c2514266bc59f265932ee66b8d2303f632ea66bc20503f23bfa655ccd71cea394c6554cd799ae394c0f98cba99af335c0fa8ece9ca707fc0fc8e52996b346465a81f719493af677890e11a1d37de6fb8eff1d7a07d46914df79bee32ac0fb8cba9bef080c6fb53f3a7ea4fcaa34d18d2881519e038813e98e331c41d48c7aa0230edc1d59010a8cb16ec2dc8bfea8c716ec2dc8a3ea8c34634a264d1588b6110c68a4cb7996e329c0fb8d1ca8ab04a425b4d599a9607d46ac4ed183fe07d476851cf83f23952634cc6903ee31ea69dcd4b03fa34ea727ceb903fa393a728cedf03ea5152721d2df0af200ec8e747278e4e0c1a6fec5751d7d37de72981fd1d7937ce6f98dfd089237da65cc2b328920ab264dc2b30e4f0af41584073805a01cc39390aa992b390c6498ca9192a07ec64d4c93992608040f98cb89927324c66a4e439c8608140fc81ff1ca1390e7668e4303fa39ca766c20303ea3b32a2fc5710ad63af2a2ec56d0ae615e48004f778b3e438a657c59f046a438a649c1f7195d3226644846108963dda644cf5d089a3d52642d45d190a32242248c92a8bb5174230844b1a29517667b844d19d9516e2258eaea8b33a4472381fd193d19a63198668a8af515c6728c9d03ee32c2a2bd4571d0207f4722545783ea080c76c54559dbe07f475f91531ba5514e7458dc9089a3a525a7c5b7169d511e2bd85c4a87b042c158535586524d52a1bc2031d454436384910ca837342475181f51dd932cea0d94371966328aa1bc1f903fe3922a0dcecb1cda07d4667514da8364532659c1f31965506ea0d81fd04063922a0dcea703ea3bba9c8d391197d4fde66f8fab076e3e2a82bd3f7087a115482b53f7a0c6112482553e78c9a506a9c1c0371909011602380451dd112665ed9383142912362468498979f50f45e753d58e12428a3e0c7c124014d560a392d89c5306e417d945097af4d549ea9446979f4fdc9f34b4f8e0e50dc1ac4a118b6a187a24cc49914222f1c2488bce85c30b845a782fb13d1284e71484491c21127e24f8bd7142628942528a3aa8a31c2c1ac544f974a12745035447a88e281a9e8c4850925217e42f82fb27a15136385861ca89747dc8c0d1810c35512606f810a9b2f0eac6cb544789422802a22cbd7093e281a8ebc70923ad510e3018b9f27aa2802a20c70b0c312fbe5f784971451288e5118a24a87f06640d380ce88d719ec235543da7ee06e40d989aa94d350f4195833714d150f65bb8329153550ee13a82b0a80f1eec3f54b7d864e2df25a7c2e1169d2a860ad84da94db2a84195833714d92a86550832916f94db61fa8f62a3ff16749b64791897e142a3bfc78b12f51bd63bf931e8de71bd437985df043a501c04581aa8dbb0d0c33e82dd04ae1b743c387911fb34c7c7ebc18b06212bae32b84a109ee47fa41bcaeb1fae20dc20183ff1fb150e62468cfaa86f4aec34e52f592f60ce44a94f5b823a3d6c812509f8df612bc84f4965893a4bd23c5c93112660cc44b2477f8f161dfaa1ac5eb250150ce1c78486a8630cb41978a7ea85f0cd41978b5ea85b029c0528ac697ef141c278850317ed24c61958337126150ae95d9024a853121c25c5427852e3892a12c1b9035e24caa11cf6f0d1e3dcaa10cf6b20761a4481b541f8bae17ca78acdf11e2a0a1c734541d902a1b12a0dc0eb086d5066a0c941b12f20bd448d541b85da0bbc4955419815e254c17d8914a407097c9018320a6c74d8c84b54178cb219744c55415a82a0cd419b892ea82b24e41998960a8270e6402f4bd7893e2f5c25884a91785504624b8ada95af12bc24e8ad687270e4c02f540f83320b4a097cd09025e3daaa06c10502f5217e9e882e310bd277627f89dca817097c96d540984320252a03c08f27e1304625d8f6a9533304454c536783764d9aa02c70706a9500e53c8b5b06622ed254cca99182d304654c8c10a8033ccc1408eaa9f3f39ec78e82891f5d35ee070810a980b35ec7cf83f51f1d298e1958a62929f253c602940114713016257849d1809500624a8a2ea7ff11cc1ea53fd8b3a0e8a9fdc64304e14fe6382870717614d463839350a7ef07040da81bb13454fd69fa83b30772336a9facf93076a33929f9cfb71f1e0edc6704a11895212745df4499941e28442478a16891b123424d84b1094e2fba246c4991452123451853f18bbe0872803cd091fbe0eac80353ef9a123f7c1db9036825f04bc70e53eda44e124a9f5c59d07354f8e2a393e2a7d32ee453d833116b9)) (q (ReplayFast.packedGroup 6 0x15442a485c28b17155c2a785c28967032c0d5439d854249ec954839c884b15742a785f28577156c2a685f2856f0de486a42a18486071c00790970dc6548c150841907da0de42ed82208543071ca91927b212e1b840078077007e00f415082bb07d24ef49758551056d0aee1878484854349ec0e38077001e003484b86e30dc243eca91848d054254141f48425057620bc7b5442580ee00f41848307073a46d415e85470aa619b4158439d891a172477642bb807a00fc00682bb21c60c3c16942bb8aa20aea187c19f02f50aee2a382b78be64352150c39d074210642a883ec853f489c99f900e84af0984166420fa43a05ea0c7c34b069a0a8c136417d82fa38d47fb844b209505f670a845708823fba0a6c1b9037a249a0a5c01729dd03ee1e4914a8097160c846400b85ba095c33e86a90df619647eb8fd90dea1dec4108833103e0a8414f93470d321b2436380ed006e073c24484530ace137c15b878d235a423c188830f031a062c0c78143029605342e7931f0dba1e0c3c386150b1616ec10181f7001603ec39c873b0fb613ec259817d0ea61c5c31d84670095002e24484af093a05f400587b10e361c7c10787f682fb0aec43f88cd038a05f215dc1cb10e9002e00587cb0ea2083e212863a80171dbc005820f009617fc15d487590ea23440e3853c856f196435486fb04ae0b747ec867d10421a643bd829f0f0207dc15b46f585ba095c37a4fd98efa1e247ec552ba67e02ec9b950c7a4ce431ca28552982ae071c284817caa4f13ac4205525838605faa91c5092631056e0af815aa80b072429b51db8d92476ca0255218b0217caa8fc8392a3b20947d1551b85fe0d7aa8cc1610d6a0c82a8bc83f0f420d5aa8ac599255d4aae1e892ab07b14aee95d8698aa2706640bd55118afa19b2a87c177021554362c2837a8bab0dbc2c085d4a16b1b8c37090b482b7056c012550b890211fc0d386ef0835426e174909aa3bb47741aa5509a4420d528e2c415082e1bbc0d384868d6305848e246ad8d5a1ac42b155078c0a421aa82c0b10835540e04883ecaa031bbc2068486a7af003c9eb54ffa77e106aa7ec473098a4c942ac8430a9f708b499f54f984864cfaa7bc5d90bb613522eac5db0ac50f8e01987e48113146428a80890baa0f8aa7ac019021553ce1e0837ca9e30a8c04154ef801e01e2a76c4b521f553ae31a828904b1108e28a85170c66108aa74cbcb02151f6628b85130262110425994e50f8a1f62a72c5150a2e034c21252138e1e14d212dc63904b511c69bb921308e117b635f856f0bd946560e09194a38717bc8e1509b8962426a8d4c1b700d646a21bcc09306f14dce02e94e49d331c3c302853b0336106a650cca126e63a62a73c9cf00d62552a72c5a5073d32866548c9f07523282a71c07100de2452a70c68509094e8e2a885490b8d4a4e9d1939d161e19645e349a58aee4a4a456c06b134922ae45588f7121e197445648aba73a23d432c88aaa73b195c9ce54df8c92191437b4ead8d021bdc32484869b7f11247564da39b4636fc1f88d92a6f3166c0f7463fa6f23f1a31ec63f0c7a1bdaa15c1bd0e0e50ac1ac54dd820a041c05b51f18dfe13dc33086a923e21492115c0a9045547e638681c123f20d62a6dc6d90d3d53661ac81910f361d14918518785ee461aa6bc5fb0c3953460de94d0a9ab19ec24e869ea16b0e3c85a81a70835534e0de806b29a305c4063518780d6495c8c390c4889b047433d870706b21e6c3a287d5104a219c932844d0d354dee08e849d26f548c60db9230a99f461ca2852678e12499a868c38f24791dc62db8703014a434c3b890d0a99b1c0c93387ed0fde2094406869729971b6430f54c985ae0d7aa63c2fb218953162bf9084a77b151c2a593bd26fe10dc00c839ea987197432b8b1687df176c1f745a18b421bdaa59caf1296553062c19084a97f110c22d9054a3d747ac16a54bd8b6e3d22a5dc45d1c6d52e602b839ca96f17f450854b5837a0d5aa59cb89064e2da2508c703142152c67fd84471fd951aea359002a95f17ec07e54ad977a2f1c4be8bc516fe52ae2db90f2a953066c0d09315281a041c93a54a780820df2a52c5e107cd04362dd810c8deb061c0c286f49faf1e6c3cb87810f123f5c15c51bb8dd61b7c31641038252489c852933f1d3d03f638591bb06a50016081800501f9528e2cc83c70b8952862bd85510b85527e0c68408a93b199c98a8510a807160c2f94d8d81264b346c68024953f0cac54f4a6994d2500aa4dc23b28dd52662308e42986b15bc61a5277806249da66bc5df19ad517e2bc945ea84b06dca1253f98e064fe29dbc683276d4df6174937ca58300bc960500f8d12403a99fc5a5267d487e1a3921ea42b0d3c90a41178236045aa4bd4971ed54d5e0299356a7ab4f549bb5497a92e08040fd8e4ca92f3acc0f98ef8a92b0bdc17c8a28a9273dc46b284011ea514a63828528a92339b47b781f71d95523e22492b0a91b11547214bef87fe35925e5c011003201fa301c60314462fbc5fd4a239796288aa45c1d90441522610387650f35521e0fb8daaa7b34f648525485a90a3f141d68fe2a90b0ecc1d39008a9073f7c1ff8da6a903004c00d807e9ddb3a8c77681f7206d51fe6d3901507ea3f7a2cac5950c2151f61c79226a8f731b47138457087a38ba76bcfb71dae) (ReplayFast.packedGroup 6 0x487e12f8308a40b0574a044e1d9fbe40ec2308e1ca38f0cac94051c189c613f427a8a88a333175c2ec86f6a30312bc08d82e924ad102e05485ff081545e61ca868927b143f6149828d1f7142e65468b9d17f24ccc6004b7b9f522a7e7c583ff1aed29ae9f48a9f14d60cdc5bd4a9f86522a7a33fc67f023a42e48e050f7944e12745f64e93a8ba517c74985671d2143ae75986911d6d2be657c90eb1bfe115470450eb88ae11647cb40b3869e02cc04881aa96c30ce45b050c58d120c12708ce1708a23842851c4251b55412e37082d4a05b4c0c15540ab816202ac1f550159ce61a3c73b4fef9fde40527fbc223267d3fbe1fa8da69403279c5004211861a4af41084fd9893a047485c937a81330df404c837a9faf39ec0ff8cde9f1306fc9cc4f2f8d124e3a792c4c527cd132e2f084cb07d93bd619092cc9d17537c21b407389965292002c0730eba027439f80049d0f190473ac4c5086d37be6f78287052e3c8a6f7ce09050237ba71acfbf08c23e4270ad199018537f60d8809d21f929861d2837a94932924537943114c136866d082810ed21d548604df38a3e48123d9c64704e919d62a585f2885308cc871418986421abc33a40c981a61ecc14b853f0851030e06181890191359e381879b0f3a20944068d4fa9961a7a6a5c19f06412dc6380814909e64b62514c68305a60b54131830893cf28a45b887030b6e092c49089e7134e06c412089bb014a02748e390d284cf1abc1334d43891243ea644c6fd28692dc61268a2693cf09044f34a23a30245ca005c32f0015279e4dd8a2b038a092c1268921144e029437e85fd0bd6487c9438c2b13ce202c408880903be20943f88815145216dc51182d706ba0bfc4e9939f266a1a7436a84890d8a137c27d85391449288e1af900f144a288c9d34b31a1ca4732468c2f92189233617f900e84b318d4186825890ff17f443ac7092146499a3fbcc891be504360f0810c886310c46d747dba7ce496a3dac3cb12bd1ec615183088f1b16dc1034787827a1c760dc871c8ef70dac373c2bb21a9096e06c825a8ae31de43da44b3a2f23a6a242d3e3283d10c67f38401208d10963c38fe28833176c1f6439d873a0fd47c58fdd1e4e1064744439d873a3a1c7c48f251fa610660198760873b00d474d90131f3a1d84797430f9aca4db47a942a18cae419a0eed523038e425c37082a103ba1b9c28d839d061e4eec241848500a612cc07493db24390e761ce95232632071c84b86e1054207743bd86e721f6146c0bb9115084a120c20c8561226d10960d38129164e09dc03f8307105e0e946b08d691a82390c21e84551ace4a3c6b84419a776120c0d580e124e90e760e390970dce146c1ce8277084a10640e390970dc2077415086e70a3610c223ec4011ce910c69dd8221262a44fc0ec80cb033e1b4423e8482884b032c5934419838e548c84b86e1054207749dd86e70dc649ec212843100a6106474e921d0196087c04a90ea88631214a8286d1033e069c74e821f012910660ee82a1038e425c85a807e873b548c0e390970dc20a840ee877b0dc649ec1ce843125aa15c42b285790aee15b484685f3200610642ac884b26fd15c693d8431084a0e740e390970dc20a840ee93bb0dce02fc0b2851b0e5202143c64431873a548c0e390970dc20a840ee877b27761b9c371927b017e05942188729010a43541f483ed0196106c1cc855d21d510c62b2857928ba1ec487b439d873a1594a9181c7212e1b8415081dd0ef649ec2188e890ae215d4a2f8ec10f6319b42a985c288631594a9181c7212e1b8415081dd0ef61b8c93d92d5211a17cc20c855926fe212c3c184311d191e0e2b58dfc873b071c84b86e103ba4eec15086e724f6146c1ce80850f0610943c64783aa46071c84b86e1054207743bd87828f1b41fc3688483019611f21ced523038e425c37082a103ba1dec1ce878288fb014c90e847d03551e1e20090428f071cb4744477b92be1eb41e0854b26fd1cb62008ea8873b3a8c93d8431073a0e941d983a71d4e3a5c38bc599288d10c60e390970542077493d931925aa0e0c36f90fb2a463a54065821f0ede490474887870d1e4f9c05782ad05620c1c09486e4873b49ec96a80bf02ca00d404f872d0f560ddc22a8eaa83bb0a840e390970dce1b8c36f90fb24f6548c05f81650a360e741d280750e2e0e0c96a82430ede0f4499f877b0a8e15942a4854b074610c4058841906f20fb49208085227e2c9c13b81dd0f1a1e0c01a87291d4e3a84755843d0c661a3c77a47838f624ac46a58d4f1a861a3c3c147b1887a11546d8478d8f0e1ca46a947879d223a547458e790d1e10fc3c1cc03173e0cac5b8472980661ca485541dd817e05943c18ff51b163a3401981dd0e531ca404f4783a05a40eca478ea28ef749ec84685f308321544972476f8af618542f9475385f24d6a3a8ca3f05ee2eda38bd5230e2e1ce61bc82208e2f0e7438b83c121a91c5e1ce82a1038e425c37190fb24f6548ca8282430e2e0f9c39c90d50f5a16141e685470a9646d42188751208e40cc821868f087e2e7c5698bff145217f40dc82f71ca51d463a88daf1b2a369497b8daa8ea30fec7758e9b03ee406239cc1c7212e1b8ca82952324f60e7438b83e70de91c5e2a4861525551bd681c901507f6369a36ec3df166118ee17b8a428c2b)))) (q (q (q (ReplayFast.packedGroup 6 0xaea40ec36d06de17d42fd841510f118766c388fb1b49149e2fd87de881710849c642bb8cf619f4947425186da0dc433d867d103900564878539002a241c128890b11ea13d48fb87ef101a102c482861c84a3149c00a890711ea13d429c836f06e2094448086b1117e243c37f93af0fd6205415d91c7119d14ae2f390d484a30054483836d0a4e4cac47288f509ea14e412880a922b61fa43de91cd11d1149e42b82bb002a241c47a84f50a7206fc29387ef101a21a4452890f0dfe4a1c485872510ae005448388f509ea14e40df85270fde21a445287331af214aa434c015120e2184386908911ca215c15d88f509ea14e40df85270fde2034a6b88688577179c98f40d786de0dc426e866709a900760df91e6802b0aec127836f06e2007400a80d72025007615d92d911ca215c1b5836f1fa20f7c480920d110602746c34015857623d42af80230a9a00541ba84490896236c00e84b511fa1084480931b0cda042c71242bb8576243a47dc4491b5d0aee48588f50abe15341b583710bd619b415d90471fca112481948e98492229246bc1bb22d9139e38284e686c30db41b8867b06c11e8e19a82ef0f45235617882fd015d234e0df9150919f0944054471185ae0bec054871125f9232e1b683710cf619f447d48c98f861e541ef949f2345231e28b851511f122ee17d935e916b09342f9477b86de09343bd48b18662455a457c36d06e222c492d88e086c319f41b0487786da0dc433d867d25d521ae18e831f032e1b7c86e4869848a242a428c24d115d207647c925b11691556a0e87ea8a7314e4428886b0a7312241b683710aaa12040cc881d27761b8429c88691176241a2aac8770aa9230e19b8b7090d7128c43548c18e025342447c0a7037e4cd240ec877103900761b5836d24f6007243bc88f10ed22ee25488ba903b155440e848906da0dc4240819f06de4eec37484dd0a152076244881d0aa921ae250886a917723d425788ec90cb0cdc9179221248d1556474855f0a9a156c2aa886511f922be19580a8911f1274247886290cb12a4432487791ea12444354851a57a218a426c09d2101007600e83d2903b4eec370836d06e24d8424047f387be1fca0b7c1b3029205ba364c6a70e021b223bcd239235906960d286f68aeb15d431a825b0ef2207461947ff82aa0c723e4c28d25bd1efe96c85f2839f073c2b985cd24c642aa234c36b06de11a47fc4725849a02a2373cafb14dd16466db85910dce3f5232fc65f06de3fba2c8c3f30b211b9e1fd8d8a8cbf0dac7ef459188023672272c4e51df207d475944e5840607f472644bd89ca46f2234cdb907ea408a205c5fd0bf6239484488a4881306e417b945087c338dc225904c86c322e492d88fe81ab1224a3d40a991ae02a445788cf0f7e21dc26f84e5256102a645788cf0dfe02a442881bf070e1fbc3998861111e029482480c6815302a412785eb11a502a645788cf0dce234c3df88770152135c465836f25b249b446140a9915e02a425e850a81531efc43b88cb118e0dbc1b884bf0dd622bc46786e711a61ffc430888f109a0db420a88c3015206fc1278850815302a42ff84fb0dfe144c1a3836106d60dc41c3840b0fd21fac3de87f9102a10242c886c507c218bc32f87250f9203547ee80d787ea369206ac4690856035406b87228dcf0dac1b786130dcd22be98a87bf10ee231c90688cb038e157c2a6836f06e24b6446183df11824e5446488d50cda108432b901e8fff0dbc1b886a9223d1efe46a931f05764b6446187bf118e0dc41b786b11176218444785ff0a32141c45787fe8f7f232c2838861111e0f7c3df87f2a5b30db41b792d890c3090c43048c186d60dbc8f188c0a2f71c0c8bd5335a2a20e1a8bdc0a70bf616dc8bd51d3858a07ba6acc49723a534ee69d82031ab123ee45b925b11f54c7e1b5836f21a94c561b7877aa5ef065c86e4905920a241c384890a920b1c0c382890490c3090443052eb90e6496c43e52e58e0616dc8d448af86da0dc433e867b115e496c46452b189ae232a430c24510c149e67d98fbb08863e4a906c50909ad218684488c311a617ec42880a706d60db400e88d70dfa412443080c7241a1cd4460881124f2187a430c1b710c145ce04e90828c3b17ac30e50898c1e422288fc8bb0d4e1ac4465508986da0dbc05d841ca093214403588609f93413c2258e389f4341247f9844920b9135e0ab84d69afb14042748902906f3fec67883b11f91050e43d814311da380c15d883682873e840ab88eb0a2a055445e83430342050c9728853037e42246be88c711ee1394126886311e64ac488f91729afb3e840ab88eb02aa35f445e483786d60dbc41b52e59f42055c4758155117a092c4638d7d91ee0cac6be52d98c0a1052844c36d06de02940539088a57b12bc47a52b186da0dc408d811d251d4aa61ef88de9f43135c4758f65030205fc07681c5038e218c46388ed11ee13947d082fb11e93e861b68371237a23a4240848925d135f61b5836f09ca35f47c883f51f414a3e459925b11d1422646f90891125398e14c8e62a4ab17ac77f4d4d8376427c92a937c9a8f351c6a64afb866e2922537ca4914de2bea940c2fd05f22832575c32b15d5495e7b98eab051a3eba8cacaf7160e2cec1959194899f1bdc2678e8a8957495c25884ab13b1495e58984af139d) (ReplayFast.packedGroup 6 0xc960b083248c13182411f46b18e0e5342355c1b509fe14a2351c6e90dc24bdc190413b8cfa046c3a28781104a04ec9be869b0cbf03b4930465b8c1e4f8232ac47318f9172e0db86d30181157e2fd84688ab75354882937a87c311742258f7481ab389c63680d507c114e6589884715f914ae80385390a560e9c67c454d8c4e435229ccceb0a570ebc1da8fc489f3115421f8fea88771144227843b1fe113b6276850509f2303a293c3311615139e6bb8fa902d23802192c1db03b21ad419244c189820cd41998a9089832ca419b8a508193059c06444698e1641aa205c57b0be50e761ce8cdb07623e4a1cec3ab075233921b8cc6502f50dbe385878686db06e4a67886686d73944642436187623d3a171cccd0752335215dc3ab076e3d82128c5fd16625132124c19921b9053e31984491349008e210846f03161302010c67d05c61a6a00ac55f06d60dbc86a821f1852008c1b5836f029e12cc00a901d07ea3f9a00ac0330046008400a836f06e2197432d90ab0eaa1da4124844907ea404a124c36b06de3f448908f06829f0dac1b8861c828717ac82340d79ea235aa054cf9108923ec2011c8f7002a0dbc1b88021117a1ac447580230abe153433680a9262a4b6446f83df10f6407432a88ab038e0dac8b18d9910c61c447b182a3073902a60118021117a0dc41b786b111d613bc0b2850f0e4a214a011c021117a005437d855f0a9a19b4011837106de1ac447584ef0d4e145415d853911da142c0a184e70fd21fac3ee88150fe648b446f8337211202a4449834704921fe2011c37106de1ac447585eb11e64b6446f83df203a1afc7ce4021802a0d0c29583610df6053c43d82bb0042483447584ef01ae17ac47992d911be1f7c2ff802281af0d840a7852b00420aec00a86fb10f6483447584ef0a2a1aa41a180d723721f743ca88330ffa471c43080a9112609262fe824d11e5035e43d920d11d61454354834307be237c84492d9112623cc2fe85ca8043053c295887b002a0d8437d855f0a9a19b429c88ed09f60924455802104a20db443080a91126050c28580d70dbe4bf417f8863116607846c8425186de1afc1f984011ae900862af854d0cda14ac1b080150df6053c12488ab11da13ec1b580210bce1afc7de8d7280470914449402191da21ec18585390abe008c010855b06d60db443080a9043a050c28580d70dbe094497e8f951e160bfc18682751e590db68e3917722b5092647684fb0d5214e41b58249081640141b686c488170dac2f588f310a23e5a124c4fb0d5214e41b78249081617ac47988511f49102e29c836f0d8a40ac1b6c83d04a21fc48ad80a8849313ec1f98555275d053e00a83610a02053c124836d0152157c32b854d0cda102a1b6c52711960db2205c36b06de09441aa436d8df614e429393ad116e20e4171951c86ab37148a18fdb07f6364a128c54d0ab622d2124c0150a560d840a78251241a157c2a6866d04920d543bd80a88493195c1b5867b0cfa09221aac5010df614e41a893ad1072209442f8fa284a3140437d853910ee21cc3bd80a905c6547c9d6414f84a2053c1b6837124b60d8428080150df61aa4295834306aa483443e85170cbe1fe42fa836d06de105440e8879110217fc122887086ab0db41b8925b06c2005432b855f0a9a19b425b853908d109460a7836d06e2496c00a852b0a7221dc906840a829f0ad41b080150cae157c2a6866d06d6053c33d824984a23f9c1b7901d0a9a156c1ef83f3115e1efc823414f86c2140400a86570abe1534336836b06de053c8138fff07ea368a0a7c36d06e2496c1b080150abe1534336850b262a231c28086fb0d520d0c96c814f11c623e432f87f90bfe22644308249065621540de82f906a9197e32b86fb0a7220844199025275a0b5c1af80a8829f140432b86fb0686197c470814f0fbe17fc3ee889510664eb4430465f8a021aa41b5836f06e21084a938ff1203e1f741f988330d890d5632b86fb0a720d548ed879b09d620941288fa28a4f1aa40e08aea89af0cac89d440b896e197a1b0c36d06e2102c92d88ff0a56221400a88f709ae0d84481884108421f843ea926510d90d8647b852b110a135c1b683710816496c47f85170d4600541b083430a724834441890911ce1c1445244d789be135c6be440b8a56221447b86ab121248346be852b110a1aac484920d120600541a188f70d4622e43eb88e707be071c1b0853906d60dbc0a787e10faa102c47f8527121a4e548f188dc8a4f0d0c38185268faf14541b0853906da0dbc1b8908925b222a448688690e061ff43eb840b238a23fa355c52b110a1a8c00a836111ee0d0c1b6836f0a261c1445f890309c21aac3f487f90bea233c20a88e6919f138435587e90fba053a45fc0150e0a144c29588850d460d841a1853909ae220c26f88e7114b14943f487f50ff21e842ff88a911a22182441c52b110a0dbc1b884bf0dd60db420a46ab93da06ec43646a386de0dc435186ab097e240a434c5ff0bfa239c96c890c90b3065c36f853a90a70dbc98a8d9f25b24aa2392c09d262a49f4429452b8a561aa4392452b90d214aa392c8690a561b3c98a872510b24d52434c5070a0623da295c015262a1c9438393550a56216604e824f10b114ae1b5836f06621dec05481b30a56478242bc1b928a10aee00a836d06e2)) (q (ReplayFast.packedGroup 6 0x34f49f3424984be092232ac3bd0ca91ae637d86d50d721a625a1c0b7047d016602c805503552cf6075864d11b1109e3198426966b15e45a14b31a01e10d2593c01f021d284e5098b271c5e116c7064b278886111470b4a13942638ea58ec4af0e0a4dbc84c91809627023c0d54b098b6e0bf434e4afb838a458a576c29d293108ee11d93f0916b06ac44c89dc8a37146c45a4aa98a362aa22cec51b0b3902ce28d80b295d7146c8cc44cf8a36133a537c51b1d15298e28d8b1c8f67146c3d94a5f8a362c9a515c51b1d59287628d930a93eb146ca6f463d8a3618f24eec51b2125269628d93229343146c88e46478a36191a4b2c51b2485039628d80e49107146c44149318a362bb2487c51b2429243628d8b349217146c88a423d8a3608f2484c51b225d036e28d80da8def146c37b41ab8a3606aa483c6fb275524160d983292a124562481c5530c8a46d416a490182ce1ca247fca0114560cac4fa451ba262146c62d48fd87a616642e148fb845a088247cc54b0b8523de47185c911eb16641e948f392da24c44c148ed848a4522355d1bf0d55119e22083ad08cd23ae4938923092a24aa233c467119e4b1494b42f185e20bac4fe48e98b361712473c3291755239615e830491c7189c87f48cf88ce0e3228fc8cf1509146e28d851f0c05235e08e88d691c304c483648df86fa0dec0068547073d237610081ff1a09207617c85b71039236e37f91d4919f298c53846a39922268419589a2804720f43ca88390faa008a124c2ff0d46480c16886df0491232e46589bb095e2b4a465c4a109462712464d33f244d231e4638a1f092a2872463c49717cd22fe06f82a7021d109e069844b084d048e69e8274800f001c0918480917b1bf42f5928691731c2430f48b78bd6394a426c4fd109911a62fe8468916b016c98948b3813a4362457c1610d6a4f0a455c4fb2215214e9e2825f1102214a454c7f50f42531a453c0b9004922960c8813e91434cfc845937281ff06fc8b2400788fe489c34082708003000400380fe913b091496645898b120e2a2abc5570b36166402f8024913713bc2fd88c88b4313ec92a459d8b3a16823e6c69d08c61f344114015802a3632356c0150d59056e00a815a841f00541074899802a487244bc0152951225600a94dc912700548e44891802a470a303c0150c0d223600a8b3c911700546034889802a49d2443c015249d221600a8dbc8233005408c4883802a2c22300c0150c01220600a907c90fb005483f4025802a00922b1c0150ac521ee277887a8c2f16d430b86d90d2d21ee2fd85eb0dfa1a9c464883d0d891c3659580ae8c6f04743868d58887319242638438822f18dc08b48798b6e359a43bcf2f060d06960d181a490e306d443841d58952075227cc45109f11b9e1a886e684b30a1412c48738382431a431c863192521be383886e8f0715e43c1414d8382053212bc12104ad063e06f818e816f00541118013016d21c637f89dc83ab0bd49d9411783aa045a437c2fb12c921b617d935090d30bf49da48658e024eb2431c1ff1d9921862818a5e90bf06bc84f485d864e50c20a8c15128190e4e05c839290a71ba416a47119d8607d465f40b18162421a2a7c54f10a6004c11182530e22075c0ec82210c4e4532429c24f10a52156067825290a3071490b455d8bce08822a7c54f0aba0764126885090a7153c2ae81d910a317cc11041498b6e187a009c149048a004a427cd55290e35221fbc3f708063662009c1490486004a00dc0a729a1004e00d81d7002601e42c5914c903f3984736827d1b952076a20918d21411fce0e08efe8fc306e417b84688fbf06f4a2847d79e5e12e23dfc2f90b6e11a23bdcd3b18d2319a392c1a7047d1c4600d801300f11b2e35484ef07be46e2145c2f729a50526145886f0e4a223445383370292006c0eb8013049e522c313877a864b01ac09e428b82920c9444d828b09be380a192c28b09f6229a145c7df11160524392888d049e213c0de8725111a522c2f388a706561aa48f041498fae1c9444688a70d9621bc19b87bf110e1f843cf87970e9a1e240a48897064a222c8d687f301da0a2c38841498e4a22340a484f310ca21723dfc8a70e4a2234365886f066e06cc3eb81db0f7e4d743cf874d056203b43f9888b064a225c279816e8fe71c94446850722b11efe3eb81db05ae0ab2365c7d703b61b2c16b87bf0e4a2234176885c8d97229c3ef888b0d521c94446832b113a1c2c2f5885d112206e440f8799102a140436547e18e4a2234923885c8fbf076c0ec87fe8faf227432788a111222174392888d03720bec2548b4e8ef701e4a2b47258496213c42e87250ef6006c0eb85570026093403c806b28ae436c673472590ba2284392888b03b6006c0ec8013049609344278079113a162c03585b719820c34662477b83b6193c3bd8e5b0f7f0ab4443477b85ae1efc32781db0fae221c15882ff01da222442e811b11421c94445801b0a9e155c0ec80130496213c03c806b026e1d0c3be937d17d60c3464b81f70ef6330209bc1b700d604da3ebc7bf05320a14125884f03b6006c009885d00f201ac64c47bf8496006c2a781d70aae004c03c94570ef709342e1472583b607643ff886f063a0c7c42e81d7033e1ba416a8889114e228461688908e23076c6f78e828da73b6c74181f519cd) (ReplayFast.packedGroup 6 0x1c0c76650a7836a429a8e6c64325f541b601d925e8c97192c83651c9878e54528e3c4c50a920fb400f854b086d47162a785629213077c48451858e0649720c4c15503111136247844c8fe717ec3f951798e06461254cd179244d032601b80c893530cbc8f841038d12040a446c54f1119221e9e088868c0326a417e8a988b4f17c42a788910c02169a89dd13b0a022a6a876d24b22762a2a53fd25305ee29fa71dc2fd12f1384687690389c1f113c71d45e58bca056c00a44539c1e114c7084e0f9fe63fe422f8e0e9e2734f47894e3b88aa38ea649cc9324fd470e7d78f8b08c238028decf531bea11847b951b9a6863df28acc147245d29e68ac8a79066a0cdc52b51ab85ee273a8cccbb50a022e6a8bbc2d1278222027b1cf6303ae0b328b6c405280e0e1a3d2c7a506ed3fc680b8da907ea3f827bccf7914960bcc53e4e27888e389c7f843e987ce0fa42a8801721c5459617c82f71389456e17c82f7143d3e767ce82f705fa2eca53ccb05067229e28acca9b176a0ccc59b515797420ce453a44dda25613727b6c2cd05a6076c4c64893a782224a5a0cf711ea60ff47b642e185c22d028aac48927a1454607381aaa23b0bdc351911ca287153c4444b45968a283288ec2f7223a27ea89dc5030a0e2ff2898c1b30e024772897cbfd16da0cac5cd4b61a90640d2577c6fb0cb21a62293c52715dd217642e8b6096d30ca45b45121958207845a44df3811e0872690cd211be645545094a4d949a2bf419b8b16a23f0394537511d865226ba53fc4fb09fa29fa2aac6ff0aaa0e1a88ad49d0301441627d84f5174143e68db900f2a2937be6f786f690e30cc443850dd81220fa286cc05921c5431e32082b0a17b1afc68841a382ae068a850d33f07a93de617582f9015d3a0e99f8c94998b4f9c4818436996b070c065807500ee3312658c105020e0092272c4e51969068e0d181a502aa3a0a0fcccb103fe07e47224cb1993a07cc6584f499f5a35dc2008f8a82bf057c672cf491d0207fc6724f498402081464e4ed99db239a472281fb1d013b667a4820103e63b621a9c70706a533467378f790406334284fc5470f59426601e94e88eb31d64855490983e224221cdd317267e49bc1cd41cf86ce073a464c8c91e5d3f567ea89fd05f2285a849c1c9019d3d2676381f71e9142262a7817f030200f444c5087931a4072840ce7f19c6080c7dd507f833e0254440415d833e057432582d4a0fb0ac4838c43501a941b618c80e704e9057e6648e6904063d220acc32302b231a418f415d82be057435b4f7d869a220401281ab01ce0b52738cda30355393615882bf0355056e0ad950299a70ac48b18274968b0b945a24b9999a63df41018e70897b2e5c5cd8a01174212f45cc41a998ca06a487c8e4ca0d7036c08550498c7a19b2515ca2b29c2158a693c0391a4d408e46a902305d60bcc5055023a04602ba5fdcbfb173d40ae01f94f29afb1a146be4ec99d9239ac0fb8f58a04f07ec1008e46a0470bf417c89cc896712cc6a44bef97de3db280fc34b0355206e370881aa03b0b4c90f82d4a00f0b0c183500591020c1a7f5c5470aa619b27edc2fd05ee29f27eac2fd05ee2e1a7e6d00f09713f161f590d49f7b0a7c3014fb78a9e00927d8c6351d553e967548d4907f63a6a7ced223140d3e6e68781ff1d513e1e7c393269f33023c0124f8787f641c2759cf2f26e6489a652ceb3040a32927bac1290d12097c16a49af8d4626ba682c63d0c8e0ac2649cd0519260a4c7124f63931a0b427b0cfe72356382a7a7c4af16453cb64c682d49e17270456b8ae09df31c0c34f4ecd8e0a1bec60a4ec381aa279a71dc4531c753ab62cc94e09d171ad49a94e8395d61ada728c5a70ac5368e00b8da29c9b146c1d14e3793ea44a26cbc05903d1360e4c686f698e3360c63883b71b2d37161a786f70d123712717c48927d9360e6c18d8f076231ba003d0bd000d389e22e8a129be7284c2308d208d5f176435785629bdf37cc34285629afb0e542d34b41968235f45d94dcf8376246a5fdca8f17f64ccc6014dc5869e16748784dbd9b661a546dd4db1889611846d84d3981ca44a269acd311a72112469a4db99ad21a3c6b64db797f6300c27f8a8e9b6b118422f8ff288a7115c22c84531ffd0e7e2ce839e931b1a1c341856291d7263447545e18bc21bda6d1c01f0255367e1448d5e9b3b3a346e7845d1d61364688b86f69b1b505c4ab4d8b8c8e19da6bec2e9140d35d604580bc99bb35d466e8fc10d263eda66ec6910d2a3ee21d4cf8b1f560ea47cc476b8ed63f3467a83a919fd0e761ce8cdd1f0d31de6da8c771b1535e68439373261935d67a68f490d1e3d126b5d09121a935662d191d29a77077c0f8864705962bac2b14ce799ce3e2a682cc931b9533e6393830899bb3e6c1db8cdc98db31b47d74ce79f520fc47ce4ccd857a4ae2662c899035524de06f802481e303c449b891501ee244249bc0f301ea24ba078c92112ae03c449b44ab895602ba660c0910355325e04a802499270a4414a8eaa992321f42404c6d853a3802634c64704e1134e26981a498b752241ac431b86360872619c6270b9109ee619829104f6379a619cdf5050e3c5a0b4cea502d23522616cd5503e63592607c1590049301e2bd908c97cf52149d047c18f8247a25b8c889019d22a64549340969f))) (q (q (ReplayFast.packedGroup 6 0x23fe1868b6e8a7b3a842248eaa8a3b176c127840a8217153c18383090a7a0e44a1e40918a9e01dc03a80cd0196056c18383090722009404881291ac635ec28e93e70561024603b80750a9e032c066830907220094183815b05ae042c15882bf04be10d40d5851d0122179c127876f0a1e090c47f83cb1426339c2f2c06114d62acc2fe85e491ff0f442c192aa8bcb44b453288ff0e0616dc0d791831b0a2e5a2ebcddb1c4207dc6e5448b9ad6088221cc1f71dc90e4606d80e30561096e773900303ee3a520aecbfd09162fc20adc15d078a096c93486df048601dc815815b0612014c2a782210bca435212dc15b02ba10e41298221042e084c81583c5078e0c1c1848253045a175c02991451e423a4c13b82b5074a0e441528c1d134e428c8ea86110eaa1dcc6c1817d04b629ac2f585b714da2eea12dc25b080234ba6c1ce4304b629ac2db912c84b73c6c12d8f8c934f071c0bd9141033e412a1c8c54f0b0e0ac41318563072235aa0adc15d08720f14029821f134e01dc12181dd24d2501499f86e10196153c06683071efa007c184810b02b515d67538e611d423aac2db857482b7153c7be8d830bb6056ca908e4c9b07153c83f851d0a1d35662598d219c864fd24d3c21f08720f1c1e2902b00a6094c0a59145134d325e5368a7c934f0c2413b8307074a269c690823f0c12196ca908c969a4328ac1848277060e02ec878873d1e5e0a9464bc4b327ea3fbc721845508ae513c6f149a7a5aa326a308cd31215505760ae83c52056014c30880cb019a01dc12183070a9e088429e92628c2310e481583c702ba35641848307078a094c110821724be175e7978d2115310b1e88c859c846f390c6a483ff1d49057611b824300ee0334065854f043e0f1c21c8d5906120c1c1e2902b00a60e1416b80610e2a28ac0ae86ef0bae3df48e991ff0c22103483f8c9705aa14745e782a320e2143c7f88861134d057651580770a9e057446493cf0162176c846952102b60ac40d5831d01b6220c16383e51b21057615f80e3058206ac0128aeb02ba1bda11bc053228a10e46ac8309060e0f141d282d7046d1ac630793fc846f094c111814b043e179c13b902b00a628ac11b823f0c1217d4307865b2a420e8c09486b11b06199c0d581ad1d9e38726c1cf0d1b051ac67e884b2846f1c541298223029640ac03080a10342066c11b80bb1b8a05ec39e86e90a22474c6c1924b1e1a36dc8cc86b113093566184830700a6356499f94fb048645141108c9b23a754847ccc71515d53bd61bc908a8a7b0afc0718f99035510e6127814b06120c1c1e383c51dea14f438781970332091499f843923a608849f8862c9fa3390c7f38fd11e0e1f9c7054ef580a6093c8a2814b06120c1c1e383c52056091499f927b103646ec110927d054a0b540cf8ef521a949f6158825f242549ee122933f0a9e188c31485ef0be2341454c856307221cf4301947ea4274b3486a501787fe51b2786d4791c39360e7528e1f202e3c343f3904088730f1429e8199035a071c387921300a6093c8a28f210296153c1848277060e0f1c8158385074a0b5c0308623048a17bc2f8933f153226346c182d50872132c15280d5134e12cc7219275a8d251824d3ca87151e3f644d3526d833e544a73ace7521a9498e464925f8c0638428aed08b22b9459e14b92dea2a3151c8b349c9939202ba7a8c7db096d389e28788269afb21f424183c5090d038e07191509ac742941e2925a96ab0b945aa4d619afa355e53786ad0ded3486152858694273484509845f1c4d0fc62008d5681af3d4406b8d6107e2358a4e4c2fd139149762548df8977f4c942ac8e748c6f2efc5078bc30c6e2dfa269c4d3223d49569fd8643203f039c071901f04dd494e05785bb0b6e2c522eec5dd07d9491e385801aa3ab3a243968d48a3574d2492391d48bc328ac8da45dd8bba1782219c4c508650fe66c383f91fa145ae0e191629f830a1414c8e609f6704f40dd916a9c3751dc7f142f185e246ac57e460b9c364abc30580b09f270bec9e346f3882e105491e819b034e1bca740c745026d272617389c89457151c96b46218c4228aa372d13522821b9498c4d619ea23582698c03b1a61381e2dd85b9176d109e7038e811f823ecc7c985e9257e109a927c6a92261491e9a4930f08ba419a6c1c34d1b05325e0a88899192d490e17b82df13dd48e691e8d6a9ebb40547218f590d1e3d72917d37f0c0535ee6bd925a9dd73b746aa83f51dd537f63818dfca45b132c37b52239ab2526c37b5221862a306e60d8274a43b12dc8568f2524b51d463a98750a42f23e4a88463b8c762eea719cff51c6611848304d27806a349a698c033006e34c290ac1551be5457e8af92cca41b0de4a8c92cca40719f408d9366a2bf54648af48f98aa623e2826c443209947c60e191e3834605ea5abc33716ad47860ec80eb253e08640124a6594ca2a441958a74a3bb2a2c5438497134d476e2dc85bb1539181e303841aa3ab400c22f8ffaa3a7097c19086e9203944ce4c688928ceb156433a4f21802244ca6f5cf21052e0a046f54f219e420a1c70347b1a28e1ec22d3c2bd0c8e169a3d8c14b007a01e444987b12685240614b890091af125c46b402389d6008a107c54f041d11360dc844ca1f30f1c87c4db588b236d2481c64d1205008638380209d9b) (ReplayFast.packedGroup 6 0x3fd20adc9af192e156c5338a93065629da042cb870b6e2e12004c009010a4a6c1848009054a0c1c04280810486058c0ad82211fd602048da8f2f09724abc93486e321aa54148484163810a12ec24f8e11001202140adc0810123093c96a400986120c1c0428081019a032c5e5934529020b5c004803d0546220c96191b91e5e1b849a29481179600f4012805301da020412785c90486426425c848d10a6055c8a0815b01222f9a0adc081049e018431b815b1dad00261848009056102c62a88fc480130c24183808505ae0b0415f82bd270e02041219345001200fc048c38129821524904400981024e1c121800924260882004c081019603340d58263270e093c2e4824317964d142f38009012249a4a0281dd0dc6058c26484cd214a0354058860b0bca2f9c1cf4091893e020412785c917964d1488a949d09a215c41e694831f75002625c84650102032c06681ab04ee093c2e48bcb268a00240c084d1079a02441d48473084e139c8ed43cd879a29946258ba089a3284c26883f8873f2ef45e38bc516fe17ec40e40098976020406580cd035609dc12785c90a5e0024a9484c9099a51d42e48a6b134e16e470d400995d612e404080cb019a06ac13b824f0b9202fc5e5934527ce058c35b848726ae05948f8839f00fe507ca8080270aca51d42e489a7096618443ae873f0e4a175c080800901a624046d2472586ea3d8237ac33506662a12163c2c7074119b66828cd28c834ba45bf462d866e44c22dfcb5b065e2ed2270caf129662c5a248c12327cd0fbe1f783f882b7056c4fe8b8517122e0c37e84f71f65056e0ad92e909c213dc5e9415b96ca0cac5ec40919cf6390ca3040858122093c042815b060e0c241528491043e18b42df9291007e206c9a180788b7f087c1e885bd0b7e18ac312863d22724352316c21f06120a941838245049e052c089881b23764d0c32084b70e1e18b491193f11a960b52320cd631e5e19048da85470cd9124604280910442122e2c086230c524122048c085091601dc0ad80910eea1242372ca6b0b6e29b2248d21707a102460ad848b0196033403b8307010a0c2415286e5048601d404886f5043e124237ac54f22be024ca8286ef2371024606680cb058a401c04881aa8dcb088496a8084850f3c741438e00891702140ad854f0296094c91e830709161b9410f822f045a35ac948803f0b0a2acc8028a288dcb153c0a58f2104a60c2415283070442160430683d1007e01e480280b700a247aa306c8e322924efc392926e89170f2c042815b04a648f4245821f1ad5122e96a8220810b021418441e78532509a085cc6d1cf50216042815b02160c1c91381291ac60f2c24581e71e420914481843721aa131442241e7860e489c08983cb0b0e358c9c08f210a9e094c38a81290d12183416a823503ce355a306c689057a098c3068d6089170c1c042810b02b6489c089888d060e021408586890f62056c91383cb0226052c129923d0e7a326c2598e1b03ee3baa1e6cb7314c9042e372810b0c56189c1e783cd02b61bd484b819b2196122a37ac6e50216189c1e783cd24bd042e372808502b623fc59c810a87ef265c195896882170c1c40d87b10296153c16b806117f600fc1e5807911020144903901d044222749f8862d0df21c3c37a88eb111e0fdc085488f99ce438444788c699cf211ca1694d097f7052c1e890d517f61c3c25b4bfb8c5a42dc9f0489d84420ac412f889c9673091437248ff8dca02140ad888d8c52188c183854f0bde17c44c687b10b4f169c1584885a8b6514a1fccff1202e0fe2372c08502b61b941e68615110a094c91e814b1f8922163b786e582b60214129923d060e3c840a5854f11fe223401f83cb00f2220405b805114522214559854907d60c1c5148f2122521b9416b80610dea0e4459c8bfb196b36ac80c83fb20852fee5fd85b721ed2fee5ff8be3248e262259ccb3917f607dc7d24bfb97f641542208e3e97f710fc22c8e2a96733bcc21f84591bb9221610f8583110922360ad808504a648f44468b392122088259cc88d21a92216442823e911b056c0428253247a0c1c13b814b074a087c4468c9b05621cf421a89a7896634842598edf03ee386a47fc08502b6269c47f83cb04a648f40a58603255615241f586f49567221411f8217131a394247fc15b11fd269e0ad808504a60c1c10f888d05620b0438a8aeb0be6160c47fc4b707a12236790814b0a9e00f48a382a3110202dc8f5440b95d6102a430d1350aeb00f40bc8177155115c65fd85b7217114f64308a8a8a3b48140124491879643521c8c3910922123c24e8a008923282c2488b9e87232ea450184a9172d042e778904303ee3aa2042c085061102460cf82d5045a42ec8da40858122153c042807700ea0334065815b0722009404781ab02160c1c09480cb0126105c28e84b70c061bd228ec1dd079635aa12ccfb11cc1042e06680cb012201dc03a810a81230884042c21f00ee01d42a780cd0196024410780db004a021444691a7113232d40b2824f017e056c1d280950bb614741e88b3904ee0a8c18e8307056a04a416184b7086617cc41a85651d3a101c12c8e7b0e5235fc0fb8d5084b315c412c853d25be1ca43aa8d951aaa1c648fe457184b2390c730857511fe396212ccd530e523a1474a8e5f1cae391c8fe857104b1)) (q (ReplayFast.packedGroup 6 0xd6c33a876f1d9a00746db90a11e5d36de6dc8d5b1b27020c50948f784820d741ad83490816087c18288f71b6e1dbc6c9876f03b936de18284b709761a246db8f2f15d636e4509925b0106037c8ff900b143936e66dc93e69ab70604805925891ef0c14120840b1ab623dc6c98ab3956613926adc24b04820c141ae835b0692102c24484b71b6e1dbc43f8cb728ae1b046be8d5b07fe376257bc675226d07760ee84e48d572ccc4ae8a5916761aac57b41dd83ba32da00ec9e716462a94592801d12ad364e99f82bd07ae38bc6c94db99a7a41ea00ec01d268136de99f82bd24b615140708083021e05fc0ab8f19001a3ddc88f487f97fa262c56a8c03180216dc43f4d599ab239e2325c1eb1b2e192c4844d7d995a3afc0fe8e549ab3116c2218eae993332b41428c9888174b542054b4f813a030a57dd18d0c351c965808957164a29443ef809d1c2919b66e9829b1d7d178633a850f1a7a09ba205c009081643ec00482410bc2102c52384b5079e0f14004824b0e4a546c9768f21074a09041ae835b15f619b46ac8dcd069210d471b881b090919b641385db08664c040bd8dcd0cd92bee205800904961c94a8d8d7c90c319d45a7850e8e4b00241ae824b0692102c413830510c2209c1258f21043e0ac41a4872515f634f42874db1806a35226cdcfc12801364e6c98d9b050a398a6cdcf3905023ada6c9cfb91e3e0a2473e440b88160022378c6e90dde1bc46f74d918bb6540a6c2d01f04e1159691e907917a5102e20583a522f9102e523840b0aca1ec617f80088acb0024338821f081609041258f210aca4bb40a5835b1b0a0904125834d0ede1ec437283d107f21bd4846873d081e03542a5947d1a7136161258d7da5da042a5a7cd3d04e5159625b85651ac604a434485e11a7a3a7a523d17d0011102e004840b22f921362228fe88eef2d3c94f46f5954a29445928b23109a255a336cb29154a2944592877712ad102e004854f06920d6c125866d081624c48a2814b226a0684029815707a215ec47188f90b2e181c917873d28fd102e1ae86f511c6165c20546f58cda0904944824b06b60c1413b8f2102961bd46be8a4702f6055c20c8d589afb4b5406a4c298b3a158a205c34908151bd610f8d908cdb0d74125835b0692153c1e283cf096e3c840a5866d110600f489a81a102ee055c6148a6f0dea10da614c54f1afa1bbc20d86818e7a0fe2336c24b1e420c1425b835d06b60d246c2817b02ae067c6c484870dde1a04614866c9b0b0c141258f21043e36146c8cd891a7a4a7c1588581254936269f390c7086d36161828d8525aa0ac26c2c30504ee090494482a51b9a291e9fa85d728ea390c7248a471a9134d62db8fec8217042c0f38eab0536372a680c2f91359302609486891812496a4e8c0af13a20bec57f4aa395462ae417a89b4998b456c5c982fd198931ee22583f30802366a637d11b19ea100c6374c7783fe081475c4c71a8d6454c71584491c25285e68090111f9e0ec480147c19a6a36c46ea8d92852b3a741fc427f960a2c2c5258aff0f822a8a13ec27d052a09fc6f2427d9c1209f4791490d921a086c50b4c3fa53e1ad49f34b1381162c4a50bc90d142d20de06f8a1c8ed71dac6388403080220da1b0cc7706c231ec1d98c6e86c30ed41dc8d8e85c71bec61f42bb86c20aec1714d83a066112c7114b3fa2521fda4f0d36b1f0a1b047bf42df85be0bdc1728b3e85bf27c416f89e0999754642854127824e332a678c40119e10fde1fb8974999702e4a094a4da82a4bd449944d189a229321b0cf5906c2332a046c08d07d935fe0d3907e9af702340d54d73a48234f4a524d6d9cba35cc7ca84031f211e4623a87909ac3403c25b4d578362249a6a8c1bf036a24426a5ca33147a12545214d2f9eb2332c1018e6a9a43091499f4ce989fa211a673d49514020bf45cf4cd199a20bdc71d4cd192360be44954cc5a2b627fa10dc21b0ac529b6156928d056527ee00683a0935f02bc25084a913b11a8e35189af141a0ca44fd460b94da182a652cccf026237d25a2d2431689223e48490d8911b223c4464c97877233a2635cc6b1ada080c6a04c6d8faa4dec1c283d8989746fc8534c0989a606aa5fdc41b017246ca5f7c57f22912f4e3078b7296930b9417e8b48977b3344514cca5040228a25b9c0bb047d285e8f9856293cb27941738a1696cb0034a7a4b5b931a0b3a47ac8f521fd2ce650a85b7142d2cc6598929e966f3d3422a8f3e95eb038c13a4af180d606dc8bd4ab387b6127a4f4c2e713d119ae60b849d181119960fa8ec68a7f19ac29f86649527535c872930494ef36e46b84a679ede333c1018e6c94cb0a647a14a2983fe34624e7c6d72305269e7688e7692d301648d948ff91aa285c17989ce91d7429483c847f0902168c9ac48c7853e07a499f81eb024e538244ec5fd23ad223e87e8e7d051e3ada446ce6f1e8a0a647bd485381c609ca40ecbef1ea5206e20a84170dde48ca3d8c6e50a211c963d982750deb152ca0f46e5a2c2060235bca6b0dca16dc3054641a8a20d649fc8c128c6f2bd41958b368c17325c5af833117751796a058c0f063915960948cc51ac5130626091571601134637a8b89067229c21d4c64117850026004834d060d0e062208fd307f6362212dce0f08a50776227845104b5058e7708e8d03ee) (ReplayFast.packedGroup 6 0x209c0138308888b3bf45e98252804f0774013840b087b0a8c21dc985060d077600e88270816153c10f843b0af60c1c8a493bf0c2a077221dc01d043e0c7c01383cd08162a7c840439da7a64dea013c01d104e009a054d4bf0875009e00e840b043e009c1ce80a91b7207b60f6843c81530a8c47b825f20fa02a48819226873b0e746dc8d92873b0a8c47b826104be098c5099129096a11cc2e491ab0d6e0e743204027804e0c22054c0a90f0e1adc26a844f08a2400a054ca250d6e416483384551ff5009e158821f004e11140f6878709f21a8c0f683070c161adc25480a909ab418422d8ff4888b10f451284f90d460c1c30586b709524164054c57b294223e42e49149153244aa013c0270152056a21dcfed088a400a18fc31f10b20c720adc5010a0613a454b40a9860e087c69e8027003a102c2a782d709aa53dc05484b902b615ec8a493bf03bb263416a81a7287e07720adc53d02b649e41018d5882b7182c53586a30d6e1c0c1ea83850ab6056c28288e716e902a625a8f2f24b6172499f8243015249e428191db087513561588b65147a087c69e840b096a11cc79785c909a917965b48b8889ab28ac871824301520e761ce843b8a02140c54240a98d6e18dc692845b19e5009e183843b05622d9413b854f043e0ad457b80a90ede196c35b830b0bca009c2df856d215613543aa877329d63ca42248f348b7f3aec6df8e8e89ab3cec3b0905288770c1c10f8d3d05624f5c00e840b0b7e344c05486b709aa1b7c32d843b21fd196e8338ffb0892413a26ac21f1a7a1adc30594f708161354351806b069a0b5c39e8efd04a6196c81f82c50dee1be491e83850c6e156c25a878b132502a60548fbe8c6f1a8c038806b11e516fe1588b6527ae28ac33a912b25323cbc871923d0d0114f668a8ced088a33da21dc6ed2316094a193cb2309fa29420f6c43b03da116c42641ed887641347fc401d803a21fa0eec23f04a5073631b85bf066a0c9c5bb415d95f6514200ec15d03ba0074151818121d905be8e0853c803b07740ae81cd003a087c15890ed020a041c78c854f060e1c540f6816e86df283c035897c83bb05740e681dd0546114c22d844f297507760ae81cd003a087c1588771020a041c10f801d039a05743b88f190a9e0c1c38a81ed09ea0074183821f039a05743b88f6508160dbc93788e303b90dbe00e83070c060d3438a80ed039a057416b82c515d6466428093e506de3d9ca9241ed869a429434492271e5e01740f680251132133c04a47718f0e13d43b847878f0e113c2288f968f0f3ee422d8f8e82df180ca41415d803a0c243c381cd003a102c10f82d704ee2a2c0ae816503020a8c3ff912f13ee0b5c534415d881607343c38277151600740ae816f079912f6852860282df097c183415d979e087c16b82b101da0f340b78d3d09f20c7c18e86e9033e120c25e92e902ba0cdc8ee4a8b9f6a338c73f8f91076a390a0b7cb9b17f22a2ca28870b0f3e24143a68b6d1a7a2fcc5fe833702dd18de31b8b0493ef345c6d98f111fe63ac49748f37010e15e4186872900d627c23c3c787039a27da51ec675225527de7b2840b13ee127c301913d21fe0f6a4fbcd171d6228f40fa857b13ed29a64238bd6947b345c758820320b11e1e10f81cd087a13e4512801d0816179c3c38a6b0d46128c68b8eb10406512a3c3c21f039a10f427c8a25003a29a227ccd3d27ce1e1a21ecfa109f23ffc21e9052944b3ed47df84551f2127de8a48ef6932f13d42818a568f0f0c7c18e864926d1190671a8e0487ef17f472942a18b6e186a11bc5b721a507361508997069a073478c8181046e0074205854f043e13d41848105020e0a8c25b87150d123cbc3c3825303ca08d40128899012a133c192d02f208211247f042a1839a06040768a2b046e122400e840b043e0b5c18482a321fe1ffc1508787029a0dbc512864121021e6c19583f70e8a0c944fb42a1a3322ed45d88bb30b6e0a82512c50106dd265e00e8306839b102c00e823714560c1c1a68309096e12ec38a90ff132e13d465b8c9b27ae2d940e649979456102c00e8307061243fc38a84bb096e0d344cb93d716ca0a8c79781cda1c6090c11a8233039a30241c78680932f4e1c64d8a6928ad0dbe51e8c15132e01ac1b7477194d234f4276c4ed153613ac54a464b8b6e46122b8d2cf0c9508de00e8307096e12ec1d2887f04ee122416b86750ede15c40c080ed05463cbc11b82432a4a4cfc0ab913724b508de3b8823723f244147f045718ae243b47fd8e431d7126169c38c9b079a515a43fc01d06111e1e63295248ee32e6c5fe8985144a1c040358786803b102c1ad835d003a0bfc3b8887e95c73a5467b81f51dcd21fe120887e956733bc77081f51d1921fe1a4876f1566068e0f58d9703d2167c2d1864b0aa6068c006801928791dc600e82ff04820d74125835b0692102c25b84d310fe1dbc65b850109ea2b8c5a88997182a1dc460b48f785461ddc509487f86920d6c1ae8241003a0bfc25b84d309760e9424482770496102c3b7887f28ae32dc3608d7d1c863762269d33f03d6365c2cf85a3033e06842698486803b092c12088f7015e102c6db801d060a02bc3b781dd267e0b0c16283d7244e50e48aa92532986418200ecb23164a1c2400e4db78496090447b840b043e0c1425b84bb015e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ce29881df03e212d41ea88d70d6202cc471c52f2459235e8ae83d4821f043c06e817e914f00bc01c8c7e8bab0dac5b244ed8cea28ac2c085d5283e10720b7d1c109da05ba05cc417082a02e47bb48a180d62702445c4c10a4e13e450945e58342066c0bd4319857e0b0418c81a50355135626a888a8a3f147c2f28b5706160cc428f4897970a2f7419b8a8291170a6442ecd2503ea3c0226ac2990817080c0fb8cbc850b102c26a8285193239040fe8e648dcf07dc64042838506372a293c52714921b9c42e48899f56337c1018e7a90ff15ec47445278dce149c52448778532390a3fec5fd0ff921ce0a88cd290b33b3437f8709183102d605a88a690ab4a5429f484d9da607d466d480f9e2641ea3ebc4e31746235c502401da5aa00723b0c82709751bb612583088817515c26a8d7c81fb17f407e41a38de2120a06acd9b1f3d007600e80d5060900763eb801d03460354205821f0dda172424693ef0346087c06a801d0dda1234949903a803b035400e848584820c221b5c17902ee06aa00ec1a30972068c2e480d5003a102c10f81290d12203c298852f0ec2092c1b585090cea12141b091370832121c450914c890b19d4344834d15d605ec8b1902123c606847b38273090a105c4508f2e86d71724041836b08770e8c986436ba52610ec243933f06d510ee27c8db90a8a4a0c7d7436b86d610ea407c4bb0347068c3ebc2410ec30354184473d9e5e36e485246ed820613e48524681852e0a6470b452b96162cbc22689de873f24544a9844d12b10d860078b2683471dbc1b040d5881603541a4835b06ba090417f839f0b9214ac0d184e5212e127a295c39f01aa102c120835b05fe0d741a484b909a614aa264ce9d09921cf2295c5c92299140e30184e4899320d49eb439f8ede0e7a1d4ce891dba07d467543a3a67e45321cfc0d504820d8620583d5267e102c8a640d58752172400e83a307520e7c06a840b043e179c33a8a2b04ee137c16b84c902ca140c0e3850902a2213421b836127de4dc49c88027010e1ca40378d0719d64acc68644c98a1e34f41e693f308750e7e1d483a301aa0074205854f043e1d842f38a2b0a22143c8498efd1a7a4f741e6852b073d0ea637683a38746172406a8277003a137c205854f043e179c16b868114561d841298223069e0ea42988509109a4c349b89391269649cc01390ab0fae1d54158913f0ed243bc20c880f09924fd2426c25316fe2f045e4897d037a320c195914d16c608cc90c89648753094c1a7848909be153c1d4930d269645343eb8c9b20f11a061d185c901aa007426f840b043e179c16b850f1a7a0f349fb8a8116fe2f249278b6288772a045e28bc712fa02742db8daa874728ac87f801d0746102c1ea8681056243bc8a643a381aa102c3b783a308751d860e180cf912e033a2abc09510f911162bb92a7215508f65058a43066e26b206ac5570b92215411e801d0816087c2228761056203549f39523093e1392222c5c90a22143c2228d3d109a2be427486b71c65213618385c905464f5c759884c8ec31d8424684e490ab00742ab81df03e208f42a7821f060e326c16187d716ca4f5c86486751456143c8718d3d10aa31f445092e111d52156913923d109b123439e8fef180a1adc7fa47d782f205dc32d81aa899340641db8d02847b155c00e840b043e08f43c385c9099212e4239836a89931e1c15880430b921f5c15f82c1097612e4298852f088a121c9f38a2b09911f5e3bb8dcc89930c1c25c834d04c20afc160925b15d64ee426484c703561bdc05b93e2847b155c00e840b043e08f43408726847b172411e82b119361ddc320cc85110a080c638423d83be07c418384bb09722d9409486890a6214bc575823d24b654ac32088a0847b28ac28790e30992131c11e478785461dc63eb83068ec30a8c43b46f989d213922abc5570ddb102c31bc8f507b5155e205801d0aae1a0415883071936098c1308637086a321476f876f03fa31c231bc40b0086153c10f84b5222a094c5a1888b07aa11cc31b46818a9e087c0bc8177020e0c1c1a6865b035604a4161907f096e20d42228e9c8cb7225c44a82528c6f221464283d521de18360fa8ede8aaf0074205854f043e0c1c1a683a300860ac464d826304c20afc306857b180e43fc9df8b4304a6319444480950aad1836021860d04a602dc28884b50a6234e46e6460d8a9e2224849851087470c1c00e840b043e0a8c5b2863704a60e8c1ea857b0c190e8e10f8511096a14c41a68a2b074643c45e9908b0586176c320d301035518de00e840b0c6e15ec87f9149287e49ba31bc2430a2212d429883d5035250fc99f926e8b7f269487f43f792ae2c045528b25037a0fda2adc9d3160222a4591453d891e12a44ea4503893e4fbc5e18b7f178a21cc4be44e98d4612a430541dd96522c04579832b03b90c660d5831910a50b566b38856804f1e0c2bb856d2005007600e802726321dbc00e882705a913561408299198e080c79e42d5804e060400e81c705aa0a8c33a8d5a85ab009c0c0801d038e05fc78c8f650816153c0e38309060e041c44c82d509723cbc0f2885485ab14ec37093a905a9114668985bf0406196a0eecb01164a52bc58c4027803a102c2a7821f03ba009c2bd9149277e209c1848307054609840218b4304a607245b84027803a) (ReplayFast.packedGroup 6 0x3dca0acc0af05b250643c582cd0e06077c61588c8824702a412981c50dc904268fc87d681af1b8437840b38a7a495c14782931cf502a6091821f02d602a406b85830cea17cca0f8109147a0d740ac873d0a8a090405785e711ce0b5c05980af10e21aac47b8f888213035c3b7812302d6090405485e7234e0424132cc93064e02ba084c3cb14ce324c46a88e71aa212241e483cb14ce324c46a82650705035e06b876f14560074091816b04820444084860084e316dc51140d78ede19d400e8123043e05ac12080a9074a13f41eb80611e42052c31b886b1a7a09c4286829f0d6e035c3018a488c6f19d413985450a221ada27ec76f0bce13f469e850d0bc20fe40a5841889fb122408588e709fa06fc4384601a1c632521c1c8d5070628ea27ec489074a239c13288d50efd09964ed889d1361048e27e816b05fe28ac00e824103d61dbc3c880a909fa19d40b582ff003a160c51e82b1043e048c13245e1a1423252299d1a7073d13f61599135056605ac120876f145632545b290e281af106430080d687af3a0c1eb439f87a20f6c029914487070e0c17e892687070bf44754327a84214cca11416b81520e0c2f08c9301520e0c2f082b30ede0e7c10f83270a2205ac03087b50c6e222c8e1416b97323de463b816a873f02bc3b7838319ba087c2938a4d14f234f428684fd12d602747bc839e8d6f0c9c31b825b11ad18de5288b23164a45cc4ab45e1810602a41c182ad234e179c2f0825f0a221dbc31b86af228e5242357cd2f18d60ffc5cc46379f3a1d446688a7f14461adc1008e7e8bc302a41c191a7105e144440e453da4ae299473645338d261a54822452184264962260c8fd07b50e7e4238a4a84fb39a47218f3e84d319d438a941f121a496208cc6af064502ce25086f4815328ac05483490e260d7c00e90ff0b0617cc57580b3060a0b143c890fa81671c4c1a4835f003a160c2f98aeb0cea28ac17f94ed0d1502a61d284bf02321dbc054902301660f2c53340b3a046020c25f821f016639a479f8df115da3d32059c527098213e43fb40a98ede046425a84bf0cea0acc15691a716ca44ac89a8253016609a412f8c9502be0b2416580a9079909a615993d7234e29b498e841904f902ce1599135096a19d48958b65234e0ab43b78ce7105e097c64a815f05920b2c054c0b3015104662f085212046289425f826902963c8410f8253073e19d4139931d083209f42c1803f283e04645a1427d8a1e035a134c5e10a42408c3b78a25097e0e9410f82690a8a42b413e80af280614f47ae8f6a84d3289429082530446087c2f09023097e153c31b8583009617cca0f85330a4e47cc0cb81a1047e09a429b45339cd237c47818f4d0fce3d02134c583283e087c1a68675145634ec119853304d2214a2f0c5212046289425f82530bc20e7e2a2839e8bc3094c10f90230cea09c413785e1003e039c98e91f3083217cc2c180d68a43289425f82b284fb14842938cdd015e09f470c426984d2218252ad1a701ad289689a91a70c6d25ae6de8a769273396c96d85270e4b3374057439f815e0e7c868893913a61c944ab4939810624e44b5809d14962964a558a4e873f020c1cf853d13a61c96035872492d703c492e8914927335c469684591ad114f629e8a251ad23d140b38df891932a8c17d89b08f172c1c17d89da8eff37d47b98e6d15da3d4a393ca99244e3334464447f813a261a142c28528ad0e561ca847e897f12fc10f801d0b06469c2f983090bca1c9c304825286531dfc3c5896b065224e225fc4bf103346c400e44bf861212fc00e91a70e4e0f243c8c3cb2299139e385835905161e6c0c88e80897f00742c185f30706087c8ba87ad002200fc25f82b10cea09d464d876f229912fe69e91f30a1e065c29b41238096500c28686750bb22a84091409582a602521c1c3830e2a087c00e8583283e17cc33a8a3d030212fc0ac85270e7a15142738fa914ae13ec52e473d94be09ba25fc715003a160c2f98a3d0562297c1834265897e34f413287ad086e05bc01f8e1f208240d48178d0b10323a9225fd2c904e905662ec834b0a42297c0ac43838e2a007402591a7280617641c185110cce05ec25b819d0f222baa1c1c01d280619d438a804b14aa17648d3821f07061444333850b002205ec25f819d060a44a457582c50e79295600e94030bb2469c38a804b043e0ac452a8a5f869a0b045754a558a22142c3bb84be94933ed482e82991d6128f68d3801c89fb138c27e8a548173422c99f80b894733e642f94a2594a6267c2268a4a941f08e40f44783a482496203dc01100f5009e01387831d2a15a474849f7816a106a4eacdff053a3e5a4d5c67d02364d92136c34b04d9235e22988d71b39265e5e285b7178d264e52f817a8337066c84b439b9e5e0e6a087c10f03010c9627a832492a30c5c41b452b815e4e74295439f873e255a497c48f124521c64ad8961125e21c44a848f39e16264c47989c493273c2c56b94108de74b34379405780ae02f243ec10710fa0daa4c2c8950bc90a1e14382970502379a4bec06b22f5256636b8efe91ef192c0574327932e0c9a47acf4f015d23ce24a84af137923ae4e089ab1bfa28e2473c0af154e295c5998dfd12b51a6e382869a91af38c4576905c8d630a8ca8c4451838e07c60bf900b1be502a635b80a908a1)) (q (ReplayFast.packedGroup 6 0x21ce1d38cfc858b0b140f548718c6a1112435c4bb1a31218686f82031a8d21662dc8c1887374cfc1cd46c18bd6418c360905a903f13bc5fb8a888fef275473c437183860dc2095c5830039016e02d812a87630ec46ca47e7896e4ffc25d447788ee34e23edcb250bd62ca23ebc8f922dd1ece8a1836a8f232c5c2f58b148f171b5434c47838b3a0e8218dcc8d1df1069610081ff19e5023e04781a50bc60c6a3bfc3fb20311cf6a3289968e771f6c856405d83ae017401247279a1e3aa410190428233153c08c471b849e172237ccf5707c237ea0b5c16b17311bd607183150f651bc62c29320890f035c24346e5852e390a35bcc351a0d1abe64c82810532331a13dc27b103d1ab60f98ee285270aec6508293142d1aae26690dc8ad315a41aa82991a8d1a1663e823f17a64faa2b4cf871b010ff62b48d8f1b820ff46dd45698ad240041ff90648ad3100c2008ffa8acf15b42b485671d811a0e2da8d66810b381c0424283850e39841418e7a8b4f4b6c293414d829a169a325c14d0c9606dc4ba465b835e355a325c14d0b4e281a31bc71b0e75185e71e84011a6d18066f084011a51001e91380068bc335246d7829d1a6516fe0dc81bd1241169e0df8dce84db09b4634458995d630a22abd3091345111e2238f548a7b0ef420b45038df61b120b8c6fb070503060de817101810c7618e92db181d12fe10e8df3011639c2245d0ed249644ea21ec1bf22d90c9e19380b3015d0e8e11c8d74869b1a8c035832881fb03f412692d5091603f607e834d01fa12fc12285f10c4e0e8c955933f0bde18a4004830707b61c9c8d3843d2282140a21ec309060e4e1c1588009087a1be4a2b43a3874614f412692d48a7b0e8c245c24d01290e8e07e83a3069b0c1c1a6848b25a90e8e07e854f097e18a42f885ef0c46189c29e8307069a26341d191a7077a169a1d1c0fd097e0914004862707460f5229ec30901f914ce81682b28a5707ec75340fd81fa1436313876e81fb03f42c0850d0c5209343119049069a20bc620450da5aa03f227eca6709fa34341008ca289fb08140ff8ea684cb0c3c25982011c3505ae63b8d1d0402329a07ec0fd05660ab406f854f234e02542f882450bde093431185e1073e0f148a3814b007a27dc89983eb02d503f633880fd0c4e13f4299826489fb03f43138245049a408c27e91a725da178227ec3a50efe0f2c1e48a6689d3342c75282032079096e244825a89bb153c4c240dd81ba543a26cc08f2441113617d844c89a7015450743958d0a0e52264c52310b1076e0ed893682770ba409d43f7874a35e21e6c3650b1107663818616802b076400a4383893a3d6a192cc93266e396a168c4e907990b2e0cf81a70aad0a3e63a82031b5509c61a4835d0482134a134c89902fd07766bf82d0839b3bd45e94159826604d4643412583763542084cd911af61062054c9af11ea274a04ac095147a02a407e84bf038a0bfc33a8872812b042404a80a901fa0acc0e3815106be153c10f865b04a60acc0838a2b0cea29b492089650dd64d645a140958152042407e82b3055a041c0e3815106be153c10f865b04a6025426485db1ece183c48740959afe02548f680248247154c34181248213042407e80a9234e041c2a7867502464bf412086e10dbe087c920876f14da05646bf82d3267e4be20acc1c50692176c7b3817f15520f6c25b921d267e2332091c675021203f405491a7020a041c10f812304a607340ac908c839b3d9478c854f012a00940e691ed14d90736156825f02d720bc18741598a923d9433a92d3055a1c5451591a7020a3d9c0ac8a6d02d613641698235099e20747ce832519cd05ae74e91170c1e2dcc16586f682b3097c9208d3d1ae61bac20c81cd16e5048e10f867501fa4b4c08480a9234e0414083854f02ee142c69e8a6d024615ec12980b70aea0daca2a83da824719d4515908d14721ab434484dc82130acc07ec0fd003a160c2f985d9097e0d24084871315d616fc18287ad058a00fc8a64109815203f425f81c5147a1b9207ec12301fa19d451580a9043e042497e82410dc21b7c3b7924124b204940f594908213087c059812301fa19d405482530212071c0b5883502b220d40e3817f1b2229520acc76f069e179c8d3857506c210640ac83da82d71ffc0aa9241266e1ba4375816a8213094c3b7834f016602bc09180fd0cea28ac0548ecd03ba496408491a704d2055c40e81790aea325402c81ee84d3142c40e41cd802e07ba084c0af215a2cac0848157039a3d9426c82d0839b15d425b8bbc821342b4076850b1eca0b348a38b9902be04240e641dd8ede087c515854f0ffe05549208d3d04d21bac2c1850b1e3208fc8a386ae82d7243c0d39228824703f4054812302d60904811416b843e19d4515902325fa1b8436f89c90f060492091c0a90cea03f472d9259043e490436f92fd204503f664980a90bce03f412090230ede048c0e39529227e458c20c80af064e05660b5908b03b9048e07e876f0482408c054818109be324c05785e702b2337409181cd108e4654138895282b33b34649818109be179c2448159051e2ccc0e694bc851f4654325852482b30604091d31d0a1503f6054926d192619d42f38123038e0d7c8b1902104e605641fb80af02d63dac25489cd1362276c4ef89cb065603f20b5c4b50a56) (ReplayFast.packedGroup 6 0x16264028848800b0ebc002457b857a4732008d1c70f5a003c0088bbe8a73034431a8a348a3b10fc3344005826211642f4829d0009124607582bd0c9a1242276d529224910a63bf8daa831f063c6c540e38bbe038a136c6ef04d9015602a842889b30dcc473448d8c960536291814c836b06d432d43a380aa0e8a073c0e709b110b60098080825717c409544218802360a209c351223909a62a7826885e30bc429c43ef8ede49221f4c7030dfa2f7a1dcc1af036206cc48d43b1818e435c45c434f8d5a3a421a5c24d00110c7613b8308863331d41d88daa861f15ec51585c0859331d467583f51a050abe63e8bd329721a120ebc1d716aa290a0ebc2fd05ce27ba0e6d13503ae073404081dd81fa08820e6c21f039a45c442241d7839a45c41278845039a00f403a807f00a63c642a784ed039a01d40e1817f02ae4d148b883ee839b153c0bb8179039a23ac03a8bcb268a30f444141cd849e02040a58575069e0d2c07e8221189e08720c2c07501f9048e4f08f4d1e8e1af47a5412188260f42081d0271d91038e1188594819b040c18240cb8c660f3203ac8d700e901de323831880eb01d40918013292101d60e68075019a032c12191b50b46154c2a885472512092c94581d7024601dc1d2818501c60c748568f6322ee04840ee83b9121e0abc8a88b3f0a4e09f2157c5a71e29077603b8243213e46d2071c1d701c6108428e8852830b01dc12191b5213e0334121928900ee01d4065928b02460614210830e830b090c8da81851fd60aba0c2c0cd048646d40e68013267e0f4403a8caf00ee075c94485a303ba221c94581850196106c25b906b04d214241f441cd819a090c8da92892516032c03a8077217606ac16481cd0486032c03a821f195e4cfc20d8d6b019a090c94481d700ee032c9458075236a42ec0d588810592092c00983cb22a225ac49c442183ae038c1648cc100490b3e27a8e4e84af475410090a28247092c16b80cd00ea01dc965882f2046048c12191b50b46221c00f8feb0919083e0d79250839b08b48da8feb055906169cd873a8247153c811882f05ae01d403b8257004a502c091818505ee0bf45af418593f20be44f8412380ee0b5c417902304ae01d42a78025201e093c3a880130686048c38185b705fa0be49408c5f14061aa433d818519ce0e4432b87fa830b0be417e85fb0bfa33144da908b07ca0732091c63b0486093c3a886fd105e408c03b82d704ae01d42a780252816403c06681230c422ea455c85fd030a182c10790892256137c67383910bd6393c7ce8509175e1084420842d265e1f8a0c2c24f0ea2188455c85fd00ea03340c28c8909be141c8448a7c830b0b5c417900f1752145c354824f0ea21bf4066883d10661fc43c492850cf20b3c12a91ad211e0c4453e8baf030a1622310c6a9049e1d4437e82d7105e403c17b9165065628c42fe85170c4220cc41f8789250a1e8433c8357059e06148e846e98a023222310c2f7019a01d431084df211226b42828ce68c43093c3a8832b19111626844850909be0e1c7ce412384c6048a246c2ad056632e416487b3211110b60fd82011c950b1637486e112120b12136c6e1058209b20d1c3df232643948bc419d848603f206bc70f212e06740cc91410a9e12342f885ef0346035c310850f085a131c2c4499780260f1c040499381fa020245ac24100110ee645a89dd033e264a089c01302250ede1db8d2519ee0ecc68d43b787720ed41db90608773400c1dc8ff88f0737bc3c1498d80b24de24c2ce150fbd25ae1b0913e890749b4241493789762d82487c1c300ee01d4107490d990e31d468892771a1d23d66849437206d23ae6178574910b0adc11047f781fa1722306cc850c1a2212340c6810fed236e24f8c109193180c25b8f6a916f4dcc659484b86f60df42a389fa8f8711dc0d5458b8bf6162a144cedb1c8a0a2476246958bf617f45644693a02a1a543498ebe8dff44a40f64043820e010a18cc3191b090e56955837a83370e540cd456595e22e321a4c19f038a05ec0cf81c50692092c49844ad842615920c9c6ff11b6064c256476f8fde06448c841938322062c0c992348e2f06e424e867b05f642ba24dc11d0936519a0cdc4b5071e42d40cd841a8dc717ec45b46ab9a22118464342d585f60b52303c1b700da12c438382fb29b253422c5c0a7036e0bec71480c59ca61e7c39a87c3267a03121ccc709231245e21cac38f0dc61bbc25a936281b72f549748b848027004c1e38a4701b6004c1e3884b23920e6403f803d049e528c2be87172522092c15988ea81b7004c12190f88027024c009929111ae524a009c0130127093c3b7401391ea4a4406680cb108a43540498013236e15f416b824f0b9223e430a858b2596170c303930107d623241ca81ab1b464c0c5ad40138afa435442282d7049e088c123923d2472004c3558615105e4efc8a4890f16b5024e121929111ea384416b809301b63ef4125882e81b746dc16b929121f649a441786e1053e0b3c8388ce681274b2c948884521aa093c30a93010b16033406580db1106024c11048fdaa16180a47bc2d703e630b42008edc91eb093c1e785c891d70b64a4948e79a62349a46bc24b00111de63bc8a5a87e30fc477d48c981ca3a1a02dc47b00b5227602680bc9133014c9154873876a21ca445c0fd1031))) (q (q (ReplayFast.packedGroup 6 0xeae28980751886424c7ce43898a32145c02383ab071121ce46e90df040a3a9a407ca1905ee2e223efc47d1cd51d3e3ef93cd260917761af8252875f33ec1d783b310e50ebe2ee83af075a33ca2eecc971f9512ce03681b70fda1fbc3a28733027e0644180401b8bba203c16a8943037a2b4c383874f06b21e6c3a284b3111e2b3c4dd806b003653445628191033604fc24e8acc911f26ec4548ad28e9f177440782f915a517765688ad313760bf44dd85dd159e0b544a188cb24ce1fbc40687ed104a2b4c2db81490c0f1b6477c45dd95a612cc16a89430bba2b140cd92e51599177616a894315e22b4a259cad3157612cc568824d156a0b544a18607137512ce55d86130b922b4c2da8abb05aa250c03780811a190b5612184b3049e26ec5688ad30b6e177456782d504862b4c259824313760bdc0dc824f15a212c424e8abb159a066c56a86e315891776259824f048626ec17b8ad110ae1e7c3f881b911562b52295c6fd0e9d133659292f317fd0cb619691588967092c1218ab4884f04540d5410382063b221a7cd5508023bc2081c103069d106e06e817ba92203c607881f304023bba078c52b1c91037646b8081079603f4078822100120bfc120928902260e9406e8277108a428c86a91d50a7248340fb82a51dba373472140f18012092c04083cb01fa211404083c50966044c1e580fd01ba088418280f1247a43549068539057a19c46e640f18012044c1ad835d01020f141e580fd0966106c06e817b060a42dc91e8f2100c203c46b18129120639d2078c9e7111e0b5c2448671115a151444884350b6e1c0c07892e5150e2fc419c84268837002404083c509660d740a581a1082e106c26686ef0bb922b66018a8f20ea0ce470040f181e236340a04891a7164bcc712488f815e2c8459292e512ad220e9a183048c4330f431046bd987a1af243ecc3d15e9219e61e8b128f0730f43c14853987a263203bcc3d00ed1bd661e86f488ef30f423b4841987a4362084cc3d021112fe61e84be907f30f443e45d5987a175241bcc3d11c50dae61e836a8f8730f44474787987a38da2bacc3d0ae9177661e85dc8ec330f469c471d987a447a37bcc3d20911b7661e8d9680b330f402c451b987a146a2cecc3d0b39133e61e84ce8d0f30f45314677987a287231ecc3d0c79191e61e89dc8c5330f44d245f1987a26822f3cc3d0c8d039661e80e48b8b30f449845a3987a242a2cacc3d0ded06ae61e81aa8967020407e822101020f2c07e8d6a890f08d4a3740dd987a00f4004835b0a9e121c5e59345110603743b04487987a00f41e580750d7a03f406e8844887730f43e1441981da0ac21fbc45d0b890e6e61e93cb13e90dfe61e8b1304390c060db91d885e34cfc7bb9504818b06f42fd80a7018a1f7a0acc159025d02f661e92d1017a298a165c48709710b1e127899280b730f417881c71c06093c07e8835048a189c126808106fe016c4b592d108320b1c05e836b09fa45341618300858f093c04080b9061232ca02dcc3d05e2380c1bf8177049e03f404081c70c52425c2f8837b106a188c122854f049a010c0828a6f00b602d41638d970f0e32ca163c24f01020b1c92d84b8858f22dc151839a80b730f41bf8105049e03f404085f105e20dec0218e03038e18a484b88350c46087c2a7836b05963a7420c89f7002e016c23d940b058d0b2e2a782cb09710dfe61e824f01fa020417881c70c52425c2f8837b106a188c31385e70a9e093493685e52042458c084950706fe341444891e30d0e168c57a87710a650dfe61e8a1d05060dfc58884e1162e2bf436e8b0c86ff0fdc8a642f18c52188c1228627049e03f4126808107f20dfc0c085e509be12cc21d8c3d05e20a0c27e914d057a1c7403b44b3987a0dfc2f2818107f2093c07e80810c52188c313854f1a0a22448a68d211212106c0398e1b0966080c164437f87f2093c07e837f02f2127c49b437f987a0fe412780fd010218a431182450c4e153c126837f02ee12ec27e914d060e0c24690888f1c5e054402189f700e651fa1bfc18106fe05fa1fcc24f01fa17c41bd437f849e03f42f8837f0bde3d9c1fc4521835e4dd2181c6bf13bd063e61e82a301be09b441b818f057e087c18186770a4223e430a9259062e0c5437b81ab277e16542bf841121a9148661e862512a22682181c2a30dda18ac1ae88f90a42094a0c7c2a3031e0d74181483786b60c2233bcc3d042608c441b418f8cee063c31288f880434df49308020907b115422b8e248c0b181491e8bfa8b8b116c71245998afe16641df85c48c7718ec07e483390660bdc41981b9049e2aac1219451148a1e742fe880d029202ba419c9df066e267a407c24d15691ff60db94cf24611fee5d085eb17391f8e1a387fc8d271a4c8758e6e8f6710a4800471d838a0c022abc71d10cd0ee61dc94250aad1a6e33e869a8f17034407c477fa56e25a23b7c051258601d48a246cf800e203a35ec00906b62aa2219c473086514a624a85288a7313141bc44338866007ca7e402b88b204c401585388d5b07140bd46858366315212ec4531b6a096c22e905c8203059c01880d10c6a0c3412e81008cb701d403c464b915a24d231dc24f003908463b487730c6a0842310c2c31b2d182e99f91b307a9177e40385c1a1d21df47fe41498e0605222d3c6cf0f15) (ReplayFast.packedGroup 6 0x29b4137404b8122012c03a824f0352092c2c18243012628ac10f91a70f5a0dc4159800d18ca438c08c852728ad06a604980750096093c51583d507b606a40e484b700ea0f54a7c900e8393024c03a83d5009641e464a41a980ea15740e481a8809701d40488093049e04ac31d804b09921c6c1ec85f30cea1764632824b06e21bb418382b104c2297c38a855d0a5e4e94274815b97ee056a38dc07504864cfc049914c8df3037c91d46f58a0e22ca379c2e913551b6e42e8d7c8a27144c1cd452b8362027429542f985f216dc3df83590db24aea012cf21029600fc02880248d930d74004417594b605d48d240238cf6008a350c85917bd1a2e41783071ed514a663785288cdf12a400d4665815e50bc0578b7d1775196e18280af244e2caca0d462184664cfa29dc6e10a7514a663c8cf11a3d125624a9025191a14a200ec22100b6007226cc6bf067d07060e081bf12f1106e17b841a877b0ba490143898b6e0e2211bc703046d067e0cf8620832f06840cb403189b200c201dc70b077900b601d802c89cf161435040e38c4a038a0ccc1a7033111de154867088bb090499f427186b609c220dc1b909cd065e0cb86f4864b09dc1924199833211da0c2c1850102092c1278a470226117432d876f0835196e64982b324a6408c7b7445d858e4b52221c45d1c72384c2218e2a88bb52c422e8fc88c7b21f41584639a8c62ce22edd4e329cd056e0ad881f1521168e2d181588ad7055412f884280cb019405194d081f713f407d8cb28abb12d40ce45538aee15cc823452b8bd614aa28ccf6b08ae37d2148c291051a380228bc385260a288228ac1bd036e282221bc20b0ab90b0e11081dd229d0426084873884730b0c11c81aa811318940444035806a00ec0198d86806b36c47444029806a49cc64f80291a8900c66988d45006237221cdc39b086d144e9cb80e489c31c04a8b86c88783154c2a590e31e590e5e3d8868a83070ac41844007800e138203cc14b0da2180a003c95f0796144c0c18079000e257c1e083cb00ea00fc28a80170032013c35e860309020e5c0748b650eea0ac228ac03f02b109d602881588307257c1e58fa680f3001c3d8895f07820f2c01f854f1f4e180c03a8f2102961af41cb8c9126d209d2003c95f07820f2c2898079000e180c7d3407992be01d4976803f12be01d428a85850306220c03c4515807e4a444af83cb0a2601d42a280a900f2014476b4513a1f60022270c95f00ea4a4401f807900a23b62211c42302b10eae02983aa82b3196c03f412f825e0564652414f8076053a0fcc1f90cca3322265c241043a0772264c0fd049e28f2223c61b21ae2d3a1f0c6f907c2111a25ec921144e28048798a1a81f715fc07d44798076229a01cc039006e4ce2206d38b0807020c70043bd8e0e1c0460c43a181be0a8c91d437d964a2c1c4ed844d165903a607493b082df05bc2744099877a46c41d0837d20660ef404c43a1877a11cc425437d877a02641bd854706fa00341d0847308f2003c46f8da507f6404c2068403205e20dc25d42d1899214b20cec0fd0a1a093c03a821f24d21c4c1ec83db0b06500c8d38551033a31941b88119267e515c16884e488a748f4379444b93b617ac4ef43b1837e0ec221fc0a5018e45fc900442b9a66382c2008e2284b7096c97341e383c220c436c81e2806b00d4017803b18cd0bd617a8b928847013402785d487ff0e9424f43f7918e32521d5c04d083900b60169382871306fc382806b095e0bf49ea924924161b6c0c8818b24690dde48490e286c7122425e407d80fa1f8a12ec07d2509065603e819484b701f4391410180fa1fe206cc25b08a609741fb8e30819313843ff84d0811315f431e856280fb309406483630202315c03e8c450112309c3378c3b0192145428b80d90c7210ac3e5875f0ce20aa462187c9186101f661280c900fa0d8e2008c6080fb01f462b810181920dcc1d580c90112309408083f518a504062ed9325003e3a1a03ecc25019200d4044844b29ca1c7c3d3840118c216041bb83f518a642342ed824f0a9e03f43138c5f02020d8c8b48c59183e313403e947100a6132c3c1852f09750dde0648373075503260448c490b0a29841bb8c49011216146138775019200fc62c8c1f0fb24a9462b4377811245c46244101876615ac1bb4089984a0224630810108063172080cc63011231840808401189104060808c5700220fec6294101880231240648c59087e108c3e5875f18620f8c62240c9a5461ed462f8c1f040630c2055c575226902266128c4518c602ac1ff80fd236230c410f851302020f8c3ae87a90eaa1ee428a8c371892309c0448455258203246298c1f18ae176c03e93248203318c1ff80fd236230c41f187550f8a0a6410f8c490712108c1fa8c37184e315c62981011e4a30ea289c3e30eaa1f1410f80fd0a2631241c483f50846145461b8c5718a613e42628f2516d60c3461d43898f721c642248c3718b2315c0448c530bb64c94219807d189a0e2460f45138a261154624451387c61d743d4829901fa312472192c107660e9c6198c23113231421ffc0fd23620eae6128c5d07fe3122055cc63015630941d58c5307ea3122055cc6301560eae10f80bf184a30dc6188c45010e15dc48091a7184d02ae2ed80ab0496093c00e83ab0e3630c4621820118bd)) (q (ReplayFast.packedGroup 6 0x9747838e891f1644243aa877303fe0ea47a9822d0e821f1c1628017056a0af479394eb061608748fa85f10c290a5612e821f1e0d097612e84371fca046402d8f531d1207cc1008edd10fe3f8a12ece89086e3f9402d8f530c4e0972001c635000608448f7425d84023f8a12dc2ef143d08ae17a89d0841f189c60340b19c3a02c47f384591c1507b601690aa8397473c4d341c38386072c712829918fd072e14b829b1959070e70086d3053a32720c9c90d1a0d062e497892a82b71f7c6a041458bd613ec511413d802e003c0ac41378a6a14dc370940e825700343ba411f8bfa02941d841178ae61d62044c57d0fae4544339921b0ac2022208ac3e11be900e601c8dc881c3313c7f5854f0112485a06cc6ff03da038406c410d929e23cc234944281df0bfc31e40c191362044a6b406d8912072a010c06d151a00845928c01067210345134021821a03045f6811f17fe0b9c33e834518021bec13b8021130e01b454681b111de289c035849d0cfe46a4067933b0b1a16cc5b787430efa1f4c3ee91e508de095495095190d4a2fd408085d12349030651380ef004203045ce811521f503be01080c1173a261c035810d18022ffc0368a8d17f203bc32783bc822b00844c3806b17fe04341738c010df601b454681b1091212d439e909c821b30045ff806d151a00844c388ef169a289c0608b9d05fe09245b78331028e1aa40678bed215a0954188878f0fe2217c1af8bf8819f051c1a182fd00d61bec0d8867b023a127499d91a91fb20e0c12d87430b7616bc2d986510146029c3c4825d079a174c189406d944e0434600806d0df62ffa036c06d17f2289c0678bc50042261c08a8b252a362ffc5a6873d213504560678bc500da2fe451382770042261c1af824105ae006c05283010e6220940678bff270a133439e869c80db2ffc60080cf178a00844c38a2700da0bf40c940cf944e008408a80cf17f200844c381b706be090403582d70036029406387310e8a04ac09f81170236546c5a6412b819e2fe438984e8822f00844c381b7019e2fe4389806b0482006c05280c70e621d141af82d7038e04f48d780ed17da54a425a819b218a144c241411581822e72067c115019e2e7208ac021130e06dc120801b014a01ac06387330fde4d045ff410d973a008406040ef944e2ffc010898717f24d34625885f16de1fb41248745169a3534174852104aa1062067c1370043092c5ce8a2700422c9417684cd0ce21bb47b940218042070c08680750a9e033a010c12b052a2a340778bed0042043403a8a2717fe300424e867b26be0cdc436879b0b5231b2010c48901de2fb45468bff1802289c4378b250cf61c1c08e81af0a0e4d7c19b89630f36472c43692dd01da1e04412864f004207f45a6820319363912077ca8d01de33a45fc40ef951a04340ad819b09be143c5f08c01066e289c0d78bff11761e7c3a681450f2e43a43cd878105aa17fc01d835111e2463c115820b03be04545b78905065a1de4107825d01de045a08acbff144e3a2c12a937d169a487c807410d9802092c5ce8701144e06e40958bc505aa0d64038879b0f2e1d14412878909362fb45ff93850e7a043409f8c5b0d3e2d3408a818b03be19e480e8f2f16de0954264412b82560a561258b9c82b712d4a024137944e03064c382cb01822fe49a6918681830b2c0ad8a8d130e01ac17b81bd18021c041ac879b0f3e1d1439a8795027e0a542448be101820634052801b1802071ca91853721162fd426f83dd2345030617b8987037a300438083590f3e1cd4035813701810b2e4c3806b05ee06444608c0082b7261c04e815a826f261c23f8295026e2f8214ac1bd00d642c209bc2f7037a2a34600870106b21e6c3a281c700d6153c41a8bf5052a0cac19a8b6f164a458c0aa815101da041c05a8427026d0a560de870106b21e7c3ca84ef0d4e49141fd84c31181056e17b815b0e661e743428bfe82b7261c03580c282570bdc513409380b6046404940fda8e63b5206bcdaf1b3e3522058c83d1c39016e2c1824d0c4e03f438781190a9e056c06b812b0bde016c1228623267e0b142ca831f01622dec298819f0a1e131c16540b1843e06140588d3d0a1e3a6414a40d781fa1c3c08c80090a6a035c47a415b81fa1c3c08c815b001214d406b84e482b7016c0c2811901fa147c0958623043e0c241fc815b28ad0c7e08c91b082b71c3c0588d3d0dee13e4287831f0546284c1b7815b1a150dee843830682db31d40b68d0a81fb03f42c1416f9d36080c80c40fd8256147c2ec805b0a2203f4040805b043e0dec5bd80b11a7a05ba058c24d0161176631385839116147e025824f10310226315808886df0dbc038806f124102c628f80b11a424532297c8731add10b668089a2878f004c0a585832522435421683c7079e14bc87d801304a648f430a83ea8a5f160c4cb852e8b07004c3fb452f8026020494883cf1c22211486a80130c2a052c99288fd07d501de1ad80768a4f029c2fd83b089d312248a044c9865649c21cec1b9073a3152243c4a917910dc62508bc884df003400b81e5112502c61d2930d01620202135c76f02f502c698688d704963d7c417930d17ce061413583a5268a121ca828243016246d2135cbe7074a3f320e4d33f0c0906a62ac826b0439046602580fc812713f44748cb28123) (ReplayFast.packedGroup 6 0x22c121825d00ea012c1d291d500f210ac99f8aed07aa0384218408b80ea090ca1f804b00ce211403c860b015a175203cc04b00ea09748ea90cf03ea0d3a033c3730001018e0708dae809f25642aa404d857e4952024c5eb177500fe02d82b28067352c606866a803321842149028801f0a9c33840059a1a1a4466740018002097495a80050082153c007876f205603740048eed06b60d7487d8159009e013400b8a4700ea44d42ea80790c062144377871d19210046523807525d9003e4448005074200148b8800f01aa016c0088ca31a1a343c661856d0032052c65f4019801e330c31a805b0006328c06a914d045a31d40198445241a0122008c00f01aa453402d80111d4e410c79891090eaa00ac00c822d241a32d2015c5cf0421004600780d5229a016c10185671d52398412c86bf002239642e782111002205c2f685b70cc5004602d8ea9045a48340b783fb1a91003e755904504063442002d2b504d613f2001cd0f217a337a000c25d000200fc13a825d0006000494888b502f50006001825d0002091427e8bef19650006001825d000a003c750800101c23aac02d8ea91b96352473d816707f61afc74d80111d4a060422f8a90801f0004070805b1d52107c75582ef1cf50006651906f0446453411680011cb2074c02d8ea91b96352499480870eda1cac0078ea106d2034c39080631d6a027a007c277167a0a0a000d14d045a39640e98ca300b63aa46e5906f0446352499480870eda1cfc0008ea10056003c06884911cc1003e39f800f0e4100ae8a68ca306ca0d9c74b8e9b0caa43bc00888f51cc205a4098878a801f352403380f907f605a40088e9a80031cfc651836901a61c84033804700023a5c220809911e900168378003000a00ac8a6822d0446003a015cc8704063882007c01900b601142e78573229a00ac0078d11011642ac3aa876911120834186830b19860af461c408b852e337a007c05b008a080c00782971f5501168d0904280570a74007d107051d001602d80030446097407085530056003c75e8245255a1664a0d923d000a1c4402281f51a220a7498840459de60a748838d54800b003c04581f5008a3bcc77480051aa9022e63a83fb2122340a015c57f11d9009627e80e1059500667878203197d003e6438dcb03ea376a001c54f04ba0094001802b001e00648a680e10afe0f241df941b01ca0d6c1ae824d0b8623e431490fb0216022c8fa83170562196a045c08b043203bc066870c81cb0f242bf80e101ca189431585bd01f6178c2f8818305820c1a07dc5630bce060a072c5a905ae18542e18253287e0dec756907706fe424c0d6810c803300647f5812b21c501266868d0f1946340c2d781ce803300ac16294fb001e00641ad835d006e067c433804907b209340728059108206ac3e1824b1eee15441d190770d6a0de420a40e58342023c11d8cd72a320de429e404986ba0d6c162857f0efe4524312808e803333e4015400f8056016c2a7800f229a2224a7d80e50a8e15242a5858500aa438c0f5810b1936003400b8019057a012410e80fb04a646ec190805b0bb64da40c940fba2d63194849872709a20c8418c86eb10660fec4fb827e81cb00ac007914d210a003497882832a1a0ac402492f103050126125824d24a6176c686400f8092003ca624049805615fc07085c72746172410e824d0306165c18b85f0805741bc2a78cb309fa1d04070857f0056005c00c810b05660b2c049914b0f8e0ad42bf859b079204bc024830301c901260d4821b04e5000e012825d0092000c07084fc800732cc27e933f0056024c0018fd71e85024e7cd8f70805715fc313809280070b2c159810b20de15bc0158c87197e328c2e787e500061d6c66188051b721ada015c2cb0d7e15bc159810b09fa41bc17482ef1b7200ac07d8ea285df372c75092771a910ba62b790ab03fe1d6c6fa8f05100a173c0018c351e2e3da495186ce85973aac68881ff1ee5052e2e780028057372c0158e6081cb3ebc66f8f1d1c0223847d34037857a0d6c1ae8570804b0974948803f004a00dc024c05b044100de13a817a804b09749488025052a03c2012c25d007e4a4481580251cda3a5c75380dd1d460a54724803700924a4475386f11d56042c94e404981ba3a8c1d682a50f623aac073868f224201d435e4037804a39b414a8e4901ba4a448158dcb050600dc1588585072900de9488ea720563a5c06e8ea31cc2119c75080af09ce1a3c7554025800e4a440128297050637d42eb82bd25110096948854f006e093c012834b02f500de003929120560a542eb8037059605ec777900900b60374024859320863bb42b990ab0eaa1d6c38c8793148e0e9403a838b119e0e34129814b080e40c4232835106b622740728c1d1b5641140b384d8859700dc2b681f71d9642ac3ad8793148e016c778800700ea094c0a583511aaa059c19d833f06161afc2658c4f1de50a5601f827484bb3a2412e8f07052a3f8c165820304024fd46758f53045a4a24a7d876f01ba1ec415e83d1050e494a16ac03d02b10b2e74482951fc60b2c1018cea85970a547f18e89049a08040048f52852b0b2c14a8fe51d1203847f3857704ba3c1c7c58d8705321afc1f1875b100a0b5412291b70a9a211447b85391ea63f7406e851d1fbd0b561e382cb99d60a547f280e11fce)))) (q (q (q (ReplayFast.packedGroup 6 0xd4c0dc90af0f321b5440a8501120d01fe5ee8a1501160b5c010807f17aa128c0dd938909ee1fb406d874504960bfc4bf8bdb168e01ac8c0407f942a01fc5c29385011901fe0108501142a022c16b81b90e020d643cd87970f3243a440a807f038e2f6c9c2844d027621945e68b4716ce097c09481551eea1ffc4b281df041608e40508225157d023650a808b0042092c17f8bdb12fe2d1c37d8657036e01ac379408b942a024c5c2808b1506023458a40938126022c5418b15142a02ac5c2808d97ba06e40108661066a48fc0468bd4815719c40108b15142a092c05592d124562f74330824b12fe4e140358d1a815700849a78bda811b008441a8bd117ba13ac270408b962a022c1998b85011a024e05f84ba811b2c540458333170a092c4bf802101ee059404694f1142a45f403593851915023658a808b23be12646f4408b80422c5407b8165080502060d988c302ea0cdc1fd8c8280ff2a0c0dc870106a2225c1ab879f000a1bd44bf407b8a0a05ca03ac05b192901ce10e801f27ae50ea031cb4913c901461568724808b00041b980ad04ba47540318051002602b4200804480c7018c1b98051015a004c200901b1d7a02b4422824503920b1403985f080c7014405680130802024a028c24f188e014494880e1015a018c03a843105323d2203ac0510226018c948825d01c202b47088e4308aa10c2031c051252202b48ea4051869602b4009800106e61cb42128201292500f62008012806b3f6c21640139aee004c6d78d490002034407d80351b4e31d46d5884f07661dbc086403580c6004e6a480e50c9e004c0568dad0c2600041b980351a9235dc045802b0b9a173c22d861d1b32357429c8da8805742cc045875b0a861622009cd49002631d40ff8051007a36bc01580011a920dcc01a8d6500b636b46bb90b30d7e1d6c3c983f31b32001402d825306a20cf418592cd044101466a4803d01ca36ba009c03d1b5e3524072805100260204028c051007a36bc6a48001074a01d4721845b015636a2028c03d1b5e35240008d330bc2118402883a51c85014604080138026291c08b403d80a200f41e38d4901a2001401e800106e6369c1e880530255014601e8051148e3592028c12f007900ae028802b007b03ec63a402b800200ac6a4803d1a6602346d380d71b2a0e9c22b8b351abe0144321837300fe359407082a507a2213c46c88d700f501fe0288d490402034a028c0011a9202346d380d71b2a0e9c01e8d3315da36ba01ec08d01ae03bc000837301ea03ec63a803d00a201fc07083d081f73524030813081eb02346d3800101ae36541d38d491b5e115483687ab0ebe04cc63a80f501f504ce046876f01df35246aa81f5185a213c63a80e101de36ba06bcd4901ae359409981ff18e904ce06b8d65025f35241e382011b55035e06b800901ae014c0468da7048e04ae6a48001228a35dc699829708ae390c1d283b30b9236aa06bc08d1b4e000463a83b51a9207d46aa85a521de0a3c86d8daf01ae5232077cda700021154077408d811a352409785c91b5604ac52381348257023409785c9025504be6a483c3078a0a3a046cd4902660e9409f80e1079e31d40ff8d6500b60234097413f80020dcc1ea88b5022d04d61008d64826735242e48dab005e080c63a402f800a0202015c02f00560bf46b240f9807a108a015cd4901f200ac098c0e1051d00ae07c8c7500e236bc07c8c7500b636b46a4800106e635dc88482990eaa390c42290d50c3a3c9429c8d5f00563572097cdaf1a9200045768d32811b36bc6a4800106e635dc14c8e43108a435422a861d25c213146d384330ab2152c322864907ce02341ea85f129fd03e602d8d4900020dcc52383a500ea03e46d78aed108a02ac69940f9948e01d41d28d77005e00041b980e101ba369c1cf84a90dca34ca017c02f01f2369c089802f01f2369c06e81179b5635941008d48805f00bc07dcc751aca07fc6a4402f9a92000463a802f025603846d780fb022e09dc06b81f511ca355208bc05b1b5a352405782a31aee357c35f887081f704ac0708daf1a9231d40008d3300e22bb207cc0f91b5e03ec6b280e1022e04ae1478d48822f00040708dab076612241b98d49148e35dc03a839f021b34cc22b86e481f704d463a81331a6603e46d780e10ede36ac0fd8d5481f303e46b28133026a34cc63a8d490ede30b207cc00108aa03bc63a92c10f561d7c6a480f5800200bc02d8dad216635da077c001148e35dc1d288771a91039614c8d7681a703846d540d181c236ac147820101ba3592066c09d242102fe5ee8bdb049625fc120835f142a2afc16b805b017e2d1c17f8b150cb2008433880f51c4a529c21840bf80d606dc08d81e117d61e143a39385027d023e0cf808f035502f61b080bc815b016c163862709f9027e37084750f0d01e603c825c81171afc08b407980f207d48de80b101ba1aaa03cc25d1d5611846e5404b83e632f2002c24f009617240338005011601e410191d4811701e4043c067214501e60028061004b016c27e4005800200141b9804b268a291c121801304ca05ec02890e305e24b1a002c0050c9e433402d8024800b0dcc8678c751a22328c2bc83730096093c05f805b043e02cc65f8cdf010e24043948c8702da0b2433a800525c2341a002c05b029e0c3c002404b80ce) (ReplayFast.packedGroup 6 0x682245cbc9162e02fc03f886917bd06860d081b700fe0bfc5ef8b4b0b6e4cc2241c0bf034201fc5c4870b08fd098605f826086e32f7c1b881a100fe2f7c7c487f50f421c240df91e711a22b0c1208b8888ff06e41ac879b0e8a2294a68424f89621a0a022c045049d00160228004811f0114047407f808a01fa225c04508950086022802088f30114350439b808a0e6a23ac0450a2900ee022803a864301141904469808a1e42168c04505a10df6022837c8633011418c4467808a1fea232c0450fb50216022808488bf0114260445d808a18e222dc04511f111660228752888b011430a42c5808a0b12220c04514d510de02293f8886701142e44431808a1c52123c045048d10be0228a58885b01145bc442b808a2ada214c0451385109e0228b1a884b01145c84423808a28fa20cc04515b105be022816e82db01140b6416b808a05aa20ac04514f5103602289da881701145db4403808a2cca1fec04517610fee0228b5c87f3011451743f3808a27aa1f7c04517590f8e0228ae4825701140954117808a045a1f0c04516750f1e0228c0a878b011456f43c1808a2aba1dfc04518250ef60228b528773011450443b7808a2e9a1dac04515390ece0228a40876301145dc43af808a2b9a1d6c04518310abe02282af14190ea60228750874f0a0479943a39c5e12ec51441e5802e079410e439f873e37da1d0c42f08ea133a1cfc6bf073b35f420586da872b231c249438d80e2044a1bfc4b31f110dee3578cde840b08141fe436f8a3200020cbc2b10f62065a14ac07100de04d213accdf04063eaa12dc9df00d6090a072c0e513a2096c4ff424fa63a093a130c02f199d09361af84ba82a70934033837b02a62334130845d07a9098612488cd007e04a414a836f1089054e466859b21b6326c02e851106fd017617f90ad04c223340948689038a041c02a81ab02a6055c02e8f5104e90dfe4668bef007e21121bdc0450b9200bc17f84fc840b14a4102881c81af122c06b436f8a22199c0e281ab00aa08cc2a8837f03b90d2e37d85b706961b6436b863f0d310d2e37d861f1016202441288150695078e398872f0f0243a40f1423b939a0dbc0228b0704762bc40574139892e04e4880846e86df408c057836f139a2c1411d804507122c1a1b7caff015e0dbc4e68045160e08ec0cd92e516050c6e43a93770db20c6a1b7c0af008a2c1c11d8afd139a0da62da870309620da4409882d29b628421b4c7370e920c040c89230807b00f400043678e0a12521b2c8a103d502062788080819b06c406640ad85f60e7204ac0ad0129022e0de808a86af0114127409f8dde027a1a9c50910a10cb60568a2a864f157401f431f807e35aa16cc559065906760ce803e855f17ac504421f823203260138025830a0092028c051007d009605685c90049014602d835e80531c0c30c4027807e009c056819d0b91009e08c802900b6009c87d802f09562ef2013c027015a093a014c05b0ce20c9c72d4027823200bc08c8671063e009c02d8327015a090410f80291cb6014405792530d2642ac3ae87a901920edc1d782af215a0b647b58f5925823352193c119064e1604907432798660c9a1a7c35f20450c9e02d83268587234c933403f823212ec0568119043e28ac068805b05860c9c01f834d89fa4b0c0bd426784ce1acc8e2434b8b4e3f1a1a2cef308c2376a1a1c045078d09e686a82791089052650c80bf80d6068201cc2f30b6e052436c8aee805b11e40168038800b001405f408f800a023a0e6c005039902f600280bc831700140c54057800a015a199c0050bb5070600281c085870014161432d8a9e0f02194c00509950c8600285dc8633001425e41dd800a0772189c00506dd0c4600283b8861f153c658430d800a192a181c0050b7d0bd6002848c829b00140a641b5800a06d2178c00506990256002809485df00141cf42ed8a9e20fa05ac54f01690496002812485d300142ba42db800a2602165c00519a10b260028328858f001479042c5800a52b214ec54f11290a3e002941884ff00149ef42758a9e1b42135c00505b5099600292ec84b300142e242538a9e2202127c00504a5092e0028920848f00144944245800a255a121c00512c108ee0028952847300144aa422b800a256a112c0051229086e00289668423001448c420d800a24f20fdc005127507ce002894c83d700144a341d3800a25020e7c005123d072e002896e8393001449641b3800a26520d6c00512d906860028982833f001448e4193800a24fa0c1c00513210606002898a82eb00144c44173800a25c20b7c005131d05b6002897682d700144ae4169800a25120acc0051225053e002894a82970014493413f800a248a09dc005122d04d6002892a826700144cd4131800a24ca097c005122104ae0028998822f00144a44113800a246a086c00512e903ee002897881ef00144bd40f5800a2492077c00512e503964e882ed0455036e83992fc81af14440b540d3a67e1cea025cc9501c2034c66c804b1959034e76881ca81a302b496a40bf80b60884047c22d058a094c17f835b06ba134c2cf808e81574b8c0f4409380d602361f79340811706dc4fe407f97b6285417e8bdb004201fc50a938517ba195c7b584b909760d7c5c281b9215e022c33e832b066a2d1c5b393931629022e0108657142a)) (q (ReplayFast.packedGroup 6 0x3f0a03ac017048e05642fe8075016a443c07a40b582aa1acc28484511a7901d612381590bfa052c17a85a0802f044c1a082470dfa005c0a582f509ee01d40e78387108e17ec3f987e9221a1aec080868d026901d6089832b04220cd402383570ad612b200bc1130656084419a8047048e071c2f580af02b2005c8b1883502a2041c07a80b504a2073a00bc335008e0cac10880af02b2071c1958211048e17ac0aa86b3066a011c41a80f504a2073c03a80170a360fb420b4075838e458c4b2830f2816368c10c92050336449c110832d041e07bc03a40af838e055491b856b04261bac26e8965047e4d641968220815312940ec400b84ee19c400580ed0215002e250865d015e002c0a689ed0fda1fa43fa87cf104a1ef43d084630152107c06680c503921e8c08940c58a4603143d189e307721a24094925b214a0e1425d9305286627fa062c3b3018a27ba066c4a10a4612dc32e82770ce240ea005c2770cba19c4291803f0942033412381c9001612dc2f59062801703340e480af04ee19743388e250106128438280dd027609ac005867d0d3631cc1088821030e1df415c8255060a036a06ec277010607141b08523025214944d487ed04221f3c4b28463083e429492d824109760e3c02b40cd8cba128405781bf13da1fb441280a901ba0fcc3e78463083e09dc3388e2506c2020c2919041019a09040ad40cd81ba06fc057865d019a0fe20add0a50d1204a492d84bb06d650cc02b40dd815e03740df89ed0fda1fbc40688250071037632e84a1015e06fc4f687ed0f9e118c20f882501521fa43de852313de031451980cd85e60d9a062d0a50d1204a492d84bb2866145a057c65d094213dc0e483b30b6e5332054c2dd0d3501ee06690d722f101a632c834a808f011c11d80a9015e056c012807b018a2804010806929da0b92062c0af0cae277c05483e1015e056c0008af125ca0dd458f8b2f033602fa03dc0a9008e08ec87d867102b6411c225835f01ba01ac6884069815e056c587802105fa0da2023c04700f61024062404780f603140ad80af00d2162c02340698f3e1cd4112806902b6297412d8b4e808f03147c980af00f61c2c0ad806902d60e94054804703f5089603d8d3f02b501ee062806902b60f842178337044a1e7c3a6809d00f60082112c3e100d210bc19b8701296a056a062c9df018a10320fdca530336293a072c67b091e3e8a062c06902b634fc4cf406982b606f4057803b01ca01a4206939f05f101a6054816b018a3e4c072803b015e066c2038165074a056c0de835106fa0d643cd8825008e2c849ce84a91611011e0de83590f3620943ea8745093a047499d94d50e2e02b4932836d008e01a42d5838b0c6e42a2072c0a902d60314057819b13be2cbc2268b28818b03142138b1f0bd6056c21381bd06a202bc07285b702b9031606289df07c2056c2c580ae818b056c0fd80c5015e02a47c9939f10f620d44eb41fb8e02056c053828b081905ae0ad816b07c201fc380806f081a0bdc23f84a7004105ae0b5815b0e160ccca68819103f6112c2348465094e1ff20fdc02f06660324687416b85ee0324199802f0896343a0adc16b09be02a4413815a82d707ec057816b0b6e090c7d580e104ae09120fdc0af02d616dc0ad80af02d602a412185eb06be0b5c30d880b1012209440a86b90a06195c122415b851e089411d80af02d6090c42b824f047204641228671273a050a054c1fb048a0dc40fd801b02b606fc1b7870923ce02a49334371848202bc2ad81fb82b607ec11d83812046211a0fdc24106e207ec4d8815b06de0e24057438189ea056a1b8c15b09ea0dbc057815b094247dc3f7880d046d0dbe0ad80af02d610340df88d5012508ae013802e82b7276446a8403045600041b8823b070208ac0ad803f06de343a1c0c9d900d610044c24371880608ac4ec824106e1056e201822b13b2056c1b8caa7014a489439a8811046e02ba0adc2410012056c667822b06df01ac4ec415b82b6236a1a6c15b199d0bb6667815b005d0b969728b2084af17ac10f939d208d05f6516817d0b2231ec1c041a78f82108412e404d834e0132114d51b06be0884039c073039b090418340bb81f6102c5dd80bb14fa07342958b5e8177102c11480fb17762ecc0e088ab0fde203445e8ab90fd6205427d804908621c2401f8b9f04ae2e4c05d860f21160f741f2843d263a2d7c35486e90aaa1994327846108aa112417284b7074241441768e2c85cb1b04262905684af102c1148bbb1766070445587ef101a012438494d6845307345af840b01f620d453e852b177507362058bbb02c21ad407d931d157217f405288bd100e43a48ce822882b7000412b83a5039a41b43d5875f02b637d48b38f4284af35040008027033a11f20adc027033a056c12b83a5039a390c000425784ee09920adc00106e6056a0e6c001004e3dac1b78455089e073407c8f80839b009c0e6836e823f0fcc09d811f1365061617e89e8822b0ef4172842281a3374422182010229009e06e818500260f2c12e802708023dc2013c18507960f3c12b402582320094013805b0a1a03441a682b285df48f41ab426186860bba10bc0bf0b7611e20d0c2170c1106060c08021174243cc5f240bf943202fc407837117b2532405fc0bf090e2f7a05fc0bf04c2120c245807f07d2) (ReplayFast.packedGroup 6 0x21e401040db90f20fe206cc2fb019f01ac23f40ad802e002c16581b9015a0d6443c816e803f0f0c91e85a90912090400f8ce70302005c1818ce700425144371887917c5007e1e1923d088a116c1e480e1023212d486a83e707d6007c89488450a124f5c0d340bb834a34ba05ac213088102be05d801705d6011c05a81070232339c41780af05ae033c7b28f19276e0d5c47d82cd05a6068445f86e11eda0364935857f0c06525a067c01705d6011c05a882f06ae02de0838105016d02ee00b82eb008e02d40838105105e02bc16b84b701760d5c05bc0b706d6030e129821503b902ee0838357038e09a429d826e816b005c17580470232339c41780af05ae49b49db80b5096e13b40098421000102d641782d7002e0bac023926d276e046467380af0bca02d40e395290ec2042401185330b0a05f205ac01705d6011c417835705ae49b49db8119015e180c01188fb2a22525a057c82f05ae403c1938080814f1eb43f3409380d614a2045c06f0185021667f8027201900963d783cd0e32194c3d24017802e022c503801701162ecc0868085004a4b9404980af1749022e04280170e12029c0dd8bd726ee1fb43f78825101a022c2db82fd1a9d022e04280a70376005c07d806b0115029e042801717ae282c0058a010b6e533432b8a0c812704345038af1171d022e05d8baf17661c2407d92ff09c61fa48f380ff0fba2ae40c680a71726422c1ee91a31775021600b840b07fa05b40df845901260ee2024c5fd0f1a1d8c4184025802e5114012816d07fa01fc205845906fe0ee2012c017005e51140428433004a03ec5c3806f10d5009600b8025021a3e745c18369140d009600b843705ea00bca228085086614b49ea87ed0db2209477c8fd5009221aa00bc025002e01240d6806b13f90126037838c804b005c024808b0b7202fc2f580248117005c0248001016a06b405f808b0bd6033c30d8a7110221cd43ca8b7f0186031c28083f5031a468c41a8b80816b00041ba80b5068614342338d0e816b005c05a40cf8bd6111a066c357045a088c8838f088093008400b807f06ea000200bc119002e066c02480cf019a2eea067c3910bd603061ab9039247a009c1e18726809305b41d8840b08ea008432b80ce802f036c00b804902da10941f7847507720ea4035834d060e0c241ef83b102da42c421f872f08561f742b586cb07f5012600b8049018203dc50640c1802e01242f582a1102203040e5889b01dd030600b80490182159450240c1802e01242f582a1101220540d186a709de140c32b8b8a80932eec0248baf17261bf406040db802e04642878067108903161a183d2802f20d407a80c503360c4405d810b244e42941c2841f002e040417e80e501ee037407980da81ef0ec407b8af117290396098841512fa29ca06dc5010cae1f3423185b70fa205b420a87370e9201ac04e85ca802f036c07286fb00160ee4157801682171a2c072810180160ee44d1807b13fd031641a80f502320312067c16d07520ee41d883b700d605c2062c0bb0722040434585b7019a17ac82f845b2a22031483188af0cae2d640b988c514ea28040678b9681eb02ec41a84b5020216dc08c835701ea021a080c31100420ea41dc841507620b8c1db40f58b52116c22283c901c20f0c13c90d5247a0fac9eb81a7004205cc673831925ca2e5a072c4a901bb00840b98af11715036e50684a91741033650680f725ca2eaa062c04720460c2432c8f8522de3e0a05ac02f1a19009601780251a1d02be1c782ee810323ec1ab407786ba01da03ac1b1035e002a036c2ad1cb6011a034c02721f500e6155827b008d00a632b86f28047324c1598046802f2a4c4ff400b801604bc00b81b50046091c0a5910b0fde20340148113026a08dc03a4029802e052c1a88028802f005c00581c91c4e005c07a800b025e020408940298226008c16588468047005c07a800b025e13cc0e44017848e072400b8159001604bc011814b0052011c0348113066e00e2034c247026a546c11b85df027500a6005812f03920ce4011814b048e005c0ac8029022600e62f5919e8053002c0978339048e04d411b85b70cb20bcc4058069104a137c036869c8047091c0e4800b025e47a43f687ef104a20340118047007204d2011c0170392091c005812f024a008c10886b502c20c8c10591e90fd243a4457813b048e05642fe81e1044d008e8f487eb102a439c3f4878909fe1aa4198874b235a22c4891865f008d005e0e4800b025e091c2f585070482002c1888113025e091c09a82cb0b6e273c316400b802e011c011814b026a002c1254023815e005c338824b008e072409a86590052091c37e81190bd6140436290690a1203d443d81cf033604fc0c58022815f005c3388047039204d432c82470192050a014c1c90d52084435380f506a600a200bc1c9048e005c0a587090bd613ec09a80af049501d61208158805301d41254017848e07242f58017048e546c1208135027605642db85fd0b82201c01440af8cae128416785250dae1fac054c8150a05005e09a824b048e17ac00b86570d9a20e441d8825101a02a4057819f064e3eb2057c2470bd604fc03a82110d52005c12386fd026a195c3638839104a0b2c0724075802e044c1238075263a03d427580af232e052a057c0af008e087c2f586610ce2))) (q (q (ReplayFast.packedGroup 6 0xeba043c35706be0bfc04381f3015a2ac2043c35706be0bf400d865702821a74076882d0ece081c043806701c201e2043c05b010d02be0f58aad015b06dc99840a7936e2b040c9807f07122af2052d00b05d2458a04ec047111a007401140999ba6377c0fa8c8e812707dc6eb4089958216dc03f4065822e01ac214405d83e601ac4e34057837e06ec0054015833a015c2228015045a1d040409215038a016200ac04900ae111422d805d0afa01b403280150482084c0578a6d16623dac05b813706c500560838357242a0d7c97e81c50dbe07c428d830f002a0864598854080cb019c062405d80ce0d0c22f4057833a0882024c047033a116c044822100da496499b8213053e22341ab835f0c050116022804901320b5c0328119002603e4288866702f212dc02b81d704821b7402e811505fa0b9c1f9405d8bd632ea022c04901320b5c03284df0912005c285804500ba024c170405d8092026416b8065003a14440bc866706ae0a740d581070185015e0248065002603e400e8511020e017402b8547014d026600980f9003a0264002c005229902660248119002603e464a88fb0092019400e83570a22199c0bc88c902a61b72049c2df09ae2d1202bd00f24b6169402e4013812605e4222801d00920f0c08c880300ae004c1108453063d004e00984b506ae0884a8d84be80af024c02b801d0546012408c88030d620adc3ff409380ae111422d80490232038400e851100260d5c28786b10451022e35f833c80af012403280570a22166c02a817902ee0dac25b812910a501be08c88fa80af015c070806d08b635840484057803a015c083851080af038403680df009203e40ee82191f6e015c09384b680af200c18f4049897600ec05f805701f2007425c806f06be0d5c7ea923d199e0b1416d865700920a9c7f590ad009607bc11993590ba901be25c803b017e10cc07c801d00b60aa4037951b04e2020a02bc0f9003a00ec21980bf00ae016c154806f2a3641e4041c39f28ad01be00e82a300b602043b84057807602fc21980f909120d7c1ab80171faa333c1898057066e4f2422e8faa80af00ec00e84b9061a11ec14e836a80930d7c01d8fd51ee5009e2db82da803b007402480830a12009c10f8884803b012400e808300ae0dac23d84b680af0d8401f8027003a01bc02b822f044101be01f840f21a9012610f8845004f026400ec0830092121400e811906ae08840e2806f004e010437c80bd021e332c229402780920c14037835706c20d7400e811904424b4425b812924b6009c79782d906ee44dc35a91f4804f012400e81190442009c045406f86ae071441a806e8117063c1ea406f803a0464024822106f20c1423b806f00821be405e80b9103501be11083790ad2011a024c01d0092019600983208093019400e8083004e011c0248357038a19c472d83d508b6496419281550efe3582024c047003a009c037804903b901be07080b280cb011c37c8e66803b020ca53802f008e0074032805b08661dac6b6802f00dd0196219802f019219c400e8047052623fc032401d886619c4017801d01920884126804906ad007604580df003a09b4049836b045e0d5c1ae84bb23364f9ca144093857e0c12045c0d5008d01be05f8335065e01bc8fd801680df086c04989f280cb333c09182bb029101261168c94807700f41d2802f007610cc686403b807601bc02483a5004216e422e824106be0f8c095951b05ae02941de811b03c60c0201dc06f00920e940178357002e022c17b8ccf060e00ec2dc821719be0cdc19583b50ad610b201dc3a5005e01bc00b808b05ee333c18382b50092016c0dc803b06ae088c13b843318b6348c65481df015a02741d68065026502b617b81b906b21e6c3a2849b030601941e3409d80b6348c79782a519be1afc692406583720bdc62d87e100ca26142c790c10eae0742045c3a5005e10cc22e8d0c80df0e94219802f0b763432024c3a5005e10cc023803d009216ec0388cdf053232a2024c049007a0e94017806f199e0c24064808b075a04cc1208ae9014a489439790e92222082c110408b874a00bc06486710005012601e83a5005e337c064843308ba348c0248a430d7e01c2024c3a508ba00f401780470866012404583b280930e94219802f007a01bc667830919be11740058047013a09044e394b70092202c0ef8765041219c426a409d808e022e32c80718ce23492037c02105ae0d3a01ac1e70cd9008601085bb074a00d401ec06f00e2002a01ac433005e127c435402187fe008401a85b9074a10cc017829510d500d61df83e30256029403781bf018e1ccc3f782d0804300841df8241002e0ea48fc4021874a00f4219803500420b5c120817b007e020201ac3a5007a10cc11680f1006900f6120801703824c1a01ac2410b72005c385835923f205743cd879f03661edc39a806f0776100404540218b720084120801680431c2c1ac91f90abe1e6c0d98be90eca01bc8618bd2802712d40138489003e090400b803b00ce0f541c2825d0026008400582cb030605d40dc8359023a1e6c2ab87d508d9008612080170076008417b80ce8043046412083d5070a004c00b842300421d3c50f803d01810086057823d19c9004e12e8013002e00ec05680d9004202bc04e8034804306f41ac879b0faa036ca15846b0892) (ReplayFast.packedGroup 6 0x25400f88fb1ac100b6219800e8057337c2098cce8043000413a400f8016003c0e68006801f000400582bd2299002e00084fc800f001c02d80210016063c110400b8016001c0108357006e011c07e800f00021352010c00706ae00dc00580470002008407081e70d0200ec7008aed0da500860038357006e002c023800101fa0a5c04c82030dcd002e003805b054a43d4151827700020d5c01d835105fe00dc0f6875b0f26002c01881650086008c72180210c19008e0008ae3004a1364014400b800e016c13b82a5054600ec1ab835105fe00dc011845b000243d40f6875b0f2620141ad802d00160d1c0588e4315662b8c0128029109200ac35f86310c5e18cc19e833f0a7e0c2c03a81470e064a7c43e807d1d863834050812d032900a600080288063001c02d8277054a0a8c01d835706a20bfc01b802308b610cc1ae835b000200c430680eb1b121ddc21a929f187e4da404f843b217e53b4071841109b500c613b803b1c860972014ccf503ea3b92012c0011099008e00090f503da1d6c3c98805005a515c6fb8083073a0cf4185929f0c82390c015853f0cd234d2010c7770c9a10d40cc847323c2179402f4007800e00041ab802106be007401280231779009600e80490865008e00083f70051008601180e10061001e019835700a2071400380210566013c01f800110c600940bb86dc809f00040288045004a1f1c659402580020812010c0010c9e190c02586dd02aa02aa003c03306ae4bf4370835f004200040e28263000e009414f8603177a00fe00a8432804b0d5c0e2835f008a12dc0bf81570049001e000804304ee008c89f80e1110e224c00380591c86055c074850b01a100f60738267183500ce000803d06ae0d7c01f801d006603840278bbc806700f401f801d06ae0d7c0288001013a017422d9337053e044401991b31956012c35f81f880bb02741af804f803a0004088886307ae4cfc71781e8807f00fc1ab8051007a0a9c87a827706a2000493990ab0eb61e4c02787c708b629b418580011956012c04581f8809f00fc01e800110c607a40069448807f0d5c01e824906ae014411092cd007e10cc22293d7065100fe1ab8051000214ba01ec02306ae0d7c070800101ad00c60008047052237d414b815e80530f5c2494007817600060338001005e08ac1304001800200bc01882b300ba00f40148343000d00a6115802f033a000413b803d006200fc159800906a20d0c87a86110eb61e4c801927509b200a201fc0b10b523764a3081631b8600a434786bf10aa17a2018c03d000209dc017822b033a04f4070803128c2040c93a8d530052002486083510eb61e4c19d830b189e0ca2018c02f045606740708e93007a00c4000827700c218443ae875b0e7e1e4c01f8fab1c2640047fa8d8f019a059c1a8833f0d863fec02782ed007230847f68f250f65013e07082a5011e3cac6d08f08807f0004017806100c900f60008277005e08ac0ce83a500c200fc070804f007a019610082ed00bb023c0ee404f9c8600f40fb860108ae0fc201fc00104ee00bc11583a50162390a01ece430c2e115c41540018002011c01782c700c20dcc01e828d052e0a0417680090d920d6c13281e701c200fc027826d009a28dc0ee8057845600bc18b83150b2a06ac090823104fe168a027c0931bd500fe017822b033a0b1c2bd8d2b080237b201ec373005e08ac0ce8f48800f001ca30402988724002012c2ff01a6233200dc2410017006c005835707c62714035802515c22ba42f5802900762b02014c11900d2343a012c00b15d2148c01f801b00160f8c4e281b700d6228c44f81450b4222ac27d85eb007602242d685b10db217d42fd85f70d2a1fb43f5908301fe013c3a287d50f76026c04b80a10322028c09c8adb071e10741ee8405004a232c042401b829e002e014800b00ca16dc00d8365028a017200dc029007a002c03589b700ca1c0c2db8357138e17ac30d880b104a015c4dc819b21f626f4244867b0d2e195c00d405780520194005806b06ae01ec0d1899d06a626fa005c3570052019438185b7007a002c0c982fd00ae0d940f985eb00e21864405882529aa53b40b4407183e61c0c36b85fb03a6066c413816909be535400d88230cae02a202bc057268212bc3f693d5104a181a014c02900e200ec0534071810e1c0c2db802906ae01c44e082fd069a023417f804710d2006a046c9c10cde02ba038c8cb010e01c41c4885b00ae0e9405684070b6e00a41ab9267299a21d4161831b0fda1fbc36c85f70bf2064405182f3011a1f5440680470c3615bc0a989bd08e2032c2374071810e1c0c2db835700160bf458e834d00e20832056c0870b6e00a40568057016612bc1c4839903a502ce0058527137102b64e081eb15e22b1a046c18505fa0b9c08f40878052045c21483c5037e0bf4046407185fe011c0ea801a80530d5c0568029008e0bcc043865900e2045c21481b707061064a76803b00fd01c60148047010e19642db80b3005e10cc03840b38052011c043865905e60d3402d86710285021e4e383af03e64b945788add1596066c01d8ac280530d5c1af82ff015a021c2db811708520ebc1e0801b036e12a4014408786ae0d7c16b80ad0166006c32b80b7010e1a7421488290bd6444a05bcd4306ad02ce05689c70cde021a056c7030df6)) (q (ReplayFast.packedGroup 5 0xd741ad800304ee001400880670442002c003827700220a0a005c2c7027a0d741ad82770a8a09b418282bf00ae09cc33b8231035100260048004800f0b1c02693fb0582015c51b4005800a000c13b80070ce2004a003c00304ee0034002c3db000a002c001827706b625ac003921b0b0a4c840c48328800f09dc1ad896b000e003c968804103b60a12003c35b04ee001c2a280410d0e18841ec401384ee0074007400b80164532007c00128ae00d40e1839d03fa0a6c6e3400b80064bbc001808104ee001c005400d800a001c13b801d001719c42a24007806e08cc11a8076800b0c74001c047000608ac0024003808e000c003824106b60b1c09e835d00160d2411080a5259a08749f891f50aa215642ca8397001a0b5412c80530756055c1cd8480801b011c09e821d27e21ab462781968017000c0038241058e0d74110924d008e019c00582a5000248346a3400b808e1ec48be8067058e04f41588587183600f418b859d07a1001e00480038002011c110808f0ef637dc033840128b10006000805b00060034000805b00150006000800700060036070806c80030034007800722e2000464a88fb002601140008007001a45c4102401380022ef464a835706be0f5c1ca400f800e000c01c400d800e000c0364007801a001c00780470006005403380e10562004c422401580024532007c007008e023c110400d80ce001c0238221011e000493980030046038415890f521561d743ad87a90f2600340078001020e10cc0478357060e0854129830f072635aa006c0470442023c01180e1000249cc87a90ab0eba1ea43ad879300060034007c241241a00541aa85912582437a006c0470442023c01180e1000249cc87a90ab0eba1ea40068003056203b400b83570426003a006c00119be009467092c10da5001e001800104ee007c110801901c21114003837b03ea0a2411687410b36425404080550f8e00340f2835b12ca191a00cc01f0442000c0008021000e45c40148241241a0062014c01f0042001c8b8835711f6008e99680011bee10043bd401f80060a1a00ac08f00520094000932d01c22b8c35f845b088a09dc1a882ff00460cf40b2830b00e5003e05a82c908361a8a003c00305320e9a001c067001e001c219806f0006001c0238485000207e414c804a8007003c070800304ee0a8c003803b002a090467c401585ae097472180790689000e003800f01c2000c016845b0122084c0ee4003800e000c120800f01c20acc13b825f005a0e9400a8017000200ac0ff82f11ed62cdc13e4003801e038415980130002007c0168095168207fc00181d6803f003c0708007005a) (q (ReplayFast.packedGroup 1 0xbb401380008007001402d8433000500160338119000d00060008e72800700ec0008005017e01fc00182770ce24a4c2f58ec0800f00048ea40058012) (ReplayFast.packedGroup 0 0x140178003086600ec64a80011faa018c1af801b1fee0e8a000c07f0866)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28382 : (runProg 6 (evenMask 217) (s28382,get4 s28382 0) p28382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h70 h76 h82 h84 h86 h88 h94 h104 h106 h124 h126
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3810,Z7766,(R u1 Z3 1)⟩,⟨(R u20 Z985 20),(R (R Z5005 u76 76) u106 106),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R u38 Z1943 38),(R (R Z5851 u106 106) u126 126),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2834 127),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4180,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1293,(R Z5150 u106 106),Z1293,Z1293⟩,⟨Z2237,Z6732,Z2237,Z2237⟩,⟨(R u127 Z3056 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z484,(R Z4704 u124 124),Z484,Z484⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5535 u106 106),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u38 Z2365 38),Z6855,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3268 63),Z7396,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4866 u124 124),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1762 u106 106),Z5712,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2572 113),(R (R Z6990 u70 70) u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3575,Z7684,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3858,Z7810,(R u65 Z30 65)⟩,⟨(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R Z5035 u76 76) u126 126),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94),(R (R u86 (R (R Z1127 u70 70) u82 82) 86) u94 94)⟩,⟨Z2084,Z6018,Z2084,Z2084⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7155 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z300,(R Z4362 u124 124),Z300,Z300⟩,⟨Z1311,(R (R Z5192 u124 124) u126 126),Z1311,Z1311⟩,⟨Z2254,(R Z6755 u82 82),Z2254,Z2254⟩,⟨Z3097,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4744 u76 76) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1496 u94 94),(R Z5566 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6880,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,(R Z7585 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R Z4909 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R (R Z5737 u106 106) u126 126),Z1815,Z1815⟩,⟨(R u113 Z2634 113),(R Z7014 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7708 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R (R Z7829 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5055 u76 76) u126 126),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2140,(R (R Z6466 u40 40) u104 104),Z2140,Z2140⟩,⟨(R u113 Z2946 113),(R Z7175 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4516,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1371,(R Z5471 u124 124),Z1371,Z1371⟩,⟨Z2318,Z6790,Z2318,Z2318⟩,⟨Z3196,(R Z7292 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z591,Z4805,Z591,Z591⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5604,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2515 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R Z7635 u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z768 15),(R Z4962 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1848,(R Z5769 u106 106),Z1848,Z1848⟩,⟨(R Z2694 u124 124),(R Z7034 u70 70),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3684,(R Z7731 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z141,(R Z4080 u76 76),Z7847,Z141⟩,⟨Z1264,Z5127,Z1264,Z1264⟩,⟨Z2156,(R (R Z6647 u40 40) u104 104),Z2156,Z2156⟩,⟨Z2984,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2984,Z2984⟩⟩,⟨⟨(R u65 Z441 65),Z4628,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,(R Z5504 u124 124),Z1400,Z1400⟩,⟨Z2349,(R Z6834 u94 94),Z2349,Z2349⟩,⟨(R u127 Z3249 127),Z7357,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4825 u126 126),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z5662 u126 126),Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z6972 u70 70),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z7657,Z3500,Z3500⟩⟩,⟨⟨(R u20 Z922 20),(R Z4979 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u38 Z1874 38),(R Z5820 u106 106),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2743 113),Z7066,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3737,(R (R Z7750 u40 40) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3827,(R (R Z7779 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z5009 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨(R Z2001 u40 40),(R Z5859 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2847 127),(R Z7127 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4318,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1297,(R Z5173 u106 106),Z1297,Z1297⟩,⟨Z2242,Z6742,Z2242,Z2242⟩,⟨(R u127 Z3063 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4720 u126 126),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5540 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2378,(R (R Z6864 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u63 Z3272 63),Z7450,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4887 u106 106) u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1787,(R Z5716 u126 126),Z1787,Z1787⟩,⟨Z2594,(R Z6995 u70 70),Z2594,Z2594⟩,⟨Z3589,(R Z7689 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3862,Z7815,(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5040 u76 76) u106 106) u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2108,(R Z6182 u82 82),Z2108,Z2108⟩,⟨(R u88 Z2900 88),Z7159,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4368 u126 126),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1330,(R Z5429 u124 124),Z1330,Z1330⟩,⟨Z2258,(R Z6761 u82 82),Z2258,Z2258⟩,⟨(R u63 Z3128 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4748 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1503,(R (R Z5571 u106 106) u126 126),Z1503,Z1503⟩,⟨Z2477,(R Z6885 u70 70),Z2477,Z2477⟩,⟨Z3375,Z7593,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z754 79),(R Z4916 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1821,(R Z5741 u124 124),Z1821,Z1821⟩,⟨Z2647,(R (R (R Z7018 u40 40) u70 70) u104 104),Z2647,Z2647⟩,⟨Z3639,(R (R (R Z7714 u40 40) u94 94) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3885,Z7833,(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),Z5103,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2144,(R (R Z6543 u40 40) u104 104),Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4532,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R Z5486 u124 124),Z1381,Z1381⟩,⟨Z2328,(R Z6818 u94 94),Z2328,Z2328⟩,⟨Z3200,Z7333,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z622 15),Z4810,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5615 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R (R (R (R Z6910 u40 40) u70 70) u82 82) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3439,(R Z7640 u94 94),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z793 79),(R Z4966 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1858,(R (R Z5773 u106 106) u126 126),Z1858,Z1858⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z7043 u82 82),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3704,Z7737,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z152,(R Z4108 u76 76),Z7851,Z152⟩,⟨Z1273,Z5134,Z1273,Z1273⟩,⟨Z2203,(R Z6715 u70 70),Z2203,Z2203⟩,⟨Z2990,(R (R Z7227 u82 82) u94 94),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z450 65),(R Z4652 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1404,(R (R Z5508 u124 124) u126 126),Z1404,Z1404⟩,⟨(R u38 Z2353 38),Z6839,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3253 127),(R (R Z7363 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,Z4845,Z689,Z689⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5671 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2543 49),(R Z6977 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,(R (R Z7667 u40 40) u104 104),Z3517,Z3517⟩⟩,⟨⟨(R Z964 u84 84),(R Z4987 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1919 u102 102),(R Z5833 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2761 38),Z7102,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3758,Z7754,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,Z7795,(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),(R Z5015 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2019,(R (R Z5868 u124 124) u126 126),Z2019,Z2019⟩,⟨Z2855,Z7133,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),(R Z4342 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1302,(R (R Z5177 u106 106) u126 126),Z1302,Z1302⟩,⟨Z2246,Z6746,Z2246,Z2246⟩,⟨Z3086,(R Z7254 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z510 u106 106),(R Z4733 u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1470,Z5546,Z1470,Z1470⟩,⟨(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R Z6868 u40 40) u104 104),(R (R (R Z2400 u102 102) u106 106) u126 126),(R (R (R Z2400 u102 102) u106 106) u126 126)⟩,⟨(R u127 Z3299 127),Z7479,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4892 u124 124),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1797,Z5729,Z1797,Z1797⟩,⟨(R u49 Z2608 49),(R Z6999 u70 70),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3596,(R Z7693 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3868,(R (R Z7820 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u88 Z1159 88),(R (R Z5045 u76 76) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2130 u106 106),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2917 49),Z7163,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4440,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5442 u126 126),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2262,(R Z6768 u94 94),Z2262,Z2262⟩,⟨(R u127 Z3164 127),(R Z7283 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,Z4756,Z580,Z580⟩,⟨Z1510,(R Z5579 u124 124),Z1510,Z1510⟩,⟨Z2493,(R Z6891 u70 70),Z2493,Z2493⟩,⟨Z3394,(R (R Z7615 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z760 15),(R Z4952 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,Z5747,Z1828,Z1828⟩,⟨(R u20 Z2660 20),(R Z7026 u70 70),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3647,(R Z7719 u94 94),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4008,Z7838,(R u65 Z117 65)⟩,⟨(R u88 Z1228 88),(R Z5108 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2148,Z6591,Z2148,Z2148⟩,⟨Z2966,(R Z7185 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z414 1),Z4543,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1390,(R Z5491 u106 106),Z1390,Z1390⟩,⟨Z2339,Z6824,Z2339,Z2339⟩,⟨(R u63 Z3233 63),Z7342,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4814,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1606,(R Z5649 u126 126),Z1606,Z1606⟩,⟨(R u113 Z2530 113),(R (R Z6921 u70 70) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z7644,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4971 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1865 u104 104),Z5780,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2712 49),(R Z7049 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3715,(R (R Z7741 u40 40) u104 104),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z4132,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1285,Z5138,Z1285,Z1285⟩,⟨Z2214,(R Z6722 u70 70),Z2214,Z2214⟩,⟨(R (R (R Z3014 u106 106) u124 124) u126 126),(R Z7234 u82 82),(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z3014 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z471,(R Z4663 u106 106),Z471,Z471⟩,⟨(R u20 Z1408 20),Z5522,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨(R u38 Z2357 38),Z6844,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3259 127),(R (R Z7381 u40 40) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z4852 u106 106),Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5691 u106 106) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6981 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3536,(R (R Z7671 u40 40) u104 104),Z3536,Z3536⟩⟩,⟨⟨Z969,(R Z4991 u76 76),Z969,Z969⟩,⟨(R u38 Z1929 38),(R (R Z5842 u106 106) u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u86 Z2792 86),(R Z7107 u94 94),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3762,Z7758,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R (R Z7800 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),(R (R Z5020 u76 76) u126 126),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2027 u104 104),(R (R Z5872 u124 124) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),(R (R Z7145 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u38 Z256 38),Z4352,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1306,(R Z5188 u124 124),Z1306,Z1306⟩,⟨Z2250,(R Z6751 u82 82),Z2250,Z2250⟩,⟨Z3093,(R Z7262 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z517 15),(R Z4739 u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1492,(R Z5559 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6875,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3318,Z7577,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),(R Z4901 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1809,(R Z5733 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R (R (R Z7009 u40 40) u70 70) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3615,(R (R (R Z7698 u40 40) u94 94) u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3876,(R (R Z7825 u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z1167,(R Z5051 u76 76),Z1167,Z1167⟩,⟨Z2135,Z6338,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z7167,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4468 u126 126),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1364,(R Z5462 u124 124),Z1364,Z1364⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6776,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3184,(R Z7287 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z587,(R Z4767 u126 126),Z587,Z587⟩,⟨Z1519,(R Z5584 u124 124),Z1519,Z1519⟩,⟨Z2503,(R Z6900 u70 70),Z2503,Z2503⟩,⟨Z3412,Z7626,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z764 15),(R Z4958 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1838,(R Z5751 u126 126),Z1838,Z1838⟩,⟨(R u20 Z2666 20),(R Z7030 u70 70),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3661,(R Z7726 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4048 u126 126),Z7843,(R u65 Z128 65)⟩,⟨Z1257,Z5112,Z1257,Z1257⟩,⟨Z2152,(R (R Z6635 u40 40) u104 104),Z2152,Z2152⟩,⟨Z2978,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z426 1),(R Z4561 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1395,Z5496,Z1395,Z1395⟩,⟨Z2344,Z6828,Z2344,Z2344⟩,⟨(R u63 Z3241 63),(R Z7350 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4820,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R Z5656 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R Z6929 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,Z7649,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4975 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1869 u104 104),(R Z5785 u126 126),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2731 113),Z7058,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3725,Z7746,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4160,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1289,Z5144,Z1289,Z1289⟩,⟨Z2223,(R Z6727 u70 70),Z2223,Z2223⟩,⟨Z3018,(R (R Z7238 u82 82) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z480,Z4676,Z480,Z480⟩,⟨(R u20 Z1412 20),(R Z5530 u124 124),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2361,(R (R Z6849 u40 40) u104 104),Z2361,Z2361⟩,⟨Z3264,Z7389,Z3264,Z3264⟩⟩,⟨⟨Z710,(R Z4857 u124 124),Z710,Z710⟩,⟨Z1754,(R Z5705 u124 124),Z1754,Z1754⟩,⟨(R u49 Z2551 49),(R (R Z6986 u70 70) u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3561,Z7679,Z3561,Z3561⟩⟩,⟨⟨(R u20 Z978 20),(R (R Z5000 u76 76) u124 124),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u38 Z1933 38),(R Z5847 u106 106),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2811 63),Z7113,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3767,Z7762,Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,Z7767,(R u1 Z4 1)⟩,⟨(R u20 Z986 20),(R Z5006 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u38 Z1944 38),(R (R (R Z5852 u106 106) u124 124) u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z2837 127),(R Z7123 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4184 u124 124),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1294,Z5154,Z1294,Z1294⟩,⟨Z2238,(R Z6737 u94 94),Z2238,Z2238⟩,⟨(R u127 Z3057 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z485,(R Z4708 u126 126),Z485,Z485⟩,⟨(R (R Z1442 u84 84) u124 124),Z5536,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u38 Z2366 38),(R (R Z6856 u40 40) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3269 63),(R Z7423 u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4867 u126 126),(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5713,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2573 113),(R Z6992 u70 70),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3577,Z7685,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3859,Z7811,(R u65 Z32 65)⟩,⟨Z1129,(R (R Z5036 u76 76) u106 106),Z1129,Z1129⟩,⟨Z2104,Z6019,Z2104,Z2104⟩,⟨(R u88 Z2889 88),(R (R Z7156 u40 40) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4363 u124 124),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1317,Z5420,Z1317,Z1317⟩,⟨Z2255,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2255,Z2255⟩,⟨Z3124,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),(R Z4745 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1497 u94 94),(R Z5568 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2454,Z6881,Z2454,Z2454⟩,⟨Z3327,(R Z7587 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z4910 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z5738,Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R Z7015 u70 70),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R Z7710 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3881,(R (R Z7830 u40 40) u104 104),(R (R Z87 u70 70) u82 82)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5056 u76 76) u124 124) u126 126),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2141,(R (R Z6467 u40 40) u104 104),Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R Z7176 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4524,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1375,(R Z5472 u126 126),Z1375,Z1375⟩,⟨Z2319,(R (R Z6811 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3197,(R (R Z7300 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z618,(R Z4806 u106 106),Z618,Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5606 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2518 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3432,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z786 79),(R Z4963 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1852,(R Z5770 u106 106),Z1852,Z1852⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z7035 u70 70),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3686,(R Z7732 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),(R (R Z4096 u76 76) u106 106),Z7848,(R u20 Z147 20)⟩,⟨Z1265,Z5128,Z1265,Z1265⟩,⟨Z2159,(R (R Z6651 u40 40) u104 104),Z2159,Z2159⟩,⟨Z2987,(R Z7222 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z446 65),Z4632,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R Z5505 u126 126),Z1401,Z1401⟩,⟨(R u38 Z2350 38),(R Z6835 u94 94),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3250 127),Z7359,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,(R Z4836 u124 124),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5665 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2540 113),(R Z6974 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3508,(R (R Z7660 u40 40) u104 104),Z3508,Z3508⟩⟩,⟨⟨Z943,(R Z4980 u76 76),Z943,Z943⟩,⟨Z1897,(R (R Z5821 u106 106) u124 124),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z7067,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3738,(R (R Z7751 u40 40) u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,Z7788,(R u1 Z18 1)⟩,⟨Z1023,(R (R Z5010 u76 76) u124 124),Z1023,Z1023⟩,⟨(R Z2002 u40 40),(R Z5860 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z7130 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4322,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1298,(R Z5174 u106 106),Z1298,Z1298⟩,⟨Z2243,Z6743,Z2243,Z2243⟩,⟨(R Z3068 u124 124),(R Z7251 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4724 u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,(R Z5541 u126 126),Z1447,Z1447⟩,⟨(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R Z6865 u40 40) u104 104),(R (R (R Z2395 u102 102) u106 106) u126 126),(R (R (R Z2395 u102 102) u106 106) u126 126)⟩,⟨(R u63 Z3273 63),Z7451,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4888 u106 106) u126 126),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,(R Z5725 u106 106),Z1788,Z1788⟩,⟨(R u49 Z2595 49),(R Z6996 u70 70),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,(R (R (R Z7690 u40 40) u94 94) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3863,Z7817,(R u1 Z37 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z5041 u76 76) u106 106) u126 126),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2109,(R Z6186 u82 82),Z2109,Z2109⟩,⟨(R u88 Z2903 88),Z7160,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4396 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5430 u126 126),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2259,(R Z6762 u82 82),Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4749 u76 76) u124 124),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1504,Z5573,Z1504,Z1504⟩,⟨(R Z2478 u40 40),(R Z6888 u70 70),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3378,Z7594,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z757 79),(R Z4917 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1822,(R Z5742 u126 126),Z1822,Z1822⟩,⟨Z2652,(R (R (R Z7019 u40 40) u70 70) u104 104),Z2652,Z2652⟩,⟨Z3641,(R (R (R Z7715 u40 40) u94 94) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z113,Z3886,Z7835,Z113⟩,⟨(R u88 (R u86 Z1222 86) 88),Z5104,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2145,Z6558,Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R Z7182 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z385 88),Z4536,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1382,(R Z5487 u126 126),Z1382,Z1382⟩,⟨Z2329,Z6819,Z2329,Z2329⟩,⟨Z3201,(R (R Z7336 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z630 15),(R Z4811 u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5616 u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R Z7641 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z794 79),(R Z4967 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1859,Z5775,Z1859,Z1859⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R (R Z7046 u40 40) u82 82) u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3706,Z7738,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4116 u76 76) u124 124),Z7852,(R u20 Z158 20)⟩,⟨Z1274,Z5135,Z1274,Z1274⟩,⟨Z2210,(R Z6719 u70 70),Z2210,Z2210⟩,⟨Z2991,(R Z7228 u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z452 65),(R Z4656 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1405 20),Z5510,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2354,(R (R Z6841 u40 40) u104 104),Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R (R Z7370 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R Z4848 u126 126),Z690,Z690⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5688 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6978 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3521,(R (R Z7668 u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R Z965 u84 84),(R Z4988 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1920 u102 102),(R Z5839 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u38 Z2767 38),Z7104,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3759,Z7755,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3832,(R (R Z7797 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u86 Z1051 86),(R Z5017 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2022,(R Z5869 u124 124),Z2022,Z2022⟩,⟨Z2859,Z7134,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),(R Z4344 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1303,(R Z5182 u126 126),Z1303,Z1303⟩,⟨Z2247,Z6747,Z2247,Z2247⟩,⟨Z3087,(R Z7255 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4736 u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1471,Z5547,Z1471,Z1471⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6870,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3300 127),Z7487,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4893 u126 126),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1798,(R Z5730 u124 124),Z1798,Z1798⟩,⟨(R u49 Z2610 49),(R Z7000 u70 70),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3602,(R Z7694 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3873,(R (R Z7821 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R u88 Z1161 88),(R (R Z5046 u76 76) u126 126),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2131 u106 106),(R Z6222 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2920 49),Z7164,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4444 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5447 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2264,(R (R Z6772 u40 40) u104 104),Z2264,Z2264⟩,⟨(R u127 Z3165 127),(R Z7284 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z581,Z4757,Z581,Z581⟩,⟨Z1512,Z5581,Z1512,Z1512⟩,⟨Z2496,(R (R (R Z6894 u40 40) u70 70) u104 104),Z2496,Z2496⟩,⟨Z3395,(R (R Z7617 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R Z4953 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1832,(R Z5748 u124 124),Z1832,Z1832⟩,⟨(R u20 Z2662 20),(R Z7027 u70 70),(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3649,(R Z7720 u94 94),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u106 106),Z7839,(R u65 Z118 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5109,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2149,(R (R Z6603 u40 40) u104 104),Z2149,Z2149⟩,⟨Z2971,(R Z7186 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u1 Z415 1),Z4544,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1392,(R (R Z5492 u106 106) u124 124),Z1392,Z1392⟩,⟨Z2340,Z6825,Z2340,Z2340⟩,⟨(R u63 Z3234 63),(R Z7343 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4815,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),(R Z5650 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6922 u70 70),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3465,(R (R Z7645 u40 40) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4972 u76 76) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1866 u104 104),(R Z5782 u126 126),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2713 49),(R Z7050 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3716,Z7742,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,Z4140,Z163,Z163⟩,⟨Z1286,Z5140,Z1286,Z1286⟩,⟨Z2217,(R Z6723 u70 70),Z2217,Z2217⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7235 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨Z472,(R Z4664 u106 106),Z472,Z472⟩,⟨(R u20 Z1409 20),(R Z5525 u106 106),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2358,Z6845,Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R (R Z7382 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,Z4854,Z696,Z696⟩,⟨Z1712,(R (R Z5692 u106 106) u126 126),Z1712,Z1712⟩,⟨(R u49 Z2548 49),(R (R Z6982 u70 70) u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,(R (R Z7672 u40 40) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u20 Z972 20),(R Z4992 u76 76),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u38 Z1930 38),(R Z5843 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R (R Z2800 u102 102) u126 126),Z7108,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3763,Z7759,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R (R Z7801 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u86 Z1058 86),(R (R Z5029 u76 76) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2028 u104 104),Z5978,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7149,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z260 38),Z4354,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1307,(R Z5189 u126 126),Z1307,Z1307⟩,⟨Z2251,(R Z6752 u82 82),Z2251,Z2251⟩,⟨Z3094,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z518 15),(R Z4740 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1493,Z5563,Z1493,Z1493⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6877,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,(R Z7578 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4903 u124 124) u126 126),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1812,(R Z5734 u106 106),Z1812,Z1812⟩,⟨(R u113 Z2624 113),(R Z7010 u70 70),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3616,(R Z7702 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3877,(R (R Z7826 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1168,(R (R Z5052 u76 76) u124 124),Z1168,Z1168⟩,⟨Z2137,(R (R Z6423 u40 40) u104 104),Z2137,Z2137⟩,⟨Z2935,Z7169,Z2935,Z2935⟩⟩,⟨⟨(R u79 Z346 79),Z4472,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1366,(R Z5466 u106 106),Z1366,Z1366⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6777,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3186,(R Z7289 u82 82),Z3186,Z3186⟩⟩,⟨⟨Z588,Z4799,Z588,Z588⟩,⟨(R Z1521 u22 22),(R Z5585 u126 126),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2504 u104 104),(R (R Z6901 u70 70) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3413,Z7629,Z3413,Z3413⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4959 u76 76) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1844 u40 40),(R (R Z5752 u124 124) u126 126),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u20 Z2667 20),(R Z7031 u70 70),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3672,(R Z7727 u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4061 u76 76),Z7844,(R u65 Z129 65)⟩,⟨Z1259,(R Z5113 u124 124),Z1259,Z1259⟩,⟨Z2153,(R (R Z6636 u40 40) u104 104),Z2153,Z2153⟩,⟨Z2979,(R Z7215 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z434 65),(R Z4584 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1397,(R Z5497 u124 124),Z1397,Z1397⟩,⟨Z2345,(R Z6829 u94 94),Z2345,Z2345⟩,⟨(R u63 Z3245 63),(R Z7352 u94 94),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4822,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1649 88),Z5659,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2535 113),(R Z6931 u70 70),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,Z7650,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4976 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1870 u104 104),(R Z5786 u124 124),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2732 113),(R (R Z7061 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3726,Z7747,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4164 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1290,Z5145,Z1290,Z1290⟩,⟨Z2224,(R Z6728 u70 70),Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z481,Z4680,Z481,Z481⟩,⟨Z1413,(R Z5531 u126 126),Z1413,Z1413⟩,⟨(R u38 Z2362 38),Z6851,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3265 63),Z7390,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4858 u126 126),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5706 u126 126),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2568 113),(R (R Z6987 u70 70) u94 94),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3563,Z7681,Z3563,Z3563⟩⟩,⟨⟨(R u20 Z979 20),(R (R Z5001 u76 76) u126 126),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨(R u38 Z1934 38),(R (R Z5848 u106 106) u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u63 Z2814 63),Z7114,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3771,Z7763,Z3771,Z3771⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3823,Z7768,(R u1 Z5 1)⟩,⟨(R u20 Z990 20),(R Z5007 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R (R u38 Z1945 38) u40 40),Z5857,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z2840 127),(R Z7124 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,(R Z4188 u126 126),Z194,Z194⟩,⟨Z1295,(R Z5156 u126 126),Z1295,Z1295⟩,⟨Z2240,Z6738,Z2240,Z2240⟩,⟨(R u127 Z3061 127),(R Z7248 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z491,Z4712,Z491,Z491⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z5538,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2367,Z6860,Z2367,Z2367⟩,⟨(R u63 Z3270 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4885 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1765,Z5714,Z1765,Z1765⟩,⟨(R u113 Z2575 113),(R Z6993 u70 70),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3578,Z7687,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,Z7813,(R u65 Z34 65)⟩,⟨(R Z1150 u24 24),(R (R Z5038 u76 76) u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2105,(R (R (R Z6075 u40 40) u70 70) u104 104),Z2105,Z2105⟩,⟨(R u88 Z2892 88),(R (R Z7157 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4364 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1318,(R Z5424 u106 106),Z1318,Z1318⟩,⟨Z2256,(R Z6759 u82 82),Z2256,Z2256⟩,⟨(R u63 Z3126 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4746 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1499,(R Z5569 u106 106),Z1499,Z1499⟩,⟨(R Z2475 u40 40),Z6882,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3345,Z7589,Z3345,Z3345⟩⟩,⟨⟨(R u79 Z750 79),(R Z4911 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,Z5739,Z1818,Z1818⟩,⟨(R u113 Z2636 113),(R (R (R Z7016 u40 40) u70 70) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7711 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,(R (R Z7831 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z5088,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2142,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R (R Z7177 u82 82) u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4525 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1376,(R Z5481 u106 106),Z1376,Z1376⟩,⟨Z2326,Z6815,Z2326,Z2326⟩,⟨Z3198,(R Z7321 u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z620 15),Z4807,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5607 u126 126),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,(R Z7638 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4964 u76 76) u124 124),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1853,(R Z5771 u106 106),Z1853,Z1853⟩,⟨(R Z2696 u84 84),(R Z7036 u70 70),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3697,(R (R Z7734 u40 40) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z148,(R Z4098 u76 76),Z7849,Z148⟩,⟨Z1267,(R Z5131 u106 106),Z1267,Z1267⟩,⟨Z2189,(R Z6713 u70 70),Z2189,Z2189⟩,⟨Z2988,(R Z7224 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z447 65),(R Z4644 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1402 20),(R Z5506 u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2351,(R Z6836 u94 94),Z2351,Z2351⟩,⟨(R u127 Z3251 127),Z7360,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,Z4838,Z671,Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5668,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2541,(R (R (R Z6975 u40 40) u70 70) u104 104),Z2541,Z2541⟩,⟨Z3510,Z7663,Z3510,Z3510⟩⟩,⟨⟨Z960,(R Z4981 u76 76),Z960,Z960⟩,⟨Z1912,(R (R Z5822 u106 106) u126 126),Z1912,Z1912⟩,⟨(R u113 Z2745 113),(R Z7096 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3739,(R (R Z7752 u40 40) u104 104),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,Z7789,(R u65 Z19 65)⟩,⟨(R Z1045 u22 22),(R (R Z5011 u76 76) u126 126),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2015,(R (R Z5862 u124 124) u126 126),Z2015,Z2015⟩,⟨(R u127 Z2850 127),Z7131,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4326,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1299,(R Z5175 u106 106),Z1299,Z1299⟩,⟨Z2244,Z6744,Z2244,Z2244⟩,⟨Z3080,(R Z7252 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4728 u126 126),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1452,Z5543,Z1452,Z1452⟩,⟨(R (R Z2398 u102 102) u126 126),(R (R Z6866 u40 40) u104 104),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3274 63),(R (R Z7470 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4890,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,Z5727,Z1789,Z1789⟩,⟨(R u49 Z2597 49),(R Z6997 u70 70),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3593,(R Z7691 u94 94),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,(R (R Z7818 u40 40) u104 104),(R u1 Z38 1)⟩,⟨(R u88 Z1156 88),(R Z5043 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2121,(R (R Z6190 u82 82) u94 94),Z2121,Z2121⟩,⟨(R Z2906 u104 104),Z7161,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4420 u126 126),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R Z1336 u82 82) u94 94),Z5439,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2260,(R Z6763 u82 82),Z2260,Z2260⟩,⟨(R u127 Z3162 127),(R Z7279 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z569,(R (R Z4750 u76 76) u126 126),Z569,Z569⟩,⟨Z1506,Z5574,Z1506,Z1506⟩,⟨(R Z2479 u40 40),(R Z6889 u70 70),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3380,Z7595,Z3380,Z3380⟩⟩,⟨⟨Z758,(R (R Z4919 u76 76) u124 124),Z758,Z758⟩,⟨Z1826,Z5744,Z1826,Z1826⟩,⟨(R u20 Z2654 20),(R (R (R Z7020 u40 40) u70 70) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3642,(R (R (R Z7716 u40 40) u94 94) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,Z7836,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5105,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2146,(R (R Z6575 u40 40) u104 104),Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z7183 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u88 Z396 88),Z4539,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1388,(R Z5488 u106 106),Z1388,Z1388⟩,⟨Z2330,Z6820,Z2330,Z2330⟩,⟨Z3203,Z7340,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z632 15),(R Z4812 u126 126),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5635 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),(R (R Z6915 u70 70) u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z7642 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z810 u76 76),(R Z4968 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1860,Z5776,Z1860,Z1860⟩,⟨(R u49 Z2706 49),(R Z7047 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3708,Z7739,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4120 u76 76) u126 126),Z159,Z159⟩,⟨Z1282,(R Z5136 u124 124),Z1282,Z1282⟩,⟨Z2211,(R (R Z6720 u70 70) u94 94),Z2211,Z2211⟩,⟨(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z7231 u40 40) u82 82) u104 104),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z3012 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z459,(R Z4660 u106 106),Z459,Z459⟩,⟨Z1406,(R Z5519 u124 124),Z1406,Z1406⟩,⟨Z2355,Z6842,Z2355,Z2355⟩,⟨(R u127 Z3256 127),(R (R Z7378 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,Z4849,Z691,Z691⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5689 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6979 u70 70),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3524,(R (R Z7669 u40 40) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z4989 u76 76) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1922 u102 102),(R Z5840 u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2775 u22 22),Z7105,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3760,Z7756,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3841,(R (R Z7798 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u86 Z1052 86),(R Z5018 u76 76),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2024 u104 104),(R Z5870 u126 126),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,Z7135,Z2860,Z2860⟩⟩,⟨⟨(R Z244 u70 70),Z4348,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1304,Z5183,Z1304,Z1304⟩,⟨Z2248,(R Z6748 u82 82),Z2248,Z2248⟩,⟨Z3091,(R Z7256 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z512,(R Z4737 u76 76),Z512,Z512⟩,⟨Z1490,Z5548,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6873,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z7567 u94 94),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4899 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1799,(R Z5731 u126 126),Z1799,Z1799⟩,⟨(R u113 Z2621 113),(R (R (R Z7002 u40 40) u70 70) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3613,(R Z7695 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3874,(R (R Z7823 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u88 Z1162 88),(R Z5047 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2133 u106 106),(R (R Z6266 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2921 49),Z7165,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4452,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1341,(R Z5457 u106 106),Z1341,Z1341⟩,⟨Z2273,Z6774,Z2273,Z2273⟩,⟨(R u127 Z3166 127),(R Z7285 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z585,Z4758,Z585,Z585⟩,⟨Z1513,(R Z5582 u124 124),Z1513,Z1513⟩,⟨(R Z2501 u104 104),(R Z6895 u70 70),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3397,Z7619,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4955 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1833,(R Z5749 u126 126),Z1833,Z1833⟩,⟨Z2664,(R Z7028 u70 70),Z2664,Z2664⟩,⟨Z3651,(R Z7723 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,Z7841,(R u65 Z126 65)⟩,⟨Z1235,Z5110,Z1235,Z1235⟩,⟨Z2150,Z6618,Z2150,Z2150⟩,⟨Z2976,(R Z7187 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z421 1),(R Z4548 u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1393,(R (R Z5493 u106 106) u126 126),Z1393,Z1393⟩,⟨Z2342,Z6826,Z2342,Z2342⟩,⟨(R u63 Z3237 63),(R (R (R Z7346 u40 40) u94 94) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4816,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1629,(R (R Z5652 u124 124) u126 126),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R (R (R Z6925 u40 40) u70 70) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3488,Z7646,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4973 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1867 u104 104),Z5783,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2719 49),(R Z7052 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3719,Z7743,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z174,Z4147,Z174,Z174⟩,⟨Z1287,(R Z5141 u106 106),Z1287,Z1287⟩,⟨Z2218,(R (R (R Z6724 u40 40) u70 70) u104 104),Z2218,Z2218⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z7236 u82 82),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨Z475,(R (R Z4668 u106 106) u124 124),Z475,Z475⟩,⟨Z1410,Z5528,Z1410,Z1410⟩,⟨(R u38 Z2359 38),Z6846,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3261 127),Z7387,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,Z4855,Z697,Z697⟩,⟨(R u38 Z1723 38),(R Z5697 u126 126),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2549 49),(R (R Z6984 u70 70) u94 94),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3557,Z7674,Z3557,Z3557⟩⟩,⟨⟨(R u20 Z973 20),(R (R Z4995 u76 76) u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1931 38),(R Z5844 u106 106),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2806,(R (R Z7111 u40 40) u104 104),Z2806,Z2806⟩,⟨Z3764,Z7760,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3849,(R (R Z7802 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z1075,(R Z5030 u76 76),Z1075,Z1075⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7153 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u38 Z262 38),Z4358,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1308,(R Z5190 u124 124),Z1308,Z1308⟩,⟨Z2252,(R (R Z6753 u82 82) u94 94),Z2252,Z2252⟩,⟨Z3095,(R Z7267 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u15 Z519 15),(R Z4741 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1494 u94 94),(R Z5564 u124 124),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6878,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),(R Z4906 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1813,(R Z5735 u106 106),Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R Z7011 u70 70),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R (R (R Z7705 u40 40) u94 94) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R (R Z7827 u40 40) u104 104),(R u65 Z63 65)⟩,⟨Z1174,(R (R Z5053 u76 76) u126 126),Z1174,Z1174⟩,⟨Z2138,Z6438,Z2138,Z2138⟩,⟨(R u113 Z2940 113),Z7170,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z349,(R Z4488 u106 106),Z349,Z349⟩,⟨Z1369,Z5469,Z1369,Z1369⟩,⟨Z2295,Z6778,Z2295,Z2295⟩,⟨Z3194,(R Z7290 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z589,Z4800,Z589,Z589⟩,⟨(R Z1522 u22 22),(R (R Z5586 u124 124) u126 126),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R Z2505 u104 104),(R (R Z6902 u70 70) u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3417,Z7631,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z766 15),(R Z4960 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1846,(R Z5761 u106 106),Z1846,Z1846⟩,⟨Z2679,(R Z7032 u70 70),Z2679,Z2679⟩,⟨Z3680,(R Z7728 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4062 u76 76),Z7845,(R u65 Z130 65)⟩,⟨Z1260,(R Z5114 u126 126),Z1260,Z1260⟩,⟨Z2154,(R (R Z6639 u40 40) u104 104),Z2154,Z2154⟩,⟨Z2981,(R (R Z7216 u82 82) u94 94),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z437 65),(R Z4588 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1398,(R Z5498 u126 126),Z1398,Z1398⟩,⟨Z2347,(R Z6830 u94 94),Z2347,Z2347⟩,⟨(R u63 Z3247 63),(R (R Z7355 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4823,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1650 88),Z5660,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2536 113),(R (R (R Z6939 u40 40) u70 70) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3495,Z7651,Z3495,Z3495⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4977 u76 76) u124 124),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1871,(R Z5787 u126 126),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z7062,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3733,(R (R Z7748 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4168,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1291,(R Z5146 u124 124),Z1291,Z1291⟩,⟨Z2230,(R Z6729 u70 70),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7243 u82 82) u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z482,(R Z4688 u124 124),Z482,Z482⟩,⟨(R u20 Z1414 20),Z5532,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u38 Z2363 38),Z6853,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3266 63),Z7392,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4861 u106 106),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5707 u124 124) u126 126),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2569 113),(R (R Z6988 u70 70) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3572,Z7682,Z3572,Z3572⟩⟩,⟨⟨(R u20 Z980 20),(R Z5002 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u38 Z1941 38),(R (R Z5849 u106 106) u126 126),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2815 63),Z7117,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3773,Z7764,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3826,(R (R Z7777 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R (R u20 Z995 20) u24 24),(R Z5008 u76 76),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1977,(R Z5858 u124 124),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R Z7125 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z200 1),Z4314,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1296,(R Z5172 u106 106),Z1296,Z1296⟩,⟨Z2241,(R (R Z6741 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 Z3062 127),(R Z7249 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z502,(R Z4716 u124 124),Z502,Z502⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5539,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u38 Z2368 38),(R (R Z6863 u40 40) u104 104),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3271 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4886 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1786,(R Z5715 u124 124),Z1786,Z1786⟩,⟨(R Z2593 u82 82),(R (R (R Z6994 u40 40) u70 70) u104 104),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3579,(R Z7688 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z35,Z3861,Z7814,Z35⟩,⟨(R Z1151 u24 24),(R (R Z5039 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2107,(R (R Z6143 u40 40) u104 104),Z2107,Z2107⟩,⟨(R u88 Z2898 88),Z7158,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4366 u126 126),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1324,Z5427,Z1324,Z1324⟩,⟨Z2257,(R Z6760 u82 82),Z2257,Z2257⟩,⟨(R u63 Z3127 63),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4747 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R (R Z5570 u106 106) u124 124),Z1501,Z1501⟩,⟨(R Z2476 u40 40),(R (R Z6884 u70 70) u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3352,(R (R Z7590 u40 40) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4914 u76 76) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1820,Z5740,Z1820,Z1820⟩,⟨Z2645,(R (R (R Z7017 u40 40) u70 70) u104 104),Z2645,Z2645⟩,⟨Z3637,(R (R (R Z7713 u40 40) u94 94) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3883,(R (R Z7832 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),(R Z5095 u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2143,(R Z6522 u94 94),Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R Z7178 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4528 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1377,Z5484,Z1377,Z1377⟩,⟨Z2327,Z6817,Z2327,Z2327⟩,⟨Z3199,(R Z7332 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z621 15),Z4809,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5614,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R Z7639 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4965 u76 76) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1854,(R (R Z5772 u106 106) u124 124),Z1854,Z1854⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z7037 u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3703,Z7736,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4100 u76 76),Z7850,(R u20 Z149 20)⟩,⟨Z1268,Z5132,Z1268,Z1268⟩,⟨Z2191,(R (R Z6714 u70 70) u82 82),Z2191,Z2191⟩,⟨Z2989,(R Z7226 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z449 65),(R Z4648 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1403 20),(R Z5507 u126 126),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2352,(R Z6838 u94 94),Z2352,Z2352⟩,⟨(R u127 Z3252 127),Z7361,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z688,Z4839,Z688,Z688⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5669,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6976 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3515,Z7665,Z3515,Z3515⟩⟩,⟨⟨Z961,(R (R Z4984 u76 76) u106 106),Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z5826 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2753,(R (R Z7100 u40 40) u104 104),Z2753,Z2753⟩,⟨Z3756,(R (R Z7753 u40 40) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,Z7794,(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),(R (R Z5014 u76 76) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2016,(R Z5865 u126 126),Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z7132,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4328,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1301,(R (R Z5176 u106 106) u124 124),Z1301,Z1301⟩,⟨Z2245,Z6745,Z2245,Z2245⟩,⟨Z3085,(R Z7253 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4732 u124 124) u126 126),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1469,(R Z5544 u106 106),Z1469,Z1469⟩,⟨(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R Z6867 u40 40) u104 104),(R (R (R Z2399 u102 102) u106 106) u126 126),(R (R (R Z2399 u102 102) u106 106) u126 126)⟩,⟨(R u127 Z3298 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4891,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1796,Z5728,Z1796,Z1796⟩,⟨(R u49 Z2607 49),(R Z6998 u70 70),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3595,(R Z7692 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3866,(R (R Z7819 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u88 Z1158 88),(R Z5044 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2122,(R Z6194 u82 82),Z2122,Z2122⟩,⟨(R u49 Z2914 49),Z7162,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4428,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1337 u94 94),Z5440,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2261,Z6767,Z2261,Z2261⟩,⟨(R u127 Z3163 127),(R Z7282 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4754,Z579,Z579⟩,⟨Z1507,(R Z5576 u126 126),Z1507,Z1507⟩,⟨Z2492,(R (R Z6890 u70 70) u94 94),Z2492,Z2492⟩,⟨Z3392,(R (R Z7605 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4920 u76 76) u126 126),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1827,(R Z5745 u124 124),Z1827,Z1827⟩,⟨(R u20 Z2656 20),(R (R (R Z7021 u40 40) u70 70) u104 104),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3644,(R (R (R Z7717 u40 40) u94 94) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3990,Z7837,(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5107,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2147,Z6590,Z2147,Z2147⟩,⟨Z2965,(R Z7184 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z4540,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1389,(R Z5490 u106 106),Z1389,Z1389⟩,⟨Z2338,(R (R Z6822 u40 40) u104 104),Z2338,Z2338⟩,⟨(R u63 Z3232 63),Z7341,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4813,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5648 u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,Z7643,Z3458,Z3458⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4969 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1864,(R Z5777 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2707 49),(R Z7048 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3710,Z7740,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4130,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1283,(R Z5137 u126 126),Z1283,Z1283⟩,⟨Z2212,(R Z6721 u70 70),Z2212,Z2212⟩,⟨(R (R Z3013 u124 124) u126 126),(R Z7233 u82 82),(R (R Z3013 u124 124) u126 126),(R (R Z3013 u124 124) u126 126)⟩⟩,⟨⟨Z470,(R Z4661 u106 106),Z470,Z470⟩,⟨Z1407,Z5521,Z1407,Z1407⟩,⟨(R u38 Z2356 38),Z6843,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3257 127),(R (R Z7380 u40 40) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,Z4851,Z694,Z694⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5690 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6980 u70 70),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3525,(R (R Z7670 u40 40) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4990 u76 76) u126 126),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1923,(R (R Z5841 u106 106) u124 124),Z1923,Z1923⟩,⟨(R u86 Z2783 86),Z7106,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3761,Z7757,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3842,(R (R Z7799 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),(R (R Z5019 u76 76) u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2025 u104 104),(R (R Z5871 u124 124) u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2880 u40 40),Z7136,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u38 Z251 38),Z4350,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1305,(R Z5186 u126 126),Z1305,Z1305⟩,⟨Z2249,(R Z6749 u82 82),Z2249,Z2249⟩,⟨Z3092,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z513 15),(R Z4738 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1491,(R Z5550 u126 126),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6874,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3317,(R (R Z7571 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),(R Z4900 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,(R Z5732 u106 106),Z1800,Z1800⟩,⟨(R u113 Z2622 113),(R Z7006 u70 70),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3614,(R Z7696 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3875,(R (R Z7824 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u88 Z1165 88),(R (R Z5050 u76 76) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2134 u106 106),(R (R Z6323 u40 40) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2927 49),Z7166,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4456,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1363,Z5461,Z1363,Z1363⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6775,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3175 u126 126),(R Z7286 u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z586,(R Z4761 u106 106),Z586,Z586⟩,⟨Z1516,(R Z5583 u126 126),Z1516,Z1516⟩,⟨(R Z2502 u104 104),(R Z6898 u70 70),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3399,Z7623,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z763 15),(R Z4956 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1834,(R Z5750 u124 124),Z1834,Z1834⟩,⟨(R u20 Z2665 20),(R Z7029 u70 70),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3654,(R Z7724 u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4044 u124 124),Z7842,(R u65 Z127 65)⟩,⟨Z1236,Z5111,Z1236,Z1236⟩,⟨Z2151,(R (R Z6631 u40 40) u104 104),Z2151,Z2151⟩,⟨Z2977,(R Z7192 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u1 Z424 1),(R Z4552 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1394,Z5495,Z1394,Z1394⟩,⟨Z2343,Z6827,Z2343,Z2343⟩,⟨(R u63 Z3238 63),(R Z7348 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4819 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),Z5653,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6927 u70 70),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3489,Z7648,Z3489,Z3489⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4974 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1868,(R Z5784 u124 124),Z1868,Z1868⟩,⟨(R u113 Z2727 113),Z7055,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3722,Z7744,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z180,Z4148,Z180,Z180⟩,⟨Z1288,Z5142,Z1288,Z1288⟩,⟨Z2219,(R Z6726 u70 70),Z2219,Z2219⟩,⟨(R (R (R Z3017 u106 106) u124 124) u126 126),(R Z7237 u82 82),(R (R (R Z3017 u106 106) u124 124) u126 126),(R (R (R Z3017 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z478,(R (R Z4672 u106 106) u126 126),Z478,Z478⟩,⟨(R u20 Z1411 20),Z5529,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2360,Z6847,Z2360,Z2360⟩,⟨(R u127 Z3263 127),Z7388,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z704,Z4856,Z704,Z704⟩,⟨Z1736,(R Z5704 u126 126),Z1736,Z1736⟩,⟨(R u49 Z2550 49),(R (R (R (R Z6985 u40 40) u70 70) u94 94) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3559,Z7677,Z3559,Z3559⟩⟩,⟨⟨(R u20 Z974 20),(R Z4998 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u38 Z1932 38),(R (R Z5846 u106 106) u126 126),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u63 Z2808 63),Z7112,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3765,Z7761,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,Z7807,(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R Z5034 u76 76) u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2083,(R (R Z6003 u40 40) u104 104),Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7154 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4361 u124 124),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1310,(R Z5191 u126 126),Z1310,Z1310⟩,⟨Z2253,(R Z6754 u82 82),Z2253,Z2253⟩,⟨Z3096,(R Z7270 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z531 15),(R Z4743 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1495 u94 94),(R Z5565 u126 126),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6879,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,(R Z7583 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R Z4907 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R (R Z5736 u106 106) u124 124),Z1814,Z1814⟩,⟨(R u113 Z2633 113),(R Z7012 u70 70),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7707 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R (R Z7828 u40 40) u104 104),(R u65 Z65 65)⟩,⟨Z1181,(R (R Z5054 u76 76) u124 124),Z1181,Z1181⟩,⟨Z2139,(R Z6450 u94 94),Z2139,Z2139⟩,⟨(R u113 Z2943 113),Z7171,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z353,(R Z4508 u124 124),Z353,Z353⟩,⟨Z1370,Z5470,Z1370,Z1370⟩,⟨Z2300,(R (R Z6786 u40 40) u104 104),Z2300,Z2300⟩,⟨Z3195,(R Z7291 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z590,Z4803,Z590,Z590⟩,⟨(R Z1526 u22 22),Z5587,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2511 49),(R (R Z6904 u70 70) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3418,(R Z7633 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z767 15),(R Z4961 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1847,(R Z5768 u106 106),Z1847,Z1847⟩,⟨Z2685,(R Z7033 u70 70),Z2685,Z2685⟩,⟨Z3682,(R Z7729 u94 94),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,(R Z4072 u76 76),Z7846,Z139⟩,⟨Z1262,(R Z5120 u106 106),Z1262,Z1262⟩,⟨Z2155,(R (R Z6643 u40 40) u104 104),Z2155,Z2155⟩,⟨Z2982,(R Z7217 u82 82),Z2982,Z2982⟩⟩,⟨⟨(R u65 Z440 65),(R Z4624 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1399 20),Z5503,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2348,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2348,Z2348⟩,⟨(R u127 Z3248 127),Z7356,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4824 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),(R Z5661 u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2537 113),(R (R (R Z6964 u40 40) u70 70) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3496,(R (R Z7653 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨Z917,(R (R Z4978 u76 76) u126 126),Z917,Z917⟩,⟨(R u38 Z1873 38),(R (R Z5788 u124 124) u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),Z7065,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3735,(R (R Z7749 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4175,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1292,(R Z5147 u126 126),Z1292,Z1292⟩,⟨Z2236,(R Z6731 u82 82),Z2236,Z2236⟩,⟨(R u63 Z3037 63),(R (R Z7244 u82 82) u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z483,(R Z4692 u126 126),Z483,Z483⟩,⟨Z1421,Z5534,Z1421,Z1421⟩,⟨Z2364,Z6854,Z2364,Z2364⟩,⟨(R u63 Z3267 63),Z7395,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),Z4865,(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1761 u102 102),(R Z5710 u106 106),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2570 113),(R (R Z6989 u70 70) u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3574,Z7683,Z3574,Z3574⟩⟩,⟨⟨(R u20 Z984 20),(R Z5004 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R u38 Z1942 38),(R (R Z5850 u106 106) u124 124),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2826 63),(R Z7118 u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3774,Z7765,Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28382 ok28382)
