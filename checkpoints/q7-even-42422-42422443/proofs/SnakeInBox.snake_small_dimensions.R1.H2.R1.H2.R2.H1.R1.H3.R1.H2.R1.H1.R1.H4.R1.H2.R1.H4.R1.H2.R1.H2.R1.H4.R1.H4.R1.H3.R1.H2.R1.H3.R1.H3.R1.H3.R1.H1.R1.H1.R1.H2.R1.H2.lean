import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33697 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 1062977062656868360) (lf 57349)) (node (lf 319523) (lf 123156241842240) (lf 7748542346939895201862) (lf 319523)) (node (lf 121509793800333) (lf 7516717084) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250187) (lf 1117012562677792858) (lf 16846250187) (lf 16846250187))) (node (node (lf 9740205138888510980100) (lf 3342701) (lf 107762072190996) (lf 9740205138888510980100)) (node (lf 8929043885775664726162) (lf 3087237136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191327264458147414166) (lf 112155286831150) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 122606686879780) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161191059) (lf 89620398440472) (lf 97867675353126) (lf 14161191059)) (node (lf 68723839311901) (lf 963853888912588824) (lf 68723839311901) (lf 68723839311901)) (node (lf 68725987057755) (lf 963880283500363848) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 120959097602104) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 10939760686) (lf 13556596792) (lf 6107144219)) (node (lf 40136939708425) (lf 900803496679899160) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 918844280247222336) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 1062977068226936936) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335429) (lf 3457359) (lf 93467883945996) (lf 1335429)) (node (lf 12282290311) (lf 963882481382768716) (lf 8707836091368343273546) (lf 12282290311)) (node (lf 1071978770998051014) (lf 1117004865827602460) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15906676941) (lf 107758515421192) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 3187075) (lf 8707809040083765051412) (lf 11476770955)) (node (lf 65424633258023) (lf 119852807602192) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120967257) (lf 963882476215304238) (lf 8120967257) (lf 8120967257)) (node (lf 66527500640313) (lf 1564708) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810731505810817156) (lf 1008913529116033048) (lf 846770192461004842) (lf 810731505810817156)) (node (lf 11806492703664705601568) (lf 83570400280600) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8389369885) (lf 119858847940698) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 14966882372) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 119858848358490) (lf 7969876248729490063420) (lf 33537050976269)) (node (lf 1044953874296258756) (lf 9150566928849641881624) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906676933) (lf 117655261069376) (lf 15906676933) (lf 15906676933)) (node (lf 3162407) (lf 3758391304) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 107761535320076) (lf 4630585349)) (node (lf 1053944578863022218) (lf 1117010368419266646) (lf 8707908156658962727000) (lf 1053944578863022218)) (node (lf 1089990970752647314) (lf 136347764326428) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657386792662171752) (lf 122604942032908) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797112474236461066) (lf 13086515216) (lf 120952453529636) (lf 9887797112474236461066)) (node (lf 66524816023607) (lf 100059853537296) (lf 66524816023607) (lf 66524816023607)) (node (lf 136904298930377) (lf 119855089664046) (lf 136904298930377) (lf 136904298930377)) (node (lf 8389615723) (lf 1004421475300212774) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642899) (lf 112155286593564) (lf 8707746006181656166450) (lf 14429642899)) (node (lf 5167947781) (lf 7379517368183718068248) (lf 5167947781) (lf 5167947781)) (node (lf 1827035) (lf 100063074844726) (lf 1827035) (lf 1827035)) (node (lf 3227907) (lf 1004423676470984774) (lf 3227907) (lf 3227907))) (node (node (lf 778267) (lf 963870386754863158) (lf 7969939299124273365052) (lf 778267)) (node (lf 129207314784459) (lf 119852807602204) (lf 129207314784459) (lf 129207314784459)) (node (lf 15503777959) (lf 918844283468480584) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 120952453529608) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617434119) (lf 3514795) (lf 8707809035685718540300) (lf 2617434119)) (node (lf 32439284424723) (lf 13087244400) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426915254343) (lf 963870381587218478) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315699) (lf 1004423672578670604) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 107214866432016) (lf 1062957271447273508) (lf 13892706439)) (node (lf 94905178124558541550600218) (lf 109958679560208) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825608357357961242) (lf 100067638738998) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492541) (lf 909832140035276850) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 84626873552489231146975240) (lf 107214866432046) (lf 945859281344233528) (lf 84626873552489231146975240)) (node (lf 98531217821732469624815622) (lf 837753101896597528) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 876645) (lf 900822184887844922) (lf 876645) (lf 876645)) (node (lf 3326221) (lf 14967046232) (lf 3326221) (lf 3326221))) (node (node (lf 8191210140627507527822) (lf 1008913531397734458) (lf 8707773037675025088580) (lf 8191210140627507527822)) (node (lf 51132458688525) (lf 12080611356) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712016101) (lf 9150548943038434689100) (lf 16712016101) (lf 16712016101)) (node (lf 3522875) (lf 13288128520) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548869) (lf 3408201) (lf 7453151215494289850380) (lf 548869)) (node (lf 1400995) (lf 136350381572160) (lf 127556637229126) (lf 1400995)) (node (lf 990904631520952460) (lf 927851479636181020) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1941613) (lf 12818571320) (lf 1941613) (lf 1941613))) (node (node (lf 1138699) (lf 3441009) (lf 8560172037099036901396) (lf 1138699)) (node (lf 12685058227) (lf 109955994845200) (lf 12685058227) (lf 12685058227)) (node (lf 1777753) (lf 123151745286190) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 122607492284452) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 878301993096364056) (lf 7748479278952925855782) (lf 14161240211)) (node (lf 12685107381) (lf 1116976278524887064) (lf 12685107381) (lf 12685107381)) (node (lf 6241869853) (lf 109963243389000) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 909830485197799484) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 102266661527610) (lf 14764703800) (lf 6107389979)) (node (lf 57730333745221) (lf 8265060162915189489688) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 1008916274136809536) (lf 1990819) (lf 1990819)) (node (lf 3359007) (lf 882782497342062600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335431) (lf 3195219) (lf 882782497342423052) (lf 1335431)) (node (lf 1908903) (lf 963883583041880142) (lf 127557442535506) (lf 1908903)) (node (lf 8781650092016033906830) (lf 1008919572671741980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211047) (lf 122609103093768) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 3416479) (lf 8707908119275567382548) (lf 11476885643)) (node (lf 93696104730989123407855638) (lf 8321875984) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901657) (lf 1117004865827602478) (lf 8120901657) (lf 8120901657)) (node (lf 13872496543862660726840) (lf 122609640030244) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1677910035) (lf 10939121692) (lf 107763548586026) (lf 1677910035)) (node (lf 581699) (lf 837768496938434584) (lf 581699) (lf 581699)) (node (lf 123160135155916) (lf 1117015864970772576) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034801) (lf 1004421477313478724) (lf 8658034801) (lf 8658034801))) (node (node (lf 85835946946058649289785356) (lf 13087703152) (lf 108864268189756) (lf 85835946946058649289785356)) (node (lf 50033081294923) (lf 1008889887736987672) (lf 50033081294923) (lf 50033081294923)) (node (lf 7986815079) (lf 1117012562409111616) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 115454224138248) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 8707745985290935238668) (lf 2483200005)) (node (lf 15906201741) (lf 119857707090010) (lf 15906201741) (lf 15906201741)) (node (lf 6241804357) (lf 109963242962990) (lf 6241804357) (lf 6241804357)) (node (lf 1990771) (lf 105012756152332) (lf 1990771) (lf 1990771))) (node (node (lf 13758472325) (lf 123156241842243) (lf 12616957988) (lf 13758472325)) (node (lf 1405189058732695606) (lf 102258876825616) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1117015867454570696) (lf 136347495825454) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255332411) (lf 846770194809847850) (lf 8255332411) (lf 8255332411))) (node (node (lf 7896026202252887867526) (lf 113262784528412) (lf 111062620389426) (lf 7896026202252887867526)) (node (lf 1026932878649893058) (lf 8043600154838469885976) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 12986944728738600517664) (lf 7896107283534492270646) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3326211) (lf 13556768842) (lf 3326211) (lf 3326211))) (node (node (lf 1319063) (lf 100066497790006) (lf 8560280145480326545468) (lf 1319063)) (node (lf 129206509461643) (lf 8321875996) (lf 129206509461643) (lf 129206509461643)) (node (lf 62129454243913) (lf 9150548940839411433544) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277107) (lf 945859281344233480) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 882786895388770324) (lf 11208417415)) (node (lf 11289920813158002606098) (lf 98966247243792) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 65426780905495) (lf 1116992771199516718) (lf 65426780905495) (lf 65426780905495)) (node (lf 16644980964) (lf 105013292859412) (lf 16644980964) (lf 16644980964))) (node (node (lf 1224996691971784716) (lf 112161125400592) (lf 990902974870536228) (lf 1224996691971784716)) (node (lf 138001260109995) (lf 117656066375696) (lf 138001260109995) (lf 138001260109995)) (node (lf 121510733439131) (lf 102266661994554) (lf 121510733439131) (lf 121510733439131)) (node (lf 14020102025499227422780) (lf 1044940128856637490) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 119307280507029) (lf 109964249595950) (lf 891820483057057848) (lf 119307280507029)) (node (lf 113812943986823) (lf 963853888912883736) (lf 113812943986823) (lf 113812943986823)) (node (lf 876611) (lf 102262098100282) (lf 876611) (lf 876611)) (node (lf 3457297) (lf 15570108479) (lf 3457297) (lf 3457297))) (node (node (lf 4362346525) (lf 109955995164736) (lf 127556503011396) (lf 4362346525)) (node (lf 59928551661581) (lf 1116992771199516700) (lf 59928551661581) (lf 59928551661581)) (node (lf 1925227) (lf 1008918475039309900) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 1062958370958917640) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548871) (lf 3244363) (lf 76969572335628) (lf 548871)) (node (lf 1315106069256880132) (lf 963880284506996808) (lf 8560262136579375169606) (lf 1315106069256880132)) (node (lf 1695823) (lf 109958679560220) (lf 1695823) (lf 1695823)) (node (lf 62129722662989) (lf 105012755791880) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5033271307) (lf 3539313) (lf 111060607123476) (lf 5033271307)) (node (lf 1499191) (lf 8321728528) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 918844280247222318) (lf 5973401625) (lf 5973401625)) (node (lf 16577781975) (lf 107764957872164) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329107) (lf 107212584779800) (lf 108862791794726) (lf 1946329107)) (node (lf 516155) (lf 837753097467314200) (lf 516155) (lf 516155)) (node (lf 6510321741) (lf 112162266546252) (lf 6510321741) (lf 6510321741)) (node (lf 2056383) (lf 1044940129527726140) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 109964250480712) (lf 1044953867785797688) (lf 14698111115)) (node (lf 12101460469257547055112) (lf 8043708241229526974488) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7047258149) (lf 963882476215304256) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 81366276538376) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3391829) (lf 1044912086343680012) (lf 1597579)) (node (lf 58827831894059) (lf 113260637323342) (lf 129756868477016) (lf 58827831894059)) (node (lf 5839151123) (lf 117656066375708) (lf 5839151123) (lf 5839151123)) (node (lf 7449927727) (lf 115461539381256) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 3539325) (lf 1062942977795899428) (lf 1155085)) (node (lf 135801968418983) (lf 109963242962960) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426767385) (lf 113258019799086) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712130777) (lf 122606687027238) (lf 16712130777) (lf 16712130777))) (node (node (lf 3691175955) (lf 12080144412) (lf 111062083518506) (lf 3691175955)) (node (lf 1630403) (lf 927840489486008344) (lf 1630403) (lf 1630403)) (node (lf 14832845004) (lf 136351522455672) (lf 14832845004) (lf 14832845004)) (node (lf 8657969217) (lf 909835989198389318) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 12080930940) (lf 8560181066288524214332) (lf 85837127663780156267462668)) (node (lf 99740291233317385855918146) (lf 12079972380) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6912794663) (lf 136347495825472) (lf 6912794663) (lf 6912794663)) (node (lf 3260715) (lf 11408850952) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221601413) (lf 3277149) (lf 7969903243938975268876) (lf 13221601413)) (node (lf 129754989936780) (lf 119859854671962) (lf 129754989936780) (lf 129754989936780)) (node (lf 6241853461) (lf 119858847760430) (lf 6241853461) (lf 6241853461)) (node (lf 13651140118578511626290) (lf 1004411577950584844) (lf 13651140118578511626290) (lf 13651140118578511626290))) (node (node (lf 1140973575) (lf 10938974224) (lf 1062952873400696868) (lf 1140973575)) (node (lf 33539064487979) (lf 109955995140112) (lf 33539064487979) (lf 33539064487979)) (node (lf 1117015867454455960) (lf 100067638247478) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 16846315707) (lf 909832139498405930) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759301641) (lf 123156241842204) (lf 118759201898546) (lf 31337759301641)) (node (lf 1026932878448541828) (lf 819738703387082776) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 141302345474265) (lf 9150503894947532996662) (lf 141302345474265) (lf 141302345474265)) (node (lf 3227913) (lf 990902981514461258) (lf 3227913) (lf 3227913))) (node (node (lf 1269911) (lf 100066497888310) (lf 7748524331441874059332) (lf 1269911)) (node (lf 8634004080183119200394) (lf 109963242962972) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282160193960349040712) (lf 981894678251782216) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3424567) (lf 1062952873400696840) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271623) (lf 3211625) (lf 990873288056274964) (lf 13745036271623)) (node (lf 133602945179827) (lf 900803493189845008) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748167) (lf 918836583665713198) (lf 119311441748167) (lf 119311441748167)) (node (lf 16242213044) (lf 1004411578487455764) (lf 16242213044) (lf 16242213044))) (node (node (lf 1543675923) (lf 119857706909712) (lf 15570108452) (lf 1543675923)) (node (lf 9224227824150620029098) (lf 83565970948120) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9224371956933029675210) (lf 117659824472128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 108864469516344) (lf 1056891) (lf 1056891))) (node (node (lf 972865490711134356) (lf 119859854393390) (lf 972885277557686328) (lf 972865490711134356)) (node (lf 8486466157489772093634) (lf 1116976278525181976) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1892581) (lf 900822187572265018) (lf 1892581) (lf 1892581)) (node (lf 3277077) (lf 15838576703) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 112155286855744) (lf 8707809066472044118084) (lf 6509830169)) (node (lf 12249124504285601103884) (lf 1008908577555300380) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7181262891) (lf 8265123242996786741326) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 14764703752) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440973) (lf 972854491231846412) (lf 77978150488493595035746308)) (node (lf 30239724199943) (lf 1117002671837872200) (lf 118760812511306) (lf 30239724199943)) (node (lf 12322920488879339913230) (lf 963882476215304220) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13429788193594314408012) (lf 105014769303560) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 5033517067) (lf 3424633) (lf 127553281785876) (lf 5033517067)) (node (lf 31339772698647) (lf 4295344144) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426882121) (lf 109958679560238) (lf 66526426882121) (lf 66526426882121)) (node (lf 2039929) (lf 111063492804644) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190675) (lf 918817891968114712) (lf 118758396592166) (lf 99516071190675)) (node (lf 1564855) (lf 927825091356901400) (lf 1564855) (lf 1564855)) (node (lf 53332555702301) (lf 113261778272334) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 909834883244310596) (lf 1958111) (lf 1958111))) (node (node (lf 33537051025429) (lf 113262785364046) (lf 7305793462074738245692) (lf 33537051025429)) (node (lf 128107668906181) (lf 963853890657894424) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 1117004865827602496) (lf 15906709733) (lf 15906709733)) (node (lf 3227941) (lf 945837291111350280) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8117414146134136815628) (lf 1089541)) (node (lf 10994736881380117200906) (lf 981902377450422358) (lf 8707836095766389784658) (lf 10994736881380117200906)) (node (lf 133605092909203) (lf 1117015860944044060) (lf 133605092909203) (lf 133605092909203)) (node (lf 131407344877774) (lf 129755190755336) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 42332338626565) (lf 3441023) (lf 103358120001572) (lf 42332338626565)) (node (lf 1107989974220161174) (lf 123157382692880) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509721) (lf 117656066375726) (lf 123709622509721) (lf 123709622509721)) (node (lf 141303956185305) (lf 12819152934) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268893319) (lf 102265520603164) (lf 846774590507515954) (lf 10268893319)) (node (lf 5167980613) (lf 1116991673835913240) (lf 5167980613) (lf 5167980613)) (node (lf 778331) (lf 918834384642506806) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 14966898758) (lf 3162371) (lf 3162371))) (node (node (lf 778273) (lf 107214598045750) (lf 118759872987196) (lf 778273)) (node (lf 99740291233317385788735498) (lf 109955994992668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911047) (lf 8043699260418551283784) (lf 16040911047) (lf 16040911047)) (node (lf 3408175) (lf 103358120001544) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1006706695) (lf 3408225) (lf 118756651761676) (lf 1006706695)) (node (lf 11142328850567594852390) (lf 123156242071648) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1531274456747098132) (lf 12080611374) (lf 1531274456747098132) (lf 1531274456747098132)) (node (lf 1990835) (lf 12818939916) (lf 1990835) (lf 1990835))) (node (node (lf 5301723147) (lf 13087703056) (lf 945863679390810148) (lf 5301723147)) (node (lf 32439015923739) (lf 7516717072) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398212635) (lf 981884786405228598) (lf 51133398212635) (lf 51133398212635)) (node (lf 1130536563082215610) (lf 846774592856358962) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 48929945329673) (lf 10939760668) (lf 8117540267814424346674) (lf 48929945329673)) (node (lf 47834057990151) (lf 7600896311467144855576) (lf 47834057990151) (lf 47834057990151)) (node (lf 9445746397716005191840) (lf 9150593966940080570422) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3178765) (lf 14966997074) (lf 3178765) (lf 3178765))) (node (node (lf 1237135) (lf 918836589504331834) (lf 8707755023276515573828) (lf 1237135)) (node (lf 51132458688581) (lf 119858847760412) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835915977) (lf 1117002666804641864) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359035) (lf 972885277557686280) (lf 3359035) (lf 3359035)))) (node (node (node (lf 40133315338245) (lf 3178861) (lf 9932570644) (lf 40133315338245)) (node (lf 133602945163411) (lf 1008889885857349648) (lf 133602945163411) (lf 133602945163411)) (node (lf 119311441649815) (lf 102262098051118) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 9932890132) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 10939662352) (lf 990910671452045348) (lf 5570453523)) (node (lf 1548349) (lf 83567178907672) (lf 1548349) (lf 1548349)) (node (lf 9224371956382669815962) (lf 136351522422848) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 1564728) (lf 1007735) (lf 1007735))) (node (node (lf 1269787) (lf 136347495284771) (lf 13288128568) (lf 1269787)) (node (lf 8486466157489704943750) (lf 8043681219631762702360) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1876131) (lf 918836586887086138) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 1004421478253002834) (lf 3424537) (lf 3424537))) (node (node (lf 15100813465) (lf 117658683621440) (lf 8560280149878373056580) (lf 15100813465)) (node (lf 130306960629963) (lf 112155286831132) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726091) (lf 117656066588758) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 990910671452045320) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3260743) (lf 666609713080860684) (lf 90117)) (node (lf 352291) (lf 123158389325888) (lf 115462009143366) (lf 352291)) (node (lf 130305886822541) (lf 136347495432220) (lf 130305886822541) (lf 130305886822541)) (node (lf 16846250155) (lf 1117015861212676192) (lf 16846250155) (lf 16846250155))) (node (node (lf 9740205143286557491204) (lf 3285391) (lf 7748515297854340235284) (lf 9740205143286557491204)) (node (lf 8929061900174174208146) (lf 12079824912) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571222) (lf 113254932676654) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 93464864047140) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 107212584484888) (lf 7231970444888118886438) (lf 12013723795)) (node (lf 1423172670715281436) (lf 981868287690506264) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 53332555816989) (lf 981894682009878600) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 127556167467064) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 8322048046) (lf 1062960569982206008) (lf 3959644179)) (node (lf 57730333745223) (lf 7600977376260437671960) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925315) (lf 927851479636181056) (lf 1925315) (lf 1925315)) (node (lf 3473693) (lf 666609712007053320) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597573) (lf 3490127) (lf 97865930522636) (lf 1597573)) (node (lf 15503646887) (lf 112161125695564) (lf 8707854105766852788298) (lf 15503646887)) (node (lf 999912930287337614) (lf 112158508154908) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307833233612) (lf 108864469516296) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13624254603) (lf 3219847) (lf 8117540251321749930004) (lf 13624254603)) (node (lf 65424633258007) (lf 123151745138704) (lf 65424633258007) (lf 65424633258007)) (node (lf 6510288921) (lf 981896874993221678) (lf 6510288921) (lf 6510288921)) (node (lf 13872528070710259417176) (lf 778276) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 98966046916740) (lf 107212585173016) (lf 11408965674) (lf 98966046916740)) (node (lf 11806492703664705568800) (lf 1116976278525034520) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68725718491165) (lf 1117012566435889242) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 945863680263340100) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 119858847760451) (lf 8117450201319434911804) (lf 51129237020685)) (node (lf 127557845983430) (lf 981868289972715544) (lf 127557845983430) (lf 127557845983430)) (node (lf 1876165) (lf 1117010363385823296) (lf 1876165) (lf 1876165)) (node (lf 3211559) (lf 103358119837704) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3293529) (lf 7969876222341210996748) (lf 1409392645)) (node (lf 1548459) (lf 117658683932758) (lf 8707908158857985982556) (lf 1548459)) (node (lf 6241853523) (lf 100067638165550) (lf 6241853523) (lf 6241853523)) (node (lf 1657395039200723052) (lf 1004393985764278284) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797112474035109892) (lf 10939293760) (lf 127550328602660) (lf 9887797112474035109892)) (node (lf 66524279136281) (lf 900819985864507408) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709622395033) (lf 123152819290158) (lf 123709622395033) (lf 123709622395033)) (node (lf 8389615707) (lf 1004423674323501094) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 112161125400604) (lf 7453376416366379712562) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 7527091320773662916632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 1116992771199598646) (lf 1827031) (lf 1827031)) (node (lf 3285391) (lf 1044943978019749958) (lf 3285391) (lf 3285391))) (node (node (lf 188431) (lf 963877534855512118) (lf 8117513251714218213436) (lf 188431)) (node (lf 120410282221707) (lf 123151745138716) (lf 120410282221707) (lf 120410282221707)) (node (lf 9076870068535266164902) (lf 927851481917931592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162419) (lf 882808885621522440) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 8707836057283482812428) (lf 4765048839)) (node (lf 63225878437907) (lf 136352529088632) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106488855) (lf 981884780365135918) (lf 48934106488855) (lf 48934106488855)) (node (lf 16309182643) (lf 1044940126306500620) (lf 16309182643) (lf 16309182643))) (node (node (lf 113259295359110) (lf 10939269136) (lf 13288128548) (lf 113259295359110)) (node (lf 103916399648923) (lf 1117002666804314128) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 102266661503034) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 12819251250) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84628054144109948558278664) (lf 10939269166) (lf 972880879511109688) (lf 84628054144109948558278664)) (node (lf 98531217821735768159698950) (lf 900803493190172696) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 942181) (lf 918836583665762362) (lf 942181) (lf 942181)) (node (lf 3375377) (lf 14765514844) (lf 3375377) (lf 3375377))) (node (node (lf 1318945) (lf 102265521045562) (lf 115461874925636) (lf 1318945)) (node (lf 59928551710733) (lf 100059853537308) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 8265123241897275113548) (lf 15638241481) (lf 15638241481)) (node (lf 3277117) (lf 945864778902454280) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3457353) (lf 81373255860236) (lf 90119)) (node (lf 1466531) (lf 136352529055808) (lf 129755660517446) (lf 1466531)) (node (lf 1062962225558880396) (lf 963880277192015900) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 68727060930667) (lf 107764958093380) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1006739467) (lf 3457393) (lf 8707745989688981749780) (lf 1006739467)) (node (lf 12148170901) (lf 112155286536208) (lf 12148170901) (lf 12148170901)) (node (lf 6510288983) (lf 7516717102) (lf 6510288983) (lf 6510288983)) (node (lf 16712130743) (lf 12818251812) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 83567178965016) (lf 7969840207837843128358) (lf 14161436819)) (node (lf 12685099188) (lf 83571205439512) (lf 12685099188) (lf 12685099188)) (node (lf 68725718605901) (lf 927853685504589900) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105535) (lf 12616982588) (lf 2105535) (lf 2105535))) (node (node (lf 12550627475) (lf 12080930880) (lf 15570108472) (lf 12550627475)) (node (lf 48933166948361) (lf 918817894384107544) (lf 48933166948361) (lf 48933166948361)) (node (lf 8929278100447367282850) (lf 109958679560256) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408159) (lf 9395339272) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597575) (lf 3227987) (lf 909804095509299212) (lf 1597575)) (node (lf 1900710) (lf 981897981551394894) (lf 129756465823826) (lf 1900710)) (node (lf 1728595) (lf 1008923970718318620) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 1564680) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624369291) (lf 3441021) (lf 801731996492808228) (lf 13624369291)) (node (lf 93696104730989123407757334) (lf 100067638165520) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769417) (lf 112158508154926) (lf 66526963769417) (lf 66526963769417)) (node (lf 113643749955258445145505848) (lf 122610311200804) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910023) (lf 13086605340) (lf 8560172049193664806954) (lf 1677910023)) (node (lf 614467) (lf 98966247571480) (lf 614467) (lf 614467)) (node (lf 123160135155916) (lf 123157382922336) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034785) (lf 1004423676336767044) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 136351522422819) (lf 7748524327043827548220) (lf 85837127537679366701088780)) (node (lf 58829979639883) (lf 1116976278525575192) (lf 58829979639883) (lf 58829979639883)) (node (lf 7047274567) (lf 119855089664064) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 11140382728) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 108861046964236) (lf 4630683653)) (node (lf 1548429) (lf 119859854573658) (lf 1548429) (lf 1548429)) (node (lf 6241804309) (lf 112162266251310) (lf 6241804309) (lf 6241804309)) (node (lf 7986896947) (lf 882810539720867852) (lf 7986896947) (lf 7986896947))) (node (node (lf 112159649513604) (lf 83565232717840) (lf 945859281344233508) (lf 112159649513604)) (node (lf 1405189058262908952) (lf 900822184887795728) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1008925627905540248) (lf 8322416686) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8255266875) (lf 882810541734133802) (lf 8255266875) (lf 8255266875))) (node (node (lf 1253401) (lf 117658683621404) (lf 7969903264829696196658) (lf 1253401)) (node (lf 918844288368394372) (lf 8264961083723387158552) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 106390194929471084095537184) (lf 8265042165009354391606) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3350935) (lf 14966931530) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 107214598438966) (lf 8707854098070271393852) (lf 1319055)) (node (lf 129207314768011) (lf 100067638165532) (lf 129207314768011) (lf 129207314768011)) (node (lf 66528037642341) (lf 963880279742267464) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309875) (lf 972880879511109640) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 9932406804) (lf 13355901063)) (node (lf 11289920815357025861650) (lf 819738698689216528) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 103366625961301253300994070) (lf 100063880069166) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 136355684057268) (lf 1004393986301149204) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 1224996691971784712) (lf 113260637044752) (lf 14093533220) (lf 1224996691971784712)) (node (lf 138001260109979) (lf 1117012562409111568) (lf 138001260109979) (lf 138001260109979)) (node (lf 138003542139083) (lf 109963242963008) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672121417788) (lf 1062954527366152242) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 119307817394325) (lf 113262784528430) (lf 909834881834975288) (lf 119307817394325)) (node (lf 127008023060679) (lf 981868287690801176) (lf 127008023060679) (lf 127008023060679)) (node (lf 942147) (lf 1116994970222854202) (lf 942147) (lf 942147)) (node (lf 3490065) (lf 15570821224) (lf 3490065) (lf 3490065))) (node (node (lf 6509830173) (lf 109964249595968) (lf 129755526299716) (lf 6509830173)) (node (lf 59929625468941) (lf 102258876825628) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255283307) (lf 1117004865827897420) (lf 8255283307) (lf 8255283307)) (node (lf 3440961) (lf 13556596744) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 882782497342259212) (lf 155659)) (node (lf 1315106069256880132) (lf 981894683016511560) (lf 8560280150977884684358) (lf 1315106069256880132)) (node (lf 61028197556295) (lf 1117002666804314140) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727060930637) (lf 122604941836296) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 2885804043) (lf 3424627) (lf 8707773011286746021908) (lf 2885804043)) (node (lf 31339772796967) (lf 12079972368) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332287348809) (lf 927851479636181038) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577781943) (lf 122608700391460) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946361877) (lf 900827138058944536) (lf 7969885243834116915238) (lf 1946361877)) (node (lf 516151) (lf 83567179055128) (lf 516151) (lf 516151)) (node (lf 8389402717) (lf 1117004869854494796) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 891820491177246788) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 112162266251299) (lf 1062968266563715128) (lf 14698373275)) (node (lf 119310502125765) (lf 9150512885654113337368) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315693637) (lf 981896874993221696) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 846758097832804360) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1335443) (lf 3424597) (lf 1062926485121597452) (lf 1335443)) (node (lf 58827831861259) (lf 113262784806990) (lf 127558113624156) (lf 58827831861259)) (node (lf 7718264915) (lf 1008926169741606940) (lf 7718264915) (lf 7718264915)) (node (lf 7449731119) (lf 122609640030216) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559947) (lf 3359103) (lf 909824986230177828) (lf 15944059559947)) (node (lf 135801968320663) (lf 112162266251280) (lf 135801968320663) (lf 135801968320663)) (node (lf 103972048137830297584074776) (lf 981902372551442478) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17249018089) (lf 846767995786592294) (lf 17249018089) (lf 17249018089))) (node (node (lf 3691175943) (lf 13087703068) (lf 118758665027626) (lf 3691175943)) (node (lf 1663171) (lf 963869286505037848) (lf 1663171) (lf 1663171)) (node (lf 15034196172) (lf 837769590544482358) (lf 15034196172) (lf 15034196172)) (node (lf 8657838145) (lf 1004413780866187334) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736230924) (lf 12080611395) (lf 111063291478076) (lf 85837127663781805736230924)) (node (lf 99739700883462732043010058) (lf 100059182383132) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040927463) (lf 8322416704) (lf 16040927463) (lf 16040927463)) (node (lf 3309867) (lf 846774590507466760) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221666949) (lf 3342685) (lf 8117477196528920117260) (lf 13221666949)) (node (lf 25841409253391) (lf 123156241973344) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973254165) (lf 123157382692910) (lf 5973254165) (lf 5973254165)) (node (lf 2023667) (lf 909832137485139980) (lf 2023667) (lf 2023667))) (node (node (lf 3154255887) (lf 13086457872) (lf 891820483057057828) (lf 3154255887)) (node (lf 33539064487963) (lf 112155286831120) (lf 33539064487963) (lf 33539064487963)) (node (lf 1794139) (lf 900819993112412214) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 12819185706) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945346057) (lf 123158389325852) (lf 120958225186866) (lf 48929945346057)) (node (lf 1630279) (lf 837753097870065688) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 9150512902146787754038) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293449) (lf 1044946177043005514) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 102265520652346) (lf 7969885260326791331908) (lf 1269903)) (node (lf 8634058123378647646346) (lf 112162266251292) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 13282196222757368004680) (lf 1008916275210747976) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178809) (lf 891820483057057800) (lf 3178809) (lf 3178809)))) (node (node (node (lf 40133315338247) (lf 3309929) (lf 97866467393556) (lf 40133315338247)) (node (lf 102816485367955) (lf 918817891967762448) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 927843783054671918) (lf 135804250415315) (lf 135804250415315)) (node (lf 16644866228) (lf 909832138022010900) (lf 16644866228) (lf 16644866228))) (node (node (lf 3422724115) (lf 119859854393360) (lf 15838576676) (lf 3422724115)) (node (lf 9224227824150620029082) (lf 98966247276568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8191345281055680184474) (lf 119858847760448) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 122608834625592) (lf 1056887) (lf 1056887))) (node (node (lf 118757524684948) (lf 123158389325870) (lf 990899676335603768) (lf 118757524684948)) (node (lf 7896134315035445444742) (lf 83571205734424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1925349) (lf 900822188377571386) (lf 1925349) (lf 1925349)) (node (lf 3293461) (lf 15839256684) (lf 3293461) (lf 3293461))) (node (node (lf 4362346513) (lf 112163272884288) (lf 8117540277710028996676) (lf 4362346513)) (node (lf 121509793849541) (lf 102262098051100) (lf 121509793849541) (lf 121509793849541)) (node (lf 109412288176133265261412394) (lf 8265123247394833252438) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3547567) (lf 15570108424) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 990868890009763852) (lf 1106053)) (node (lf 10846928735012479320070) (lf 109959484866595) (lf 120959835799626) (lf 10846928735012479320070)) (node (lf 131405532717255) (lf 981896874993221660) (lf 131405532717255) (lf 131405532717255)) (node (lf 13429788191944845590604) (lf 105015306240008) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 80396297311661228071944203) (lf 3449251) (lf 129752305074196) (lf 80396297311661228071944203)) (node (lf 65424767508519) (lf 109955994992656) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106505241) (lf 1117002666804314158) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528440295513) (lf 111057050353700) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 99516071190661) (lf 927848735823216664) (lf 120957419880486) (lf 99516071190661)) (node (lf 70922862567481) (lf 963853888912736280) (lf 70922862567481) (lf 70922862567481)) (node (lf 68725987057693) (lf 981902378591273046) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 13153894463) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025421) (lf 117659825102934) (lf 7453367414664683094076) (lf 33537051025421)) (node (lf 1044953874296258756) (lf 9150548914451132366872) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908965) (lf 112158508154944) (lf 1908965) (lf 1908965)) (node (lf 3260709) (lf 972858889278226440) (lf 3260709) (lf 3260709)))) (node (node (node (lf 872488965) (lf 3408215) (lf 8560136003903971360780) (lf 872488965)) (node (lf 12550758539) (lf 981902379597906006) (lf 8560280157574954451026) (lf 12550758539)) (node (lf 1089990970954113218) (lf 123153624596508) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 62129856946281) (lf 129757338238984) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 3473791) (lf 107756703383588) (lf 42333143965709)) (node (lf 1107989974220062870) (lf 12080513040) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136903762043081) (lf 1008926169741606958) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058410315186392) (lf 11140849702) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282175639) (lf 10939269148) (lf 11945836594) (lf 12282175639)) (node (lf 6778593349) (lf 98966248063000) (lf 6778593349) (lf 6778593349)) (node (lf 778327) (lf 927841584031465526) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 945864786217418822) (lf 3187075) (lf 3187075))) (node (node (lf 221207) (lf 900827140072210486) (lf 120958896275516) (lf 221207)) (node (lf 120410416455883) (lf 112155286683676) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 8265060189303468556360) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 107756703383560) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1543577607) (lf 3440993) (lf 120955675049996) (lf 1543577607)) (node (lf 11142328850567594852366) (lf 123158389555296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1531274456746983444) (lf 100059853537326) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16577880275) (lf 9396019212) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 100066497314832) (lf 972885277557686308) (lf 3154239495)) (node (lf 67623924949035) (lf 136347495432208) (lf 67623924949035) (lf 67623924949035)) (node (lf 50033349713947) (lf 1008906384169500726) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019293) (lf 882810542271004722) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 48932092846101) (lf 13087703086) (lf 882808885621522488) (lf 48932092846101)) (node (lf 98531217821735768226848834) (lf 8264979098121896673304) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1153045214564941984) (lf 1008906380411404342) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3195149) (lf 14496235583) (lf 3195149) (lf 3195149))) (node (node (lf 1564823) (lf 963877535123947578) (lf 111063828348996) (lf 1564823)) (node (lf 59928551710789) (lf 123157382692892) (lf 59928551710789) (lf 59928551710789)) (node (lf 16712016103) (lf 109959485194312) (lf 16712016103) (lf 16712016103)) (node (lf 3391803) (lf 990899676335603720) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133852209157) (lf 3195245) (lf 103364025614356) (lf 40133852209157)) (node (lf 133603213598867) (lf 83570400100368) (lf 133603213598867) (lf 133603213598867)) (node (lf 118211661586583) (lf 1116994970222805038) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 14966489108) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 13087146000) (lf 1062968266563715108) (lf 10134659219)) (node (lf 35738222026781) (lf 900803493189877784) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 12080611392) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 778296) (lf 1007727) (lf 1007727))) (node (node (lf 1946378259) (lf 136347495456814) (lf 945864778902454328) (lf 1946378259)) (node (lf 1646665) (lf 8265042148516679974936) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 1008908579434659898) (lf 1925351) (lf 1925351)) (node (lf 3473689) (lf 1004423677276291154) (lf 3473689) (lf 3473689))) (node (node (lf 15033704600) (lf 117660831105088) (lf 8707854102468317904964) (lf 15033704600)) (node (lf 121509793849485) (lf 117653516058652) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906726059) (lf 1117010363654537302) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 1044953867785797640) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 666609714423037964) (lf 155653)) (node (lf 417827) (lf 10939662400) (lf 118760544075846) (lf 417827)) (node (lf 130306960629901) (lf 8322023452) (lf 130306960629901) (lf 130306960629901)) (node (lf 15772246187) (lf 136347764326512) (lf 15772246187) (lf 15772246187))) (node (node (lf 9740205143287027277830) (lf 3375473) (lf 7969876226739257507860) (lf 9740205143287027277830)) (node (lf 8929061901273685835922) (lf 102258473926672) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 117653516058670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 105015306240036) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 107212584632344) (lf 7305757421183091310630) (lf 14161207443)) (node (lf 1423205656265465914) (lf 1008889885857382424) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 6241869901) (lf 1008916279774150728) (lf 6241869901) (lf 6241869901)) (node (lf 2105591) (lf 1004410481660166204) (lf 2105591) (lf 2105591))) (node (node (lf 6107127827) (lf 100067639058486) (lf 14093533240) (lf 6107127827)) (node (lf 48933166964745) (lf 7896125281440327368728) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925283) (lf 963880277192015936) (lf 1925283) (lf 1925283)) (node (lf 3490077) (lf 76968229961736) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1138823) (lf 3539279) (lf 8707664920497642422284) (lf 1138823)) (node (lf 15503515783) (lf 1117004870861127756) (lf 118761349382226) (lf 15503515783)) (node (lf 1071978770998050958) (lf 963883575726948380) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 122608834625544) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3375485) (lf 8707836061681529323540) (lf 11476787339)) (node (lf 65424633159703) (lf 7516569616) (lf 65424633159703) (lf 65424633159703)) (node (lf 8120901705) (lf 1008918473160097838) (lf 8120901705) (lf 8120901705)) (node (lf 13872528070710259417144) (lf 1826852) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 98966248267908) (lf 1116982327987077144) (lf 103365502009386) (lf 98966248267908)) (node (lf 1597507) (lf 83571205586968) (lf 1597507) (lf 1597507)) (node (lf 105181121531399715726917660) (lf 119858848039002) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658067553) (lf 1004418178778546244) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 119859855130714) (lf 8560172059089269456956) (lf 51131384569877)) (node (lf 127557845983428) (lf 1008889886931681304) (lf 127557845983428) (lf 127557845983428)) (node (lf 1892455) (lf 117656066375744) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 107756703219720) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 8117450174931155845132) (lf 2483134469)) (node (lf 1400973) (lf 117660831416406) (lf 1400973) (lf 1400973)) (node (lf 5973368901) (lf 102266661453870) (lf 5973368901) (lf 5973368901)) (node (lf 1657395039200723048) (lf 860280996711710732) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474236461060) (lf 109964249595939) (lf 129749620293668) (lf 9887797112474236461060)) (node (lf 66524816023577) (lf 1008906378532012048) (lf 66524816023577) (lf 66524816023577)) (node (lf 136904298930329) (lf 1117015860944044078) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615675) (lf 1062972118746890278) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 112155286855708) (lf 108863597101106) (lf 14429642887)) (node (lf 125907840344261) (lf 7600878297068635340824) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827023) (lf 100063880151094) (lf 1827023) (lf 1827023)) (node (lf 3293443) (lf 1062972120894373958) (lf 3293443) (lf 3293443))) (node (node (lf 86441664369572614215221262) (lf 981891933365026870) (lf 8117540273311982485564) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 7516569628) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908841) (lf 8265105225299742343240) (lf 1908841) (lf 1908841)) (node (lf 3195187) (lf 891816085010481160) (lf 3195187) (lf 3195187)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 8707854071681992327180) (lf 11208351879)) (node (lf 11289668611578869858322) (lf 83564762955792) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 65426781003847) (lf 1008906378532012078) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712097973) (lf 1044957718492545036) (lf 16712097973) (lf 16712097973))) (node (node (lf 9346855575561) (lf 13086752784) (lf 13556596772) (lf 9346855575561)) (node (lf 138001394393267) (lf 109959484866576) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 900822192135667770) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025499227553884) (lf 11946156082) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 84628054252200188107210772) (lf 4496818222) (lf 990895278289027128) (lf 84628054252200188107210772)) (node (lf 118211393167559) (lf 918817891968090136) (lf 118211393167559) (lf 118211393167559)) (node (lf 876647) (lf 981886979388473402) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 14764728412) (lf 3408145) (lf 3408145))) (node (node (lf 2214830105) (lf 102265521143866) (lf 118760409858116) (lf 2214830105)) (node (lf 59929625468997) (lf 900819985864507420) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712016073) (lf 981896877275037772) (lf 16712016073) (lf 16712016073)) (node (lf 3350935) (lf 972886377069330440) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155655) (lf 3162443) (lf 7969660049559096819724) (lf 155655)) (node (lf 160531180961796) (lf 10939760704) (lf 8117513257211776352326) (lf 160531180961796)) (node (lf 1062970472097464460) (lf 981894675969933340) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129722712141) (lf 1826879) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 1812045835) (lf 3482023) (lf 108861583835156) (lf 1812045835)) (node (lf 12685058197) (lf 123151744991248) (lf 12685058197) (lf 12685058197)) (node (lf 5973401673) (lf 136347495432238) (lf 5973401673) (lf 5973401673)) (node (lf 16577880279) (lf 105015977410596) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 89620398735384) (lf 8117414160427787976742) (lf 1220629)) (node (lf 1564735) (lf 98966247424024) (lf 1564735) (lf 1564735)) (node (lf 51133398229021) (lf 963882482523619404) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056439) (lf 12819333180) (lf 2056439) (lf 2056439))) (node (node (lf 14698111123) (lf 109963242962979) (lf 15838576696) (lf 14698111123)) (node (lf 57729259970569) (lf 9150503878454858579992) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726437) (lf 1117002666804314176) (lf 7315726437) (lf 7315726437)) (node (lf 3440927) (lf 972854491231649800) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1204363) (lf 3293523) (lf 9395699724) (lf 1204363)) (node (lf 1400875) (lf 1008919577168183374) (lf 120960775323736) (lf 1400875)) (node (lf 6107619411) (lf 117655261069340) (lf 6107619411) (lf 6107619411)) (node (lf 7584210991) (lf 778248) (lf 7584210991) (lf 7584210991))) (node (node (lf 13624500363) (lf 3473789) (lf 11140382756) (lf 13624500363)) (node (lf 93696104730988573316399126) (lf 102266661453840) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287234073) (lf 1008919572671741998) (lf 53332287234073) (lf 53332287234073)) (node (lf 13872528070709319761976) (lf 127556167467044) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 3691192343) (lf 12079882268) (lf 8707746001783609655338) (lf 3691192343)) (node (lf 680003) (lf 900818891721736216) (lf 680003) (lf 680003)) (node (lf 15034196186) (lf 136351522422896) (lf 15034196186) (lf 15034196186)) (node (lf 8658034753) (lf 1044942878508122180) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 136351522422851) (lf 7969885255928744820796) (lf 85837127663781805736280084)) (node (lf 50033081278475) (lf 83571206127640) (lf 50033081278475) (lf 50033081278475)) (node (lf 7047274535) (lf 1117015860944044096) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 945847186716147720) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3490139) (lf 8707754992490189996044) (lf 4630814725)) (node (lf 1941693) (lf 1117012567442522202) (lf 1941693) (lf 1941693)) (node (lf 5570600981) (lf 113261777895470) (lf 5570600981) (lf 5570600981)) (node (lf 8255332403) (lf 1004410478438940684) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 83567380201488) (lf 972880879511109668) (lf 1171471)) (node (lf 1405189058732695576) (lf 102262098051088) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1117015867454570648) (lf 136347764326446) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8255135803) (lf 882798991828877354) (lf 8255135803) (lf 8255135803))) (node (node (lf 13745439023113) (lf 117660831105052) (lf 8560199075189475590194) (lf 13745439023113)) (node (lf 8412634141899923931268) (lf 819738702581776408) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 12987084341976450695200) (lf 900819988549009462) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3178761) (lf 1004418179181199434) (lf 3178761) (lf 3178761))) (node (node (lf 1564833) (lf 1116992774085738550) (lf 8707908141265799938108) (lf 1564833)) (node (lf 8634058124478226456770) (lf 102266661453852) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 62129454227529) (lf 8265123239698251857992) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326259) (lf 990895278289027080) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 945837291111481364) (lf 13356032135)) (node (lf 102816619602099) (lf 837753097467133968) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215151126) (lf 102258876825646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16644980916) (lf 882810540257738772) (lf 16644980916) (lf 16644980916))) (node (node (lf 1224996691971768328) (lf 113262784528400) (lf 14496235556) (lf 1224996691971768328)) (node (lf 138001260044443) (lf 136347495825424) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733373595) (lf 112162266251328) (lf 121510733373595) (lf 121510733373595)) (node (lf 14020088513050138345532) (lf 103360468844600) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 87971199107220) (lf 117660831105070) (lf 13153894456) (lf 87971199107220)) (node (lf 118210990497927) (lf 1008889885857677336) (lf 118210990497927) (lf 118210990497927)) (node (lf 942115) (lf 102262903406650) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 15570108511) (lf 3522833) (lf 3522833))) (node (node (lf 2214797329) (lf 112155286831139) (lf 8117513256112264724548) (lf 2214797329)) (node (lf 12249124504285601153092) (lf 900822184887795740) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315742795) (lf 112158508449868) (lf 7315742795) (lf 7315742795)) (node (lf 3473729) (lf 14093533192) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548875) (lf 3342667) (lf 909804095509135372) (lf 548875)) (node (lf 1315106069256880132) (lf 1008916280780783688) (lf 8707908146763358076998) (lf 1315106069256880132)) (node (lf 43435743043599) (lf 109959484866588) (lf 43435743043599) (lf 43435743043599)) (node (lf 13429788193594314408036) (lf 12818087944) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2885902347) (lf 3252619) (lf 118757188632596) (lf 2885902347)) (node (lf 31339772796951) (lf 100059182383120) (lf 31339772796951) (lf 31339772796951)) (node (lf 66526963769431) (lf 963880277192015918) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 108864469516324) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893637) (lf 918817891967852568) (lf 111061815083046) (lf 1677893637)) (node (lf 516143) (lf 900803493190025240) (lf 516143) (lf 516143)) (node (lf 6510321693) (lf 112162266644556) (lf 6510321693) (lf 6510321693)) (node (lf 2023647) (lf 1004411581708681284) (lf 2023647) (lf 2023647))) (node (node (lf 981886983751221386) (lf 112162266964044) (lf 1044956066809086008) (lf 981886983751221386)) (node (lf 128106595147973) (lf 927825094444171288) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693605) (lf 1008918473160097856) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 882786895388639240) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3490133) (lf 103363488743436) (lf 1597587)) (node (lf 10994736881380318601250) (lf 113260637421646) (lf 129757136912476) (lf 10994736881380318601250)) (node (lf 63227757748243) (lf 1117012562409111580) (lf 63227757748243) (lf 63227757748243)) (node (lf 16040943823) (lf 120959097602056) (lf 16040943823) (lf 16040943823))) (node (node (lf 42332338626571) (lf 3383707) (lf 11945787428) (lf 42332338626571)) (node (lf 855784546461073558) (lf 117659824472080) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 123709622509769) (lf 1008923970718318638) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249018073) (lf 1004410480183771174) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838921751) (lf 100066497314844) (lf 120957688315946) (lf 5838921751)) (node (lf 1728707) (lf 981883685014552600) (lf 1728707) (lf 1728707)) (node (lf 1826911) (lf 9150422830154240180278) (lf 1826911) (lf 1826911)) (node (lf 17249018081) (lf 13289119814) (lf 17249018081) (lf 17249018081))) (node (node (lf 270363) (lf 878304194132918326) (lf 8117477222917199183932) (lf 270363)) (node (lf 99740291179273090748661770) (lf 102258474074140) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577798375) (lf 136347764326464) (lf 16577798375) (lf 16577798375)) (node (lf 3326251) (lf 11945787400) (lf 3326251) (lf 3326251)))) (node (node (node (lf 107762072780933) (lf 3318163) (lf 8707773006888699510796) (lf 107762072780933)) (node (lf 61026049810471) (lf 123158389456992) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241689621) (lf 12080513070) (lf 6241689621) (lf 6241689621)) (node (lf 2056435) (lf 1004413776973873164) (lf 2056435) (lf 2056435))) (node (node (lf 5301739535) (lf 13086605328) (lf 909834881834975268) (lf 5301739535)) (node (lf 33539064422427) (lf 119852807749648) (lf 33539064422427) (lf 33539064422427)) (node (lf 51133398278219) (lf 918834391621926966) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 14966669354) (lf 16846250171) (lf 16846250171))) (node (node (lf 31338296188949) (lf 10939662364) (lf 127555295051826) (lf 31338296188949)) (node (lf 47834058006599) (lf 7379535382582227583000) (lf 47834058006599) (lf 47834058006599)) (node (lf 1153045214564942040) (lf 9150566945342316298294) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326217) (lf 14094426194) (lf 3326217) (lf 3326217))) (node (node (lf 1564827) (lf 107214866481210) (lf 8117459212916736180292) (lf 1564827)) (node (lf 8634058124478159274122) (lf 113261777895452) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196226605860044872) (lf 9150593976835685220424) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3211577) (lf 13153894408) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40133852209159) (lf 3342697) (lf 846758097833099284) (lf 40133852209159)) (node (lf 133603213615283) (lf 927825091356721168) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748119) (lf 981886979388424238) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023543) (lf 9932627988) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 123156241842192) (lf 972892974139195428) (lf 5570207763)) (node (lf 9224227824150619963546) (lf 819738698689249304) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029675162) (lf 123157382692928) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056879) (lf 111063492804664) (lf 1056879) (lf 1056879))) (node (node (lf 118757994471574) (lf 10939662382) (lf 1044942872669356088) (lf 118757994471574)) (node (lf 8486430125394151096454) (lf 7527172385566955733016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990885) (lf 918836586081779770) (lf 1990885) (lf 1990885)) (node (lf 3375385) (lf 15838576735) (lf 3375385) (lf 3375385))) (node (node (lf 6509830161) (lf 113260637044800) (lf 8560262135479863541828) (lf 6509830161)) (node (lf 130305886871749) (lf 1116994970222805020) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 9150593984532266614870) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 15838576648) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 1062926485121433612) (lf 1138821)) (node (lf 10847144907794593103878) (lf 109959484866627) (lf 127556905664586) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 1008918473160097820) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314358860) (lf 122607492284424) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9597722763) (lf 3506553) (lf 8117513229723985657876) (lf 9597722763)) (node (lf 65424767508503) (lf 112155286683664) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526426882073) (lf 109959484866606) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528440295481) (lf 122609103093796) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 83572884127876) (lf 963859940656201752) (lf 129753513033766) (lf 83572884127876)) (node (lf 11806492703664705601592) (lf 981868287690653720) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8389369933) (lf 1008923976355545174) (lf 8389369933) (lf 8389369933)) (node (lf 9445859000902036996286) (lf 13154902084) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 117660831875158) (lf 107764756545596) (lf 18143888187405)) (node (lf 118760746303684) (lf 963853891463200792) (lf 118760746303684) (lf 118760746303684)) (node (lf 15638241477) (lf 1117005965339246656) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 990873288056143880) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409359877) (lf 3424599) (lf 7305793435686459179020) (lf 1409359877)) (node (lf 15772115115) (lf 1008923977362178134) (lf 8707908153360427843666) (lf 15772115115)) (node (lf 981902380672499858) (lf 136347495825436) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926084186217) (lf 860268902083624972) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 108856349229092) (lf 9887580933094851559428)) (node (lf 9076653868811560468630) (lf 136351522422800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441666201) (lf 119854284357678) (lf 119311441666201) (lf 119311441666201)) (node (lf 2056315) (lf 14966636582) (lf 2056315) (lf 2056315))) (node (node (lf 14429659287) (lf 13086752796) (lf 103366038880306) (lf 14429659287)) (node (lf 4899512325) (lf 6863008534118911098904) (lf 4899512325) (lf 4899512325)) (node (lf 778319) (lf 981884780365217846) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 1004418178912763974) (lf 3195139) (lf 3195139))) (node (node (lf 221199) (lf 918834390481076278) (lf 127555966140476) (lf 221199)) (node (lf 129206509478091) (lf 113254932529180) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781959) (lf 918844282663174216) (lf 16577781959) (lf 16577781959)) (node (lf 3457327) (lf 458760) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3473761) (lf 127552744914956) (lf 2617319431)) (node (lf 11142328850567594819598) (lf 136352529055856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1761367) (lf 900819985864507438) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 14966423564) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 107214597963792) (lf 990899676335603748) (lf 5301985295)) (node (lf 67623924949019) (lf 8322023440) (lf 67623924949019) (lf 67623924949019)) (node (lf 104576584825608357357961290) (lf 100067638640694) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68727732019261) (lf 882803389875388466) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 31338296188937) (lf 107214597963822) (lf 891816085010481208) (lf 31338296188937)) (node (lf 98530627489893313900199942) (lf 837753101091291160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153045214564909216) (lf 1116992771199991862) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3244301) (lf 14497079384) (lf 3244301) (lf 3244301))) (node (node (lf 1826967) (lf 981886984287633466) (lf 7969903274725300846660) (lf 1826967)) (node (lf 42336231399437) (lf 12080513052) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257865) (lf 1117002667073142856) (lf 15638257865) (lf 15638257865)) (node (lf 3473723) (lf 1044942872669356040) (lf 3473723) (lf 3473723)))) (node (node (node (lf 40133852274697) (lf 3244397) (lf 7969840197942238478356) (lf 40133852274697)) (node (lf 6863008549520194945170) (lf 1116976278524854288) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804116164759) (lf 102262903357486) (lf 135804116164759) (lf 135804116164759)) (node (lf 7986896983) (lf 990896931314827284) (lf 7986896983) (lf 7986896983))) (node (node (lf 10403094675) (lf 10939760656) (lf 1044956066809085988) (lf 10403094675)) (node (lf 68723839311931) (lf 918817891967795224) (lf 68723839311931) (lf 68723839311931)) (node (lf 6510321755) (lf 918844287226576968) (lf 6510321755) (lf 6510321755)) (node (lf 1007711) (lf 1826872) (lf 1007711) (lf 1007711))) (node (node (lf 1946378251) (lf 136352529055790) (lf 1044943972181000248) (lf 1946378251)) (node (lf 48933166964805) (lf 900803495874592792) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990887) (lf 102262903799866) (lf 1990887) (lf 1990887)) (node (lf 3490073) (lf 1062964973599031378) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 119857706909760) (lf 8707908145663846449220) (lf 1335331)) (node (lf 130305886871693) (lf 119852807749660) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1008926171620704346) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 1062968266563715080) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 7231790286609372577804) (lf 286725)) (node (lf 1368227) (lf 13087146048) (lf 120959567364166) (lf 1368227)) (node (lf 1062970472097464516) (lf 918844280247222300) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234301610) (lf 105013293342740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205143287027277828) (lf 3408241) (lf 8117450179329202356244) (lf 9740205143287027277828)) (node (lf 103915996995733) (lf 4295196688) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798001593970114710) (lf 119852807749678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 97862910623780) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 819744752580083736) (lf 103365233573926) (lf 12013756563)) (node (lf 1423205656064114716) (lf 83570400133144) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 8389369947) (lf 109963243290696) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 891817742196850748) (lf 2105583) (lf 2105583))) (node (node (lf 6107127819) (lf 102266662314042) (lf 14496235576) (lf 6107127819)) (node (lf 57729259986953) (lf 8043699234030272217112) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990851) (lf 981894675969933376) (lf 1990851) (lf 1990851)) (node (lf 3522845) (lf 76969572139016) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1204359) (lf 3162451) (lf 846753699786588172) (lf 1204359)) (node (lf 1035927981061849222) (lf 112161125793868) (lf 120960372670546) (lf 1035927981061849222)) (node (lf 1071978770998018190) (lf 981897974504865820) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211051) (lf 111063492804616) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624270987) (lf 3391869) (lf 8560280123490093989908) (lf 13624270987)) (node (lf 93696104730989123407855654) (lf 136347495284752) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973286937) (lf 112157702848558) (lf 5973286937) (lf 5973286937)) (node (lf 13872528070710259286072) (lf 115461539381284) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1237015) (lf 1116999920173121560) (lf 7305793452179133595690) (lf 1237015)) (node (lf 565315) (lf 819754098428919832) (lf 565315) (lf 565315)) (node (lf 123709890977997) (lf 123157382824032) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067521) (lf 972885278027612228) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569869) (lf 12080930928) (lf 8707746011679214305340) (lf 51131384569869)) (node (lf 1663051) (lf 9150593950447406153752) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 119854284357696) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 294920) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 8560172032700990390284) (lf 4630618117)) (node (lf 1941675) (lf 1008926176385433690) (lf 1941675) (lf 1941675)) (node (lf 5973368853) (lf 12080119854) (lf 5973368853) (lf 5973368853)) (node (lf 1657395039200706664) (lf 860285394758287372) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 13758472331) (lf 112161125400643) (lf 882808885621522468) (lf 13758472331)) (node (lf 1405158271937331224) (lf 1116992771199516688) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 136903761928345) (lf 123153624596526) (lf 136903761928345) (lf 136903761928345)) (node (lf 8255332443) (lf 105014769418282) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429905047) (lf 113260637044764) (lf 8117459203021131530290) (lf 14429905047)) (node (lf 112713432342661) (lf 7896026202248525037592) (lf 112713432342661) (lf 112713432342661)) (node (lf 1843297) (lf 7527172402059630149686) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 13557555274) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 1008913531129298998) (lf 8707836083671761879100) (lf 1319067)) (node (lf 120410416439435) (lf 136347495284764) (lf 120410416439435) (lf 120410416439435)) (node (lf 66528037642343) (lf 963880278936961096) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227955) (lf 12616957960) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 8707908114877520871436) (lf 13355835527)) (node (lf 11289920815357227327522) (lf 83565970915344) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 47834326425623) (lf 100063074762798) (lf 47834326425623) (lf 47834326425623)) (node (lf 16711983285) (lf 1062926485121654796) (lf 16711983285) (lf 16711983285))) (node (node (lf 18143082815497) (lf 109964249595920) (lf 972888576092618788) (lf 18143082815497)) (node (lf 102816351084699) (lf 1117004865827602448) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139091) (lf 918836590645182522) (lf 138003542139091) (lf 138003542139091)) (node (lf 14020102025499227553852) (lf 945860937054306354) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 84628054252200188107210760) (lf 13086752814) (lf 1062952873400696888) (lf 84628054252200188107210760)) (node (lf 127007486189767) (lf 927825091357048856) (lf 127007486189767) (lf 127007486189767)) (node (lf 942183) (lf 1008908577555349562) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 14967079004) (lf 3440913) (lf 3440913))) (node (node (lf 2214830097) (lf 109955995140131) (lf 120959433146436) (lf 2214830097)) (node (lf 51132458639373) (lf 918834384642424860) (lf 51132458639373) (lf 51132458639373)) (node (lf 1117020816129425608) (lf 9150593979034708475980) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375425) (lf 990900775847247880) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 286727) (lf 3195211) (lf 8707529812508821061644) (lf 286727)) (node (lf 160535408844834) (lf 13087244352) (lf 8117540278809540624454) (lf 160535408844834)) (node (lf 1062970472097415308) (lf 1008916274136809500) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 68727060930661) (lf 1564767) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 2885787659) (lf 3506545) (lf 8117459186528457113620) (lf 2885787659)) (node (lf 103366241173652) (lf 136347495137296) (lf 103366241173652) (lf 103366241173652)) (node (lf 8120901719) (lf 8322023470) (lf 8120901719) (lf 8120901719)) (node (lf 16577880247) (lf 103360468844580) (lf 16577880247) (lf 16577880247))) (node (node (lf 1677893651) (lf 83567380529176) (lf 107763280150566) (lf 1677893651)) (node (lf 532543) (lf 819738698689396760) (lf 532543) (lf 532543)) (node (lf 68725718605853) (lf 1008918478797406284) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 12617244732) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 109963242963011) (lf 990910671452045368) (lf 12550627467)) (node (lf 57730333745161) (lf 918817895189413912) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047258181) (lf 109959484866624) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 1062926485121237000) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1335435) (lf 3342675) (lf 972854491232010252) (lf 1335435)) (node (lf 32438747488267) (lf 1008919579315667022) (lf 127557845188696) (lf 32438747488267)) (node (lf 7718232147) (lf 1117010363385823260) (lf 7718232147) (lf 7718232147)) (node (lf 7449960527) (lf 1826824) (lf 7449960527) (lf 7449960527))) (node (node (lf 7453250302387237781643) (lf 3506557) (lf 11408850980) (lf 7453250302387237781643)) (node (lf 100617327796375) (lf 12080119824) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526963769369) (lf 1117005965339246638) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130793) (lf 129757338239012) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838675991) (lf 12080930844) (lf 8560181056392919564330) (lf 5838675991)) (node (lf 1614019) (lf 918833290231250968) (lf 1614019) (lf 1614019)) (node (lf 123160135155916) (lf 12080611440) (lf 123160135155916) (lf 123160135155916)) (node (lf 8657969249) (lf 1062957271447273535) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 12080611363) (lf 8117459208518689669180) (lf 85837127663781805736280076)) (node (lf 58829174300683) (lf 1116976278794076184) (lf 58829174300683) (lf 58829174300683)) (node (lf 7986798631) (lf 123153624596544) (lf 7986798631) (lf 7986798631)) (node (lf 3244331) (lf 882798990016725000) (lf 3244331) (lf 3244331)))) (node (node (node (lf 10000375941) (lf 3539291) (lf 111060070252556) (lf 10000375941)) (node (lf 1941645) (lf 119857707188314) (lf 1941645) (lf 1941645)) (node (lf 6241853509) (lf 117659824472110) (lf 6241853509) (lf 6241853509)) (node (lf 7718199347) (lf 891817738975625228) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140973579) (lf 107212584452112) (lf 990895278289027108) (lf 1140973579)) (node (lf 1531963) (lf 102262903357456) (lf 1531963) (lf 1531963)) (node (lf 1117012018962432152) (lf 837769598329110582) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16846315739) (lf 891817740988891178) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301653) (lf 119857706909724) (lf 115460666966066) (lf 31337759301653)) (node (lf 1026930679425286276) (lf 9150404799263056248856) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 12987084341976450662432) (lf 900819989354315830) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3211529) (lf 1004421477716131914) (lf 3211529) (lf 3211529))) (node (node (lf 1826977) (lf 1116999922186387510) (lf 108864805060676) (lf 1826977)) (node (lf 8043708269824413548682) (lf 12080119836) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66528037642313) (lf 981894677446475848) (lf 66528037642313) (lf 66528037642313)) (node (lf 3359031) (lf 1044938474622779400) (lf 3359031) (lf 3359031)))) (node (node (node (lf 891803995751956615) (lf 3178857) (lf 972858889278357524) (lf 891803995751956615)) (node (lf 100617462112403) (lf 83567178874896) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038939215052822) (lf 900822184887795758) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136355684057268) (lf 891817739512496148) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 1204243) (lf 117660831105040) (lf 14764703780) (lf 1204243)) (node (lf 7010609527555859234970) (lf 136347764326416) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855819) (lf 113261777895488) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025498287898684) (lf 107764957872184) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 972865490711134356) (lf 119857706909742) (lf 945863679390810168) (lf 972865490711134356)) (node (lf 127008023109831) (lf 83570400428056) (lf 127008023109831) (lf 127008023109831)) (node (lf 106994141370981130044981282) (lf 8265042167208377647162) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195157) (lf 15571083368) (lf 3195157) (lf 3195157))) (node (node (lf 4362346521) (lf 112161125400640) (lf 8560235113882099269700) (lf 4362346521)) (node (lf 12249052438445024641036) (lf 918836583665713180) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7315742763) (lf 1117004866096398412) (lf 7315742763) (lf 7315742763)) (node (lf 3506497) (lf 14496235528) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548883) (lf 3391821) (lf 9395535884) (lf 548883)) (node (lf 1368103) (lf 109964249923656) (lf 115462277578826) (lf 1368103)) (node (lf 12322920488879339945998) (lf 927853678659469340) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13429734148749317144652) (lf 122606686879752) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5033385995) (lf 3408249) (lf 120956211920916) (lf 5033385995)) (node (lf 65424767508531) (lf 102258474074128) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348761) (lf 1008916274136809518) (lf 53332287348761) (lf 53332287348761)) (node (lf 9150697582724241866934) (lf 122608834625572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182728842672787832836) (lf 918823944382414872) (lf 115459861659686) (lf 10182728842672787832836)) (node (lf 1564859) (lf 918817891967942680) (lf 1564859) (lf 1564859)) (node (lf 68725987057741) (lf 963883582035247182) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 909834889686761540) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 112162266251331) (lf 1062977062656868408) (lf 15944730714125)) (node (lf 128107668906183) (lf 8265105198911463276568) (lf 128107668906183) (lf 128107668906183)) (node (lf 6778560549) (lf 112157702848576) (lf 6778560549) (lf 6778560549)) (node (lf 3195173) (lf 9932275720) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7969840193544191967244) (lf 7158066364012550996100)) (node (lf 10994736874783047434250) (lf 113262784905294) (lf 129757942218856) (lf 10994736874783047434250)) (node (lf 102158438020456222074355730) (lf 119855089664028) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040911055) (lf 127556167467016) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559941) (lf 3408255) (lf 990889780730806308) (lf 15944059559941)) (node (lf 1107989974220161190) (lf 119858847760400) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136904298930391) (lf 117655261069358) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712016089) (lf 1004413778718703654) (lf 16712016089) (lf 16712016089))) (node (node (lf 10268893331) (lf 107214597963804) (lf 129753781469226) (lf 10268893331)) (node (lf 1613893) (lf 98966247964696) (lf 1613893) (lf 1613893)) (node (lf 794719) (lf 900819985864589366) (lf 794719) (lf 794719)) (node (lf 17249009888) (lf 13288333382) (lf 17249009888) (lf 17249009888))) (node (node (lf 270351) (lf 100066497396790) (lf 115461338054716) (lf 270351)) (node (lf 99740291233316286277107722) (lf 4295344156) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15638257863) (lf 7896125307828606435400) (lf 15638257863) (lf 15638257863)) (node (lf 3359023) (lf 972875381952888840) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3375457) (lf 115458116829196) (lf 1105927)) (node (lf 11142112669538808283150) (lf 1117015865977405536) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 12544200349672228290580) (lf 136351522422830) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 1990867) (lf 9395757068) (lf 1990867) (lf 1990867))) (node (node (lf 3154239499) (lf 12080930832) (lf 13153894436) (lf 3154239499)) (node (lf 67624059232299) (lf 123151745286160) (lf 67624059232299) (lf 67624059232299)) (node (lf 67626206978123) (lf 963870387895713846) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 1044940128319766570) (lf 16846119099) (lf 16846119099))) (node (node (lf 31337759285257) (lf 136352529055772) (lf 129754318340146) (lf 31337759285257)) (node (lf 47833655336967) (lf 7527109335172172431384) (lf 47833655336967) (lf 47833655336967)) (node (lf 1013431976714764448) (lf 1008906379606097974) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522827) (lf 14093639762) (lf 3522827) (lf 3522827))) (node (node (lf 1826971) (lf 900827140340645946) (lf 8560181070686570725444) (lf 1826971)) (node (lf 1679437) (lf 117659824472092) (lf 1679437) (lf 1679437)) (node (lf 13282196226605860028488) (lf 1008916276016054344) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277113) (lf 945863679390810120) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13745036271621) (lf 3539307) (lf 882786895388934164) (lf 13745036271621)) (node (lf 133603213631667) (lf 981868287690473488) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415303) (lf 1008908577555300398) (lf 135804250415303) (lf 135804250415303)) (node (lf 8121147507) (lf 12819005460) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570256915) (lf 123158389325840) (lf 990907372917112868) (lf 5570256915)) (node (lf 9224227823600260169882) (lf 837753097467166744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 12080513088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 516152) (lf 1056863) (lf 1056863))) (node (node (lf 118757994471572) (lf 13087146030) (lf 1062957271447273528) (lf 118757994471572)) (node (lf 8486466154191170060422) (lf 7896107267041817853976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 9150503897146556252218) (lf 1876163) (lf 1876163)) (node (lf 3408153) (lf 15839518828) (lf 3408153) (lf 3408153))) (node (node (lf 6510092321) (lf 113262784528448) (lf 8707836088069808390212) (lf 6510092321)) (node (lf 112713566560397) (lf 109955995140124) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846266603) (lf 1008923972597448790) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 972892974139195400) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 91268860657676) (lf 1204357)) (node (lf 10847144912192639614982) (lf 109964250021960) (lf 129755928952906) (lf 10847144912192639614982)) (node (lf 131405532717199) (lf 112157702848540) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906726093) (lf 107764957872136) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403029131) (lf 3539321) (lf 8560235087493820203028) (lf 10403029131)) (node (lf 30239992635415) (lf 117653515911184) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510288969) (lf 927853678659469358) (lf 6510288969) (lf 6510288969)) (node (lf 70926621024313) (lf 516132) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 98966248267922) (lf 963877532842246168) (lf 8707836071577133973542) (lf 98966248267922)) (node (lf 96718788228421268288241696) (lf 1008889885857529880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6241755165) (lf 117659824783446) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 13154115652) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477269) (lf 119858847760419) (lf 7748515319844572790844) (lf 33537319477269)) (node (lf 127556839325892) (lf 981868289167409176) (lf 127556839325892) (lf 127556839325892)) (node (lf 1941733) (lf 981902372551442496) (lf 1941733) (lf 1941733)) (node (lf 3326245) (lf 1062930883167813640) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3473751) (lf 7453367388276404027404) (lf 2483101701)) (node (lf 15771984011) (lf 117660831318102) (lf 8560280160873489334360) (lf 15771984011)) (node (lf 1089988771729391762) (lf 8322416668) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13577380161132323242088) (lf 105012755988492) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887797105876965343236) (lf 3539327) (lf 458788) (lf 9887797105876965343236)) (node (lf 35737953558553) (lf 12080611344) (lf 35737953558553) (lf 35737953558553)) (node (lf 136903762043033) (lf 1117012562409111598) (lf 136903762043033) (lf 136903762043033)) (node (lf 8389615731) (lf 1004418176765280294) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159251) (lf 109964249595932) (lf 107764085456946) (lf 12282159251)) (node (lf 6778626117) (lf 819738699360550936) (lf 6778626117) (lf 6778626117)) (node (lf 1843423) (lf 1008906378532094006) (lf 1843423) (lf 1843423)) (node (lf 3219847) (lf 1004421477447696454) (lf 3219847) (lf 3219847))) (node (node (lf 516123) (lf 927848737836482614) (lf 129754989428796) (lf 516123)) (node (lf 113813212455051) (lf 117653515911196) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577781927) (lf 9150503904843137646664) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 115454224302088) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3490145) (lf 129751768203276) (lf 4764803079)) (node (lf 1466419) (lf 10939760752) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 918834384642424878) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 1004421473555382284) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 102265520603152) (lf 1044942872669356068) (lf 13892706443)) (node (lf 94905178124558541550665754) (lf 918844280247222288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104575551798932480008470554) (lf 1116992775226589238) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 70926889492573) (lf 891817741525762098) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 48932092846089) (lf 102265520603182) (lf 12616958008) (lf 48932092846089)) (node (lf 98531217785703672605851654) (lf 9150422813661565763608) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 843877) (lf 1116992771468492854) (lf 843877) (lf 843877)) (node (lf 3293453) (lf 14496292952) (lf 3293453) (lf 3293453))) (node (node (lf 1564815) (lf 1008908582051905594) (lf 8117477227315245695044) (lf 1564815)) (node (lf 59929625469003) (lf 136351522422812) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835899593) (lf 8265105227498765598796) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506491) (lf 1062957271447273480) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 7453367392674450538516) (lf 9739988966106397196292)) (node (lf 8929061901273753084066) (lf 83571205406736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798002144061571270) (lf 109955995140142) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896951) (lf 1062954525352886292) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 13087244304) (lf 1062977062656868388) (lf 12013707411)) (node (lf 68723570860061) (lf 927825091356753944) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555817037) (lf 927851486481334344) (lf 53332555817037) (lf 53332555817037)) (node (lf 974959) (lf 122609640030264) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 8321876003) (lf 1062958370958917688) (lf 3959660571)) (node (lf 57729259987013) (lf 9150485864056349065240) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 1116994970491748410) (lf 1892547) (lf 1892547)) (node (lf 3375389) (lf 1062972121699680338) (lf 3375389) (lf 3375389))) (node (node (lf 303139) (lf 119859854393408) (lf 111063962566726) (lf 303139)) (node (lf 130306960629957) (lf 123151745286172) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 1117012562409291866) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 1044956066809085960) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p33697 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13d62a084f489e7150427944f78a8213da2abc53f0aad155629f85548ab714fc2ad534386624d0a99dc4bd26754c5e19a9316a54b150c95252ad86324ab29a8c05324ed4d3e2cd866aa69b05949a5c85b0ef3226c3bc478b8f160712420c86110811f4644d87d0a69301940f0534783f2130c0ba534580da0e829a1c06d0b820de29a0c3190d1604ec15c533f8a6e1ccc2a5524d831e493221fc335087d4cf628a9324a67704f4993533983d20bec99bc17f03594cd639584a10a2a4cac0f5933390c606b43c3c7f30f0d4c960fb9324a6630624366842d09c1419683290d920d2112c86e454f8a6e153a997c4a90942123c5cb532d863204ec15a489991362262995c53703d614542a5532982ee1fd221fc663087d4c9e2a1869106d6121221fc10b087d4c9629b87330a964b3c1905323830210b426f5321866618142c552a780a24a9a179c31705e54c7e0e381d102d91ed63f287b486a30fcc1a8531d839e07740b6531b8202110298cc5430a7e133298bc5410a8610ea2dfc5bf0b761c72134c20504d14c56223844d1fb14a5e19a8101087d484622691c2a0cb4194836844920e1419622a844d21ed415619a843ea0a716ac02f85d3010621cc3a9c8550ea5411632287b7a52e1eda81fc0d304b91d2e2d7864b054215bc10f874b10d90bd618b82f4a05f163c2e9500d8406023c11c5005a00a47d41c391d2a00b0e341c0921099bf337c0af81592009337e817815720192ce659c8cdf208a0f6c8324cdf9672337c1ec904899bf0f7c59cd05520a60f9481f4b27964e2ce466882c519bd2ce615f82c319f12c9e59c8b2705822caa989c70d0e061aea988c7230dd14c3e09e8482a4fb0cac2f8927d261147ee1f083dd23f54c360e381d102dd4c2e18b86550cb20bc2984c203013208e23fcc8550ff14c1e0e381d102e91dce42a87728f5f167c33547698af615f436c413183ea1cbc29b862d062a034c167885710ba22d444687890f6e22cc3b4888b260a097407480eb0c86191411685ad00ba023c01d85ef0b1a08e43d987af10aa22543a288690f4a00642b7821f026219fc0e2870102f21af417a53058c5a0c54069825a910f229c4548886a6071c9c18f53018a6e1cbc2a652ff8f561e5297ec3310a8a150c1bc507782be056483b47c3813208da0bbc8a10f8505ce0b981c902ed0aa618982a8a5f71d3c3fb52cd861e4b3297cc041068509e601b926104f20ae297bd1e507d2416297ac0a3079d4bce3f392f1916a1eda977c5370a9a06ac42c878191521e02976c13d02e94bae94b881aa5d317f431c52e781460f4296dd2e523d64b6c8ed52e5a5ca0f741ed905ea5cb487c1f4904ea5c718041e883cd005e1b3c2c552e19faa3fd41ed8feaa5bf06f407452dd8302138a96dc3e307b6410296cc0a307a54b5e7ea8ff507d23e2a96ad2d523d60f9c82f52d587ca0fac82052d3a0b648d41f491e6a5a314dc0fb92cd0a9a4b3e3f7885f90c2217a966c1f706454b2e366818905bd4b262a083170dae1c72963c6530b161a1c33752b38ade4acc30d42138b22084a962c5b100c60d82961c2112583020495fc7970e9f228c3a752bd89a614c295dc1ff0f2a084a95cc87d0f314ade02780caa56b1cec3fa52b390f22284432420f83fe083a10ac1ff008a0852958c5ed0c2d21f644a887c8e8f1fe43a392af8f3a0842956c695028e0ae2406c80d11421fd2955c1a301854aa640688a10f294a9e2008350a54b1a540a38482a54707ac0e2854b0f1222d442b52a18f361dc64418770a53f030c40688a10eb14a7635786b30e39187635581258efa218444e411f824a007c08f455d8a7e157230cc61d0ac21862948d21f082a482a945c5ed07be186a1a7c32f07320d3a940c6d505e1204e2b285d08f4303f407d81e0800f001c93a9281007e4a3c197803906a200fc2d090f28013174c94887a0800f034c06a9275250200fc004800325160f5c1fb90e50bda0ed440987470f66001c942434b865e0d2a929c20b0516494a3d4c13b02d910962a284248e971d2c3d4529b8f4e201642a8804a5331c0432288b3252f22d44425295914220323fec32f06a11cee39d87fca5271ff4948c8a110dd4a3e20190f2a51b093c87d528b807249de19792768f5722843d552898ffe203a93fc5ef24fd001e00380030bde08da943c13d03c121c62d5835e8f93174c39fc73f10e11d0e3a187c88fff1cfc3ff5285848a42ba415c811112a20aa941c32f069d4a06020803f21ad49fe43c861aa4fb0ed493dd2710f6549e639186448f47228c3d152778b460d4293ac03f0076405a939c0ff024549c63a38812a4df1e8c45187aca4db22843d047d38f4222843e947c78f8e49ae44a87aea4d3040409140ed81da499e42e9265911a1da2931c141028a00da930c143027e00da92fc139026e00da92ec0d301d5496e2a083bb084949663ec88b511490c8618783208ce70294120466d8ce615d433652578946128492ac48b1735494e07f86590501460e09d8174a2d7494c8c183e922d5494e1f183dd22ed4946103802b0afe089a927c37f071a0e247f2421183fe084213bc2070afa09dc113524d8e161c0c11d82f4a497019403481e0a48b01449225249809e048a84ec445089e4272801d247249200ec01f9002a493491c7c880451f05491e01e804300923e12922c3f706a1) (ReplayFast.packedGroup 6 0x96a9efc5d327bb1cfc3cb52718fde217c2a7478fa4e21e3a9edc04701854f663018240a7af1b5417a52bb8e724aea9eac0d30c5a47ea9c6c30127194c8e99180e898af315c07453a785fe4e9a9e9c0d301d14f4628d87250a994f3e18093aea79b1b1417053cb8b464a0a943c543250d4f2639383210dd64f1e44187e8a78b20f423753c389724bb262bc0d318ad4f0603e80eaa77f030c2e9873f0eb54ef60fb9370a6c34d8432153bb874e105a9dcc05106954ede3bc8766a76b06f49cd53b38f3e1fea9d8d2670a9d4e5e97887629a5b07640b649ad83f215624d5c0dd083115be6988bdf19f20c2c55e8c571a5a0b3c17c862d01a64df43f392f104ba096c3f6888b0fde1dac0f48727061e26b44d59397273a19143f9860b0c1e40342d6805d0f5a1eac93587a30f2a15bc10f820f0d7e19fc7518866a75f07a428d9370a75b1b5c27c53ab842e0aaa9d4c683026a11ba9d3c6c50a361c949d2c8592747220c37453a182760ae29b7c62b26dd4e7e06a8419070e19129cec0d327370c849ba80e8a73318b49cbd37d26ca190a3bfc8450efd4e5637593938f0e22c23c1c1af0f0603a29c8c13b05754b8e971854ca5bf4b7c0d7538f8b420d229c6c7270641348e27d85271a461b0c374538b8c56105a9c4c5c106ed4e1e0c0850f09c71b0c27153858fca22ba9c1c59526a64e0695c861aa6ff223c32246f5822606b2323c7130909190632386f50c814df60f4937b8e620c829bcc6eb0df6190a9bbc0eb26eb1dac3f753738e660c829b8c73306424b3c2a6536f81aa105a9b6c24d0496103a9b5d26501d54da64458644a6cf18ac1aa8418a6cb1fc4448536383f2130c2ae5361a6b2153a3bec77d0fdd4d7e0c086c326bb10b4270535b8a9a4d6642f888ea663414c075532390361d8a981c63304b91e0e9328782a5f31b0c27052ef83b205d2971c6eb1106216296ed35525a7499c07552d1881e102c1dd852ca58704bc0b252a390ce215a93ec7450f1d03b60769354a4bb071443551fb81d2190c829c76d112140fe1b28484917f035407548bd8036009c0914131862e04c213cc31904f122ee2cf8622917314dc951474b84021d2a45bc38720a522d60f592ee916700fc96148a98a724c8a453c30f25a1228e96a92d2914314e4998489b87c647ea44ac09924f90d46199835091270c5481f488d861e4c0a438c32725f11f0e2f887c290c314e496e4855865221c2109c1ff0425213619992e284cb0814132420d83fe0832191c30f0645096e18a825a846b080c11a4239840608e211bc203046d0ee619583b88fe707cc92e454d8a6e15321adc32906b50d86194836085570c4c155421f8402087a10ec2010439086e100821a84bb0c5412e4257862a095a1dac32b07690ab618982ac854f0c4c1534259862a0962135c20504d5099e1028266863f0c3c18f431d861e0c721a1c32706850d76194835c86bf0ca41af436386520d8a21bc32d086d137e29c84de89c714e427144178a7a105a26ec53909b91e263f9878881371fcc04d47f18fe61fc23f0c7f30fc11f063f987c08edb1fcc3b641c590c2071241ac86110691e1643087849047218441147e590c221323b5c8610ed51df6430877c80331f9400c479f8fca1e7a3b0c7e50ec11d563f287548f9b1f943e6474590aa1d12421c85510851d7e42a875e905b2154416488b911a222a410c88d1041202e446880a8f7b22343de465191361942419c89b106520f644d883c910722a445348479152211a418c8a91061205e45488168fb722a43ed4867916a219a3a4c8b50e91211645a8844907322d441c481b916a206a3ecc8b50fb11f3e45a87ce90a3220c42847e391061f8a3ebc8830fad204644a88108ebb22543ae47d591461f523c9c8a10f251ce64508738904f2284413470191761c0243bc8bf0e0121b645b870090d722f4380486991721c02433c8b30e01194644986508be721dc2f9456f90d215ba432c8670add1e4e432856e8f2321b42b7478f90d615ba0e2c79103891e363c781c48f131e4c0e247578f1a07123a4c7890389026e3ab809a80331d2400c47458e8a00623a0c74100311cf639e80188e731ce400c535780a61ff216fc31105bd0b8618882e089c314e4270446d8a7611b2235c53b08d511be29d846e883314f420c43b386560eca1dbc32b076d0ec619583b08a9714dc2a545498a6e152284ec45321394cfe0fb933ea54f0cbc953530f8a864c3a990c20926414c6e19a931aa6ab07d498052cd8e664b32984c5f126114bd619992f4a5b30ccc96c53538b2a0852965c31125954b9e19992e6a58b0ca4962434f8b3a0d3a940c317250110a62a28428a48b0ccc922434d865e0d32278c54109e10d26197834887ab0ccc1ea43cf86660f3a1e6c3330799108e2a284228843151421044278a8a109a15bc319056d0aee18c82ba857b0c6415e443b866a10ea17bc31705ed0bc618b82f085df0c5c1774227840e089a339c2090ce509f6105827c8503082c140443d866a10f21bbc33106ed121e2a18486890b150c24244838a86120a15ac31905690ae618c82b8850b082c142427f841609fa141c20b05050906104824086f30cc41bc437586620dd21b8c33106e10dce198837287a30ccc1e843d386660f4a220c335088111fe2a1847e8903150c24045598a7e156227cc54109f1)) (q (ReplayFast.packedGroup 6 0xdfc1c68e229a6353646988f2d1e863ab47c0804d1c6e0e0471c8e6307d253aa71cd4d91e860e040268e391ea60f6ca75c74710e138e6a6c8f430702017c026831925ce084400d8795044e1cec71c52e78146032a71cc57b0b4a4b9c208835e9c33023c05f4d319a6253c470f8e3929e6389ca7394eb0bde3862a75d4f31c4e53d4324864f1c630134a6c83191c4638c41bf82110f3a1fe41a183e507d238d4a758e10a9eb013419394f5040a53dea678790a9eb53642d58e22a9e70f6c02694d904221e743fc834306fe388aa78ce151a6334c4a7654ef8e8e0d0aa76d4d91e6934c66988ea0a9d71394051844107a6009ca74c57b044d215602083870f3a1fe443883e907b62152698cf1d29d20e1c6988870a9d300fc3a34d31807e3dcc1f483db042221562d5838700be1e543ce87970e761d4c39f8855010602042e881ed01aa18ec69854e7862e539630280ad0481538e2d5805f040a17bc10887950f3a1e5c39d87930ea61cfc42a83610c9e193432580830ba2174c315944d0e5221044354e3f8b4638faa70c03f04255056a0a85d2a9bf17bc3c954dd84523ae2a6dc5f107694f7e5c68ee19dc23542773cf63034639da770c2bf05863662768c22700361ff271fce3f1d713a662c893df0425394e95f80829c8b14f406e81c494d729ac1608a6e9c7f536418b871b03be0c643fe83490036007400f803900a60144113857b0afa16942ee82411c7e109c1e8482d905a1e7271fc31706320a1471f8e450656024473b8e2b1e6a0dec750805f062e0c6414281ff1ca61cec39c836101ea03cc22e90551dcd394e3ca94629c8b39cc7988ed11c4e3a6477083290406023c02f80f329b6518a71fce631c7a393c7238e531c2238fc7228329040a03cc02f80990426536e3a2879ca9b30c64a6bc5c129ab01b411352d98bf24b62a69c59504224ae494554d1804a032aa67c79f0421533630b888129971e7c10754c999f206b2a63c15f010553162ce9356a9870244a60c79d0ebe030aa5fc5ab06b552f627292d8a97702642f883b6a973024406154b78b464a9aa5ac3192967316c1618b12a963100c3fe47718ee21e6ca3154af87320d22a56c6570cd152ae1cc94a98b3a0d22a53c3170632529608586630509528e2fc8622a94301443fe434f80a60d3aa4fc87d0c295226a4480be869b100c1a6549d8006001411c87c704d535066d882c31a81526e4428644a93318b412c87c110ed525e186815102ba52641618c8d292e2b6aa4cc30d0632316c560949781a64c143de878ca92b055c45b54938cb209fa674c2fb19d152469f580c2a91f023c061548d85a2522e2f7900ca9131d743cc54878cae19c25e6cbcf179a0bf45f054858b420ffc1a45483870e16aca40c05f06c151d60ed81cd28ea0e640ba54758b3a076c0e69474a8ff0dfc2d5902ea8fb11c494b547b8b6e0ddaa3cc31928ef334c59682bf19d551d6941805302d951ce32b931aa8e318b4321544d893a5132a37c3110d8a219aa36cceb05fa33923e7c7cf0fcd51ae398939b83e64e6aa34c7f110ed519e21c84868cbb198432e54658d8a1baaa31c0490419518633c84990d45517e3168644a8bb072c21253e581ba4f920b7c13d02dd516e0419459a57e0842a2bc1930dae13d29d2c72527494dd69ba8322a8ab05fc36282dea8a71c94280854ca8a31ccca274c5783ea315aa27c1f50a9d0aae341813505555136097867908d94e5629182ff2729512e930803704de0ae2a24c4a1093e2dfaa23c147090d4b8e36192e2a44719e435351df9672226c8ef83e924450416084810503c14886910906307ba47da27fc5170a3213fc61b5445a88a145c28d8afca88b2e3c28c8b0aa8871b0c2839310a7eb01f49fa54418a26128c9925423826a508aa1fc2e1287b1f6c3f4540ba8160d0a9b9c1f726e550ee32c866ea87307cc98294378e624bc43f38322a86b079c39180bb27ed4fb643393eca5bf079c3b5878525bd4f4606a81e727a250ce93380e8a7df4fbc074543180ba087a0b3c07d02cd50be0f593d0a83f507c0d6542d90422172a15c147090950a609e8484a74b4e942a553f983da4fe2971c72525c5509e19a833309e5508e34182a887870f0c0c884f6a7e718ac3b1876b1036223c9f953c58776508a40fd3c5103d509609a868324b9508e381870709ee074c2125421a72606baa0fc7850fbd507610b8892a72b05fc3629395035d506e9c986e88eff1dfc0d75419827a40faa0bc1d309ed505639f88648f1f106420b85ab0f1e0edaa09c18305bd504605f940f8ec21feaa06c23900ba1d143d9540b8ba61fde39f87f6a813128c99f54078daa08f417a53e3862e4f8aa02c7790fd60c8aa01c369084550063c081aea7ff064c17953fd8ae64fee2c0866ea6470f748d94d31a646105a694c1130355348e42388589a270c840d78cf98f0a1fba62bc0d501d12f7e9789305157b08b4128456f9a6233e45ef8abd016215ba55ecabd03ce4e343f7876b18ad15be55e81e7271a1fbc42f93d11a521fa44418727060215bc81a80bb1a26348c29091baa7f318ac06a91faa7ef184c9ea53cd82fe0bfc9e653f5825a059a9f9c419070619129f8c657252d4fbe932878ca7db221432153eb8ec222029f4c24104a14f9e346871c87530ea49f2c633082d4f8e36882f30cbb197438e53e18c66) (q (ReplayFast.packedGroup 6 0x1342cb824b1c8e38f40798aad1c9131169c687490fcd2ab614982110f2a49b40bb82690ace087c02e8e10931307a468943278b2e0134108421984323c32186ce4510d5094e2cf867084333b9c10c8e47051e026c79d82931c9108667508ee7064e39b41478ee71db603cc0248e0b0136080418b830d0632091476582d1131231146718ccf04a60a7c10c94630f2a1ce455680951e6139fe0ac8082864f0a3c1934e07802609aa193cee301360c5c18c83271c0e0a4c79a4e098b3e521a703c2451d8d0c9e2cb804d01360c5c186831905a208446228ce3199e1e54129829f0f560c9c703824f155a39fc0f985ef047202549f7432785a20c5c18c8ccf0136311414f829304a60864671832704020c340798739012a38247988aac9f031fc444f4f7d87f652f23c8c26b0f9a1e427b5c72d0d4e227c3f883229ea71cb41914f438ae616043344f3b862e0c6479acccf19a20bec5e54f3183e64fba796d26d04393c5e2be85750bcd3c4e16082c5161d3c4630991fa9dd73bac04d4f0780ba020a773c31924a63b9c73b4eeb842e08aa773cf1d294e11347aa4ecf850a3ae600f802d01950ff61fe92d89d171e7c109487389aa0eda04dc09b1c550b76773948e81370b747b98ea11d9e164475c820f0f2a1cec77587970e7e1e743fc87530f56536479a85ab10e607fc04d838700be3a2c2e885d306be020478e87290c560fd431787c31e8d3c0e2be822690e70b747b982471da50b7643994e71d72536479a8ed30bde0b72439ceb929b221cc79a4ee9a572185a439cf470bda0b7616e8ee31d9e16ac1948ea10b2207fc10787950f3a1e4c3a9864910e639dc0248ef91c56055c71cc3871c6d0b767508ecf0b2207fc04d8eb929b2076c38881d50e2e3ba471c82dd00a20fdc20084f71e0e0ca42d582110f2a3c0c7a385ed0f2619243278f550b4610ec941866909761212781ce3901360b742018f729c1f185c440d4cf11010b767818ee91d423b3c2c88317061a0c6410887950f3a1e5c39d87530e7e3c1c19485ab1c1e38ac77c838700be020ca7185d30ba20d840a582c505861a6433c869f296a525c69982dd29313c1ea768eb89e073dcc71c809b048e3b4c1ff8ee91d423b3c2c883d7049a08443ce875f1cb2523c7b181a71e193bc635085d29c733c747748ea11d9e16441088ea11d9e164404d83d71d7253643ce87f91c720d0a777d3b304253bae750804d1e3a3a84022809b08063962774cea1007e38aa76fc3a325053b5e04883b49d173a8401f809b07ae3a2a767d4dd1ed53a2e74583429d5b0b44a4e4ea78b56174274ac0c327d64a2a748d28907693a363d9875f291d3a2ea6e8eb929b20e341c08f429d0b4afca314e6f8cae4152727c6e329a538fe013801b051a0482711c3811e69026e75c8229013538562c082408bf71adc2f3435b8ea638da04dce3f01360d6c2c8858f1d210d6e79685971d59026e04d8f6a84931f443ab409b9d7238fc04d824906b6536470a86990b3e19947118f131ea617ea711d4d906324944103804d042234c43ce87f91c460e344388e6f0b4a162c2fc824f1c9d388ea6c8e229cdf01341088d310f2e388c39f838d205d387e410883e8bf73ae4a6c8e3f1e2616ac0ff86090632083c3ca879d0f2e1eac3a9873f0ba6174439486230af617e42fd82271e2e3b2c02b87c31c3e18b401f862f010139a6a6588749cc703e439c4e159d7238fc169835a875f15c41d74873862e0c6407f82848d9704bc9118125824a0592317d4710be71edc44943af8af6188a04dc35b04923a4404d82d38b3e19a42c086228467167c334409b8d32536474a8ead0c123a2c3328e1506fe16ac193804100be22dca3f815710de21cc734873b02ee1d4c3fc828b051a0d7c1b0808106863a1474680d508ba081494b8ea70c9e03e43c9826b0e7218bc11983af0d960b4c05a809b0be50d06272843a84935364385871704923a447568e9506fe19b434c8e6302961aec2638cfd068222dc70a4e638492536474a8e911d5a0dfc745839f28f134c60268d31042138de02f808299cb01240ab945a84930d6ca6c8ee91cde38dc12483811cc63c0c67282471dad3396672824d1e21398e0268ede849339bc02694d91e860e34108879d0ff20d0c1248ecf29b23bc4672824d1e0d339618b831905a2338c6678ce505820afc1d0856f098e2ca2124c24929ce393e72783dd1e6138dea6c8e371c46398c774d4d91e263cb470f85ab063200fc1c3805f04221e743cb87530e7e020c2e9814b0d322c9c7774edf8b56167c1c382110f2e1cfc2e9869927f6188a737d49329b23e047748e63809a08443cb873f28fe386e34c866c9a631e5c39f947e86b70c5c18c8d311ed6398c70d835b004e38c632c828486b7386ca6c83170632089c2be828501fe0d6c7898e911cda083c0248eef0f3a1d4c70f860d80be055c041435b862e0c64113857d050a03fca5394d90c1a0d6c79d844d1cdd18367be844d1cfd0d6e18b8319044e15f414280ff005a16942bd94a706b63a9c2268e6886b70c9c0ff804d04261e543ce879710aa1cec3fc873f29e60d0c2e88e270c1a0f447188793082210bc1ad4e1ba9b23b6c76f8e851dd6013410888551c35524e18b831904fb09fc13e857d004e089a7c0c3170632524c76f4e63a9b2398c7898f53870e387a731d4d91c73) (ReplayFast.packedGroup 6 0x385c2a28e2f070e17147098f770b46171473d935107ae1d1c2a28e2f00be0e1c72a81cf0a6a3d6477e8ea51c1a397401f92a71e0a3d9c7a585ed09aa084c3ca879d0e764a543a98361076e38dc0408467012e05749f780d91f11003e00784338b8a3b12217c64f1d2d003e2a2800f1c2e0dfc2c785c51cf6384c7288f7f1d52013410888551c65003e00785451c2e0dfc2c7853f0a8617147098eaf009a0844698879d0d321d4c266814b1c6e38ea007c5451c2e112473d800f0a7e1504026852d1d55003e224837f0b1e0ca40e785411c5214a439d842f0f26003c0ff820506c23a24216828b133d10be1bf81cf0a86150421784330c9e0d8468d805f05163872294c53f0a821e543fa8211068614a47554e298b1e17a42f692af1d3a084442a8e289c87007c9414e4188be3d6270bce551c9a385c2a28e411e4a111c7218f289c833954024859108a611347208f789c9b393472a8ea89c833bfc0868e33263a3902726ce17089a3a4a721c10d06a614fc2a185c5263a0e7c2654e41a632055c34c88b69c2f168c2a28e17254e38bc086900329a63a9402f83870652164472094591c6d39062c881ff039e052c0ac810f04221e543cb87390e7e174c34c93191e9e024472f4e179caa385c7b34e19900a1e72306c03d0c19385e2258f588a8b15142a18ebd26863ce23b7c04f0b463b7a1fec0f304d107763a7876e839f16ac2d685c507fa3b043a38e43039e385c22184451d8652dc75a41cf839e394473d41cf83ba073c1fe810d02e216ac2d68ec11c9a056c38a85c50e121aec350853f174e150c92a4e178a86151475f93431e790ff61fe8e6b1c2e16ac79c4e178b5a16942a185410a8a4d0c1b892fd0726009c75a844d087a3afa1fec5ad0b56157c2d28e4107fa052c70b803f04221e743a98e191e71389602b82269c33150c2a2837125fa0dec02b80829c2f150c2a28e252686385a1fec5ad0b5617140868e410e8e390c29f854309960dec1fe8e191d02013401f8eb507263892740c37b0b56157c108879d0ff23a0475a83931e713a062af85410a8a0d0c1eb83db25ea3ada726c5430a8a3bcc9a18eb09c87150c2a28e429c83150c2a28e809c2739ec3a38e5107fa3aa472094eb29da3a4c2248eaa87fb3dbc2c88e7b1ca21d1c2a08e4d009a384c10883fd0f3a1fe41a183d7276a3d342248f669ef700fc02e945a9c9b39ec3a38f7b267e39327bdd4eb1e413d367bd83d91e994cfe73d874729d639721a6c5a100a20d32957c5410a8a028c1ea4f2b80a24a0a782c5410a8a0fdc97a4ed587060dfc7944ec58e8e3972076c1f501d93a5e101858d29bd1e4607c864f0f213a2e0d380c28e8f3a9474587471eed38662a185450b5a16ac76247479daa4cfc3a38e968ec31fec3b08e189d2f3dbc74b83eb07d23d9ca698f209d2f011429f85411e0a1e743af948f0a5e3a5a3a3c3d71daa01147b785910e8e4abca474747a67e3b547b7874707ae3dbc74bc0450b223d9c44085ef0a42186a3a3c3d7008a16441f98f210e8e3a5a76ad33f29c63b52782c04527613a2e99f947f07ae01147b785911d161fec74b8f049d1701147458f6e9e0b150499f85450bf20f54044947f07ea53e40228f6f0b223cac95783d7008a030c0d3824d1e094ec62c682109e8b0e344384ec59e8a4d0c762533f9e825402294c3d70a513d0629f85410a593a5e1a1838d1c5d3a062d685ab1d024d0c74b4f3f8cb20a2c1294f3383ee1ccc19192cf267d39c6a0783429cd7150c2a285ad0b5639ac9a18e709d6f150c2a285ad0b563adc9a18f329e2b4ec40754eb58a8615142d685ab1d6a4d0c78a4ec18a86151476093431e7d3b0e2a185450b5a16ac76193431e8154067a58f671caa53fc26a8f58a9ff53fc29f85411bfb14542908dfca9ff14fc2a08c330a2630daa7ec2d1261153ee32c80ff05160a0aa7cc3f928fd53d6351889910d153ce03185b106bd52c602885a129614a7e94f83b6a9e317b41ef84d5076153b629f8541080a14a2a75c40326a1539e1ff85a126ad538e2a08545015a18141ea54dd8cb20a0aa69c3f30a8215141e783cd003a15cc3fe54cf85720aec13894cb8446162aa5ec6590ce14f8606e93e0a96b4d642a6549d8eba1d42a4bc7310c5607cca49d31706454f1e397935526b34d6432247418eba1d029b4c73106394c5e9b487ec9ccb4f1c3744e61a8b2021a728c5430a823942709ce131cc9395632b93169ca3040421e4e139caa3984709858f06861fec3cf82111c81390e72893431c8539860268e409cab0f5ca3f8e55276a3982a3fc5410a8a17e41e653b58a7e15042944e13871a384a72ac3d907ce3952689c5230176079c3918301276a344aa3cc6d703260bd2a23c30105fe2d4a9c4c06d27111fde3fb85d0a7f70e242c78ef090e702441f08872a7d716dc1ba52af8ebe4aba9d9c60507a54bfe04883e3017d4b6619680f7011a1ce2911c4d10d12132a798c0910bda3cc27c4c5ab070e017c1af4f3b8b5a50c279ac5ab070e174a798c3e307693b9e2f7821125fe403276dc3e906853b2e34a94469d8f0e941b84e6d808a00fc7c44e4b8476063c1774e4781f209ac70582109c7b0a2ca1d4e118422087c3d18796999f195c556c4e526350c7e396831f1f021a9a10cc219155a333a705c1770f29333e1258e4a955b08647508ee70136)))) (q (q (ReplayFast.packedGroup 6 0x22ca5a6cb4d05822dba6a0cd5d1a8155c62ca8ce4a58300fc960820caadf01a4aa3511380be0174889556d9fde48141c3922eaad7362c6ec82c516f955a60fb81eb03e22be2728ce5128952dfe5bb848f16fd559e25384a5091a2e6aab2c5ff0481558e7f791e507024812ab0cfef23ca0e34917555f82ae4252aaec5b906e1556e3099394aab336cc60082ff1ad14246848909b07b64202907d20f247e0e1c7fc4d49825e04b46a442799ca209e2356d5050d59555e5b681e517fd55561628b2caaa7165473055518e5a1cc46ec554f9a5e0c045ee554d97620c0462c55478e361c3c38c87072a8d484e909838123f1552e04f809d03c1401633c8355200a11baaa4c4bd2851551e2df8226aa17497ca858036aa8b283c4fb89fb127a2754390853d0cf25452aa1c1d10571550625184a71ba954fe016811caa7b09d47fd5529858654a2a9dc209041627f47fd89d2aa7349544db5537858a54da92cd25928c954de2548164aa6b10b4a8b5533824e0af2a98c503030222e2a97c1c9057154b62878d92aa57149ca2b55298e42079425481130249549e41187eeaa4b03fc924550b823205b2446c1e9060222347c0950aaa4715f42c0863882cb044c0f783010a4222343f587ef0ef21e140b24125825a19ec09255218392120a9ffc27527fd547e3ef82dea9bf1484a6f551d84da0ae2a8dc4b71d251e461028790aa3309b41795255840e082c15b4165a4aa0592a8bc4a9289a1164418883aaa2b51bc36282ff2a27229437455118a763b0c361884710d9543e2908ebf05fe05fca0f48a78c6e229aa86c27505e5542e39086a68a931454089854926974d2c0b150a1a14211148455509809e0472a83c48308fe05141ba5505866a0cc423f550384160cd4331858aaa03179435d54f980b20202a77c27105714d3613893a0a657128c0f88113269a4caa356d26309091aa635686f30d5153b60f58a86a667127c0f585152665207e06e8135103d538e361818129bf1ba4a69d3930359207e1aa8683103d53368c5917906fe45b2a4fc51d07e30ce41f8547f825e058aa33c11303611d063a080c2824b049435354598e56153a999d3330a9151564198458a89309b4956542b828e0af2a07c13508d950260898bdca7eb3e2c82e838d20814f4e39285130a95207e40f8418a78b10b423653c38952129c6ec4d5d858a0afc6ae4e339c6643c29dac4b51d2538ce71990d6a763074415e42a9825a0aa239ec74f0e794e7e27b84f1031a41529cec72f0a9d4e669a1839ea00b070c20c4f7fa00a3dfa869c38d070e434a9c6cfa721ae0e3487853718b563a62730c03f1cc145ae1b28638a05745ac819902907b640aa9afc1930316110299fc03f29c20e1c02f92c0a66b051c15d532f896e1aea796cf2d0f293e3e01f80451f1d44be1c0912ea63b12b4a275319a00247f41c09214a5fb0134a7752fba93e1e6297ac1c909094b8e0e4855ca55f45b47de838122f14aa61c29208a54f07a4180888ca4df211c3f441b3a5520eda0d8c1b1036a06ca92bc17f266949560dd81aca49f00041a1519b88020d2a851d0ed21ae0e2c7d34ffb83260bda30ec67b0c3a3bfa7bfcffb249e3f6223cc06b08f20dda7bcc4a328913dde33d812d24b91ece3a987b2843b49bc10e48058f4e20149624f6187c6105a7acc4b928513d3e01e8fa49e9b0d542374f4b8d8e0eda062c387071a4762060c0c5000603027a2c04101023cf697d88709e7322644444f2990ba222c31f47f78fee0d0a70ec03f1c391e4619687909e4b1654a664e478c9e391a365c49d0d9509e62c382789d531a347544f219c5e47a2745c08f1d1521562c988549e0b1404971462f8c5a18ba698c58f1a613bfe0f693f49dfb1cc49cc4ef383e64e7272ec5b31cb938a67178e289a374cbc68d470983ea1c2276fc0490421391618a8e44875303741d44ed583e64f4a762c1f526e13b0e284935e915314244544eb58b2e3ad2728c1431ca139b60268e6c9d831a34a334ebf85fe515275ec1e927193ade0fc93c28f87080c3e14eb5809a0d0a758ceb11d6a279417d89589d6b0bf418089389d63274c50682ff12753abe2c78f449d5713941e94ea98b12161c931803706da1212752c4fd28113a761df80df08453a4e34a942a9d1316cc2da871c9d0307fc73dc7390f2a0832154c67b055139ae2a6942d0831397e03583729cbb17d42cc858a9cab019c0f04e5184420aea726c49f094629c2720ce411bae129c5d44e41893e128c5c04e3b9c763904717838723d139067148fd49c7738ec7148fd29c7738bc8e74e3386fe438a717c38d07024822714cff306fe3f8270ed45900fd0a0e32e8282923f07bc0b2491d923a247c2c54e1783d207cc0f78a649c27384c1f283db2369384e8d183df233538362518515214537d65e781131655346e92b8ba724ae12446fa499f8c5603543f787ed0ed6208c445939f01d5229e31a858a8e8f149c1dd93c50ab6071c0e584f70e2b1c3c212470981a650cc9aa45458e66229a29ac0d50c561062294c6590cd110ce05584ed07a50d6631593c6839f0b0415f8ba681b311b4235868106b249f2007c433001e395406c94b7039d119e2d194a0839f3d9c2218f58801f15141a985c5001e385c73d8e5107421c542e287090d763b547b085431dfa1a847208dc881b33d84007c00f1e42) (ReplayFast.packedGroup 6 0x595c4068342acc714f429c80990be20ee26f8c53d0a7214ec29b8df306ca37c2b30c0510195597e013811c90a71494429965d8f3e4d4ab2dc87925153866077811c87673864a5f400390021cec40887f50766000c1a156578a7a14e4b2b56598e760d721d8c53d0a7217b41d854bf8a7a14eca5f565781220eca993c32f068a4c9ab2ac73b2905594e02f835caca3193c21b41838f56025411c81830e71593e3278268ac9b1a841c785d6ac9717b41db5649900e1e7ca705647a4da50c2b22c4bf010d3dbe06e8f6eac875394212564186321a2c38e53b383d218b439880d328be223c98b876b038a066c76a461d89621872056c0ad2765492e0369640a25f07e42ab512ba496089a893c38d225d3ebe893912b070e3ebab20c5c106e958fe3488484a83f05fca0f93ccac7b197c32d871cac771a3438e865f090d58e60f281e714e558de32a86530e3958d60f99626a607037498155ad8e6656b2b19c5990bcd56b60fb95ac8d0b1a1c342858aac631cc43f9905328bd059e19181c30fd61de40b3562f83e60afca028efeac5b18b4449562b8c56190a9bac1f326e958a61b2903f03b2109a9bad37501d5589e33c8f6a82cf07b40b3477d8efa56dab12c72f289d588e394944f10b6217444c888b2c431a8cb0fc6ff0c89021e3448484810b021c0008084ac3b1cd42608554ac370144b0cc59d2505585e2e08226ac2b17e41ea56138b7a1c72649c62b0c5a324ab08c5a12505401624c9004ac1f130c2ab45598e6a13142ac560d83e65752b05c571250558263168d58ac0f07cc1904f398b9e18b479c9460ac0b07cc398899f06411ede316825d0f6e3562b01c62d0c861edc12e4d598e5235627b7c63327ca3dbc12e50058c561ca42e786451112223c41e9004ac034dd407455ff865e0cc471d52a1809208449508116a3df47e422591eea00b208c80255fd8cae10eaafdc57d0bcd57e62db85e6abef173c3554f399e721912966c37106ee019c2124e11857e38421a5c053069537263948dc8a4e31cb40fb92cd095649c2afad3e127ca3dbe41187be801f003c7b755f383f21314af4c7350ab939ee0ff805d1cf5359e19895e8987f0bf461f4bf197e2359aaf8cdd71b120c0460755ef8c7e57b679c86a2abb708ecaed55d78bfe575a87fc59721fd562e0f6958aa9df1a3ca7742a985860aa2a9ec6d12a794ffe36b93fe935718cc4d5534d8d1e4d3299ac69526693b060a08ec0a9330c54a4c55eb828e132aaddd5bb273957a62dc858aabcf463481683e922d91d863b08342a69707c49a555e587ce40b21e6c5fd0799578eaef91cf070647a2af0d1a12b6a4332aefc37d071248222d9c5b30c713a4e1b28e92abbb0f6482755db831e5622aecd22924060e1c7f6535b8e5e4d6c32155d1aba256da794c72f1e521532aebc5bb0c715756ae8937aaba73e1c1c69028aba34d94ad854db8132536aae7c2d11c8d49f6031927cab9b4afc10650ff8b26163c87f55cb8b2216542cb91fcab93013cabb55c780ba38726e2cdc509222deaaaec2fb2ab952d639794b4ab8b45b47de838d2315570e7e391bd071a46725a2c2c11689570620d92e8ab7f42140ab9170aa87497c0ba46638cc6550aab3c0491f2943462ca82109fa316446724eef9fa2473486891a700823bbc757555780be01748884b7faace2dfa6bdcd7b2aad56f61628b88ab771cbc9ac53178e624c5c9be55b9897a4bb2ab4cdd905823532aaec17f131134ee1618d3a97d30b0c0924af595ea2fa2aa0d5411bcd555eab49556aa8312a45c4550789462bf257ac2c515e937269ce85cf26b135662e7864496ff2dfc25484911b912d2e38985b92a0e55720e7c1cf1ab20b145a54f799ef255045bd84a5174d56de3988322ab6b165c97e55b385820b145a142a78cf60a9aad8c7310c8556be0f781629aaf355c15f8ba4ab5b49c496655ab81fe04729b0c72f26c138360898e0c9a53079469455a9858a0b0448355a783ee5696399854f259e4dcaad1c15920e956862d68e98ab3f4d949bd54cfa4aa533aa65d255028e4cd4a7794caab3b0cc419783a0ab370cc4197839c9af755a40f781e916092fc66bd82fd06022fc26bdcd7b05f630eaa69c6c502fe534aaccc6c30302143c27054d3a9a61baa5f4cbe9057e2c226acc1cf1ab134d65af82bf1a6935fe6bf82fd06022fd26bfcc4105f635faacbcbaf057e357aacac59f287545ae2dc916aa3c3145c2a651df950a2b7259cc1d103b202bc92f489b9672477c44d83eb07ce4782ac9c063043d1bd629086f4950b2a1454382ff159156463099464a4b349649e6558f82f20bca993d3270b1554b6a968d9a950b0bf41808a84ab1b12e40b8558b83de0794543558986120bd2ac3c11d051d55be0fb854ea693220c37247198e361c64ab79349044d506625e9418aa87042c2204c438582310a555caaf0ade0b0455552f58e1e1c4c1848ac784da550c1794ac1a5ea157253ec275051d29ae53e8a6b058a0b0c5604a7d95b629f415f8ac6ab0b2afc1808a82ab072bc41808b24ab03071c2ad557f9902184c647554189525502a68c01b29a1557e7f7955f230d55f61bf8ea695eb2be41608af4967b2d4c1608b3caaf70c241368e4aaaf302a4ab24d6797fe359c17f8dae97df0bf45f75577820204725f6c2fd17d955d61ee908aaae719641404d5d80be)) (q (ReplayFast.packedGroup 6 0x34c316872313e60f5c18a833106660cd4761842d2a22212c42388a50f161ef441082ff08d24c1429a8895240127ce4f98a0712ce50d447252238996488c243573183ea4d6ab97c5e52b395cb6198833509721202509c333066a275c9d68a1291df237476588eeae575cac52b872f14b95cae394872b14a95ca60fa9360ae4f48d48f3972587b6486ab91c76b01d54e9e9d3942eae4314842898952914b21144529310ae3f04f4240571d817606bab8dc6892a095c6619883350cf619e44dc8ecb13f55c5e35e84f8ae2b03541ee83e927164bacb154dc989563722b89c331066a5c4609e84bd090115660fc8558ae1f1a2425b9504a8cb0bfca3240ed817603b2b86c9d50d864eb44ff523ba41a11348475195a47611348534fc1a32a0e347e0570b866a127c25384a5091a248452b96ed14795c260fc855aab035604a1357078d6e4d3ab82c38723a95c0e62b939727c15c0613696a8aa271b0c7618721108a544a092c4a902495bfe309935aadfb0c045e64ce999d22f32aacc5211839450e35a873689df1c742779142876b10441da439186720e422fac5f50bee1c72a04c6210c3e162a6bed409166d30fe272852c97e7556461f8bf3060235f261fc2fb187d5bee1ed9180a1eb337459b82bf19ed41be86d90f5089a41bab7cc6570881572e05280a70c0d43fe38987070d750f2606f83c8a1bf572c87f90e10b1a437ab5cd6b920b95bde2508d94adeb07e42ae56f38a520a3a21cc04b06850506198836b0282120c21c858aade34334146906e9c0f0b44703823887930f24212527ba9b649ec3e156ef87f2528ab76c13d0d1212fc241536781aa124c9b3942d2c495bae0f585030a9951660968cd09c3f07d4a2c44178cf21274097862b01aa105c70f846ca8571a54a15564989ca198a746ce8d2915531e0af8e36a95f0174a63515980be0cb439d8739086a520a8a6c5c1255a089a859c3e9216644fa8a5c60109d60f4a8a1d63d088142ce1eb90b326a241ca859c3e307d60f5c859801f005a1ff42b9914308565bb28a1d14322a2111c8a751438912450a8a3c5a30ce142ceb758fb507c60facb2490b322a2450e7da83d70086168c1a494af072642d48a7914503fe538419680f500be4cfc3ca80b50e7142ce1eb9055228611c485991532dce52ac8a65143a2965b9c8ac50b3a0aa117485996e7228e42da859d14321655926b7583e307d6111c8a791532dce45228a1d6492285451e8a39649ac92520a1adc35b0f395bae7da83d707c60fac2c085750ffa0d2400e96eb088e5bb68a991491d56453ab75c3e307ae52bc85a914922a253841e883930f2a10448a2873b1f1152be8aa94af22a15ba632b96e789ca1102b72c4c702e5460e0fc9182abef1a2c9c842a98cf21264afb4249825a092415456e38c5a411498256e185f64df2b6fc2bf2ba106be0bf82ff035d5b762b985810ce122064409660adb7168cb6cc37b06914d5e2009356adaf02440d383e101855a8eb51948ca7771fbc411862b01aa4eec06a87ef0fda1dac44580e92c564f9e05886090819003e00796368a87150c9f34f118e463c42b6ac5750c455b4e6a08baaac3f1ca43f587ed1132222cb0f86aaada30c4c0968788ad9f074417956cd8a96116c418885893131c9c0c0850f13115b2e06a946aa87f0bec9be817f287d5436368950cab231c8cac856c98ae215f433856c78d161aea2a7c4ad0a9d5b1631693598e5e4d64b1256c389ce10ea4f7c9f313de00dab60d2ad099d5afe2b782c5165d5af6216944ca80b07bca024e139c2646fab27c0f92c9d382e07c8e0b2c9d5aee2c8820e90eb1f3443a56b9a3d20fa491b56b78bf20f4ab5ac5db0bc2162ab59c70d05e558562049615081d5ac61f490f2ad5f123c2548b9c9bc35abc6f0849117195abe24784a917095ab62c285790c455aae2bd85730bcd5aa634582b8ad4f130c0b956a5838a1fbc43596a51a8a4dec30a56a58e4e1c8416456a38f561e549a956a1808606840614ee98b2a3ba49a95239866e228a850d0a1214a47dc2269238a1434284229844723e1207e319881eacc317bc30d527d8406023c39c4201840249f2a08d41110e14bf62d094a29e5b0fdcb3045618b2e0e2c97e421d9e5a15842af821d046d3cb61088f2d0f2a15943d58236a7bb1644a7093dd1e693cb67968210a59f589496795b6ad3f141c450569d80fa058ab4dc0d327dd5a66344847ead2f211c41d5695851a05c2b49c289255906462d185570aaa071c39a94ad03215a4632b930e832313d43818554831b06440c6568fad0a1b9aa10d4210dd159de2d18668969359dc16282c1169159deb3b8b6aad1b0e4cb3e5671ace2109ab45c2c111195a1e0c993ad087e5a1ab44c1932d0f1b5c179568591625a0e3f88320a07f1a2425d903e9f033e0435256818af21624334567f85fe358aa0dc52128361bd2b3ec5a3069159ee2d192830042162ab3cc59b0bcd59de1618d3caceb0ccc2d1928306920084b3a56298e0e1c14b14418d831a00da38ac1d103b21c5427c461d85861872a90d5e90d125482b3ac3bd0b1559ce21084230e2659c60ec8486a82f1084211870f282d4eb60c993acacdf1b3c369858aacdb014c941566b804200cc08e553f803a54fab34c5b50d1a162ab33c47109ca3aac2c0843a800714f429c8002accb1cd42aa480d808e) (q (ReplayFast.packedGroup 6 0x2352517c62b0c6625da2c3d2931e6915de2c385770cd128a67ed8fe706fe3ffa512c9bb00fa23724b0c311062a258250cc7291e7127fe0fa92d293f7399475e49bf861226b6136828e931314ec29c8a3a92fb034c4b9495785fe4cda48dc331066a26fc7658a2891df0cc419a88ee8a5f061497c430d8c660c321cdd34910b1048e244891b09120e6c29789fb135a262452d972114aa24240918723038e25f4a138a46824712241cd852f13f626b44c4890912a64a3401a8023066a5c844ff872312ae048c4be8a47284e0744b4a9201088a470a4bec98909120e6c29789fb135a25f44a9928d06620cd4216951108c248324fdc52f073612248978989145e4a324c4c48b2519255e1cd832f066a4274843844723d9247631595d48a5f14bc4a685830afe15dc2c3891d073600d41978023066a0474089909d210e110c841439ba2e22904245839b14320e6c8b88a410912255cb978a2e92af45c42458a408eff1ccc3938a5a87371dfc1eb89fb07351dfe3bf9171146629023bfd17114820e6c05884fb131228944ab8527149a11a4531818103d23b0c180877e931345c42478a40924f0c044c4491b86620cd424081c92a0a1c14197855d073a249c244908f2e36246c4894a4188d229041cd80b10062008c522894d01960c04293898914751f1e32787c6948312249108a412e5e5c2c5084a33abe614ba517c48f14ad2866b858a1492fb0c544b949038e6219121cdc9030736122419783312e160e7450a49098c5a25ca1cdc48b0735240e244959b073614bc246848f2be62862297c52f09221234489452f891e4814244972e87371224946971b0736240c4ab439b86621224a82871306660cd424081d90852074438684f912120c4c33a908f2e3613ec51989270a5e0e6cb958a2f14ae29345318a5d12fa14dc361886b10be5baa517c1e506620ccc2148313095e291c5178a5514b614e40c0862b0d863ddc06e8972923728542578a1887370cbc19883331242246c48981eb0736102c2e28609124618ac794492789125c6c49384ad0962295a493c489211e5c6c49084ab124d4a3624485870aee160c2bf92bb123a12a4253928ca5774aec51e84892b36284425295f314814aee24484a1093e4a36520972f142148862508a3ca40b12444935201865e0cc419a919f08be46628eed4c92c0d474e05d8708a2e345c4244971b06620cd42409505211e249c0e487050946157452b5171894228cc244908f09522482481c489211e12a44814a33891254143828331066a4b8c24049cf8c5a28ca484c48906620cd4847971b1d96242425489ce93b7276c9d68a3aa22707a40c081aca1cf1b0c39386e8a1b702442f88238a11f0cc419a971ea0a350f475f41d783ae1c72821c68b056d1f16149964f0f8a1e8c49e47c781f20b4413587c72611406607a92a09e7b14ec29c84369c1f0c4c18782c69a4707fc0228091257533a60ff85950bda53da507c291044d21ce3ac929510e5282eb7e8ce8932348844c891dd07c6410a503c5870aee19c2501c7252a6127fe180846893f700c401180ca93230f6c4c849f7807e1654707499187d241424b3c32f0662558cacd83311322259c1488fef21da48142cb804104221e5493695b500be24f44598469142e25a4398862d112618bc3df83e90ed63b524f5c26d056e0ad438696ce92cf3fbcacd8991137627ac4b389f3ab6a43b24b3c3310452444c2e2804112ce4b041068469142e25a40f9879d0e6218b432287531122020c3f882bf2b6d27ae015857f13ab089c1154991865e26448b88469065e436c1978fd90662474cacd803f041a1e743a9860d1c6e421415f82c5137628649ee868b23ea08a414582b69323566c4c849ad8e6a26b24bec62d12f926e679e808292cf0cbc19990db21ce0f741ed928d203124f62d8959288d311a4507491181a623960fa80e888d311a449e47db83ea50cc2a6446988d2079c472446993aa11a45058721211e27cc6918967062a5c644f58a0313ee21b43ed8ebf04be21dc0bf8a0706660cd43c4920113f604bc09a891113724e944ff852709e21c349d053a592ce0c542348a0b2e321c8484789f31a4627ac50189f710ee27540bf8a070f124e9490082cf0a1e55129d2c9eb140648044fd89d505fe11a450589f30e8e27fc999c50f2a2527de29c853d13fe1d1c4fb49d593d6280c99981e5122227544fd813d2e5927562348a0b0e42348c4b383152e320cd419989d5275a54444ff5333a11e0cd419989d5275a27fc0c0846914161c84b8c8967062a348c29c887713d6280c5038789240254444fd5201824e0cc419a8ecb2e5a26e40968910a11f0ccc19a86c52e1927ae691846914161c84b8c8967062a0ccc19a853703d6146c4f5854b10ae217c435946f2e19348e4b3833106661894319842113ed27ae24f8495095e27ac4fd97131221281e4b380d311c911a62348a030a3607ac1998335140e4eb44ea82ff0d8a348c4fd848b2749348e19a8333275a27540bf86892dda541448884bb02264ccc4f54a0788d2280c28d81eb006a0cbc0118331066a27fc29688a513f63b2c34496ed13725414488811d025a122425d8113211e421c4f583810a91229628d81eb0e4a122c7618d230a9511a64f98a072e1e27ec45289ff08d22392452c7350a4e5602234c50f0d86060429c81e712ce) (ReplayFast.packedGroup 6 0x85c33984291c6645d49ee91688ce711a406c85830046244c4b488e703de18b4a1b8892886b10d423445c983de1df448f45838b92160c47d807d0afd17262348f290aee248c262843514a9160e50b812312ce15dc2608a550046048c2348f330a2629822bfc0231f7910d601181232b5910a6011833107020e348be433b851219c2199c023065e0cc419a917b22de0e047df40238aee1a64091832f0662008c19d846912ce15fc262842914aa25dc47d945110ba49943f980790666272cafb82291c660cf41064333885211a409189670aee15fc2628a5503ee0cd4b768a3f066610d437f88fb28a2216c41e95a51476292c9d68bf2886b048c4b385770afe13142148a5508d223eca28885725e2216c41e897701a61ccc0fb83352dda28fc29d830f0666224c10b95f7139604d43418a3b0e92219c52581792e2d10a623481230e6217240fb939d10ba222c21489cf086a1912214c5c9024611a40fb939d10ba222c93295a505f21cc42bf85770b060cc419984350c8a1904312862d1466182421480cd01d202c43ab895d0d164d04128867305d22b1c4ad475788d217240fb8123273a21744458731086a1914519926506620ccc3128429019a03a42bb83350afe5bb4316896d10ae569429b830f026a1d240cd892a886b3ce419d85cd0b8a008c2bb8699065e0cc49288e33052210d22e4c7570246259c2bb857f098a242419a96ed147a11a4398897311ee517c44488850b9220f49788a471126085cafb89c70eff1a0c51d475786760cbc19885c51c75172644887f10246259c2bb857f098a29542348333066a4eb44f096e112a515fe2bf85c50046241449184690246259c19d8577065e0cc446796310d6e3c822bfd5ff067510d6107833d80ea0b2a19dc02301b2244c23485771e52131450a812311ce07d4ad28a1f060224fa011c02301b30cc419785770bca0e7a018c62d129100ae06a8f148047008c198833512c200ac765803101b2275c473896914220cec0f680d30a7604bc3a4876301d5036609189670aee1adcaff407b8fe64e5c44940758faa1e5a018c03111aa01f44b4403181b200ac19e807d0062008c2c1824111f618b414888ef1182238403a807b02ba0c941978331066a15fc11782291c6611a4398820d0f2a1ce43ab86452b620e1c1c685c91d2e10d48e8475791221fc49bd82fd11fd15fe114832f0662449c7d7433d81b2085c0a8815d06620cd40158ecb004625844eb88e7142214ec50b80d30c5a09743df81c5067705fc49f40d98aee048c4b386b7045500ae234802312c20afc4da8a2511ba257450187f303de15dc091876324ca2174a2889c72e1e270c29d812f0e9205fc49b402388d20afc48d802311ba257401589c70e66036451289bb263a499c3f940d9866a0ccc9d689c5059e15dc09185e51d4a13f442d8857107a4bc4422959d0976270c097842d08da11ac37c86ff09ba224c12d893d0f4a49ac984402b8aee048c06c8469057e008c2bb970f13861d5c19a8333275a2714015857f044e0cbc19889bb085a3eb47f18fd700c616c419e833b1c223ea23abc5770246289406cc4c112cd008e06c88d901b215dc19983312e02076401192f5085223b201ac6132c05008e06c85770d165c04234891b0efe0cc419a8ecb0de6234c093833506664eb44c481ef061e008c0c08757107a00d40918a45143e10b41aa846a806b07bc093896a804700d40a58023023a0b3c19889db1426044c1aa908c8eff15dcb808127061e0b3c47b88f311a50366499833506664eb41988ecb131215dc48d846903de0b3c5039701024e03644ed8a4512d6253206cc57704da410c10b9701024e07bc187833506664eb409180d90efe2314a27885725e24c0c4b89531125523162bb9701024e0cd419993ad06623b2c4c48a4714b625ac4a940d98aee1a2c19a8333275a0cc406c8971085a1bcc4b4807d06aa3f8a379c7350982540206cc5770d1609b482182172e020744093833506664eb41988ecb131207bc18782cf02460c94197863326061eec3df92f10f7a1de441e81c50fce2214379960705f22b1c17786bd0e0219f44b389bf0982043435b816300fa01dc1238a13143e231450b90df030a061cb15860b085a0362379c1230de61c9c236842d14a1252610b825c9267246c234894912b6266419883351d9626740978333275a26242bb8a2b03b23f6c10b833506664eb44d281ef061e26a43df81c5030224ca4d4c25d0c5a26a2515c3330662108a4a4c57706620cccb8081d91fce15dcb808127066a0ccc9d683311d9626240f78a2b146e25244b5c30f0302311248dc46903de0afc501891b019a0cc419980d301aa256c7f3896a923723fc50180cd06620ccc46a88d911f628cc48d8fe7a5ea10a248dc7270aee06f419a8333275a03744cc8a2b12365c0413681d12086085c283842d25f2212c42787bd0fe20964190822d05f20bba501c95d01a62372479c12311fe280c4794fdb8d160aea2a5c7250a953dde41887b8937301044dc48f386660cd447993ad11c1276e199833513b53ce62e2822a8d831b0435f88649e53048c4b34a63885a28be23681bb25f11a9e33d82c10d4d273e51789cf12d5297651d96972d3d295e27881c7149b1c0c2ad430d8a7a0c3239ec73d0105187639485cf0c3929060f795b6947710b4a074a338c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x125433c92a31c3d15e65188a5f12aa1bc4319853d134e15e4524833313c61b140bf8a0511f225540f386f10c6614f40da82f9062a082c103872711621fbc3f38e4510ce049c33a8933057a27222bcc8f912aa079c37880d3036a0be418a85790b0a06043618a050e4e22c44b587e7024e219c33a8933133a27224d8c92f136206d417c830b13160ccc3938ebd13421fa4361850f274528562cd86708bbf34042458d0480d701ac72a45d98bbe17642c54a1381764b7a508c1930dae0c24a8c4a0783261b5ca2b843f05e5280e8b291610892456a4fdc0e1006d27860fa92dc93b70134729832693af01bc01b481f988e33ac6778cd1103e33c24e7c48b2b4d273607580e900be00ec0488083293a030a402c5172dfd175e0f6807d266235622eac8051279157e2eb855f0ba9272e01e8e7e938f16e4b094023804650224e2c0232d69270e011967a9377008cb3749b5804659a20c6c02303191a1601186849353008caa149a580462ce24cec023299d266e01194ca9333008c72849898046542a453c023114d261e0118e5c930b008ca25498180464b1a4bec02324c125de011925e92eb008c9314037804600da2c5c0230b1525ce0fc960e92e3173ca30463f8b9e18fc37f86a291ff082c10388ff136d25be10582072659075e0ea81d692db13341d14549894615224b4c72327ed259e0f9832291831c9c46046ef86021bba481c62d1205153e0f8854e801f026c007496380da4532154c729055120361ee880c92c307dc96742798b1209e24afc28d023d2576399956e92b7197cb6149538986460a4a6c5911dbd252e0518f2c929312dca90493f87ea4bf21e4c635079124de17f94d28a9307942a449218a1e538a37ac1e50de909e634782788e3316ec38c4913858a12bcad649098c5a0c92373d5a90dce273247fd32d121923de9b992f304b91d2e4e9817f12751bb631695d485c324ec28d8a00836b0b840da898a853f1af436186c52a7506d637681b505c21bc4105820704121c9c49088d71336269c0f996070a7618b43f787e725e20a7c0bc891305de0adc47b8986853f1bc446b80d3062a082c103829f11fe0712376c2e1136106d617089b104160b84103942b0dda24243a581b50e4e248419087e712274bc4105820902f20bbc378831511ae26144d38987260a18b436282d910ce224c14d91389213082c10389b112423b647598eed052626123a5c2e113621bb4105820728560b84490874b03d23af43f787e725e20a7e37883150416235c4c289a701a618b40e2825d053e0a6489c474b85c224ba376c98b05c31bc418a820b00660824010828f05c21bb450688e3140a274c069862d0e460ccc17882ef121227f4a3986bd02f226dc49d8539066250944fc811d2dda5a02376c6f10dda24dc31687310416082475882ef02f20bc435e828f066651cc48486f1062a00cc010811d2d02244cb76874b127e07a418088fd1486034ca12493f8de20c54468894b01a607cca12493792aa0c0452f49338fce4bc43f7831501a607cc449892b854a07123a5c53b0a7228e2376c2e104160a3c08686ed14be23f44f289590e62581c19987ef149e1e1428491128ddb22c43f787e90f0a220c495852104121bb43a581b0925724e44aa83332886253a458c7272c0e3af446846e7857e0b0449242e184160a3c08686f104120b845068a5f11fa18b439881f30dce581c3f7878512b205fc0d480b104a21824aea46e7859e3ac2170c2cf1d620b8450287230d8a082c147810d12760cc40bf94de85c3082c147810d0e4e0bf449582e111621fc4b0388d085c3082c147810d12560bf439386c504121b9c304825101621bc417e87271de62342118c2df04620b82495c2fd0e4e1b1410481e91d7a05fc3f787e90f0a220c0d4874b0dcd24a601f8e7a9247182c3c9491392262742490c301125d247610582072085246e3278ead1c8d244e4db830112692426105820704120bc4177870d2761241630482508e9718240588250846308c43a548ff824e0ad247dc13d2c8923de33a946e91e7222c103862b11df3ce432248ed85b60a7c150925c91cf12849e948e18cea0af246ec0d526e903660f9873101b1236639881f3133e3af246ac1f32b6d233e467894712b224ec30988d383e62472467c0bb03ce233c31580d52d963c4450648cf946a344c4fa48c58e625572460c2fd2c0d1f563418a5c8de3258c4c086f1060224a2378c9291302258c3ea896f0de21bba3eac96312ea2604398833312be1b1429089fa8de322c43f88ebc8ddf143c873433383260cca376c6ef0de21bb23bec355103620e420c86ff1e99099e10f856704cd1d5e23893888dd71ac435a871c8ce7028c95b457f8e4e399418e4577aac615fc2bb837d1fc105be95b816e8b07090c17b42018b6208022bfcfd50aef0e141c591ce88d314246fe443585fe33ea214d0352376068c83d433583d607a40f38ad68667082c10486d705ed0cc60f481e711c50cbe28d86ea864b1cc4a49412382463f0c1c391a482470e041bf8fce81b3267cadb40238b0611a4398843501b2008c2bb8325065e0cc419a8123121228544b988f7287225f40f995b726ea1fbc3f387ed00f201f43b592f11116248407488930c8a5bb4199808f21a628f42188e7a8247048c4b38577098a15fc35b80230aee1a6419783310456) (ReplayFast.packedGroup 6 0x1e143f281c5035e255c9c392f901e202cc05b8261102a1f343cf8019041a0184099964f21550986a6d8f3124b108be36287230de218b418a87bf0fbe21ac4498ebf0cea0a84a9c40338e461bc431681b5000200a401582f90e8e0cc401987bf0fbe1fbc982889326f60a7c5004033800200a43a3885f006628041709354806700a439181b500021d1c17c833126f61fb444586f10c5a081c477402b87ae1bc420881b505f2269c4c581f326f61fbc3f387e525e24c140da830b125e0b3c1998895270e2682014c6f101a606d417c820b006600a40178207004213844ca88c714460c243168723128627bc4ec81e726fa1b140bf943f045e1fbc3f387f10ed64bc43ec88931d7e00ac29d8ea314421fcc494942b04c226f2015c6c50de20c54105820728de071426b802a89c313840da82f90de2255450280bb0e4e3bca270c6f10c5a06d417c94350c26583449d429f8a6e1bc40698315036a0c2449d829f13a61d2c2c28ebf11da26da26cc3771c75135e495887688c71c8c309947088c31cc40da82f90de202ec77943ad8eb2523a1d5c6c30a1e15fa1d4c0b11de50cc60fa81e712a10a9639786448547034c4f042318e6a109421081cb0aba130425b837680c7079c291971c805719d4a9989bc800306d417c86f1062a15e431682a30a6e1cbc031833101a607d401580012c1a51ac9de95a726e623dc1f587ef0fce1fb43b592f111161fcc9828903007601742f7858d0b5a0e3c30d887910fe21ec3d5926d0ea61d7c39f948b1e76020ca4785d302fe23b4124402b83ea034c39785370c5a209440d87c10eda215c442930504ba03ac07496250a9a51c4322805d00760fac2f7858d071e186c43c887f0f5649b43a9875f29163cec041948f02fe5b42000c57900c60cc44fa82a303ea1bc439785370c5a4dbc29a8501075200049ad936109ae13642d740018de217541d583ad0656034c0fe800126aa2784384835910ae00ec02f858d0b56211430d92b310f21b1c0c1915909c1000637885d503ea140c26b84d90002315c231926510ba4e72000c32b03ea1bc4069872f0a6e18b40da82f9062a0004b62939d0056163442b803b00be4bc43ec88671d1a08c412e400186a61cbc29b86f10c5a0c541058207091200043229299111e221433a84611c8a4bc409382a504b900062c685ab07064a2c43c887f10f61cec3af873f291e174c000849506c117561d681f501a61cbc31693052e061efc978885f0ed622142a696eb01d651c4322803b0b1a3a522d7c48906a61bc431683150416081c317864327da223c33a84611c8a049c152c2a5057a12144e0446383ea1bc4069872f0a6e18b418a8c5727de1d8c9f9846325e2219c12e82a50ba91406198857900c627d49b782a30de21cbc31685af0f7e223c98294710c8a163428083df07c61c2233fc51923a516be37889f503ea034c3b580e901d61cbc42f854d2c4a4dbc29a809107c20e1424580d30c5a16bc44292f1260a0974a5d9289258916be31694710c8a592c94494828a0352ec94a927e80c70a8c0da82f900c6238c24bc5132779018e15185790b5e07d439786f100c64f54069862d0c86223c3b580eb007622149788823036a0be47829361100a125c4fa406393ea1bc406980630a362784316942f10ae4bc412e805d0fb207d4397885f0c1e14dc0da82f9062a39ac194829f10d625ac0bf823080c71bc431681f5100a034c39789f50d364dfc37880d30c5a07d4402869b0f7e0974982860b0c1e1cbc29b8063104a1db407580e900ba230c3ee40638de2034c31681f5100a1a6c3df825d260a182c307872f0a6e0c540fe936f0a6a0cac04c80630f920e1c3ee8c570e121d8c28086db10ce1e3c33f867d0ba91f2637887bf260a4dbc04c832b0a6a034c316825d0b5a182c30781f5100a1cbc29b831503fa00ac4f083830a021b6ca5d878f10d6203c33b87c88fbb1f7c0da82f90de20c540fe803b1d1a523c362875910d6060c118469b8c1607d442f876b1046514c07580e900764dbc048929e8b5f1bc42bc862d054607d440280d30e5e14dc0da82f9062a4f3cb06946b277a569c9b988f70c1e1b6c3f787e70fda219c3b592f1111616bc3f99305120600ec1c7808f0d364efa151c6f10af218b40da82f9062a07f4151833101a6233c51688c91402296429e87312c1a51ac0f996072c0a184c30587ef0fce1dac41192f10fe64dbc29a930504ba273401d805d012226ac06187dd0389233e378833101a615e4151862d036a0be418a89471276233c29e87312c1a51ac0f996072c0a250c3f787e70ed6208c97887f326de14d4982825d2776273401d89ab0a4e3a340e28189129d1f760c1875886632344151c6f10af218b449982a311d6237c47e872302fe1bc406e853d036a0be410582070662238c19087ef0fce3914978946f024e097433a82a5057a236a151c579126627244e98a0d13ea1d2c29e87230d8a079c37880d30c5a0c544fc88f311fe1f743c6870105463afa4fcc53d0de2034c18a89f9136e04b4479878c93f314f437880d3062a082c103942b13f223cc097878c939306d42bc82f90de218b41038f39262d26ae096812f0ba924ce49981b492d706d44e98933861226c224bd3e513564f8498183852976205440787550ffe38dc24b92c48b0b1bc418a820b040e50ac48e89f91412)) (q (ReplayFast.packedGroup 6 0x35ca6a9c5131b3535460f88b649a5b14446964d4597a233ac1808d089a833fe48f9838d247d34fe5f283011a6d34b6289851518450e6e392839b0a9934767f891e7071a48ca680cff102ae425a2a1c5430e3933a685a90eb21ca42bc3e390c8815702ac1e74cdf83d20c8a634c873269d315e9789302988b3e8cada8fc2987f46fc81a83e9233930e6396831c9837046c08c803697db3f1c8dc838523512d3614495eb2d512d1e97d82108b7f026c2df4b39918601aa591c32b19d127961c38fa68e230dac1b689e4831b063427941d583aa1c4257bc1d1015e25f2175c2eb020e0a12530c74b0239297e13693a094bb21cc33448b1916258fc2c54a5babca462252cc4fd186d29562b8857d0cd1294e994964e94a301bc0c64a4f80be0174882420186520802525cdbb1b82301c28d8dbb277a3602524c261161523d69ef88f52b662d9247ac8f51dc128864f782b8940b28845024a4780a658420a0cea902823b02522c6d50da2176217bc2f70da2288a521c2c118b928fe36886d5138928f69188ff5071647aa51dc38b22d928e6386860713dd28de36b8ffa946b1a1c11347af90e61eba43dc87b20a928ce1df842480d701ac1bb4a318cf65a2a21dd39f087528b62c892a085cb1c3417282b894573ff48fb838d2481289e2fb86d10b15150e2a186910b1528964e68db4938f34fc4e38dac94471b542c54a2199be3e0c0ad8f8c943f42a4845838d1f3d285e0829054940b337c7c348f591ea2812506d57521252826803900f07b64022502c2c31a7128062a981fa93fb14cc61f840a93f331042898c3893eb3ef48c5838722f127be349868f0b1527964dd818d09ed278e33d8b468c03180438e49dfa696153a395c7290e56374a4e3c2c316d927064e3815f138127767dc915b0716458a4eccc69057e2c8a062d319018a3f7c1bf8fe893a73f1c4e991bc936305a40b581e08247048c4d8919893a70e1c8d449d1aba640c24e4c9c9232527366a282c316e527260af81572149271e7c9815b1f9527060ab907c937b3ee4ad19162936f09cc01b49b1a3620e347e247f78b561fda13dc27b0b151fde2c787f6935703fc01b49a78b46521a4d0ca6902262a0a09fd4dd04fe04fc2da49958c564c5a4c5cac315c60b04568496b858215ba373c6e71412243416189b692b308f43034955937613c24a7d4c10419251e6a08b4d2da5250e6ce82bf1aa516d67ed82bb0b6a179a388c71109ed24ee6c482c11a9512064ba8480927317b477441b38bda06ca171c2e305ce09421eac60107a924d69129151226646e43e392189267447488386e3223524be8c4915f0dc64632495d0f321de1b8c8644929937613da176c2ed0481246e87781a3202d063e0c788ff831600da47ecfcb070246b247cc5992ddd23d615f82c51aa123ce8b6815b210123c6af18f7e91df072c69648eb863204ec0f048e9898a460a471d4790cc5238629086f091bf07e409e958c91b7017c1c38157007a020a090c02d0241235e2f293ea91a302a40f048cf850e047a464c68909761aea463d5fb0cd1135e2ca820e80d7135c03548c389ae271a375c4d70dd517d626b85f489df135c27748b189ae58ea141c4d7050521fe26b954a90f7135cb1e487389ae58da3efc4d722551f7626b96408f93135c744465d89ae1972082c4d702091e8626b93e28b7f135c2df476d89ae4a723a5c4d70f411c7626b871c83c3135c0f046f18e421ba227fc17f0d8a508205fc4d700d60dd2002c013000a02fa15ec4ff05791b369a980452911135e26b8f411ecd1b1e3cb873f1d4d1a6e327826a8c6712842478d1c8be300fc74c45d59b8a16be24584a316ed161e2ee858a86ab33c41aa8cee8b0b0fa4ada4583807e3c1a2bcc7ab291515061618e368a7f16dc1bc45038b060c2a280c2d11235117e22f92c489c35974403429f853e305226bc53f0a8211a4a7f84fd0a0e30ea230c05b0e790cce0248e98866318cc47b432fad7e33b2170c2bd1bc6141c6f442bd8a2a13f460d42a18c6e18d40fe429f97da2fda130d44715ee0bf457c422f8d06503a0fec6670cca162a019c5f110e65b5a015c587290500661428281051251e2000c019000223f2014c79521a1000600c8001036a26c41848a0d13ca256452f817f03e61bc406981b505f20c5410582070c5a1cc49be84610fde1f9c51392f10fb2224c9828029149e14e496586cd038a23b4433812711c22742014c7310de218b40da82f907761d1c52c8ec51de6583427d93e6803306d417c801911ae23e439188e30612234445888df0fd21b14441802b0c2623a498880010a36143c01488f480571b1400081b505f20cbca3288f50a46143c47480298e8e23c200cc029000206d417c802b06120064502895513c607cc39383210d8a1fa4441803314921d1c529851b0dd100ce39383210fd2220c362850f0dd100660da8001005200ac18483d708220be437880191272274c9be93cf0fde1f9c4ef87e525e21d1c98289dd112a4e1a00cc7230de218b40da8001005200ac18483d701a6104417c83150416081c3628033003207cc9bd87ef0fce1fc4978889303fa253c29c8189038a219c26b81270cea0af449a41fd8a4207cc0da82f926f61fa40d7c88302671b1498840198e461bc406981b505f20c5410581fd040e230c49d874b13fa079c29c850f045e) (q (ReplayFast.packedGroup 6 0x30327bfc5511efd3e46020804b1f2148469c492a529ad0af615e92989e6748448d14d9daac236741c4838f1fa936768f4838b1fe51266258849916010a7e14f8d9d1e660b3c17f829ea5bb362c6ed830118212f368de8fc721924f748d44435941610d45e652d3881206d413a94791c960ef4b0a52cf8c5a21aa4fdc41b073d18e631c871c81bf037c4fd4ce980ca109a3e3cce92b6a1f1c8ce4fad8812156c0e68fad1f5d1f1eada87c6a59719ec7b54b33891a129c59952c7a4c6120a090c01d024118e62df8638a58b0bf42bf52bb96e22ebc1808b08a57309842548d7ea51b4a3486452b38e5218ba8e4cfcd23460e348e44c378a3a147c2828c369b3b36746c752a3a19e56d48d1529f827a120c2a1c7050a854a6ea3c866325354a7694e85150a262f8294ecbdb0a4234aa94dc2f105de197c9af529985c2141428f8c329aa714446a9529397e251e42348c3b9876141c61945438e1a1c4c2a1528dab6a4672945c3152d354a2694d893c8f8f44a489f91db0f8e478a93fc0132d41498e38687130e2e150a471c8e3294949861eb96b70a5638ca525d00f1495497e1368a5f0e1a0bc276fc6d51dbd496668295a719d549464dd84f8927724ec6ea523f97ca0b0460950d386024cf26f4cd2d2ab237a26ddcdbb22c9275e2b78cf50582336a3d0c7a113ae434a910d4a50dae198a90dc1f90f5148366a38d81058236fa037c97700dd48164f7939091a3017cab840a5814a2342669c56f19a60b0467550d38f42434a900c6192572135a8f9d07b233a11348db428381fe0a0a8f6c689265d06561618d3280d70ddc03580250329087604c821c89df415c226900a88e711cc27751dd80fa07d4969854ea3a7363c5c082bf1a9d36be393968e9a97352c6d746d985d21b628e8d19d23660f6c8df51b199d655542b751adab0a2aba528c1d103a629425f1cae3058a29c257acaf517c62be41618c0295ef076457b4de79b2a56f46f3519f8a66228a8cdd16d22fb56d485f50c1a2e656d4860517baa82128c2508b8c936f576c4db82f0a2e321fc065516f871646728acc25f2a1d3fee11e95889b77456c1f2916693af08f42c548fd91fa46824d2c2431b7518ce319856e815f02bc4d289d69cab39548b64a49a2b656d485c474b81c61d2a130c26114922dcc17d8b609aff35fc7fd514d9f7a44e60ac907880eb0b3403a8210a26b16ac2f846d98c061b6223ec47d142d0aee92582ba9acf4e244f54647827a150c32387132d22359a895c5151d89449e146866ca20b168ca5642098412422c0fe907ea1f307340ed8174a1d31c743e48638a1ab1a2c56345bda18656d48ba42bba66a0dc472f85bd0575434e9eb858aa15759b4205509d8906346a849c01b2cbd423e4f782b6a11717fc301876ca10f014cb0c5083ac564bac29a507f8d6621cc50a507d8c5a4d8282ac10705e9296e52d916ca037229c2104a5988d2144c52c4ffb9ff635ac17f8db4a02b024489844eb970602ec57f43d5881e102c27583d4a01f37046c08301180d35e66bc8d9b05f6308a461c8c306ed402651b82432d110b8e17181949ba351b468444fd89fa144c6e84fe9a1d611348354fa38896467a719ce331fd23e8a7f3c5511fce14c2803d1e72b6a43ba6d1cda3091e12445b84da39b4612a45b44fffa44e44d490d87c722a53ff66768bd3060234527fdcd7f1805230e3b488c29fd30f9caee43bd86ce0ef42c54dfd937613d251cc7131471040e0818dfc9fcf26ec38e4a0d8e6a5b1a504ca09141a0f8c1f4907e9fc73aac2c096e69f9f18041e94fbfa1ae5ac480b4fb98ce23ebea9188728c0317f4300443d89ca10f27d6c41b10e53ea69fe88ba9f4741041f091da9f3f5b7445d4f93858a15ba458c3190d1617d2323c64711613e3628c8c149f0f1bec9e44f83a376416c0d090969eff452c38e42e785ce385670a82849eef1a2c4c24ecba55a59247654f678a2a144c60a4f4d815a5a24a724f41a9ca102a799c3011ac13cb68f995b521f13ca64f991e49e43229c2134f158cf25442788c5270aa21da42df468f856e1a3c3344f079bde36641808c209e0b307c6f683011b2d3bb62c096d49dc33b8477690dd07c2404a776c3d907ba406a770d01521aa0f9c8744edf84da0bc276cc385298d3b060e592ee824b1c840924e8983de3a2273fc1ef1cfd3ace2ca96608d4f1cb435340198cb200624b8c72912e1266e34a899a84eb1b4413a466180a2466a1fdc3fb0ce50bae33082ea9d6313941f9857307a600b42ba84409d5b000401b45bf842e16fa754c1e723b93a960f2941a9d2b0104a084d23861e4eca195c32b1a450c3618a830c824b0b0c0924249862609222b6c56d22b13a2631696de8307080c0c14e7f891e589a73dc2ff283d261692a8984866716b41994e658a3a30ea72ed2f724613956b7d918c84f7062c13d4e53adee3662728cd2b19ea0c045ed45af893e16ba722cdaf0a3a36524bec2b924aa25f2510ca21040e0ad2719d21b20b60f748f34e1f9bba2e041628d8e9c2333544b58cec96a32d2470049c7858a0b045a841cf839e271a6adcf7708b5352e5d482bf1ab52dee6a58b7b057e362213dc1b504f60bd26fec10703c109d613a82f082e304640b84de384e60bba6e2ccf9036109ee11e827b05e510d621a8ce29b775394a8693209b5b25d42414d9d85f6) (ReplayFast.packedGroup 6 0x1c725a0cd4916ee04d45a0541b8b5a087a9fbc6b705d94f2611f8250a4c34ef467641719a12341c3098cfc826f04dc0b84a31894a28c21b9c1d32af2590a176cf17269d075e2959261114502a605481d70c060bb21b8c37306e2006cb0553458122592a354c5cf0d51461683c916d089a461298cd381041d4b7eb93900699bb0dec66e52d39bba363c1608d4ea5270e64b0d4fa388aa3e8a940c20700da00da910d20b1fea43cc99f9236a3db168cb3642f5836a0bd28c7cd8b2b4e374a3efc21701361ea498f87de890f498c2435027a502409a865cd9d28f615da66ec22b271238ea4b5c96b19b913b627680aaa18f15f42ba85e713a941d69c4822aa0db173cb0f502784ea162a081c1e102060b9a4f1c67913c5406e1e0858a9c8b0d9480d4d539aa6391280ac09d01c53eb670b8af89dbf0bdc1854b45968a2d9a768ced12689003e126800e926f148c49b45bf8b7e089a734d4d7073909ee016827b0481392e222906c8dcb1c843724e03a79233d252cca55295a494247fd4a50446540a2e1c2ef1c9623fa288c5111a56147468745118a22144c68a433daa7e4ada057c53f073900ce39a84c10d75003e12782470c12000400785c30b420cf430f83ff07ea0d1c701899d1c1219a429494ad0ca64c2c14783470002503c2e28395045200cc7609307023202ba019ce6900662962734c47f128e24d432092b91b4622443988e172d0538262f2940e9c07170c19e834707ea187c007824f048e19b42d080010bca1a14129865915ee503a19ec24f0b86091c0078f9f05a6168434c85e504564d443fe83af117605cc00d8227141a3b7c98c833d1c061f1c4de902722ca51145824e03a2c6463c6968bf0867b400c0b9833d0f8e46ec228907a8f8f09842518bf0867b0a44876922f2abe0cf410945c3801e093c12385c31c061f1c2cf866914aa4c2c70490f912e61cdc204839d2b8221ca704c3d706f6382495c928c9c130f5c1bd8f288f8f380c1fc83d70b86167c123837b0a5252b43e34e038b860b4a4e6d0c7088a432a31cc5911cd2174a2e1c5e5001e0e921b3c2290749003e12782470c1200042448e090b3e0d9c1c983990456085c04d800f127e2d4430f8347133a380c2e18529295a19a452a895526163ebc38f8737098612d452c86390067457c81691231f7a461401991808c7329ac4a3862f13b23c4c6428b49139a31b43ea8c5a8b8708ac70182170136000434c84c1098e1ad435881fd0c7208940fd874b051e488417584f30b864bf23a5d53f0e9604725a8c2d311761ad435885f4801f0e64115824f048e085c04d83990b3e19b4b6e8f9f04a624fc35a83470cb2003c7d791ed20ea551a4fcc5090a422d422e1c4290c510d9e0008e0906ce093c12385c3045617142cf848906f614a433482d30ca64c2c1eb82b7200e3eb426189f9251a2fcc542962325253eb61bd919b27ee405494645c38b86000470483670b3e093c123860906f6085c114839f159e14a433482d312c64d3496983d7099a3eb438f900723364fdc94681a71afe2fcc5428261058a18bc5db45c38002382433683678b3e093c2f284bb0d6a0d9c115839f159e4e640ed88b10b8622ec96f8872a8070f5c80343678bca12ec35a86b104560e7c567939906ce0ae445888bb0cb2008a97ed2071fe243bc9ee92329c130004a0185e5097613042cf96ef0a66187c1ff852d25fa3822a08d297051d38262cf85e504a65b24704865924a20744b548acea5fb07f497e93990455500e123859f0a520b4cb7794ad07ae0ffc1bd87c69a7724740fe49439a76250a07ec0fd02390b9e05482e69cff0b1473f51ed81c2500a7fdc73523d930ee36a8ffa9357082c4d548ed862223b209fc659027d05062ba81408f07079c3c149df895a277a52ccfff237518a652c8c3a8c4f189c3148792a81f08aca6b83a293df503c519499d93de267269dc2c51a7527664ec8c8ca81f0da497754098e0e51729fbd0412b6a405a9f3d5b521e141d64f78af6a0ab28cc1bc5015834e2bd27c1c08f2029253e022894e84ff0a0482a827e885310a47c15027a0ea45940d190268193032402a4af795ee0ae29f1c15b02be3e5a9efc1571f8d4f5625e930e927b24f48e7539984524e624cecaf713394f4e07a80f3229d339e68a8ced05fa339a931c70524c54f260fa8aae81db146407645c393de162c45385dd04460d9c2e14a2783ea53b217aca2705e94d169a28226a77f04ec9d9c9ef13394ec605d8bb6a74b29ac05d8af4a74708a499a537f8bba477e111822a959f0e7c548d4d704552a168ef8a85159e0bec548535f975a2c1c1808b6ea6970c04568534983ce02ec8fd53318a6244ba286d52d17f1142e286850b18094cbe1c39206a65310d48dd531987fe14ca97ec3670c6e1082211c425084618dc1bb52fb914e1092701c42108460194aa3450d8a1a148c6d5450b8a162ff2214ce03085137962848de4a5ef3fb4875920327ba48a2019c03b0065120608084808d5b1a2435652ef81be109a6d6d53f2aee36b2519c03701be28ca975d0c9034e405a971c1cb0ab94b7e20d84089c473c747118e2aa533420484c838d1f2d29462938a5109e926d64da942880cf019c0714e03834a069c805406f80de00da6dcc6fb26b527e64fc85150a42380a321c7290c8514162828c070a1236e2282c5050a3e)))) (q (q (ReplayFast.packedGroup 6 0x1c2c0ea81db0e2e3bac1ca83990bca12147ae90f91a3522ee2ca94d88e171c2c0ea81cd0aba0e647754691892237ea318c9e52b163eb21eec3f31469086e2c7940a83ab3bac75081d51cb2086c715431981e6045a10dc21b1ee63c742cb809b009a0754108879d0ea60c647ae86910ac239241ee88f91de90c6678e86b7001e58ccb5585b71c4656d41eb88ba84373c741f485850ac20dec38d8f5c800b026c02e8319052650c410d85650ace18c47748269002600144a7807d262e2cfa10cc65728f9075605881d504311f263e486baa5b311c47374cdf8e62337a92ac38f139510f6238843c815b1394056443d887a00b4b334fe785a202649b94fe3822609827c6d041034246727a9c1e91ea51cce399906b007a3e9a758c62d04b9398e2d583830ba50cee32c833a946b3ac43fe801d003e3f8a053c0a701be0f421efca35243a0f6c8f494b7243a0f7c919416f827a21fc0b74de382ae045a6d6d53f019528d67c6905c8b130c242c441418b02050248ec91d146917fe1968e62836716540d945b38bfe16ca4b7c58f2af91a4602092d88a1325bc9df447d8a124d721b7c1c908f907c628981f085cf1a441b7418b8316378a083c10705cd289e0fb8a2695ef3f9c29948ed85b223b209fc59b027d26de92a8af690f759ac6d6447388e621ea277c3e909dd1e860da87a08b1306d44db41418b12050223ec1d908f94a2694494f2a053064c36b9588a0234044ada9028946b1a2c4cc454b8e6a1aec5068a3483e307c4251854aaa070c4c390867b0e0149a602992688b0f178c2c349e583ca079c0f48a6e850343c44f290e284ef09dc2c582230501375633392828e6700fc0248f968e571cac6ea87331b1918de31b84210b6e54062e0822aa9ff0afc2e454f7a9ee43c42c790d6a9ef16442cb91e89bdb53dc39887271bd953de6cb87231b3553b698990ff0c0d53a6269964a9d2b0e342c78e94a9c71a7cb8a41b387c602449a981b30bda0f8c725850f270549f61c386c69e8b1a840af88b69d2b3d140058e948d970ca493e46c780be00fca12821111664f7436381ed0f2a1ca43659654a9b3057ca1254758d3e47ea043c4b7010d285e7c58a1720b9504e8ff83871fd53e361f1921c8a2f3e342918517181d3e367c68dd68b3316641d785e6a7d7075495b804f22e254fa84ed02d034641e223bc59f00da17041bb847729b2081c35a85f50b1619644b1497592ea121a731c2051cc53bc6914838d1fd9050e0a182b49303535c71d41df8e0a1c34389898083ab077c0ea809b042e08ac87c871b8d6e231a0efc1d523da3c7475083270f3a1fe404d82170e36077ca9f8ef1212608ac1fd92b707ae3ad4711842527d53bc60ea91ed1de23c741278f6307ca3dca778c1d523da3c7475083270f3a1fe404d82171d6a08ac711859b0b6e179c35b8f5d0ac2113c71a41d58136085c38581cd1de252dc2d192450ab60754a3994130456076c38b85e5252642747ae54138136085ca3a822a9de30dec78e8ea12b6a165c04d8ef102963dec7154ef187ae0cf2364d4e90481158e1c785670ac63bc2182c7230e620c12004c0091e75098e3648263282553762538164a9b7088c90254d389a6198a837c58d116d2b06560906ea4c3498468752598bbe4962a48d2b101225242a67c0011351532e28e9590a993003c9c750d9a1b23602a34c731061e0b0433d946911a9531e25a91869af325845454bef97de35e255ec0b115792fbea638bef17f1531e180967ea9874d4c3ca92950bda02441db84d30a5953060898dc48a87150c23f54af859e5392a4ec00d00e24a828b8c16b02d245c2a49c5a31e5552264b19388a8db25340ab946ca90f16dc2fdc59b0bf551b695f8084882f3cd47538f892906105c71b4583ab9a160a96cc38b295d11b642081c525b211b2363c59129c20e1c36354658b220e1ca30c05f284951761c38ea6a8b70fd41a4475d811e49ac3ae887d2916030c17f9660a8a71ec43f1830693031c7437593fd130133566768cd5165d51361bd919aa8970194115544794f22db458f9439174950fe01b822105092d1e2ca8b46a1b32b4c6408d991b2e175c5b2447588ea0782725c04529860852560cac108a6392a560d0d9088e41a2258cac109611a1601986670d094d760c0935ca0db41b446a536b90ba070c9b545d781a618b42eb543d89f65872a1bc68b0de54b8e15d951a896312d41b2962925c6109a0b3c1ed00fa12c439682c502ce4dd2974c0d5117e1df43b1483b810e0724af441bf8cf21b0c216944d107620f44238869037e4be27b0d5d10fde1dac4118f6101d12b061b287070e2612d456040af815e0e921eac3d508164ba438e53dba4aa0adc32c858aa1d3180487453738bde08e2738c0471ce24f6a828d0511d794d96acf89029e03240c9b293729aa335446ca81ef171135460fb8d50805349b40144e499c920f9c7804cd5857e3352a19d1eb23b60f7c8f3542b87ca5c92463c59b118d50a61ed91fea84f51ec83a4105820a5ba2a12c03f28b533a6a6b8ce9044d0dbe1b78484985f126c617450d86260c3c69b450b8a1614320d5c1e7017606aaa10cc0901ba2ee2a0fcafb06022d8a6a4d22b07b6485a605c375096a0de22dcc5b92b812dde6c58c111b9e249c6ed4a17870e412a36ccc131816127457d447588ea285a32ec65d0db2) (ReplayFast.packedGroup 6 0x3a8c14688531e1d04261b1852506c61c442c78f7510a23db42748f3707663d5c72d836307d2164c32b83370a7614dc96c847102120d044ad8f49081620346ef837b0aa2154c59c44e99cb60d8c023837f09d121461d98f5706c6166c2298f5f10871adca56458f87663d5c32b83630b1e3db411986b70e23114c7af458f87663d5c1b184e10a4b11547b244e186c6163c72d84e11e922034275c38d1c5913861fc85f91d5600b4b7443b3889a0d8e72d83b306f63c7c8f685a306c613ac73c8f6d250638b4270801f070e3d7c79b92d91eae112c7b2948507e63b6c7ba44eb9e3e168cb6c83b289c338b41c78f6c86c73c7c2d183b306f6396c27583490e22168c8f683f31cf23d947ba8e2d0a4a14f429d82290bce3aec2d285b700ba3cdc75184e106c5149635b85248e23168ca2d44eb87660dec78f84eb23da39e47ba94850e363d94292c4511ebd13ae76d8e5a8967261c3b643e18a865a647a143b38966396c78f8e7907663d940d184eb2cfa396c7b281a309d614f429c853b07c214946138c25096a0642292ce5b1eca068c29d84b118320fac0078f7487c3068c2d1853d0a7614dc60e8c2912a230ac1f083eb06ca3d247ba8f370bf2498ca0c8b051c5a3a8c9398159100e3d7c3cf839929c23db2275c5a30a7a14e429d853709d60d1c2928c2912a230cc61583bb0e22505a292cf650b465874a56844b1ead13ae29e85390a6e3024607874718190ece1d983d707e63d24b2b88150f3e0ffc29243b38b4639e429e9277076659f400f80211ebe38b40ac84471eae195c1ee8e6f1c8a05cc2758a748a4b458c7ba43b39c5a52acb468ea307663db2259ce5b0a4a3c7c8f68395072638b47b68f5f00763a8c29d853704263bec3ce86a102be210c25948038f3e538475145259e6e14ec78f935107ae4a4c7b694bf1006200442888111e32595c7ba8f490b1a0fcc7b285251e1e0a343368699005638b2949d35107ae0d3c7af8e2d24e6200c400885110223c64b2b8f751e920fcc7b285251e1e0a34949529f88863d5a949c443134e3d5a292c5390a6e069c37185249e7b193c07c8f3c876320441d845f78bee1db2939c53d0a76594a766c0a301423b326d6cf551b593b6e76d8f48a2c74d4c7514edb8a7a458c75143b3a9c20ecc79b4e21870a3882274d2731db511d627484749e330f5c1fa96571e913b3676696631e310e061c08e2ca50f396c7b283e71e3d49ce95a94bea38f468471651c186fe52fa76dc5931db5468629e853b00be0e041ae517187b60ec2429c5390a6e1b8c0d38852a2c73cc4b2e881484cf0a4c133516180fa38d49db81629f77003c11e8250820701a411081029f433eecada8fa0a2b70ddc20e8ee2a1f343acada91e2a1d359f471d508b8e1e452c212507f91aa549c29a4fcf83e658027dcc1c31c693ebe3b2878103553eb61a985c507453e064e293129523131cb7283a3074a4d441a38a911cee4d027bfc6030dd53dce39193949ea71cb47c08f529ec74a4c2aa4f618b2a4e04108449989321b627aec01b084530be5588ceb1a0e5b2c67f42df82fe0b7a1adcc2f161105bea70803f06b50016002816e8f9300143e441df800a077a530c00514c13d560029170814b001405243d5800a0f522a1c0050a853d4600290e8820b0014082465d800a1972081c00502051d2e002874a9e8f00147bf4f1d800a4a7a239c00508e50a0e002828280d70014035436f800a0dba461c0051185191e00286469e1b001483f4af7800a2bda104c00504113be6002908a9deb00147e74601800a1802775c0051f5d29760028a5c9673001459c47af800a1eba4d8c005136102fe00280be8dd7001437545f5800a17d243fc00510fd21ce00288729dc70014943476d800a1db238ec0050e39078600281e0972f1754253848d172d3b4e1c792a89a8f2d046de8d811a8e53fc5ba4475800a11d2750c3a31e5539f68ad9163088a458273bc28b24e539ceaf9852c9cb3468422691c08c534724951446988d218a2724c05f137138e600280a5048138d60f693c09c5707cc31580d51ec22352713d3e32abd388e0f381e915a5378e08694de9abb26fcabd8c1a98d300147dc4b938612250a5a8d54d188d23f61de92fa89b30dec26c43d9a856487c1ec923486fb23f45a8838506fa3f0a5a8d19907163f12368c1b50b160904368827a968b3e24a4d4a35a72e03a2511c00518d127961c08d5c8ffb16743fe449da90638e424e8f34928706d434589eb158e088c33386651445247e59d870b86022bca18bcbcb19a20c0467042dd8a4e25ca0edd1a1238e161486641d5862a4b3a004c5ad0011026e5a880058136085c002822a839b501448f40059d4227942ca870b03aa00140ed804526a61e743b9875f039a52a41eb82dd062e250c73e81b31ce5250e2ca809b034638d47a8805d02220caa18bc0450186392c0098ef51ce6378c71342dd87ae0c5ca7282dd1da5076e4a18e58800b250c72c81cd000a3be20e6c70b210e0752002cea113ca076c0e6816d0b8a1c2c0ea8e2b1cee00147a383f3295100162ca809b00ba33949a9879d0ebe1e540bb926d01220f8c19596a1000a03d477194a71ea9279675089430e1607547158e591ee600fc1268f0d127e08347a3879d0ebe5b5ca428f62928707542ce870b1e5523e64a18b4517251c5e2ca8f7a8e17)) (q (ReplayFast.packedGroup 6 0x124cb128a8a9087124c610886b17f2569c17c8bef12862f4a417ca3f2625124e43595070463307c4358c21151608c409d96a92bee2fe410b8bbb0c5a034c47b8bef04da3ff2118cbf910d6307c5458941128a124c603823128a2569c17c884317dd124e5e98c21183e21ac2a3882f18325b9426385e5051a4c1c989925305e62fbc4e7423190d63084256849315fa214460c40e1884a0384118486d9516307c39888dd182d21ae60e8c21183e2a2c4358c070bca1304af98afd17f21cd44a089451192283460c8be7057e29043f5883d0fa2508c611800f0922464411793a9232616ac327860f0c165052435c86b177657cc57e807d17f21cc4069963126ea171415f8a0d17cd21aeaf98afd00fa2fe40f78731091258bc5f38bd3177618b43f9807b24ca085c3f6904326f609b45f748698582254c5f3486784be5a22429c331180e21446108eb7058230745f38bd309561a5452f8bef2b4d0cc65fc833110a23082198c4bd17f22a2c75b8c1d10a60b045f38bd3266a1a547498a5f042e2eec60b8bef01a60cc2429c72d151607cc19187ef10be3adc60e84a1289d214660f95f3105f307441788630fe22a2c398960717de0be44a08945108704c45dd482f827a2a2c47d8353183a210c60b903f105e301a421c1f30e6203543158535210639ac41287f12c0e1b8c611482f893e2572416c9b114c120ae41593151fae114c7fb482b9f2a3e6c2228f989053003c128482789ea5b244dd480f8cb20a2c8a3480d8676238a403c7dd0b7f16fc11548038baa3cb23cfc79f07160e24800479fa3fa0e3c7ef478d807e559a3c5d1bf219240d4a6191b287b3133cb8484c882070f64a19406580ca040a3c4c04f0442051c956887f13551d2670584d68e23266c28484ce8cdf1964144866e8e0342748c446fda4ce589237bd277003e39ba0eac0f51459000e00181d48bef000ca8141bf800606fa2c7c00328d111b6001846c8ac3000c945453d800623b229dc00324b914e600193ec8493000c124453780065b42292c0032d4913ae00194f489d3000c69144e780065452270c00328dd12ce0019498889f000c9f74437800621a2202c0030f150f96001878c838b000c0e243db80061d221d8c0030f110dfe001870086c7000c43b41c1800621b20dcc00310d50636001886682133d9c6eb8521181d00de2cd88730b15000e01b8f5f00060dfc080c397290d000e0018f371eda38b401b8f5f02023c7c1c68ea3021206347ab92d92b6a0f5c75c418d889a39e41b18327105a3cf2080c10900a2027e1c993ca806f00dc2298f1f006e0424a5b84511ec900de73c81c1013e00dc78f8109018e4d4201bc109009e00dcabb8f1f296e4a7c7b240378212071c1bf804f03f200040dc818d006e040478f91ed12960ec20c6c10900ae3c7ca7591ed1c5a3dd47518efb06f622ea04fc1c1031a0004084804f0912027c4bb848902e906e608494b71e3d027e084809d0146027c4758ee324a64fc41ed94b71d9a3c8c0dc8edc87b714e429d853709e6155c6f9418d86fe042402784892aee3c7ca5b85a323da49142ab8df12cd6424c0c643b189e637c21bfc0031e6d070624481c11cf20dfc084804f0762195c94b92ed2b910ec60fc957686ff0424000810128e6013c73b9249051a5a241bf8037014602841d888150f6a1e7c1938e871d1e3a6ca7e8e828763042405080a30a6e2fc478496631d910dfe08494d107ae3a8c2b08e2c838311147ab400380063db40e0837f0b56470439d886f27f63bea1bfc37f1ebd07061d88f1e800707041ed80031ee90f6e1bf83b10212101478f8f5f089e3d920e0c0030382195c7ba83b3801e0e06b5683af06bb261c2cd96330bee162a0e0c1c11ead000e1ae837f0762070478f8f5f1eae38b42c980030cae46847a4873b0fea21c422983e51cf22ab47b2435d86fe0ec41c08e211e4d000e29e853b0b260f6c8b88003252a0d743fa924e86ff0ec40e081091e3e3d5c1d985730b3e166c7ba8f6d1d460dfc8e088010e7620443fa91711d6a3d241f28f7d1ec90ece71681c11eae0ecc4218f6c87670ec478f91a11006201a1d8c3b10b463cac08443b186f6042402885a31c5a49cca589277248a20047ba83d707623d220e0c109038201449e583b31c5a0dec40787ff24e507060e08f1e87670424a5b8f650b4614f4a5892451eea53c47a441c1889a0ecc0e08f3c876739e41b1c1091dca094e1459524838320a43ff91c6837320ac79e410986c6042473c81b903823b9432c828b09d628547b641b983723dd472d836307d256d475141c19cb606e47ba83b3038203bc07c8f572dd23b6a0e0ce5b03723dd41d981091cf20d8c2c98ea3042a1e5476d88270382333c7ab41c18a7214ecb2841b9837207047ab41b982120ecc0dc81b50b3e39e432b947309c252b427384b31ed907060848e791e7e3b941b185390a7603e43278437105e1e7c1938ea2837339e437e81c103721bdc29d853705f2257c12991272dda57cc6fb94df1855094e32b825287670ecc7ba8f65021239e41b184491eae195c2748253851a094a274cf0f1eca396c0d3836308923d5c2278f5f021239e432b947d1e6e0cdc94383811d460d8c72d853d0a76165c75a8e710fea002cb2c43b39eca0d8c19b9287021239e472d844f08923d7c7ab865728fa3cdc2748f6d2e0e) (q (ReplayFast.packedGroup 6 0x1e140bf81aa87cf233c5438807234a0f9c81d4a878a3e147460248cf821a00d4a7d92ac913736cc44d8c00806b18c401a41b1850608ac10b81d700a6013c0868021003a006c17c824d0486145c60d8309050e18c495686b925aa00d601a88cf126e1fbc3f3878525e206c40d69339017606f454b8eb1159924de190937b12b9233e45888cf1616310473f8c30919f1c9c19087e90fda220c445959108c62ed2458cc3d058a2c1a01ac63109321b646028a8718063004069872100691b6644d8b731b66369456e812f0db1226e44d8ad91b6235a405d872109fd226e49b94351591201e28f88070d3e0b145788a65160e307458548078a3a310235ccded04620cc435c8405058a14845c7433196ca358c6cd83310d8a3a9235cc3210fde1f9c3c292f1035a4ce40de8d751d6231c232ec3a51e5a509c907451783ae19b2288cd9924ae358a1e9c3d311350a0e115801b044e075c52a427194aa089a0ebc053009e043400d81d7091209c4141822b044e535c2b8857b0c46144426084c5096e5b24929828d04a23d3496d8e3b1a8d14460298271050614cc00d822b044e15ec2b894d7009e188c28885170486156c5678e3b17fe403a2adc6991799145e14682508a2309c414185330d3208aca6b851085c340249f442838d6e075a138c1d7009e008434582830452176c2f085e50d7216d499a95f7208607240ec84790996156c467811f04e2271479088b115ee16cc128428383ae006c60b828305c2201c28b804f003a2e4c14695650136094228bc4c5023d0b860eb8283098a026c08f804f003a2e4c14693d904a10a0e115822303ae145c14181d709964ab4145811e85071a2c60b822b0446075c2448053009e008400e801b001e0e7c60f82830c023bd42dc81fd2592343c67395a71aa64982141c1d70456088c60b8053073e14cc00d801d009e003c60f8375003e4b641bd828309e20b8480342838d161c3c21281d303b213ccb5482830cba20a260fc8a325b6452c2dc8806983b184c31745178d32014c00d84bf098e14cc26c8a4b0a2e509c97e4a8d83e62a3260bc6b503ad303628f8e64981307a40f98a8283af014c027801b181a075c3338c09182e2ffa0ebc053009e006c7cf88a303ae305e5fc853283af5b242f081d6981b014c60c8c0d182d30662f283a4982f5b74010801b19fa367486582290bc23c3435993350e1e191c66a4c0d80a6006c6048bf9074a36745254c098cca0a3402780210bca0e044e28c079df209420ebc053009e008400e811f260e57cc0eb85331252528c4514bff9146528c7194bf98a9608aa5f3d5f3023d2f4e0bf8ea893cb148473d470da8920c246b342e58b2e2792141c70d05ca0ae41438282977733cc67d9599179d20064008e6d1f4a00ec8094b9b8a5a102221dc65708751ab62d5821a8bab3de435685d4969f07cc57e437586ea12ec1bc4b3d89864cc259cc4d329752bf6393968521cd24de3918613126d26de51c89b695af5bcc3364ac5814a0942556c6a126e105be109937102de2a2e1618e0a8bf71adc1cc8a550bf5297e02c805b089d295e1f287bd04b52906aaf8e27229928fe5628ad7057e29e250aca27066a2ffa1c0ceed07012766957919a909b179450643cf96ca2e2c53996cb17050f360268f908097012c0248f4e8157213405583cf079a572c0f043ab96ca2e3c1d58b86939f4d3c71d49ab939e26ac8d68b511ca25b14aa749abab4e26ac5ed81e71571273e5578cf7188e5b1467a49abab4e314c9b28d2680c732a46668aa7178e018c63d495d8e5a1c9c70246d9817650d42b0817f1ad912666468a991916323c6408bb718da1ca405d955a86b712641ad86d892b7012474280828ee3010c3b8811701663a024a8c1a30461251652b84f292831c1c2ad48f79fe24cbc91945118a224bf2476c387213123ae0248e4e8d571c1c2124195832a1aaa464ca39056d22ee01f8ff490ef0c4c18783111a6521b659b8613167521ae4f18b4f0d062e6a22fc40b25b608c21c2c38508bd21a63e0836290a73a447c44851800215c42bd94da9087148c6e28ebc90231abc30080369003011c020804d1f09065659e82c503291aae69a8d6a8b1f2e1c3bf8b84895f04bc9e241438442050a24ac9d91e2652ca249c12f03da01f497444058a4237ba198c18102fe364c6b1826d146d0aa6a0084048463124c1988c1904622fe41548c1d092a35e460f42a989262fe4118872d095e2bf454581f306461fac44c83311832307c1548c0712a62f9c24783311832124c118872d095e2bf454581f306461fac44c8c1f0552301c261883d0cf21aac7d693a8895f08c41988e7f1831124e5fc823105820b145f38afd17a6124c60e8869180e307c54582311776173c0f980d30f6e4d9410b82f913d62fba249ca8b066230641188495183e569cb1282f917de215c92f92f1045a4c145dd433184622fe419882c510a62bf2198c2310662301c2498c1d24e22fe2249cbf904623adc57e8331180e059c545433184622a2c2498c1d17f20cc457e82c5095e258460f449397f20cc470b82310e5a2bf416283230fda222c3f78823151612c460b80d508ba25044a28c1f10da18acb15938b292e14d47e785ed0b8e172c1a9948301224ed440087ff17ce20444328f4b0b1d08c660f886b04622bf44218be717f20afc52087ef10be) (ReplayFast.packedGroup 6 0x409a2e1c1b50b8518a60278f548be709b415a45e38dd619a222ac455214e4224224909e88ab47bc22a91948bc333ac5588ec51a09177e2ef824b049e47322efd03b049a419a2ccc46312d222140588bde8aff184c28e85179f0e5752288c72523c10f3e11885211bc90eae75e830119f21bd2197cb8f16ca0eac17e8b57162e0be428b832f1aa22e245c5891512324c040988a7287570cbc5398b8f16ca2e242898ec4865f2e3c1188b651d7a1fa444187ef10461dac180963914e6145c2888b8b0e46245448c832f17060f3c31588d3117e14d498b80b70c1e38dc2d5874f0d821ba2197c231171e2d941808a730a2e0eac2888b75122e0cbc26085e50de643fc506868701c233545a781fd078a2e1a197c51116ea12c45c28b8f04622d9475e87e725e229cc1d58b8b0e462e3419788f50cf22c5c316889309c2085c5ab830913d5145e5c7852104610eae5c7823116ca0c041d58b8f046214845978b651d7a1f9c978830114e6145c5ab86c50afd145e5c583090a2e51e22c7c677031914465b28a7303e62e2c5c78b170a224d9418082308a2329cc58b80d316ca07cc5c585c50b9e2e347fd8b85091a177c07587670ec6499441e92f10fda4c149bd8511045a0be42cc94790b1e2d0a2efc5c51716173c5c68ffb170a123458b862d14e60e1c2ef8b43275220fc11587bd2839177e58b8b8b14e62d9418d8599971e0bf45978b9316ad145e1169305162d14465b28b5711822e3a26cc05314c11266b3e85e50b465324b3e92770072006c9a896e52942126429984c117f1126611886992c3a1c0421482f91bd234045c58b8914e62e3ca228ec5246a43bc307807487ab044c11842e391da423215dc6131ee509de8c3845320f104ee0a5806300a6013c01c8021003e007400d8499052221441ea837b027608aca7b8d9d271a38ec26c816b042252243cd82bb0fae0934310861f2b8609dc50582c685770aec207840b083a16e492d82e282770dec09d82291fb60bb2275c93d221d0f561ea866c89d343e427490d71c8e44fa274d5b50686294c85a42e3a55a3b2c15d82e322b50f5624c885100c60f5c029804f0072008400f801b0d322f9c202868b2bee4d0411494f70cb2008c207840b2dce5bb4a1392f707aa1ad42748f2887ab007496883d489d311148f48fd51e8a473a24cc053093213a41158acf29ae334c47d8be71a8a4962274c66d0bc2176c029840500c62f9c24c83d7009e008400e93f70d663c3479484e90d5e261c45383d489d31acc9fb85e10042160432a86470bbd1266029801b06f612642e284e91e2e2aac15e82830c5a0dec2b784a526b2275c75b9427139d13a602984990b8a2f9c27585111a4e314c66d8cf517b61cc431684e928be0a642f9451180a612645f3849f0b8a26aa275cabb15262ae43168a27093e56ea24cc981045510162638c188663034c018d6c52c4a171401888568637034c0f987312c0e4d943f385c500634bc4018822a83af18b43b1876b25e2223c7588645042e3ce20d8c3150c5a06ac0f981ed16a62dcc5b88b690d8a1c8430986790a7106ae31680d312d203a43b5888f120619143948db480c7075c0868021003a006c0d88517183618c403188f514d6125457a93a5032a034c28f80e902fe3eba031c511035608a499a801b0042007428b8c1b0362075c029804f021a0adc33a86930662018c18d82470809018e31885c505f2018c27588b10932381457680bb108513ae6458a871135126645882c512ba147c53d8bd316b9018e17c863100c61264162936514ce2bc46898b2489330be403187290c62368c24c8a87062a18b436c8c0517d61b1427540638c62018c24c8a870db2300a031c9370fde1e149b28062866308a415b86930cea4cd431885c504622fbc6f08599048637b419889370fd61f9c44c86a31bd632a46f78d770c5a13822ccd6790a570dec9464511836253ea202d4e525b50f9e0078598850725ac67b41b183ae06c4184866c84830dec86541b1835608a42e281d700a6013c0d883e704820a0c1238c3e87cf047c31889eb14d612544a393a501a603a43b1876b25e2223c982864107a708b44824241836206ac11481d7009e046c12093910e0a1c4c511431b84a220a4b1942418b8a2aac15e8241045a0a0e12888290b310906120828303ce2f3a15ecc47188615ba141c0d304822f3c05d8cf7146a4c12120c31b2dc625aa0d8c1ab0452075c02780210362047c1208cfd1f76178c9028e108483075c0d5822903620dec17641b18042007400d8c1b13d623d20d5c053003608ac141822303560af40d8811b12a63adc26c8cfc836306ac141822b042e075c086801d065e18c40d88a1117de1ae47a18240836306ac0eb81b100a60f4c5f78531080a18a21e9c5310356075c19782832892378411881b100a60f4c267837b1bda10149518f071e0a0f9c6408d9b1b22364c285c3150c5a3c521f3c30107cd10161188521080a142c1f3c2c5171d0f4ea24801b00a619741d285050e1a23c215ec1ab0506075c029810d07a60cbc8bd8de707ce2844a24852b057a13346a08f2c87cf08c45f795a70a2106ae0d583d38236145a0d5c1b1050608ac10b81d700a6013c00e811f035628442988f4305a60f4a0d5c631021a0f9c6bf8a8504c22fcc39482c509322a1c316862f1126184c3df8d6d180a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x438a1e0c14b230e44641e090ed0e2e48c21e0cfb71fee1f147f242bd80523b04000859b136a0af411f806e850702bc1ca859326a200a498385dd07825c44897859b0bca38f4114932d1d82014c00085c50b0e031c03781190505161e17680290b8a0944146828287830004014859b0cae51cc2c383c10bb117762f28593015e449ca5b8828867f17742fd868f2b6a0cfc3358f7b1f951a3e7e18717234d19aeada8445067e3dec7e445fba216440c22291088bbb273486645b38b663f147d987c51f9116ce527871713b6469a057c5e50b260004014859b0bba4c1c71e80af051a090c76f40af8b36164c2f28e3d00524c1c05784fb0cd252b432a84f512e611a2057c5930bca17ec11482ed06f6052c335866d0052164c2f293070bba00042cd811902363d0ca568f1d0b6607e49a389a9027202bc29893630e0e41541ce40afa68e04e401493070bba00042cd9251078e02ba2d9c59b295a19a400087370a6614b4439925107760fec2d988288cd73f3488691cb0e2e433a2fdc029260e166c2e285fb0232046c334950d17e62a1433586250e0e4f1c9b18bf08cd73d0c01480010b3652b478e86691d8221cc39b81f9268e26a409c80af084a27bc1e38b3c8bf719ac21a865505e5164e014817289d719e47a943e1a95a0f82081c88524f1040617f82fb144900a601486b70cd900a6114871b06f617ec08082ed02060f5c01489d90f920a2c2c9910f1faa435c2d8871680531c6c1bd85fb02020bb408183d7045227643e484eb0051074e0e981cb149a13d2339d08f164d012e0259068836329ac4a393a503621252081c71b0d1e14cc0814343aaae020a081c00f06860e6408183990686166c5ff86730d6e092c38ac59b15ad1a3e2ee82ed06860e642cd868f0e2a4b6c12893210cb23d3238ac68f0d6e166c9f58ad68d1f1adc17684c306860e642cd822904961a0424095e68d0314a434745b19faa055c8404029805247aa2c9d5b521e63e9c83585932aae055c4dc43978c5a1ca43224343872e0dec34085b10e2a164c3d1873306861fec3aa95b50c1b3e9c871860d20d51e8e38a85b10d021adc1cb837b0b3638f4275c5932b6a08a427547158b621a041cb839906f61adc2cd91cf1faa435c02f859519ca420471e8229005116c6176839906f61f22275cfa721c642b485a88710b620a4cb2387f480533f5486b910f227e00fc149802909d51a061cc944c8c2337848c345e183f212e4002459d81ca05822b4ca45262506a607281a88a3314643ed454f83ea153c9b589de8a7b07fc10290b488df31fcad68c9687032d8c8288b54840741ec8dd844b236d058e248909481ef16741ca95f880131cc41c082bf00121fb4b03812f03e60c3c06983e505aa03da004c0d30e6249943de888b1c6a1fcc75894711206184400440f7870214f40b188390ece03da0b1c3810e621de441e80f724ca1dac3f6888f02c6581a07bc30f03e6034c097853d07b602549788eb11036080c15f8e351daa1fcc05c815f00e211bca1887a70f4a49ac11c93090ad24dbc3a2928901ee11aa237c6810b6211ba2bcc61328a64dca0b1c30f03e6034c09783810a7a0f6c04a92f11d620afc398947108c6240c30893730b5a1ec43d687e30f461cfc1838f3b0ba6066424d81628a7b1cc43b187e7110a3b54b03947108c602eca29948a8703034c398862d03e62354ae894391f9e4dd419287eb0fce184403e87d125e23ac42d680090ba6508c437853d0af10df625b966486bb41ac846909928ca3e5a176c00f05da0df41ae85db14a90d6e57a835b230d0d76b19866506b90df612681b485db093400782ed0d661abc2fa81b5138a195c35b85db0b360e041eb8229048e4f6c985837d2be62f9c4a48555086a521483d85e1166639621bec00f05da1acc35b85db0d5e17d42cd81b518d22714123930b049e195c01b838106fa5a6496385b90e2a2e6ca42843508d246ea1bec00f05da1acc35b85db0d5e17d40da89c5048e4c2c32b88c306f91786a3b8d4514910df621a89bd06fa04242f049bda8f622f48f948c385da1acc35b859b036a0e041fa94852c32255400d88c308d210d45f685e093571a742d48e98930f272c0ac8a5f1cc1260681190b322ad0f66382868b07b125ae0c083aa92d305fc1d5495da6a6538491b495986020c6a0d5c1e7017606aa49ed2f1157a096a494c87f158924666c683011825245e25c8f590e0a5bd248ac0eb24ca0f92482c693243923f6b5d832728c64222369c5270aa91b3e36786d31f0123b60bf86c50a75233e4e089bc916316dcb19489b897a10fa428c6c52589210e2918a12900f23f479047c9a1e656d48f5478d9a5a30346f442bb83ce02ec15d474b9d7a49bc9c345499126503412d44af8a92070c4f0447d88fa1be425745d9800224a427b8a550af61764989418f861209b44df957b0286013c0c796b313091c4e579851b167518ce2f2908689030be4593849514d623d418480d3032a4e9457a817f0a3e1e0a15ec02d09010a0e31991871556275c15e96c505051c361df840a83b7076c81b46d58daa2562257c491095d124e24d849282db04e40b647018d0e1f220a0c68d0281196e398895c809b01343c6436f8cb60dba36cceeb0b151ae67d18f328d270f8ca614677a1261d2a0dfc507037d082e105943e8cbb5a0452c4641836a) (ReplayFast.packedGroup 6 0x65457a810113f246ea03cc0370b3601cc3368a55048a14a4320806f0052461c95c915e80e701cc03c9351006e1c5203cc07305da00dc037802900f20cbc05491871f7a28ec52484a91e0d02a60378073006e166c47a82290d0101e61288073005e00dc037859b2bce228c96d914b0c0a2b5c52a85290cda018c03c4073806e166c2948037027e166c0da82291e86423c336828f006e01bc10e8947118e0bb42058029073a166c33486530cda29542e28073045a269453584950b7202a431680d304b61c7c822421d806e231c1bd83d7233504fe2cd80370cd2195433688c705da3d0c52a806f068e01e6128827b2b0d00be01b806f0b36007401685290cda561c01b813f00de166c017852904523d0c847894700f200740148209073a1ff474e88f90c5619a432a866d295a171417c828d14822bd477593170e6e29440814209806e231a09fc037118e00a409f806f1f7a461c03c802f005a007401b859b0b8a0e743fe953f20f20f8429494ad0cda19a47a181590452368c84795870caa196c43582f914a20c743f587e91132220c3528bab1742510c5d7413f8052461c03c802f006e01bc2cd83e11a3501e601b80f70b6e0bb409f80bf0b3601e42f3836500de00a430880c70e1904fe01b859b0b6e01e4037802f079208a42c58659211e0bb407b813f0e1a23d496d88a3078e14c209fc03700de2c9c32c802d003a561c063848081c319ec7a940bf9caa028caf34079806e16dc012853f27460bb42cd85e706f603dc1a9806f0b8a01e48b6918d217e1614ada902d0146395203cc8f914d6251c31585351036221493c86450e622892039c95f04a100de01b80730516166c03c85db051a19042f291ed05da1abc037802904a2013ca9f92b7212621ec1eb8241084500de01b8029148201bc08f40798002176c0378ef903fa047c039c0370052290201bc03701c201cc03c80bf00de171438993c70c5a2c3205fc03701c201cc11485e505da01bc01480be80f300042ed82290bca0bb435786b300de00a42e281fd1df2180403c80bf9c9a3fbc88c923121da183cae3407980f202fc24f8b1480f35b147f7911921da44cc90c805d007e0872039c0e1000200dc2a385db0452179435786b300de00a42e2813f03fa2e0453f8e411df21804b628fef223243b4899921900f201cc10e413f80de2cea070c06f175a00dc392806f16de00dc2f28a7b0002176c11482ed1642034c07093bd0a8a1f6c17c80b104a204fc77c81fc81c3144c5d640bf8e5e18b406996c5054a075c442891125e202c4982822d04a20be4780849f16c500de0378037017e0be45d28b6d14f20c6c58f40bf85f2176c2f282ed0d5e1acc03780290b361714af48001038e092c12180bf06160cec17b40bfacca13ec318800103fa180407082bd0a4e02fc1048b6f16ce18ac081420984122eb4585899517290af6197967d25b5038600080e084131c9c57e8321173e29dc4cf8b9082072dbc5b98b6b24f2221ca2140bf97022de457e8b62806f02fc2ed81b5006e07f477c822905da1acc03780292bd2071c9eb826104a2441c8648fc7237246fc1a1916f0e2d00de08182ed00de00a401b8ef92bd259940e384fb27ae09440588b2b15e623145944037820606d42ed86b300de171401b862516562bcc48f9316820701bc0818a7a827f1abc2cd90f50b6a410c9ed81d1027e3be49eb410380de2dbc0da81030bb608a42f282ed0052166caf481c90b6a43d40fe8bad26be3be4393825107522c82070c2a101c1040e2ed82ed00de040c5b78a7b1642034c5d687271f9e0af405886250412094215ec0d312ce3f3c49e87e68207179403785c502062d8c5388b1503e62422081c06f0b8a0af431281030c620c92081c2bd0c4a0bb4359806f0b8a29bc58983c104a208b498292f102062dca1e0cfbd0052461c1a18a3a857b00a40da85db05da1acc0378811041200dc36a8251057a0d0ea5b8f62857b09844ee40bf80de2c145d28a7917522db44ac8b1e815f16bc5cb406f805205cc03782bd0d66000401485db068602bc3b688110d9e51ccb7692cc815f0d0c2cd806f015e08a415e85db05da57dc9298029260e000412282f71d821acc8f685c50c4a092c2dc83c1017e235c5a586d903c607e4a6894730bd20f5c20384d309f6108c8518a3d1e4a135ca5a879517e24a5489294bb2365108e14f928c87831c3c35980010052166c31a82a10c8e22f42114343857a23ec9f8859b00de02bc11485db05da57dc9298029260e000412282f723da052c1258577053e39f488385b321910af603788c6815f166c03780af0b6e0bb401485e702e6000415e96ed284e22f40fe828d180d0af6014859b015e01bc2db85e702e608a4afb925305da4c1c000865728e627143678ef904a20a0e1468502815f01bc463806f005205cc8f680af0aee0a0c17692d105790a0e01481730d5e1acc03791ed015e15dc00082ed05060af47a8840a857b47b48cf8a4a8507176c17686b323da166c387881121564b6c52540afabe6231a037c0010052166c1bd85930bca02bc1ca80531d8238f4141824505da08a415e93f10cda0464037808907820d0c80f9111223a44047d590ad222e00ec9a9805f0bfe1e521a1c14b06850e1601f858286870d0c7de8fed1f6a1f147f04343a4ea0d0c3a6874f0e761e5c10690eb070a)) (q (ReplayFast.packedGroup 6 0xfc109879502ee593c060c29129ad02f603683a2815b0dec8f64093a24e12242d1802f12be4c4c19d9307050502362c690f2811700541158633224d02269ec871c802f1da42f14015a2da022400b9129048600541eb824500c24b6c06b8f4c811300541eb80172252091403092db114602b48f1824321ae00bca7b90811f1a40642d8916c802b01848f590d7002e44a4122904126a61e6c3f1879d0ebe090c8ce802f29ee3c6c044840b29ca0b3c04986e101b642047c696a101820c0c0058013002a022c04681f30ee208740e283db0fde1d8c05e832281b7005c8948061048a022420594e5059e103c400802f29ee435c66791e31c8e44fc1749253051619b4b64869917ce06c42dc86eb254a4b447634093802e44a412280610112102ca7282cf0486024c7c6908101b639dc145811f027645b206dc02f059e435c00b9129048a2004a7b913f2012391ca3991e281af018c73b409380c247ac86b80172252091482093530f361f8c12183072339022600b9129048602248ed8f4d012608c205ec0eb1c6a3392049c0172252090c8ce82451f1a42041458ffc811301848f590d7002e44a4122904126a61e5494a85ed036602441db92bd23cd01fe61c87eb11321a9a030c017048e44a200bc01723d60184126919c80c3005c8f590d700c2410403f802f23d25aec3ca87ab201a17a486d91db10021e743af859f0c465bbc1eb8e8b23cd01fe0309041011e435c01791e92d761e6c3eb879d0ebe0b3c168913f29f64204b5083d72102005c8f5916d005e47a42cf822d0136479435088f3088e0b2c8f182911019018600b824f23d5005e7ea80d7208202f486b8017007e16548b682110f2a1eac984807f0bde08d431682390126022400a800b0f361f8c0bb926d0e76018406b9041009e3c6c18280db227e03fc0a781550ace087c8878f6f04ba4a049788b45239d055686b803f0b2a08443ca926d009e07fc3c98155005e47a20aad41b0b56443c94091ce829f0a4492940db8472024c009800b046a381c1328267052e1934434825c81af435c01f80170b2a3b9a03fd0d7007e018400b85ef0b2a08444fb879507ae1eaca4582392082022495b4061802e17bc86b8595210201247ea916d0b6208443ca879d0f361e643d587730ea61f5c43e948b047208d4984800b0026035c04a8ce500fe045c0f3856101d21d8c3b2876b25e2205c44780610c2e185428e83ee80c3582475882990595005e8b690d701b60b3ca7d9081005e47a432c8061208225343cd87990fae21f405e801705fe0bec75983d70b620b1c1488ece802f036c16794fb21ae16540ce802f23d2435c06d82cf29f642042f78049029e2d1c31d863d0b2a018482080bd05ae25343cd87d70f2a097c78d91e3294a0a442d892a10596005c34e85c7086e194474b414fa1ae1654030904101b602f416a82d7059e53ec840802f23d225343cd87d70f2a4a543d585ef0dc61b8417e91e7033a478ca5296490cc60a448ed84d3058e0b2404c87c3077205540a7869d0619067684090d70b62406206dc061208244fc16880bd84964672030c2cf057a0184146830a80c30af486b85ef011e45b49a987950f5608dc3ce875f0ee60114167908100c202f406980db227e0a2418540db9e360b6418c821d03da055c48a4061857a182486b808f005e47a48b693530f3a1d7c84082a505f217bc3ca87ab046e1e6443e879b0fae1d4c94a8177008a02c41678197033a0c2c144913f01e60b6c149913f005e435c304874904d2478c2b586490c9627f4740805700c2036c9568ffb04e1036eafe834104f5018606d913f22da435c3a491e30bde165478d910f04aa018429282b506de0ada149c2910526443ca6b91cf11b63f5215ec0b107a50a9686b80450162479c45192aa84f7476c96d8b38843b053c8b64209811e15e474641b1a39e47a471d937082834dbca169354827f15542ab87052a5d040e291851681ef4e1487340cba0f628245f740a988da223a03cc86d065d01be5e78af3057e2f2a01bc381170100be01b859b045201bc054802f0d02251c535849501a601e468d8031039d01e62cd8037045201bc03980a900021a04240820900520dec1768079051a52b44a3830910ee18c42e2802f0362125457a819502fe29ac06980cb068e03dc31686690caa0be45288a410636040a065d0a1158220ac2ca95b50196016c02e80e1838a1efc75840cba9b23394842402f806e01cc0548209005e08a403793350dce166c01480370cda0a3407040a98b8a01bc01b859b045202a499a8029230e3ef4039866d051a41e40ac80cb041200bc070c24b0cd20f840a080f700a9032e480890d124a038448340a99f7a00a48c38073006e02a40ac912720f102a60398243006e166c337806f005202a45d58b09175e2dc466f87e911061bbc5d08a3716be214427d85230a360cbc5d3819126d902a60398029230e00dc2cd866f05f208a403785c501521ca406586a5113e1fc461c8da2819719d415b89e281532c1c5cc84eb16dd01e6a1d93fd0ce501ce03c8073036a00bc01b806f0052166c4638529295a19a47a18ad706f60bb41148655211e013c12282f101960f5c0549187257239f2054c19515ea040462295e102be0cfa03cc073036a00dc037859b295a52dc52a85290cda091492294b104522324320895500f2) (q (ReplayFast.packedGroup 6 0x4ee90588b71fe9036e80180db0d264dc48ff412ba0ba04ec91b4129825204ac3a2423f82fe07120dcc67b037108e680b90f307d643ba11bc0152bce45f211ad05f066e4b6c45183d7021a114c2779059087a00bc1cf4047808e1d8210fcdb907350856185843520f5081e1ea832e840b0c0408141df82ae3f720e0c2bf18d506ce23a844082df00bc50640a1851619b204ec07d0a9d02060b4816b014a01944c440738b1a204c5a3402b833a0dec045801500e60e641c9802b1f8e46f48d4800f237e168c2ad85ab0a5252b489e91b722be432401f90d10be22a2ca32402b833a003c0158073013a067425d84c70d3200541c9839906f6022c49793f1023e0a2c4958081246e3fd489a920a813b01cc015819d011600541c9839906f6003c497892b0b4614a4a568081246e3fd49059157245600fc0b740818dc648cc7f892fd240e454c913874905865192039c02b033a0dec0458015001e01cc2d180810dc648b40508529295a454c913892f12561654107809d0e921e74350875324660e547f89207007e1502050c19d00561a6400a808b001e01cc04086e3245a027649786e312563fc42ca820f0f361f5c3ce87530dc60dec0af803f29b23dec71b82cb00ae446c90382912c2d0206007807306f63f1c8dc8f0b23761b6c36f80810d3224bc0af892b0b2a00fcaa994d900be46a41ca91bd1d32169c2d4818d0fce0246b038074810346e47e3800f00e6168c1bd8529295a295489e91b7125e24ac0af8595007e1c5c10889330f2a1e740bb87532c9e020c1488e2480e74d442d181b500a601cca3993f10cae55dc98385d92676406a039d2352462110c915402b833a022c00a802b0102539c02981df29ce43cc8df80730b8a024489b80a120be02741d140a18b22539c10a87950f56203ca7e9156812301cca7390f30b2246fc050905f008a4d4440783d722ae392c17f8e47245602440e040a18802028495b4081802a022c0ce802b00e61714029810d0b1a06cc1d1809d0b464d44407835107ae0814040904f202e408c01f94e10f2a1eac0bb8fe72042024482b864f2c9e2c8c14885a50b5a081c80f4081821a01cc2c681b30b8a0e8c04e80530b460d449a883d729ce0814407853d06f60204872914912ba5a8c3ca8797226205dc39f8091242e0cb4327964f0522087c49185d0843f17142d285ad222a081e05e822681234d440da8053046d02060d9803b021a01cc2c685c50746027402985a306a24d441eb94e7040a203c040837b040e42d411a809101ce087a048c0910bda185ca48887905fe05dc94a80f92c9643ac2699472846b43b401d92ff0eb61d3c042815f217d087e85a809100764d441eb85c5074608d4a5c8759252a087cb2584d309b651cc8754235a16a1b8436e935107ae06d402982ff046a20543da87cd291a42bc07c90eb046f49a49f8865708f655dc1b69327047e306a07cc0f90d3508d631d8e9f012217b42c6964b1e62134c29a9473104243ac1bf85a90f21087e0728e9f012200ec94a964b1e62134c29a9473104a43ac1d8805b0bfd081e04885ed00760f5c2c685c509f625747258ee90d9a1e5417f830103364a54b258f310a6a207442392f91c8e454489d815f0d4201d2102d035219246cc9a98e4b0bda02443ca8ee90d9a4a5439180e71242592a04ec40126ae15c429983fb256e0cf4a68809d2dea178435583788383168c02993f1295a55dc344954883674d441eb80530b460d4440794b700e616347e38fb51f163fac7d380451c961a4c17f85271c8e51cc7f64073a9ce06cc039923683674d441eb80530b460d4440794b700e646f490e905d22aa43c42ca80451c961a4c17f85271c8e51cc914408186a601cc1d1402b802a06740298399072606cc2d194b706a200ac90e905d1fe6482402f90f10b2a1a4c19584c31c3100ae00a935107ae014c2d18351101e52dc045819d040e06cc1c9858d00563f848ff904b228a00ec8718e4b0d260bfc26195771c8e480a015c015033a06cc02985a306a252dc1bd85ab00563e2c7f58fa70c720114040402b802a52dc93a8015033a06cc02985a306a2203c1bd810d0056452487281b18b1a538499f946526e21b1c3ca879d0f2e0b0c39d87530e7e1d2420b402b8b5600540ce81b3296e168c1bd802b202e4dc4040cb230d321924334402b802a06740d9858d00a606c474f90bf002a203c045819d036616342f6802b26a20f5c0488853082a104c10386e10dba13ec1bd81c10102211c29e821c805716ac194869d1e6a00ac437845d08ca19f49f8914f040a1e4a10ec5ed0b560ca42c6821d0f25020601d805f0e9a1d6471b8081297207b40a8819b0a75087602f8329252a1ce42b6852f2c95081e0d9839307323f1c8de91a90b1a014c2d194b706a240d48d981b1219106cea7380530366077e90f85a306a106cea738399246e06cc2c890f283670e4ca73920b1fea0e6491b805303be119c0d941df8726539c9058ff5073248dc02984010367417c87981b180be5194195814b1c3106768f6801482ab0914898414fa7e622fa045c015011647b206dc281142e1a4ca09921c812730dc1e7408b802a022c06d80928277241487840db840e014c2d1828d0676077c89384c7024238fc4be8f030ce1024e00a808b0126168c146833b22a2024c934922504520e8c7f7922f21da) (ReplayFast.packedGroup 6 0x3622050ca8917723044a108031181d011e304801529ee4a3415280a12be2324cb948046846b0f5c71d8e29050224fc1ff819f11ee069c7c1894e842700bc1154203acda5bca01bc03715f506d62d18ad6836301b42e083748243149c1e140d7856e55b2046c59101190286ada90ae808304840cf833700524fd482e8f8b202e165c02094652b6a3dec82583d7203e40b405087572912415c22680d72015028680b8041033e0cdc01493f51f16165c7bd901f20ba5194825902d29ae0a44ada83d70142402c10c9057001e417c3a480d72045048601781b5033e3e2c82c838b202e165c0208337074a04840d88f7b2016407c79f9488836b067c7c590590716405c2cb804128c2412a0d8c453033d04860cf838b202e0cdcada844508a64b944519057199e402a050c19f202e56d41eb809b0469010602084a920b20484014819f202e165c19b8801008240b4108879502ee0b0c34c8f8b02ae402c0d8839f043202820d8c02920ba0104816819f202e3e2c0ab900b0b2e0cdc40082110f2a05dc39d82c30d32052c267845d2906412c3ab80a1a0ae593c0509022824300a41154041836241640a58f8b205a055c805820312be417480b819f1a62412c020905b08920caa020d05d033e0cdc9fa8f8b202e40d402095a1203e34c4825806d1d3216942b295b507ae06d42cb821320ae026c96d81210ade0a2c81185011c8e52bc81041218d621ad41ba8601083a106c0fe86eb0242422a109c3d728fa10f42c085750c464b92101c02920b106c6816815f1f15067e017901720ba067c101905f208206c4805924701de416410987950f3a111c22892950ea64f2cb3e905720b63e2c00f83d707e60e3c4e596f9209e002ca7442038362402c077905920825214228905a833f003c1bd905f202e41740cf85912082168c0d8900b248e03bc82c833b204603cc109844708a21e543cb905702ee1cfca5686990ba6157c81685670c7a056c03a826b2aba4a820cfd05f202e41742c881b12016491c07790591cae40d4107879d0ea63e2c19f81592aa652740cf8199130d06c6077905920820674015800f06f6417c9a883d7202e1654107879910fa186c2b2802f20ba0d0431c40efa08203bc1a7905d033a0e4c82585ab1f16003c82f837b021a168c4079023040619a43249017007e2c8c0d84203869e41741c9904b0b563e2c1bd86990be2405a077d00b005241747c590170b2203bc8258a1700be339481640efa05a402c820809f003e4b6482b80f52d1a0f5c1c980ef20be00a482e90171f16491c4a6815708960b343ca879d20b6002c02e92950ea60cf480f904f249617b41da40efa01600a482e90170b2241047c585a3040640b419d815701de5194950904b08520e4ca4242cda05a41042d1924704261e6443e879b0fae1e542c885c503fe055c6728a2d1c3a0dec50b93cb0692007c1eb92d920ae0cb4225873920b6033c0be83f307fe413c82f85ed0f064ac47b085cf06020b32077d247001a03d407790571f160cfc82c802908e2417450b8fd120590cfe7c5833f04264afc92a43418d4240b219fc02f20b903be07780f51cde415a19ec3dd07e6415cb3e844706f63e2c82c8e372d1a412a195c21920ad0c9e60892dd1ba64ef428d8dda863b4b74aa88ae101763bcc64c43198d8a2382186c31514ad0c2e2f9806a828709b40a182f6860f0a7c182c9eb0607088417bc0011ab90b6e969898b05b60bdc91f8301063655a217bca4319350b8e05b860f116d0b6e63f8d8b0c5a36343948d370cf6279c4f4898b19a614341648bf705b6358418492d3286a483417b8d8705c624ec098942e85ef1b0c0c082d885c740a40c986d70a4e1d1c11684f71b060e9cafa42db8a1a262c69b8d8d0cf61ca431682c917ee05fc16c86c51b1d0b6606983630a761f0414c88928593079c0f98bf6857b28a4909838d2e090ade7698fe107063fca15ac37b1c5206741718f96854b56d47d390f100820a92155c60d217d0a96ada87f721c50a4e193820d2d7601148234283a49609ee458822a84cf196431b89c284cb291c101c00f0405095615f82aa840709341014191928a0644a5684b71cdd080e147938f134e16841fa948500025b244aa834d048e10a41018be117b2141c7ff41d5a3da0a3a0e5d1ed025605ac02981c701b6156400085a31cee072c934882703aa15a414182f283ab11a41859328839704ac0e580010b464d443328807023205ac02980db0c660e8c115931325024d0c1e1931b2dd904ae0ea85e503aa131c0959341281d075609593cb0036007c02981d5268205cc4778255097e39bc1329427084d09960b984bf01b6052c34c837125ee4bf4225835c84ab1c3c38385be83ab4f2c02985928257203c0b984bf087e131c06d8559029600a49e585a30cb2524c19d87a9003e0a14a2b8469212e48cc87792270852075206dc12b0bca036a095c0db098e43fc2d1812b00a6203c1a883a31d821094115813b92c64d0a095d6e501b7036c8f6817281b700a425f80db23da23bcb3e93cb07e63d7206dd485098a198406d82550255036e3308337290a067480184bf06e2052c34c80db21e6438c2c688b71f4d036e3308337033a400c2c884bf06e2052c34c80db209622dc7c540db898a198419b819d2006164425f8371290a052c34c825501b604ea12ac3f32cf9)))) (q (q (ReplayFast.packedGroup 6 0xf44310861f05ea266ca6b814506ca093412382a1084259c467483bb253615f400b427b85ea011c1e88235849e093411586210c3e091c4cd94d7046a048a0a2c02f07a2188430f824d048e003c023827b028e05141eb822b044e17041c080d72536238c132842284f7003c02383d104f658fc242868d004509ee14282f507a209ec2e0806d004653bc863427b84f60a1617a802f0cca08ac1e8806d0b820f841134047808e0bd213ac6fd11c9074608d8054808f00bc007822b27120f44310824d03a2011c52383ff2de611a434c92fc808f003c1159389049a07441e883d71c76011c19a8275063a14b414f92a284eb08ac126824707a209d4011822505090cd618e811b0a5a132c4014285849a091c14585c2808f003c11593891c760f44310861f049a093c12383d72de60154147866503fa0f842dd8225050a16240c5839b06d612240238040850b093c007805507a218840e883d7050a005c016817307523ca2176d0dd23f24dc48ea42eb866a0dc20e8c3b307a2091c127800f049a187c310827f28f200bc115938905da0f540e8836f05d610ec27842eb87a20bac132840887ab13dc279865f11fe5042176d47907a20f5c1fa82ec87670ecc1e883f9049a5a1a1d9c3d107fe0f5c007824d005e084c9c482ec86e3289c5468a1485eb003c13fc27f0cd90bb671d842284ff084c030859f005252f4132824d0d3211dc5e68e3b1a8909f6ada8fe880c319b4017869900c2003c126821329ae035c6a28bcc80c309f40308eed1f520ecc506427d84fa4ab42cf800f0c3e0dc4510938903a20bb4336800f0d3200bc126827f179a035c6e842ed8b3e09f430f83e106e109f6176827d2ae509fe2ba857d048e093417a427d85da084c013822704fa551c2be8247049a09fc381839b0f5d0bb61ea82ed141a56521f0c22300450f561e8802f0cb2477c01143d393fe58921e8c09b00c10cf697590ee80c3003c9c78061005e093c2cf85330f1a43bc5ff922d067a48ca1e7c8b5037a1f6a1e6d50d187609a21e1d2a715010f06125804086670c5406983b0814f10cc05389b0809b490487d90a50666447a025c3cd009a012a1ded157245643cc89b95cf237d01260248880800300044ce4081800202021dcc0010d9d063e000818e876b00044db43a9800217521cdc001105d0e560008806814f0004053438b800225d21c4c00118350e0e0008486870300042a1437980021a121bac00113dd0dc6000908e86df00049d9436d80024bba1b5c0011465037e00080de86cb0004931435180020ef21a7c00124a10d360008af68693000451c41fd800207f2150c0010541008e0008022868700044e24341800226ea19fc00113310b8600088a6855700044bb42698002162a11fd2f31d79079673f8df92a6e30b20f0caff172a41445ac41d3a686492c1b58c0a835b5abc3488bae832355fc6454035862208fa010c5a326a249dcb3e802908ce026c00d801d003e00e401081910a6614c426084c3096a154c2a894ad1e8619a42948a5d0c92074c21983d1083e07840a48291006a41e485f820d0f2a05dc4c093d304d100d601480212cfa119c04d9277003a14c429984c11e86168c294855114ba0b84336801b003e0644261830903a608ac10b84b507a2107c2a9843303c2052414882f90cd21924a5684fb06f600e4b469351006a26049e981ad04d1074e2d186690caa14a47a1865d03a228842df41ad8f961d0c3a9879b041a0aaa0c8c021093219b427d967d09120cdc11885330a62130c197811308b620dc3c387f103ca044c2d1866926a22b5c17c8243035a24dca9e817f1ac5008693b80210052168cb46967d26a2064424c94ad1e8614a452a823103a6052c089907911ea28840e88dfd079e425a0e9c32f09861e348778ff12466519490341918322026c23380292d1a4d4411c8ff12466481c19f9464832349dc010801f003a5a34b3e85a30f1a30dcb0e8191295a3d0c52a83d103a637f421381c712810cfe6809188867b0e24ada432d8d42398a18fc679091e0c7a193cdbf15be36dc2479634863b13f46e685071bad0b3624892c280ff01fc68342c3805e3fea03fc07f16fa362c161833d18210b0e16182cd1bb6304496e8521065a149c8dd42c39bb6362c03f8b7d058636f203fc07f2be60b361938d8a80ff37646088d8b00fe0b346e984a125ba4cf2166cc111b1607a46ec8d07063a0b6c6ed92dd0a423af457e87e91b9e220c50882cc863b30446c5831d1b7a07a46ec872d067e04341a085271bb64b744908dce86830cfc6838c111bb64b74290828d22c90cfe6088d8b1bb2237c6e38679091e22346ed407faad637645be93c31bb6461c26784d11b1607bc7b5807f0cf60bf46a68d712892341a03fcb7d187207bc7b5807f0fce1fa437c8d4d25e2220c37893350a3a141c10b8dbd1b9e1d1c6e1930319310cf61848ddb12d235c2166c3191ae10b0e60882cd05850cee17e907a865b373c608850f15c2079c96e8afd1b150b0e60881ef0e4e4b7419087ef15c2210c6de939b058603546e1432b8a42519a166c0bb15c10b0e96e8b770e8e51046e941b78586003c304862d0c5e580c5688a71036e1bb474495d115862f8c4a18acb05fa2b92161c00f0e621c8c6c742b79c76274c11a94c8854b18240508335054a4b748c742a599264d8464b95f11dfa) (ReplayFast.packedGroup 6 0x5d6b7a817506ee1cd452a417583f2051e00d8025299d04e60fc81391cbe05d209cd343045614fc09c9346811f08c46cb808f1b02060c6cc81471b222864640408f9b36060c6cc81471b22023c2908ced0476254c19781132a2e10b46c98a111ac608bc9c98318847733b40478d9b0306366469c9529065e4d1c261817302360aac086837b04760be45f7924d26c508ee0c18d99028e3644247852126665bc46c995b508b620dc3c3822f047640a20c1c08f0e6a060c6c084c104c6023c0c18d81098232046cb862d028e36444268d390d06366c6f6808f098257a40e382310e6a155427d84e71ac6019c61d81fc84c7176c34386ba8307023caf98c8115a60cbc6cb80d31c6a1d8c9788eb1042e084a0a3c08f15a6060c0a38d8104c623a41978ded1902365c06981d71c69098e0a38d8103061a545698d9904c64e4410b8c8101a61edc6cb4263a1b2051e0c1808f028e254c197422f8462388c6b18bef266d051e0a38d99095208c40898183011e12d4952842b1c46366c336852108b220dc3c389572892358a0a3c183011e23a419782311c46051c089806728925aa46b1825f2a1e366a10ac6890de5060e6cb823103061a241188ad31902034c69c808f0de63604af9832f025a044c253827a830732046cd8ded1a72023c6cc867b2a520cbc0908d810b9e582425295ec828300ec03887408253129cb4e408f990236540a0832f15a627c44f68d97094618b4069831503ea4e741e9907d2d8a09d442b886300e201dc9789305112617bc04781290306053c1d641298a6e0f6c79d81290f4d053e069817f02f615220a0cd95029e365c640862d15a6034c0a581f513da27c49ce83d320fa5b1413a88570b1a4bc43ec9305112616b402e82151b920e340a08d98842b17bc047803b01061cf43a687510f561e4c3ae826326e5053e244814f1b02394c0b1d6e5039630620a7c49f1b29050624c8014824307e4adc406780ce08542b7406782c62abc67b837106a614d440e8847045e33d40a0814f0952123c5958cf100ce2eec9b1842b0e0a4f52033cbcf02c62abc67b837106a614d440e8883045e33d467d831919c605042548b2b03f2123c67886d703263b8c0b18aaf19ee0dc41a98535103622141178cf50822311c0338463024233b210ac163155e33dc1b883530a6a20941178cf5028212240a78bcf03ce035439a8355165637d408f849119e21a244268cd10a6e5b740c0821519e645ac964437186e208bc67a81410ade12a42478b2b122e33c21b8c22f19ea050424483551656124441d8cf086ab08bc67a873526c6053a117c141155e2f3c0f38cf702c618ac06a872f0942145473584a3091615bc1a98b2b11f633c20a0ccfb02c62abc67b8bcf06aa33d428a8141074e079c397854d10ae18ac06a8e6b070e33c44528cf306e20e041174371979e33c44528cf30a2a2abc67b816303ce1cbc2a688570fb205041d3825f087e3afc9d68ce2845f2f3c1aa8cf50a2a2abc67b81e70e5e153442d883d070e33c41178cd1114a33cc1b8885911064d042b783192012338a1c3c37106aa33d45578cf702c62f3c28a81e70e5e18ac06a8e6b06a623ec336437182c62abc67b8bcf06aa33d428a8141074e053c5958df5023e0854336837108564eb4679852d114a383425d8cf086e337d45578cf7179e0d5467a851503ce1cbc2a6945510b50d56336814f09821cd49b18df5023e42520a7c38719f633ac5578cf702c618ac06a8411029e49e4447876b104638d429a8b2b1d6e0d520a7ccf719f61c8c6758aaf179e079c0b180d506e20e3c0a7437199ee33ac2e7856f070e058c55780d508220ea45958df506e209ec9719458875333dc67585cf0ade17141c38163082223a47fd881e870f2f3c67d852119ee1c8c6758aaf03ce058c31580d519ea127c73583d3070e0d621c0c42b08ca4eb42708ce282c733bc3368381075212c426095f319e22cac6fa811f02c50ea667b8cf51c06311c31683a919da201467d43a987020ea459583b3880a072cb7243a9829633dc67a872f1c0633ec5e783a90a3602c46fa828509460cdcb66438199ee33ac1d995f307010ece5578ceb16560f342e283b3094e311c0698ffb06e10ece5958aaf19d633d4256807d076633da1e6cb2b19ee33ec39183cd1116517c62343cd955e33ac67b8cfb0e46217441f884b263a33d41e6874719e62eec5e7842b08fa252467843d1867203821e6cced155e33dc67d8bcf286a311a1d4c3a919e90ece1e980d3188d0ea65578cfb0a361c246234381988e2f3c67a8aaf19f650bc42e888b0a361cbc06982a328be0e3c01843758036009484981f9299d0dc60a58cf11bea04bc13d436b803a00b493b837527950d960a888b8866b04c42a6431d86120f3218cc2ff0631074e03681d2854b0dec8744285802e4b42055c5f9015509ee0f6916084cf0f5c5ff426585fe13fa11ac02d0da106fe3c4933483731c840df419f9efe07f20a2c61316dd03860cf93b90029028618981b8808f0c5414d829d01c1005e017800f002e168412383d1028a59b41ff893f0806122417a8047049a187c132822b0852266ca6b8267056e028200bc017049e0bd4115821707a2188430f81450912011c1eb8609133608d4395807f05b645b480885bd1f423a54317846e802f08ac13d8017028a12241524017808e)) (q (ReplayFast.packedGroup 6 0x84c0148e68820306540aa86c5128e1c8c1eb863115ea04040bf852b068a378c56b41a5964e29ac4a3806b02aa18c43168723034a02c4414822d260a4bc444286450b8a2b3c19b834500565bca0d2c0d303ae03a20aaca25138e565a035c2db164e251c24a862d14d6034c3188af5034a096c116902902aa02c40358181169236a4700830128d5069631680d30f7e4bc43b588851c6a356495d831b16e10556593830900460942035c62d01a60c5422780e90ec61dac978888f1d62356414c8d551a86249c6af4061ab6a0052011c00f00d60554127824d0b3e091cb77809b005e010427d80150046018400b86090456367403b81a5038e080c520828b05de108c14f9322840701fc3188b63283e145a0d2d5e90aba52b4382921108fe5bcc1458b7f126901ae2cf802300c2093400b95f32de6005c01196f50e0a167c0aa95f3295a4c3c381806103f204dc12682472dde00bc04d80150516029c178893514aa0f5c293806b2bbe080a0aac023002e1554382855703925994897809b00c20934017859f049e005413396f3051652b415c848306b60cf46ce95b48137008c00b824d066e52c449f819d148205cc01794852cca0a1c214828301ae2bea011c24d04fe093c12380290046055415b81a504060f5c04d42038846167c9858668834b168410140238052091c1278155049a0adc1268029049e09fc304807f00ee1c8c01185a1290a59b4214822b1512085c3178bb880471a6400a88010cca026c01183d70b4a086c9f3415584fe00a4a8084790052026c01194ef29aa08aa07ac01329ee4e347d3801527d60fec1eb90e510e21fd43d58245049642bc86494fd04a642d201eceb1112653e2009d4b108ce004c01e83370e6600ac1fb83d701ea3e9c7f585950bda4c6207ad4b108ce014404f8013007a0cdc399802b005e0fdc1eb8401007e43bc1aa90e4807b22ec879401388ce0fdc20094b106b2004c125803d1fea3fc47cb8feb11d63f1a01ec24b00260d64a49837b00a2027c017846707ee0f5c20094b1007a426c91b920b231a055ca32403d81e6055401e892f212e234490340f3a0f646a4468915e807b1b8c0aa401386b2092c01790f108ce4a3c1fb90e50bda014404f90e31f4e1004877906b29260dec1eb90c9034a42fc0ab88db007a1d3400980f301ea4a541db90b529a643aa1acd49306f6014404f802f066e119c1fb83d7080252c40158155251e43bc8728fa706ab43c4871808d2cb643bc39d9295290611749f890eb09aa52ec94241558162055490f92371fea482c8c6808d0b56017c74c88b30422519434f81ed0f2a1e5c39d873f1f121744948841323f505567b085ed0bde05521a7c227042507769ef907a807b00f408b81dd1c6d0d2e162832e864f0a84aeb430782e6046ca6740958736576a03bc07717020c2c6eb95f300ee2e046c7809500fe2b9416d8d09193a0c6c17c8306812b363c572807f11aa1fb444580951206327204ac5c51b1e2b9403f88d50fce4bc4572807f064e08aa03bc09500ee052c70f91d31726342219ad2f12c59025603b8ae503da052c03f8d73182a363c8e9829f2dc21fac3f787e70ef24bc419a81131b9604bc24881a92b5d01de572807f1b1e23543f6888b0fce4bc4398830f069607b450e8a1b1f7a01dc0a98c15193a18b4069943907b602540a785ef28e10d2e6c7834b1bba01fc64e862d15ca23543f392f11126085c3f588991cfe372c99a86a71a9d0d2e572807f11aa1fac3bc81ed0616375c8c384b71b960b340898c14866b2b9403f9335064f085cb168c9c83531e140bf81a900690c2e2a3810900fe1cbc57281f5143a286c6c793bd05f20a7c19a8c9c860750bc42e888b24ca146c391862b01aa4f441ac8e6b117e58ac05b906e85a7168c72142aba1c2450472391f0850f155ca04855484eb00ec7a2424981a607b412442419a56184c6934145828a2dca11dc34109ea0fcc1a7422f85f226b45f741a790e659da000c347068a0fcc00041a1a2ea430c8cb85852061060e1d088f100fd05668c381591f7905d614594bc827306843b9875f24fe045a085c02f029646f48b2907b051e433c32c894d0f2a4a5408593cb04263f1c028967d28ca40e41eb91af0b82492c4e184112cea17a476b91b4821700bc8de894d0f3a1d4c8d18453089a47148e1810b25b246bc46d8fc681c74dc48bc40bf87c64d12021c1a30086523a055c6350c0d029e05395f30cd9029e75b81f90236046405f84c502d204e42a8818302ea029c2bd85730b02180434b81a709da02ac4d883cb2896038a0d3c57b0bfa0db41e29389061505d605f8629069605d404d92da82eb060c75b822b27120a940ba4183805202fa09cc0bf005204e405f862902d213140fc8183034e0b6c117828b1e864cb412883031c7108be05f84c505a5069e05f84c50272060c75b828705b60f649d04183869638ec75b9074827302fc31484c506963adc52d8139252e15f42ba85e71d6e023cae28326827302fc314834b14b608c4014828d14062fbca2b813922e63f048604139834e274428240bfa25e07e408d94cf2be60dd48c1834b1d6e090429882db027202fc1f383af13a904e609c8183298a0e8c1a54183873a15dc0bac231011e370403f8adf12b2324209cd6f50e0e1cd409c817506d205cc0c18ec10849060e1e383890cd9) (q (ReplayFast.packedGroup 6 0x13ec2aa407b8fd61de405980cf1a2601e400184c1012e052c0f982070a4201ec685884d096233541668d0c8167025c0678d2f17ba0c0405f87ef01661e1468880bb065502fe6978bdd06021c9cb0380ce816701e40018bdd1a5e025c0a580b31a42149cb0e95370add02ce3f787850602143c6be9112812f000c70d856f012e57cc59d4097812e01e40018e1b0ade130439a80cf01662bcc48f8d13065e587436984fb169e2cd2059d5f30005025e0018e1b0ade57cc59b407b8d3201e406781f30006145c03d8613286e335203dc0cf00f20dec46a8e2b292e264c4cb8103065d01e605f80d10e62033c03c807b00fa025cb0296070fde1dac3f98c4c812f01ec0a58079022202fc059856f019e0344001830117aa0364249806f25c6047a03dc003016615bcaf98079017e03440d580ce80f3044403c80b30ade033c00195f30e8e01ec579891f02e22cd203dc0cf017e01f40688079000602cc2b787470e6201ecb0387eb0fde20f43b587e50fe6000c1618bb118a211f4627407b819e02fc03e80d100f2000c059856f0e8e04440f9830f06022f6425385070d860b0c5d88bd70c5a034cb1887f300f604bc216827f0b9a1d9c3b1827b0482182c41e884507b6043c08a867d08d6137404b8200822302fc059856f019e000caf98b3b00fa2f845f381131f2d01e600180b30ade034403c95f30222316203cc0b30ade03440678079019e312c6898bb08223033c12e8002817f02cc2b780cf01a204440988cff017e2cb40018d090e8e340c4b58bd08263034439880cf0c5607ac32288910fe204c20f5c0bf165a26344c78d090166034439880cf020604c66a29606822301e4624410381aa18ac39881f3061e1fbc3f387ed0ed6208c44588bf083258ac03885ab0c1e182ca0a85d30d7e21bc0c6873b0cfa0d8205fc003016657cc2b740b3819e03440f98103022204c44c68cff0c5603540f5814b17a2351475e8d13262e234c61787ef016e02cc3b587e5104622fc9c584191c6e1d3494a821d0a1e02fa0f5c0cf020604c467f80d10c5626344c781110d321cc40f9830f23622cb446a88dd064a41fcae887e70b96171c3058e7f29061ffc360858f10c904c608180cf01a2059c09881ab9662247cb0241318006034408880cf0b9e040c0f98eb7023e40145ea830126ca313208fc0cf1a2e23645eb41118206033c068800300ee34640b3900516763adc68f41038d32033c06880030822040c03b81670b9e2cec5f0811105f62d441cb81ab111e221468a87e525e23adc3a393051a3e349444a88a88223040c06880cf00ee173c0f9936518b1040e0688731019e040cb0387eb0fda226444581110b9e356437f84a50d45044608180d1019e000c5e88d1319fa1d1c0b88d0282070c045e88301019e034400181670b9e1c2c5a883971112226475b897117ad034633680032be634bc5ee8301019e01fc59b807d0e4e07cc62a80d326ee581a067c067019e07bc55d8abf01a22acc3098a83235a040a068c3d70006019c06781ef02962aec55f8723150646b419087ef0f0a268408f8521075625ac195851702fa2adc366852720e1033e06780032be629a2067c0cf0ade019c6048003235a03444a98aab1d6e0c7c55a40d180ce30248d68abb1562173c9b28a92819f019c541856f157e54dc5344047805e4c4a001c003019e2ec2001d29d052a033c143806703ee15149de8a832602215c978885f10c618b49ad94b50e5e1c241519305112600ec10482d505ae0ccc001804702a21a7416587d31e75033e1438515019e0a1c0f582952602019c9de93cf05f246b44d989af0262282a067c28718b24f3c0334007879e033c068800702221cf41bd83d0852b0a5403342978176146214ac2871a5e4f3c5ee42879572349c72880670636314a133c6c502fe0c44133829d052e0714a8f42678d8a0c441b182670fc20a5475f4283a1f656d48fb426783ce23b2120c839108a28ba0b8c50f169d00260b891ad02e20be4033800f03e6166403384c10d322cec4268ce1057e3a24a1c8e2b001212c468c417180ce18b40b880d32c1a51ac30980bb17c105c65348abf03de184c376407980ce1cc403c95f300ce07cc06987310c5a09040b895b12692223c42f8be10a222f6a120cd0f1a2a4f3c11841718c26090433f8be080f3034c316807904ba099c0b891dd0482343a133c06703da09fc6828cfd100a01da12ec07903da034c31682f500ce099c13f8d0904ba33f213fce3520a656c2133c0670e6201e434c80d302e238d43b1926525e21fb416193052c0e3ff4004c6130012347a03cc32f0c5a019c0f982f5167601e412ed60d05f21662129c333109d086e1698e6e839f2b5453b82c515d50696020909b0b0a0052080c015212211346a44031928e18b453580d3062a055401887630ed64bc44478eb10c8a063414d869d1a8500c653581ed01a6251c71a80eb05b6057c0078031039e080c2cc88f5034a0402023c62d01a60c5402382d8829f2bd431889470c5a29ac069831512b22dc459f890f1216086c33d85f702fa14e493287bd0c1603a407580b7029d086e4a3862d14d60c545b88b3f0cf60b62101c213164e12545358155128e2bd4069862d05f21c8c18481950d8a05fc101821b0452503a10dc315096a0e64115821704ba1efc3de878506fe1bd44354203959e) (ReplayFast.packedGroup 6 0x18fa0c4cbb50312062c5884189952e31e463e8c6d1a2631c418081e7031231ec0c08c77022a31d4293874712e631ccb028c6e831731f463681892a6e31ea0c4c18918ee31f45da93cf18d9062663e8bb518da2a5c75e87eb0fde1de43b5818918de57cc06c8b1083132a5c63c8c6d1a2631c439a81f309821b4c08a8c7481db028466640078a2a1cbc1eb80bb01da001c14b4181830202846478ccb12262c9425089612b4e0b040018c6b1792061e17c82fb060a31f20c2d62510b21e0428a8d29095e03941b24181955202860508a8101422a9c54c830109424cf2050c0a1178e2f145db830f03ea1c9425088e70a2656b4ad3821f2c46215c34e86dd0c760632050c0a1279e322a050c181279e323405084ab0b9e588a050d3cf0a364d5442c8883030a000c6368309011e151c0c3935510ae211442d883d191a217c0fa87250942087cb1186dd0c76028462d9449142232140388c86830f005c94691bb07e610043c541858a361c9436282ff0dd106069e78c8b0a3607d4309821e829f2c945788d13065d052617e960482830e24001411f9482019a07fc0ff00a6047208ac3010a422bf207ec61300ed03ee0af9138806300c40a740f583960452044d093045609c4034953f00061cdc03cd4490d2a0222034c22b2a7e000c9f884cf099a01a42939351159e4e64508837327b2539427c406980d2091c116822b01ea13ec244810d00f2052cac584cf06f614c41eb80fd023e052407d82c5217e56dcada87eb1066116a07dc14b099a0524ac580fb1bf631046668aef025e050207dc65b0296085c00186c312d62a3c5e3943901f612cc57a81890cea54745fa41498296061c4b581e51879047e08f81e51bfd047e0a482c5023e38020a4cfbd217e172402d92c1025e50e4659411f82960b140e78cbf186a08fc98240fd80f2562c123822d000608ac10b80f5021a03f46d38ad517fa321c6d48dab1b3e034c4f295290c5a1ca433c812f1aca34f4259830d04da1af4ac740fd89f6043407e8db12a6a368207ec10d09f603f410b862d04b21eec41e811f1b6a5af46d2411f821a13ec0a584cd01fa18b4298958b01f606ec0c0818503722fea07ecc852a6a323207dc6c30e4615442a990932a7e085c27d80030c5a12cc12c86750f7e1f9427183a70816014c0d380fd130a1c6203cc069045603d403c80fb15f22dcc5b48b7116262dbc5b587230a1503ee033822d042e03ec58e8b031746034c11f825680f3091c001822b01ea05ac08d8119014a3ab4110852d0986047c03c91ed046d03ee123822d042e13ec001953f0c6213342a985510a6203ec1d3840b00a6069c07e956525ea1c6207dc0fb038606ec0a484e309be10b45ce41499096213c3de87f104ae560c49b40fb8cb603ec0d58b0115e22c2433c84b3160d03ee03386fb0d862c2c59280d3031501a6123800327e208ac07a81c903b205a407d806909b254fc26781491002437c1bd829105660abc9cc8f4327d20b3c563908b07ae13a20d5c0670e9621840c082531649062e0c0830c830b300c6468db11b522b6c0a0c18101a618b418640f5805e0914001822b030a54240c5814106f603d20c3cbad1b6607947024141aa1203ec849804f2b5657241fd93eb0006522491185531e2219dc0a09673099d061611593eb018e013c009800302324a0471d80f5a7d60f5c009806101e905f600b825100061334296953f05161ad4358968901135594044417b866e00aa0b8d12d2b6a42c20a9d0df034256d493e916881170cdc045414d896e13049c48212828354fc0278f77044d04c600a9299089a3bc208fc02f022a38ec1158cdd00060a2c4b14115815a06d2067cad115862a2415f80ce81b3044c06c406f8e46184c291806e8223122c3bf410fa7622a6207bc309000503c6718807a81d718ac93c40dd81ca0f6c0a680f108c103660f68fb9025103460118ff4819f044c0b285c9025e2ba205bc4c1141902ce3cf8a2a813321cc3328736812f40748268f8f26e101ee147800280f357cc26182da80e319e42478a6280df210c44788af26f1019e53f8a6514de0c040338a770c622bf40338a7714ca143c53f406794f629fc3918a670c5a134c53288cb119a019c53c800314de18c41808ebd1dfa4d943f787e70c1e184c305882325e21f64197874714ea03749f093e5045a0264814878f14da1afc270864b05bd019e53f8a65279e29ba004c50701ee2282001c0670cda01e4001807b0fde1dac067809703e613045f38009038603ac0a6815321290026037800300f6002403c873509821b4c06780b307ae1fbc3b587e70e62025c0f9830f00e224b44988bd9016e0f6c0698bb0816f07cc0de8185030e3f3c0a080ea80e301bc001807b001201e439a84c10da62f9c06787ef0f0a1fac3bc809703e6034469289a306020eac089832b02f605f40b080b700e23a0483540d180de000c03d80792c3a13ec3f787850fd61de43f38097019e07cc187818107b6044c2ce8d2880df000c03c807b00121cd426086d30fde1f943f5883d012e052c15f82c302de01bc66b847d19b101ee0598731019e025c03c800311aa581c7c982bf0982213418b40098cda000c0598097029601e403d8ffd00122d4203dc7ef019e01e4001807b17c2345405fd43d142501ee03c800309821cd406780b303e601ec11886130a2e))))) (q (q (q (ReplayFast.packedGroup 6 0x3cc24f84d310ba499442d883d0ef24f3c06c8c6b164a1dfc65c8165adda12fc3319473261a0e6c1794163835603ca004c0f300122ee49e7830a82932e4c00140f3800605245e181650cce06a40e780f31d7a1fa444187ef0ed61fac3bc8009192e0c04b028cad02c632940f98521022a03640998cbb163e06241dd821f0612064c0e4968705ce0c720b2c1a9039e03cc75e87e911061fbc3f28009192e0c04b028cad02c632940b28b1f097e32d4761852119760eec099818906125a1a0b2c1a901e63af43f7876b0fd61de400480d9192d05260d48163039e0524118818d091213140b2814e831b06a40e780f302c605241188ebd0fce1f6418087350cca199c1318269031a4f340c48c3b06122e4c11e81c718be448410f82bf029d0636131866704d2058c0048c910352073c07983012c0a327c1508ebd0fde1f940f9822d24f64e1c65183b9078a1c7405586890c12145c27d939e829303cc0d381bd029207040c64149837a073c0d480f300122ee40e081890292070a0dec1a7039e06a407980090e62122425b816517722efcb17849317662e4c0e14165835207cc07980091d7a044c1d581650fd606ec0bf82bf0ef206240948b9318b9069e0e781a903e603cc00481bd098a2bc458a8115060258140d38b1c837b06f40e0c73504c6199c18e81c72bd106f60d480f30312230416187ef0fca57ccb328b1b0a4e5a7c58e41a981e62a8c00181a92be6019a0d4ca8100122a6ca6e82bf152a2e4c0c6c9690311058e0798163039e2a0430981e90409058e07981cf1a262f0c0e780f31a2600245dc80f3039e344c0f987310afe0bf45a8818917262ecc0f28af1098a07e410f4135804648aa079c0f30012073c5548cc700ee07cc9bd95f30fd61fbc59287790ed603645e440f38012073c3988aa9198e01dcaf98b2516a22f2417d81891726079463540bf977a4f3c6584009801202fc2f280f3026a06ac0b1818d279e000c98990d515e2128c0de418d82c604d40d58009039e2c942518961057e000c5c98c6a82c702fc09a81ab01e600242f296e5260e4c4c179828b16a2080209ac0f302c600240e78135163e053c39a8b2501e600240f986d315e2045458e4135801217940e78003026a1bcc33a818d057e04b446a87eb0fa24eac115418d81e617947fd884d017e31ac630849123720c045d9413581e602fc663813502b20afc0ab8c651286062417e8fc6826b02fc66385e501e6073c00481f306f61a64398830f026a32d42489187057e31944a181890d8a0bf44608daf237a5bc43f3863b0c7216a40c64135817e331c0798135057e31944a192ad03120a2c19d41358bca199c83c822b02ea258c1d140f38006131c26084890012073c0798cc7164a06ac4b08b93038103ce25d84c70982073c00481f3017e17940078135163e32d4097822b042e07ac632894303120bf44608fc70fde1fa444194cb01e6055c0d48bc281e73f1c244837b0e62073452490b922ce04341c980f283d70afc12a87cf11a904d600481cf0912589442d87d1107a02fc0d584bb098e17945c9822b042e06f45878b1b026a1a0c08882ad10ce2c720ded3cf039e258415f8bb2801300245518161837a2aa2004c00309821cd405f8aa90bca199c7fd837904c643fc54f8009152e1e847dd819301622a044938aa08013073c36282fd00122a843698a81153a07a43098dae817f073c39882f9017e2aa40018309051a2a040c496e502fe1b147528066817f08240e7873105f2581c3f5877903e607ac39a84c1109a02fc10e82372be6053c1038003057e04b40b081cd051a03ea11bc20905f2073c39896070fd2220c0f584c1288607cc39a884d017e08743698bc12c3a13ec39a936309821b4c10481cf0e620be4b0387ef0f0a1fac3bc81f30bca045458e8113057e255c166818919660c241d289a71291087662f8bb30da6045463141eb83d608240e7873105f2581c3f7878503e62f0c29083b3163e044c4ab80f7031108260e7873105f2581c3f7878503d6331c39a84c1017e2f24655961d0da64d8c27d8cc1164a044c88941eb85f207ac100cec50a2614545e441eb95520be424b4103820603aa05fc1cf03e602fc5e48613287a145a05fc1cf0e62581c05f87ee839f332c0e78bc483cb129cb1741cf83ca2c8418081cf2882330a0e7c1e51642073c63382bf254e1fac3bc8aa503d6129c77f41eb83ca2c840e78c67057e2a9403f9537040233240f58ca6839f0c040e793af1985073e75e87ef0f0a1fac3bc8301154a07cc1048cc90d161bcc0e7807e84130794a9b8b2083cb0824633821d01da330c4a9807f03ca2f12104c209076608240768cc919860b0426191871d6e123c65b420980fe08741048cc8843b57cc10e421f812a0c1a10ecbc5279e330a104ca311789080628e83010176530495341eb89821cd43938aa503e64d8c3698bc5164232f41808113124107966648ebd0fd2220c55281f3022a0c645188cbd18f2319c0ecca110005073e6658aa52be62c8408986f5037604a20e1c1c317821d1c5de41c3831223043f4888305fa510a0d5c1890356323c5e48aa905f644aa0d5c18903564e9c5e241ab83121b140e181ab176e0bfc28d942f10b2220c98841ab8a2606aa0e1ca99037b4f3c54041ab85fa3b12076c18101d9069e3a38b18831722b444588ab1132) (ReplayFast.packedGroup 6 0x3c261809d091e32140028040813b130c91840878a3a0ce4a4f84a508b620cc40c407d801201f4260884d1c1101f6001800718fe027403e800700e2023c0048c8f19162a645db8b13057607e4262821f031101f64048777000e2a64038808f009a00240f6807d094e04a41c880d9024e0d4c0438c84813b027427d800718fe01c40478191102e043c1f8409d800e31fc0048a99009a1564589807d013a321424d80d90eee1dec40b88311016001c63f8a9900e2023c0c8804d191e259428e833907e20e4422b83ed016202e405a8357086259f41d38e811dc102761be800880e3002400380bf00e232142478491013901c6003807118fe002405f80df162612a410a8c8c81bf001c0388c7f0242002205fc009000e01c463f83d7009a323c05f84b5212a27cc01540bf800e2edc003800900e2013464785210142321c293909702f6500a050c007191e1484642804d1d8610b4a2a884880e301340038009191e322c0508071191a02fc6428971113a225c3f2883511062edc2908ec3063211646438189085654aa06cc1ed00fa51fa05fc071017e3adc00440bf800e2a645db81e7191632340268c8f1626000c30e8c5b28924ab48ac818880e3001c004807105863212038c0071532028405f8b1303da00240268071191d02feaf980088143002400384a5094e027664695f3162501c609781290eea21140388c830e8e321c7618bb680e303543be404d800e0024647810d00e2323439a804d013a2c4c9b184c50ab223a446f800318fe07042938c5b190a0624643848d0fa90136004800700e2323439a810d0322028463f800f0bca1304af9884d1626000c333815904c63b440ad804c8143001c047833906f6043c0704071800e322c6478723014231fc2e784a500e20644047818b0a3a1b9437c86fb2bdd01c600380a118fe00246478c8b013a2edc58980bf0a4212e40018c8512e2227444b88410fca220c0388319190e06242938309140d0276003809c817f001c0868173162502860868009000e2edc08996a7162502760898bb68013002404e80f703550276003800901b2027454c80b10e4a2edc05080bf1625028606c8009000e2edca17885b107a028404e8003035609140038b9318b640a494d8c872dda03ca04ec00901b203ac00481ab0012036405080df0e4a001c076810d15322c4c62d809d18fe17940f8885b107a08aca6b810324a65a22081c007190e51cc0888c8509765a62076c00901b2037c39280071532322c5898c5b062604b40768bb681e7044464240ed8946044c05f932b20f6066c0c240df801203640508699002e001c0a581ab1532322c0fa8bb7000609441818c8301be29f403d866705d20b84375817281bf001c0508bb70356046c08c80df01da12fc0b5882d190a064c4528c8681db0e6c983866702ea0bca075c0a1029206aa06cc007191d02fe28a8113079d00266448007800e036400480d90006001c05f818117862a8c0f98ebd06021fa444180eb022a148418c8cbb031228441848c6505824592075c0d90006001c05f8181039e2f0c75e87e911060c0427d813303120c243f587d101da14b4508968918ca097c1608a31054e3ef41c290b881b303ac0768007199a2f1c18080d881d7073c07981030286123c07581f92b722efc54f81e91a26045465082dd196503ae07580f2828703cc0a180eb81da019c0f981cf0e622bc40a78ebd022a03aa0a1c0f3039e130c4a9918705822a545d981f31a26045462f82dd18c5040e07981cf02860584081906d0d52227c3f883c28207058407980ed162a2a6c1648f6b020619ec62e416181da12942478b151d6e32520a1c0ed000e050c24484a5162a460c16d4143858203cc00381cf02c20b6c2e781431765058607980ed039e058458a85cf15e2050e3988ebd0602050a0b0c10301e5050e3f587e91132220c35186f911c1040e0818a8102863af2081c00302c223040814161839e1cc43f587ed1132222c0a18bb90b9e58820a1c7e91106000c18c810382860622079c0ed0006073c3988b25155207cc5e480f300ee173c252906d058231ac0c3937b262e1fac37f88990d4503ce0768b2503f2130c4a995b918d632e4160848f230d03b607680f31552001c6668167193a0b142548e7f298e32e2079c0ed000e0022076c00701da03cc05f9537178503ce0e780f303de001c0b08ebd1a2654dc089811507561fac3f68ca912f225ec65f81bb0ef2222c3a38129020632ba0b0c0f302c20b140b384a91cfe461c5dc84b5177d05860038bc681e7001c5539537150103ae58e87470a4e4eec58c40d9800e073c5538bc7199a07cc6898ca901b232bc3a38115197d036639896070fda222c3f788230ed607cc46996cb0a6a22fc17180ea817f03b4662400981da331a003c0f3000e00242898bc8801303cc28a800781e6058406c80f303ee073c004930110c61fc42a381631d8a235417c8b511726001c5d98bc1057e064c9ff8af1280e0d0c11594d711f62efc503968726ce02fc299400782c62e4c0e780f300124f3c4c1897f18d6330415f819327fe2c94a0383430456535c00388fb195632e4b439367017f0eec05f40d981e607dc0e7930110b2220c0b1800317260c2406c8aa90dde2a0206cc00901e6127c269885b107a058c0e7873101b22ecc3bf962f177e059457840d98012)) (q (ReplayFast.packedGroup 6 0x4f4c36591228127007c00985950052122401f8213041a1e5c39f87950e76085c0ff907901de4264846835d1f1239d44d5805f267e51742d5948102ba054406a846d0f7e3ac40024025844e015c01294250716052c101896c80cb4f2c00d85a3000619a47a18711218d010e02182da803f00741bd85950052084c00f948913ea0ad40ab801d0052084c1bd967d291227d400184fb2796006c244803f041a1e6c3eb807b05f2019434c80db00ea0b2c033932505220c2411380051e220c6c5d24065a796006c2d18a551e861c44113401f80260decb3e840d2796007c01482130006019404a86b50d6218040fe85bb0b8211cc0494095803a0dec0328213291200a48828093abb2112c47b4065803a0dec014821329120ad2021cf430e2100ee94c81a4805b00bc84c40279f6201047cb80431fe10076001801d004e003c04d402785160a2401d801d0512168c0168fbd0126461c07d907902e600bc11582170156535c0138ea104e602541288065045a0894131854b0e3e0bac05140ab803a00bc049931321fe0a242d1802d1f7a461c07d907902e608ac10b82af02de1f741b782eb0e3e028c1168251248a53b2051c00500ce034c12b94470f7e4bc442f87e706462dbc2289354812700744078289003a004c017822b0b462b5c043c251064e021a01dc1b5003900e62d196f2805b00744078289003a06d400e828901260a2c01689bf005e08aca6b940f005e199c75086992cfa0f5c801820d0f3a400c5208041179a04e41ae402d803a00bc049828b0cce08ac1448039004f00bc07894d7005a009c75086c904a100e6049802f051605cc33382890d3208ac002829104420ac4157816f06de07ec01d8985007208343cd87d70596233c3e3811481270a2400e802f0456004c1288327101e021e12886eb033e0ba4301822327d200b4078403d8c5a00f203ec937058a1f9c62b81e080d701fc571831b1b190196083831d1c29007600e805d8516000a01dc87f27910076088802f0006007410994d7000a00ec47883a1030618b402e806514aa0b6c1138fbd20f209dc02b80e112b5019632c854b0036009401381c1041501760b9863100ee0174467810f2be22014ada405da83e03b201dc213007601740fc84c514aa1f7a02ec02f002e437c001801d0426535c01d814b000a017452a822700ae0194a128fbd159e0b6a032c02f1c7501760889143263e122410980030d321ac433384bf087e01f408a8019063a14b423485a5057a017201dc111005e000c00e821329ae1964002803b010e2954119822700d60054ada83d729a209440328553114501ae1bd806a810f18c42448111005e000c1098217062a1a6433384c1058610fc71d8b4100ee01fc316807d053e507c06780d311261efc97881c5110a05e4231831d2b6a169431c85bd03be422203ecfc720f646f49ee9199089a46aa035c00502465334035807c807700bc001801d0426535c002803b159e134201dc11122861224109800300961a643588e3b0076045400c852d0cc611a4176919526e248ea00cc27300320c9c964403b802e23f43cb873f1f8e41ec8de91bf27ba157c8cc915d007656d40ab8144803b00bc00e826d04be0e940b98d9d148200da030c0151c5e1d5c098401d822200bc10982b1003a486c00b87a903c6088c13680052286021c08180930f1a14cc03080ab0162028c07991c9020102ae00b825129ca044a049c017018e3d0412840878222450c01781d1019202c43c6853300c203cc085889b0241018600b81fd0c02044a00ec11104da0074123824529ca102c22f80931fc6032a00ec061000a0444109826d0cb2007408186310466094405880c7014603cc049401d80c200140888213056209bc136802f04be007402a80c9049e02c4318821311fa1e6c3eb829101e63f1c83d8207010e36ec0ab806705960b1c3968ef2810f14cc05581d3073e021a079cbf31afe03cc54241218d7241ea08acbf3150a0cc45f841019c264a8a055c533010e0e7c96c80ab13f63d1a055c093020208ba049d07b23a2081a043c0871f8e41ecae1803702ae457a030c21304460184193819e80c30444109822303fa0ac435a86010bea0abc110826f04da00bc32c82510126040c43f806103f5024e0fe86b50bea09443008699042600bc064809303624054055811500c30b0c7378cdd0202018208ac78d25f902ae10981b1005e14cc2608553054a06cc0808422812707f435a86010bea199c15080ab069a0d0404981139a3a4b7a076c07f16c603b403341118512000a087c0e11f7a3f640ad8f9482070ac419f40f381a603a439481d681db0c6c00240eb927214d479840e1a0ee56fa06fce3b00c1036600a81a52b6a114c72e40bfa3ee1a848fe403185f200c205cc34b011d02861bd83d700c10276262854a810f0a7c03ecd7f150a2fcc2eb826080e307e439a84c511d2199c9868137008e43fc07887010f4100c64a38155032a29ac39186c5063600c202ec63908a901361a4833e8077569c18d8a3e8013075400140078c5a034cb9882a30e124d54305803b10ae4bc4758825b00ba40343d98082800b001c5db807d000e01c40478c8f191a00142548a99191619b402681ed024a316c15d8189289228440508c86800b001c038808f0012323c03e8c8d153206440268bb7162602ec0fc808718fe) (q (ReplayFast.packedGroup 6 0x1e743a987950e76007c8cb8591232e45fc24e9186807b38dc7c493712906039c07289ab02a218ac0548642804b00fc017822b041a1e5c39f82170022014c00f800523da027c1bd9237241648842c8945d25664dc200fc01f007e4344008801d0426009401e804f00ae0f5c973802f07be0d9ca44819d10aa50a202bc01f004a0254109801104520e94ada819c807b009400e80610426007c01f90d10f361f5c2ca8251005e367401e83d71e9a264481583df0d42057ca6c8e990596015c2d28a0e807b007c012821306ce007c0308025003a00bc6ce95b5000a0c541098217007e43443ce87530b2a0044086807f291218b401e81530f7e1ef43b5807300de020c04991f51db2475a049c63d13560dfa041c5eb0dba3d82037d1bd03b609d48cc4025802201bc027802507ae36b2037c01d00c2007c128802507ae3d3496d4025804a01ba039d03d208e4cfc06982c901d1009600e80290426007c1bd802480df56d400f801480cf03f403f4061802200b61468002803f004400e802d003e022c00181d5005e08ac1d1940f12c60a449f8801d22aa1d24914403b81820b2a00fc01f005a0044017822b066e06741d185c1042e00fc00190d10f2e1cfc3ce8753003a001418a940f12c600ac03993510b4618f431d803d07ae1ef47b085650bd217ac31c81fd0a120dfc0d6869d230d00b6008801d005a007c045935107ae000c0ea8393005e08ac10b8337007e43443ca873b000a00ac9048f6100be15942f68f6f06bd00b6008802d07ae4d42016c01f005e08ac01f90d1042e0cdc3cc887d0f2a1cec008819d00560e4c75986191ec218f42b285ed0bd618e400284b32bea1a747c49178803f02b4008c03f003a01ec17c8213041a1e743b98753003e05cc016803b00ce01bc0088a3d010600340498061022e02ec11485de8127007c016806f147a0044ada802f23f901be00f802d007e0074109820d0f3a1d4c03d802f0b4600448cb90a92482111c76c923d08a2485432b92430b8209a41ee8f43048653b2008c01f005a004401dc0fb1391004600f802d007616440b9803f003a08343cb873f0f3a1d4c03d82f903fe019c041800b00220184a4e81e700de065c8c692311ee20374350964d0fce4df403a406f807e0074106879d0ea6007c016803b010605cc0338591293a079c02d8059001a1e5c39f879502ee01ec17c806f08a2092c8128e6720660aa42b1817f04d501be125906280c300b484d403b871e48c2016c01f005a00ec0b9806100ce165401f8003003a08343ce875300f60be404980950106016402d949d03ce028c05d851f0612051418782a902fe2d740378b60814700fc106879d012a1fe421c8014812b00bc6ce40938122019c109832f0126092c2ca803f041a1e743a98083293a079c02d80591c6e00bc3ca9295245e3da40208451032e48cc1f283f3104203ac90e409386f600bc00e80328123019c17c800306120514318800506362c1c5d68b5d0176148c393826480c303ec0ab91868077171400f801d00f600ec6ce824b01b100ee016801f00760f5c233801f005a00ec0b9803f041a1e743a980611482165401f80670106527405d804080c30f5cb6d403b803a16540b9803f041a1e5c39f879b0fae1e743a98795252a01ec17c8a4128ca019c197803b0106016402d949d0782079c2ca803f032e068c03080911c1e1a84b2681c500ea1fbc9be40919dee46241d883f3104a03ac8c040619eb648b41d883f3104a03ac90c403b8b8a0074109837b0067522406b402d805a007403d85c50066092c01d4033803e01841eb8467003e01840198173007e0074106879d0ea601ec17c8a41010a00140a2804101760c6c5834061807e41e401989ab0b2a007410687970e7e1e743af87530f2a05dc03d82f903fe425452090731cea536435085632c9a02140058011001a016402d8e9900ea189c135863d0aca07cca358f6111da030a019c38f2129007e109803f041a1e743fc801f0122024c19b802900c200ccb5c4061803a092c03d403380c20244019844d042600fc106879d0ff2007c04983d70b2e0cdc91c92db2bce51b4672949d017614c4272906080670cdc0194093866e00a475a8eaf06f6031450f8757089a48f2048c01500c2007c00e8029007e084c106879d0ea6463491b88db00fa482a030d09b003f007c03083e9003a0f0403d4061803e0cdc01f820d0f3a1fe475a803386f600a40308212803f007c00a4025a91238ea00fc01f0b2a00a401286990d62024c04880332dca028c1c980948147007434c8489007e000c106879b0fae01ec0ab8ce51cc201d41658059293a0a446bd82f90612001499e8d571a962d6c316873104cd025601f80e32315024634c807700fe1c8c01f8003003a084c106879d0ea6085c03d82f90612001401e87bf0f724bc43b588830fce02540ab80911cc1025603f936915a22fdc6b082c901a603a40d181328127007434c8029042600fc84c9371211a01f61c99488804b007c03283930126019400e80130b461654014803f0006084c106879b0fae1e540bb821700f60be41218309000a0084882866914aa3d0c1a386490ca602540ab8ce5004a3984148833f076a1424a4e81e707fa0b2c16383bf00f90256324803f041a1e540bb801d012a0a441fe913a812b004c1068795003a089c02b80ef22f2) (ReplayFast.packedGroup 6 0x14c08e8a5500610056013801100020e94122822b0746503c2e081b50016014c86480151f7655ec2d1827904d100c67a18234804f009c1d2402b80163f1c0af90cc804f000441480510456252c1d180bd0b82119c2d18034802b4ae401e4011800600541158001004e05a40b5811b02320044018887f005500c608c811b02d605a41158829014a00ae940839e8023130c00585a3219200142448669022a4ffc2968010804f001400a80010986122400681b5159e26fc08a4015874a000c0b9822b0516168c9a883a3281e009c09d40018002005425d84c1098e000c115824b005654fc0458acf00824e6448e828500c500ae0008003002a092c25d822b00560154567939926fe34ec1e4891c8057400c34c839300530104010c00b1f4e43c483590e3011a525200ac0010006306400a824b05120a3401f822a802b02dca074001801601240018289051a08ac10b82f906f60c241258243000a000401086311f7e0e7c020813b0052102c9b6841d1402041413e80148053023c05c893715ce37ac19a87e6804308acb5384bd27320a140154001800a0a24146822b042e00842d183471e8619a4020802900620ed40008279074e0efc0058fa720d6246c7b7815715fd00a652a91050b465a9c98f823b0a5a00a2024c049074900fe1d1803f005501268828003051a002c876906b088e43aa022c00b1f7a42f472490ba806300c4002402b8a6600aa020c00b217d00f600590ec8077002c7df402b801643bc020906b04722542014c00b20d643ac22590ee8047103c19e8230803f002c878401da83e4d7c2e792ba802311a4877400da192002e005824f0019002e00880230016084c01583668017084c00e94890022003400e801f00f6013c9738011001600bc011802b25c200a2015c011001a007400f93eb00f5008e233800c80230044050801107ae0074011802f04565224014c00b1f7a437c478820f2b6a1e5c7ee8fd91fa61cfc1964023803a084ca44801100520f5c06f4011801a000c00e802f00a20fdc115801100da1704a4483450079007e125800c802300bc0068013000600741d1824b03a900360178023001a0dec00f82930f3a1fe400592d71d6a0052006c22b0022003200fc01f26a2007c029800d005608ac2e0806d00060074113948902760d14013803b0cd254fc13c403ba1fe0dac7bb40279d824d341ca401f808a08ac801820d0f2a05dc00e85a3001a00ac2e0806d0016089c4b182910dee009c2a586690c92007c7da4027801a007403d8243008a400c106879d0ebe00ac299800b01a200ec0134045803a0034015807b0456000c01fc5a30b8201b41218227291204ec1a383b507e60d442dc813f013100ae115801d00f90036005800d005639b414988f10f3a1fe401f92d71d6900fe478800b1f7a3f647e98aad1fb900ae015800d066e0e8c0ce403b803a05cc03d800b1f7a024450283eb1f3a056c7fc402b8056001400681730c6208ac10b800b0746047c03f80d31d625c8c3df402b81ae0036006800b25ae037a006c021001a47b41bd8003051a0f5c19b8829000a08b4115821700163ef40688ff301de00ac90093830c7a01142f589ab096500962d184d1220a13247a1813d07050036801820d0f2e1cfc3ce875f0f2a1eac00e807b07ae0cdc0058fbd04860014006837b01a23e5c7f9802701de3f847d88595135613ec75380492916523c316872309cd007eb2783fd1f31003600e807b0486400c106879d0ebe1e540058065001a12dc10d80d11fe63ed47f08fb11fda0ca42d5842e801b0f5c19b800b004e03bc1f98feb0d260342005c023004a084c005800d06ce004600e9488801b00bc00f800b004a00fc86f805704221e743a9806124623d14905400b805e004400583d727d600fc001802521be0034008800b07ae007c00e828d04324b6c7a683bc801b00bc008800b07ae4fac012800b2d7200941cf800b0022007c012803f21be08443ca804d00b2003401d873b00fe482c1728d3129c63e2202cc011003e002c012803f21be08443ca804d001a00ec3cb873f0f3a1d4c39d9067209a025c172896f1c6e3e2434f93f8809b1cec01f801d23fa41248ec805f267e520c05a845d27e201ba01dc02521be007c008810d034249f48bf400d804a007c017837b003a08aca4480c4801700bc005800d003e004401f822b21be08443cd87d7009a016405995b5050645dc05f815f0075016611590df003a092c7778219048a52241bd95b502e2450416882aa809b00fc005800d21be08443cb873f0f3a1d4c3ca873b0162007c06295b522ee47f48ec933f28ba38dc7c4937102ba18ac06a9474801b00440278003005e08ac006806d0b824d442d183f7007b091401ac227018e0132006c013005e1dba005c025007a00bc00f803f003a437c05982112b6a0a0c3ca879d0f2e45dc8a0904923fa057ca6c86a102ee1d4c3af873f010a002c006805900b6157c74c80750ac6039c061826b006a169c44795b0807b00a401e8025003e1f24115801d06f65222037d1410bfe47c201ec489004a00a400f803f03fe437c06282112b6a1e543ce879722ee3cbc82491d923fa1cec3a9873f00be4cfc01e945c804b00448f68025007e00bc115820d0f2a05dc00f801d0746258ca6b93f10522455cb27813480c3490476c921480af00fc10687970e7e)))) (q (q (ReplayFast.packedGroup 5 0xd603b807f00660cc454490d315a100ce5bd95f1007d003e0008025002a1224002806f053e003a00ac001004a122400a8004804b00bc1158033004a0034244800500de0452012c22b004a00cea6b800a804b000c0008062802300042684007a712002a001c02f000e004400181cb00b1001e0178006802f0014000801585f203dc00740078002004403b807f0006052c002822b002a0424016800d053e57c4167800726962a2200ac1f9098a051c04e4011805e00940018049000208ac01a803302d6004400b84c9002a4ab40df807304a100460018025006a00cc0b4816b04560004053801100b608841f08929028100d607a8058806700940028001006608ac0008015053e088403a4033a37a00fc01180318d4201aa012c02d00050066019822a80070094017800300e2005c0b986b500f612fc21f800d0d621224002822b022a01f40378019002639cc02b401180020052001c011004a01ec32c81730466122401a802f000a052c000803100be000a018d0df0456535c71d82db0062019c01c4035836a0096002800105f203dc012802f008a05cc1158489098a12fc9c48034808b04ac0b9822b03f2122425f93890016003a012c1730912004407b82f9000a000401781110426522401280359c76003a018c2db0089003e03f800f1b120cc4568401585b60102008c1f902da486c52a834e801f0bac03f807702124dec99287e9035e35ba001c115001900060178081001e000c000805309764fc426084890456085c00280110d320dec849806d00ba003408a82cf00de402411384690a5a169402a8031002a00d4817887501f101b60fd93f109120434007833700261364006825102fa033408a822d28ae095c2348d5a80a702040018011074a54fc029806d281d0206040800f0002000c115807b00fa004c25d843f098212240028057001a14b408a81d9159d0206007800300022904008800d04c201bca0740119522000e00780110005010e021800280fb021c00140198032000a038c071000501e60db800280eb0bdc00140738102000a037c943000501b648e800280d33754001400b80160a02032c00b1581018e5a6800280c35a4c001405f937e000a02dd34d00050166005938c80af002c8324055801642da028c00b2175013600590c28093046c001403f801642e201cc00b218900d600590f68063002c86e40278016438a011c00b2199005600590fc8023004400080150016009c0188245006a3efc56780232a7e0224034855100f100d60058031048a009c7df8acf137e5394205822f001900c641480b1004e18c40028acf031e002c07990c8804f004c41485a30072) (ReplayFast.packedGroup 4 0x174b60401580161224008807b005e097c00a804d007e41e4000800700ee00140018631053e246400e805f00320c040cc8ad1049234da00ccbf725962f9200ac00b0002004403d825f000e000c16d805f053e077401b40118082001c000800b00060b6c03084ce801700bc005800300220174003800121260054122804f0b86003614f800c802b002c001800f000a00441158217029a1a64000800700fe01e440080010076067400f86ad004d0046016800b801e0b0c005807b087e4614008824f001e0b0c0008213271200bc025869900410046000800b0426085c03d800700fe0014001807900f9002e02586990002093401782130222522401440078022000c00080070016002407f81b4801700bc005802f045600040889488800f00bc115800f00020b0c0034011805e0162007c001000600440078f79007900460018011001f00040018005001e005400c8025005601dc01980350946507a015c00f0002000c002801500320094037829e804b00fc015802480330054007802f000600040068019007201740378a4104c1005617c800f000600140008015004a00b45204015802a003c01780398456535c06b402580fe005e538831b16c500560008003001e005403080af002d005601781110031003e0008003000a12240128015001e)) (q (ReplayFast.packedGroup 3 0x400585a30085002e12680030002044410994890026400c34c802f0041000e00380030016005400b800d230e00fc0008077283e12a448c400d8002001c00b82db001a0054005800500fe18b403b8003005e01749568019053e507c48c9689058a36140dc8d868033008c01891bc802f0034005800f005e084c1ba854a801b002c006827700a1003600a807b0016001c0078001002e0b6c02f80010019005e161843f00c9005601682f900160004003807f000a00460018a41002d002e00080070006002c00a8011003a00fc086848900fe01dc39186311232507c00c8be91a7d007600a800b0002001c16d80030033) (q (ReplayFast.packedGroup 1 0x24003801100fd002e017873502de011c034801b0b7d0026001800123da000c00580010012004c0da8213013601f2005c003000247b40208003000e) (ReplayFast.packedGroup 0 0x800f00060024005800523da06d2002c001000647b417c8001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33697 : (runProg 6 (evenMask 217) (s33697,get4 s33697 0) p33697).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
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
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5927 := (m.poolC false [39] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6141 := (m.poolC false [9, 39] [30] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6633 := (m.poolC false [39, 43] [30] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h78 h82 h84 h86 h88 h92 h104 h106 h122 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33697 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,(R Z6881 u68 68),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4538 u96 96),Z7770,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1968,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2743 113),(R Z5868 u126 126),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3817,(R (R Z7130 u40 40) u104 104),(R Z164 u20 20)⟩,⟨Z1285,(R (R (R Z4753 u72 72) u78 78) u87 87),Z1285,Z1285⟩,⟨Z2237,(R (R Z5455 u87 87) u96 96),Z2237,Z2237⟩,⟨(R u63 Z3035 63),(R Z6172 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4050 u78 78),(R (R Z7325 u40 40) u104 104),(R u65 Z441 65)⟩,⟨Z1516,(R Z4915 u78 78),Z1516,Z1516⟩,⟨Z2351,(R Z5545 u26 26),Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R Z6478 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4366 u87 87) u126 126),(R (R (R Z7660 u40 40) u92 92) u104 104),(R u15 Z622 15)⟩,⟨Z1822,(R Z5020 u126 126),Z1822,Z1822⟩,⟨(R u113 Z2534 113),(R Z5708 u96 96),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,Z6702,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3684,(R (R Z6939 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R u84 Z951 84),Z4598,Z7810,(R u84 Z951 84)⟩,⟨(R Z2024 u104 104),(R Z5163 u78 78),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u86 Z2798 86),(R Z5991 u68 68),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,Z7161,(R u65 Z226 65)⟩,⟨Z1356,(R (R Z4808 u72 72) u87 87),Z1356,Z1356⟩,⟨(R u42 Z2254 42),(R Z5475 u87 87),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3091,(R (R (R Z6206 u40 40) u82 82) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R Z509 u106 106),Z4108,(R Z7423 u92 92),(R Z509 u106 106)⟩,⟨(R Z1630 u24 24),(R (R Z4963 u87 87) u120 120),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u42 Z2367 42),(R (R Z5578 u26 26) u120 120),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3265 63),(R (R Z6544 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,(R Z4402 u26 26),Z7692,Z688⟩,⟨(R Z1868 u68 68),Z5049,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2573 113),(R (R Z5740 u96 96) u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3498,(R (R (R Z6752 u68 68) u82 82) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,(R (R Z6994 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R Z1075 u87 87),Z4688,Z7846,(R Z1075 u87 87)⟩,⟨(R Z2134 u106 106),(R (R Z5192 u78 78) u126 126),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6036 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u22 22),(R Z3894 u72 72),(R (R Z7234 u82 82) u92 92),(R Z271 u22 22)⟩,⟨Z1401,(R (R Z4827 u72 72) u96 96),Z1401,Z1401⟩,⟨Z2285,(R (R Z5502 u87 87) u126 126),Z2285,Z2285⟩,⟨(R u63 Z3126 63),Z6276,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4153 u78 78),Z7595,(R u79 Z551 79)⟩,⟨(R u42 Z1730 42),Z4981,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5605 u96 96) u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3321,Z6588,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z734 15),Z4446,Z7718,(R u15 Z734 15)⟩,⟨Z1905,(R (R Z5097 u78 78) u87 87),Z1905,Z1905⟩,⟨(R u113 Z2636 113),(R Z5760 u126 126),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R (R Z6825 u68 68) u92 92),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3763,Z7025,(R u1 Z102 1)⟩,⟨Z1247,(R (R Z4728 u120 120) u126 126),Z1247,Z1247⟩,⟨Z2197,(R Z5437 u87 87),Z2197,Z2197⟩,⟨(R u113 Z2956 113),Z6088,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4004 u72 72),(R Z7255 u82 82),(R u79 Z344 79)⟩,⟨Z1471,(R (R Z4865 u72 72) u120 120),Z1471,Z1471⟩,⟨Z2318,(R (R Z5520 u26 26) u126 126),Z2318,Z2318⟩,⟨Z3192,Z6418,Z3192,Z3192⟩⟩,⟨⟨Z586,(R Z4324 u87 87),(R Z7637 u92 92),Z586⟩,⟨Z1789,(R Z5001 u126 126),Z1789,Z1789⟩,⟨(R u49 Z2510 49),(R Z5653 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3380,(R (R Z6636 u40 40) u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z757 79),Z4500,Z7746,(R u79 Z757 79)⟩,⟨Z1933,(R (R (R Z5114 u26 26) u78 78) u126 126),Z1933,Z1933⟩,⟨(R u84 Z2688 84),Z5805,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3596,(R (R (R Z6849 u40 40) u68 68) u104 104),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3653,Z6893,(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4546 u96 96),(R (R Z7779 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1972 u104 104),(R Z5149 u78 78),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2753,(R Z5907 u92 92),Z2753,Z2753⟩⟩,⟨⟨Z194,Z3828,Z7134,Z194⟩,⟨(R u122 Z1321 122),(R (R Z4758 u72 72) u78 78),(R u122 Z1321 122),(R u122 Z1321 122)⟩,⟨Z2242,(R (R Z5460 u87 87) u96 96),Z2242,Z2242⟩,⟨(R u127 Z3050 127),(R Z6184 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4072,Z7347,(R u65 Z450 65)⟩,⟨(R u86 Z1531 86),(R Z4919 u78 78),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u42 Z2355 42),(R (R Z5550 u26 26) u126 126),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3251 127),Z6503,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4375 u26 26),(R (R (R Z7669 u40 40) u92 92) u104 104),(R u15 Z634 15)⟩,⟨Z1832,Z5025,Z1832,Z1832⟩,⟨(R u113 Z2538 113),(R Z5713 u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3460,(R Z6721 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3699,(R Z6972 u92 92),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4628,(R (R Z7820 u40 40) u104 104),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2029,(R Z5168 u78 78),Z2029,Z2029⟩,⟨(R u63 Z2811 63),(R Z6000 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,Z7170,(R u65 Z237 65)⟩,⟨Z1364,(R (R (R Z4812 u72 72) u87 87) u126 126),Z1364,Z1364⟩,⟨(R u42 Z2258 42),(R Z5479 u87 87),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R Z3095 u58 58),(R Z6212 u82 82),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4130 u78 78) u87 87),(R (R Z7446 u40 40) u104 104),(R u15 Z513 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z4967 u26 26),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5582 u26 26),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3269 63),Z6552,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z692,(R (R Z4412 u26 26) u120 120),(R (R Z7698 u40 40) u104 104),Z692⟩,⟨Z1873,(R Z5053 u126 126),Z1873,Z1873⟩,⟨(R u49 Z2596 49),(R Z5745 u96 96),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,(R (R Z6758 u68 68) u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,Z6999,(R u1 Z43 1)⟩,⟨(R u86 Z1112 86),(R Z4698 u120 120),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u42 Z2141 42),(R (R Z5421 u26 26) u87 87),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z2912,(R Z6054 u92 92),Z2912,Z2912⟩⟩,⟨⟨(R u86 Z292 86),Z3959,(R (R (R Z7241 u40 40) u82 82) u104 104),(R u86 Z292 86)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4838 u72 72) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2289 u106 106),(R (R Z5506 u87 87) u120 120),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3137 63),Z6307,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z562,(R Z4160 u78 78),(R (R Z7605 u40 40) u104 104),Z562⟩,⟨(R Z1759 u106 106),Z4986,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2476 u40 40),Z5611,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3327,(R (R Z6603 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z743 79),(R Z4458 u120 120),Z7727,(R u79 Z743 79)⟩,⟨Z1913,(R (R (R Z5101 u78 78) u87 87) u126 126),Z1913,Z1913⟩,⟨Z2653,Z5777,Z2653,Z2653⟩,⟨Z3559,(R Z6833 u68 68),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,(R Z7043 u82 82),(R u65 Z128 65)⟩,⟨(R Z1259 u26 26),(R (R Z4737 u26 26) u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2209,(R Z5441 u87 87),Z2209,Z2209⟩,⟨(R (R u122 (R Z3012 u106 106) 122) u126 126),(R Z6102 u82 82),(R (R u122 (R Z3012 u106 106) 122) u126 126),(R (R u122 (R Z3012 u106 106) 122) u126 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4014 u72 72),(R Z7268 u82 82),(R (R Z377 u24 24) u40 40)⟩,⟨Z1491,(R (R Z4893 u72 72) u126 126),Z1491,Z1491⟩,⟨Z2328,(R (R Z5531 u26 26) u126 126),Z2328,Z2328⟩,⟨(R Z3200 u58 58),Z6438,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨Z595,(R Z4332 u87 87),(R Z7643 u92 92),Z595⟩,⟨Z1798,(R Z5006 u96 96),Z1798,Z1798⟩,⟨(R u49 Z2519 49),(R (R Z5660 u96 96) u120 120),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3395,(R (R Z6641 u40 40) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z761 15),(R Z4515 u96 96),(R (R Z7751 u40 40) u104 104),(R u15 Z761 15)⟩,⟨Z1943,(R Z5125 u78 78),Z1943,Z1943⟩,⟨Z2700,(R Z5813 u126 126),Z2700,Z2700⟩,⟨Z3615,(R Z6854 u68 68),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3665,(R (R Z6905 u82 82) u92 92),(R u1 Z11 1)⟩,⟨(R (R Z887 u20 20) u22 22),Z4568,Z7788,(R (R Z887 u20 20) u22 22)⟩,⟨Z1977,(R (R Z5154 u78 78) u120 120),Z1977,Z1977⟩,⟨Z2765,(R Z5954 u68 68),Z2765,Z2765⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R (R Z7145 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1341,(R (R (R Z4767 u72 72) u78 78) u126 126),Z1341,Z1341⟩,⟨(R u42 Z2246 42),(R Z5464 u87 87),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3061 127),(R Z6194 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z466 42),(R Z4080 u96 96),(R (R Z7363 u40 40) u104 104),(R u42 Z466 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4954 u87 87),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u42 Z2359 42),(R (R Z5556 u26 26) u120 120),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3256 127),Z6522,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4384 u26 26),(R Z7679 u92 92),(R u79 Z659 79)⟩,⟨(R Z1840 u40 40),Z5031,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2545 49),(R Z5719 u96 96),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R (R Z6731 u68 68) u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3708,(R Z6979 u92 92),(R u65 Z30 65)⟩,⟨Z1038,(R Z4638 u120 120),(R (R Z7825 u40 40) u104 104),Z1038⟩,⟨(R u42 Z2087 42),(R (R Z5182 u78 78) u126 126),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R u63 Z2824 63),(R Z6006 u68 68),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z247,Z3879,(R Z7200 u82 82),Z247⟩,⟨Z1382,(R (R Z4816 u26 26) u72 72),Z1382,Z1382⟩,⟨Z2262,(R (R Z5487 u87 87) u126 126),Z2262,Z2262⟩,⟨(R u122 Z3100 122),(R Z6248 u92 92),(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4135 u26 26) u78 78),(R (R Z7461 u40 40) u104 104),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4971 u26 26),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R Z5586 u26 26) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3273 63),Z6570,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,(R (R Z4418 u26 26) u126 126),Z7702,Z696⟩,⟨Z1892,(R (R (R Z5088 u26 26) u78 78) u87 87),Z1892,Z1892⟩,⟨(R u49 Z2610 49),(R (R Z5750 u96 96) u120 120),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3522,(R (R (R Z6786 u40 40) u68 68) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,Z7011,(R u65 Z68 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z4708 u126 126),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R u42 Z2149 42),(R (R Z5426 u26 26) u87 87),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R Z2935 u58 58),Z6068,(R Z2935 u58 58),(R Z2935 u58 58)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3978 u72 72) u78 78),(R Z7246 u82 82),(R u15 Z305 15)⟩,⟨Z1452,(R (R Z4849 u72 72) u96 96),Z1452,Z1452⟩,⟨(R Z2294 u106 106),(R (R Z5510 u26 26) u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u127 Z3163 127),Z6318,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z573,(R Z4174 u78 78),(R (R Z7613 u40 40) u104 104),Z573⟩,⟨(R Z1763 u106 106),(R Z4990 u126 126),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2492,Z5623,Z2492,Z2492⟩,⟨Z3353,Z6614,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z747 79),(R Z4466 u126 126),Z7735,(R u79 Z747 79)⟩,⟨Z1920,(R (R Z5105 u26 26) u78 78),Z1920,Z1920⟩,⟨(R Z2670 u20 20),(R Z5782 u126 126),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3575,(R Z6837 u68 68),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z146,Z3794,(R Z7049 u82 82),Z146⟩,⟨Z1265,(R Z4741 u72 72),Z1265,Z1265⟩,⟨Z2217,(R Z5445 u87 87),Z2217,Z2217⟩,⟨(R (R u122 (R Z3016 u106 106) 122) u126 126),Z6136,(R (R u122 (R Z3016 u106 106) 122) u126 126),(R (R u122 (R Z3016 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4030 u72 72),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u1 Z408 1)⟩,⟨Z1495,(R (R Z4906 u78 78) u87 87),Z1495,Z1495⟩,⟨Z2342,(R (R Z5536 u26 26) u96 96),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z6458 u92 92),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z614 u92 92),(R Z4352 u87 87),(R Z7647 u92 92),(R Z614 u92 92)⟩,⟨Z1812,(R Z5010 u96 96),Z1812,Z1812⟩,⟨(R u113 Z2525 113),(R Z5669 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3417,(R (R Z6645 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z765 15),(R Z4519 u96 96),Z7757,(R u15 Z765 15)⟩,⟨(R Z1950 u40 40),(R Z5134 u78 78),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2719 49),Z5828,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,(R (R (R Z6865 u40 40) u68 68) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3674,(R Z6912 u82 82),(R u1 Z18 1)⟩,⟨Z934,Z4584,(R (R Z7798 u40 40) u104 104),Z934⟩,⟨(R Z2002 u40 40),(R Z5159 u78 78),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2777 u22 22),(R Z5970 u68 68),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R (R Z7155 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1349,(R (R (R Z4802 u72 72) u87 87) u96 96),Z1349,Z1349⟩,⟨Z2250,(R (R Z5470 u87 87) u120 120),Z2250,Z2250⟩,⟨Z3071,(R Z6202 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z488,Z4087,(R (R Z7378 u40 40) u104 104),Z488⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4958 u87 87),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2363,(R (R Z5565 u26 26) u126 126),Z2363,Z2363⟩,⟨(R u127 Z3260 127),Z6539,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z677,(R Z4392 u26 26),Z7688,Z677⟩,⟨Z1858,(R Z5044 u120 120),Z1858,Z1858⟩,⟨(R u113 Z2568 113),(R Z5723 u96 96),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3491,(R Z6742 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z6988,Z35⟩,⟨(R Z1048 u22 22),Z4674,Z7835,(R Z1048 u22 22)⟩,⟨Z2125,(R Z5188 u78 78),Z2125,Z2125⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6022 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩⟩,⟨⟨Z260,Z3883,(R (R Z7227 u82 82) u92 92),Z260⟩,⟨(R Z1390 u92 92),(R (R Z4822 u26 26) u72 72),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2275,(R (R Z5498 u87 87) u126 126),Z2275,Z2275⟩,⟨Z3114,(R (R Z6266 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u79 Z543 79),(R Z4142 u78 78),(R Z7567 u92 92),(R u79 Z543 79)⟩,⟨(R u42 Z1723 42),(R Z4977 u26 26),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5599 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R (R Z6576 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z730 15),(R Z4428 u96 96),(R (R Z7713 u40 40) u104 104),(R u15 Z730 15)⟩,⟨Z1897,(R (R Z5092 u78 78) u87 87),Z1897,Z1897⟩,⟨(R u113 Z2632 113),Z5756,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3538,(R (R Z6818 u68 68) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3759,(R (R Z7017 u40 40) u104 104),(R u1 Z89 1)⟩,⟨(R Z1151 u24 24),(R Z4718 u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u42 Z2159 42) u58 58),(R (R (R Z5430 u26 26) u87 87) u126 126),(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z6074 u40 40) u104 104),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z3996 u26 26) u72 72),(R Z7251 u82 82),(R u15 Z315 15)⟩,⟨Z1464,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1464,Z1464⟩,⟨Z2304,(R Z5516 u26 26),Z2304,Z2304⟩,⟨(R Z3175 u126 126),Z6407,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z580,(R (R Z4186 u78 78) u126 126),Z7623,Z580⟩,⟨Z1783,Z4994,Z1783,Z1783⟩,⟨Z2503,Z5648,Z2503,Z2503⟩,⟨Z3372,(R (R Z6632 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z751 79),Z4478,Z7739,(R u79 Z751 79)⟩,⟨Z1929,(R (R Z5110 u26 26) u78 78),Z1929,Z1929⟩,⟨Z2681,(R Z5786 u120 120),Z2681,Z2681⟩,⟨Z3589,(R Z6843 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z154,Z3810,(R (R (R Z7111 u40 40) u92 92) u104 104),Z154⟩,⟨Z1277,(R Z4747 u72 72),Z1277,Z1277⟩,⟨Z2224,(R (R Z5451 u87 87) u120 120),Z2224,Z2224⟩,⟨(R u63 Z3024 63),(R (R Z6143 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4038 u72 72) u120 120),(R Z7283 u82 82),(R u1 Z426 1)⟩,⟨Z1500,(R (R Z4910 u78 78) u96 96),Z1500,Z1500⟩,⟨Z2347,(R (R Z5540 u26 26) u96 96),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z618,(R Z4361 u87 87),(R (R (R Z7653 u40 40) u92 92) u104 104),Z618⟩,⟨Z1817,Z5016,Z1817,Z1817⟩,⟨(R u113 Z2529 113),(R Z5679 u126 126),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3434,Z6656,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z791 79),(R Z4530 u96 96),Z7763,(R u79 Z791 79)⟩,⟨Z1958,(R (R Z5139 u78 78) u96 96),Z1958,Z1958⟩,⟨(R u113 Z2732 113),(R (R Z5861 u120 120) u126 126),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z6874 u68 68),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R Z6884 u82 82),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4540 u96 96),(R (R Z7776 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1969,(R (R Z5146 u78 78) u96 96),Z1969,Z1969⟩,⟨(R u113 Z2744 113),(R Z5871 u126 126),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3823,Z7131,(R Z165 u20 20)⟩,⟨Z1286,(R (R (R Z4754 u26 26) u72 72) u78 78),Z1286,Z1286⟩,⟨Z2238,(R (R Z5456 u87 87) u96 96),Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R Z6175 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4052 u78 78),Z7343,(R u65 Z446 65)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z4916 u78 78),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2352,(R Z5546 u26 26),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z6482 u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4367 u87 87) u126 126),(R Z7665 u92 92),(R u15 Z630 15)⟩,⟨Z1826,Z5021,Z1826,Z1826⟩,⟨(R u113 Z2535 113),(R Z5709 u96 96),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3455,(R Z6713 u68 68),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3686,(R (R Z6964 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u84 Z952 84),(R Z4610 u120 120),Z7813,(R u84 Z952 84)⟩,⟨(R Z2025 u104 104),(R (R Z5164 u78 78) u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2800 u120 120) u126 126),(R Z5994 u68 68),(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7163,(R u65 Z227 65)⟩,⟨Z1357,(R (R Z4809 u72 72) u87 87),Z1357,Z1357⟩,⟨(R u42 Z2255 42),(R Z5476 u87 87),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3092 u58 58),(R (R (R Z6207 u40 40) u82 82) u104 104),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z4112 u120 120),(R (R (R Z7427 u40 40) u92 92) u104 104),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1631 u24 24),(R Z4964 u87 87),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2368,(R Z5579 u26 26),Z2368,Z2368⟩,⟨(R u63 Z3266 63),Z6547,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z4403 u26 26),Z7693,Z689⟩,⟨(R (R Z1869 u68 68) u104 104),(R Z5050 u126 126),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z5741 u96 96),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3500,(R (R Z6753 u68 68) u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3730,Z6996,(R u1 Z40 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4690 u126 126),Z7849,(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u42 Z2137 42),(R (R Z5418 u26 26) u87 87),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6040,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),(R Z3931 u96 96),(R (R Z7235 u82 82) u92 92),(R Z272 u22 22)⟩,⟨Z1404,(R Z4828 u72 72),Z1404,Z1404⟩,⟨Z2286,(R (R Z5503 u87 87) u120 120),Z2286,Z2286⟩,⟨(R u63 Z3127 63),Z6280,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4154 u78 78),Z7597,(R u79 Z555 79)⟩,⟨Z1735,Z4982,Z1735,Z1735⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5606 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3324,Z6590,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z735 15),Z4448,Z7719,(R u15 Z735 15)⟩,⟨Z1906,(R (R Z5098 u78 78) u87 87),Z1906,Z1906⟩,⟨Z2645,(R Z5765 u120 120),Z2645,Z2645⟩,⟨Z3553,(R Z6829 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,Z7029,(R u1 Z104 1)⟩,⟨Z1254,(R Z4732 u126 126),Z1254,Z1254⟩,⟨Z2198,(R Z5438 u87 87),Z2198,Z2198⟩,⟨(R u113 Z2958 113),Z6090,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4006 u72 72) u96 96),(R (R (R Z7258 u40 40) u82 82) u104 104),(R (R Z349 u72 72) u87 87)⟩,⟨Z1479,(R Z4866 u72 72),Z1479,Z1479⟩,⟨Z2319,(R (R Z5521 u26 26) u96 96),Z2319,Z2319⟩,⟨Z3197,(R (R Z6422 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨Z587,(R (R Z4326 u87 87) u96 96),(R Z7638 u92 92),Z587⟩,⟨Z1791,(R Z5002 u96 96),Z1791,Z1791⟩,⟨(R u49 Z2511 49),(R Z5654 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3392,(R (R Z6638 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨Z758,(R Z4502 u120 120),(R (R Z7748 u40 40) u104 104),Z758⟩,⟨Z1934,(R (R Z5116 u78 78) u96 96),Z1934,Z1934⟩,⟨(R u84 Z2689 84),Z5807,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3602,(R Z6850 u68 68),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3656,(R (R Z6894 u40 40) u104 104),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4548 u96 96),(R (R Z7780 u40 40) u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1973 u104 104),(R Z5151 u78 78),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2755,Z5915,Z2755,Z2755⟩⟩,⟨⟨(R u1 Z195 1),Z3829,Z7135,(R u1 Z195 1)⟩,⟨(R u122 Z1324 122),(R (R Z4759 u72 72) u78 78),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨(R u42 Z2243 42),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3051 127),(R (R Z6186 u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4077 u96 96),Z7348,(R u65 Z452 65)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R Z4920 u78 78) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨Z2356,(R Z5551 u26 26),Z2356,Z2356⟩,⟨(R u127 Z3252 127),(R (R Z6505 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4378 u26 26) u96 96),(R (R (R Z7670 u40 40) u92 92) u104 104),(R u79 Z656 79)⟩,⟨Z1833,(R Z5026 u120 120),Z1833,Z1833⟩,⟨(R u113 Z2540 113),(R (R Z5714 u96 96) u120 120),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3462,(R (R (R Z6724 u40 40) u68 68) u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3701,(R Z6974 u92 92),(R u65 Z27 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),Z4632,(R (R Z7821 u40 40) u104 104),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z2083,(R Z5179 u78 78),Z2083,Z2083⟩,⟨(R u63 Z2814 63),(R (R (R Z6002 u40 40) u68 68) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3876,(R Z7175 u82 82),(R u65 Z238 65)⟩,⟨Z1366,(R (R Z4813 u26 26) u72 72),Z1366,Z1366⟩,⟨Z2259,(R (R Z5480 u87 87) u126 126),Z2259,Z2259⟩,⟨Z3096,(R Z6220 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4132 u78 78) u87 87),Z7450,(R u15 Z517 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4968 u26 26) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5583 u26 26) u126 126),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u63 Z3270 63),Z6556,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R Z4413 u26 26),Z7699,Z693⟩,⟨Z1885,(R Z5054 u120 120),Z1885,Z1885⟩,⟨(R u49 Z2597 49),(R (R Z5746 u96 96) u126 126),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R (R (R Z6772 u40 40) u68 68) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R (R Z7002 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4700 u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u42 Z2143 42),(R (R Z5422 u26 26) u87 87),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u49 Z2927 49),Z6062,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z3973 u72 72),(R Z7242 u82 82),(R (R Z295 u72 72) u78 78)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z4839 u72 72),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R Z2290 u106 106),(R (R (R Z5507 u87 87) u120 120) u126 126),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3139 63),Z6310,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z565,(R Z4166 u78 78),Z7607,Z565⟩,⟨(R Z1760 u106 106),Z4987,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2477,Z5613,Z2477,Z2477⟩,⟨Z3328,(R (R Z6604 u40 40) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z744 79),(R Z4460 u120 120),Z7728,(R u79 Z744 79)⟩,⟨Z1917,(R (R Z5102 u26 26) u78 78),Z1917,Z1917⟩,⟨Z2658,(R Z5778 u126 126),Z2658,Z2658⟩,⟨Z3560,(R Z6834 u68 68),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R (R (R Z7046 u40 40) u82 82) u104 104),(R u65 Z129 65)⟩,⟨(R Z1260 u26 26),(R Z4738 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2211,(R (R Z5442 u87 87) u126 126),Z2211,Z2211⟩,⟨(R (R u122 Z3013 122) u126 126),Z6108,(R (R u122 Z3013 122) u126 126),(R (R u122 Z3013 122) u126 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4018 u72 72),(R (R (R Z7272 u40 40) u82 82) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1492,(R Z4896 u72 72),Z1492,Z1492⟩,⟨Z2329,(R (R Z5532 u26 26) u96 96),Z2329,Z2329⟩,⟨Z3201,Z6442,Z3201,Z3201⟩⟩,⟨⟨Z604,(R Z4340 u87 87),(R Z7644 u92 92),Z604⟩,⟨Z1799,(R Z5007 u96 96),Z1799,Z1799⟩,⟨(R u49 Z2521 49),(R Z5661 u96 96),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3397,(R (R Z6642 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z762 15),(R Z4516 u96 96),(R (R Z7752 u40 40) u104 104),(R u15 Z762 15)⟩,⟨Z1944,(R (R Z5127 u78 78) u96 96),Z1944,Z1944⟩,⟨(R u49 Z2705 49),(R Z5814 u120 120),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3616,(R (R (R Z6856 u40 40) u68 68) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,(R Z6907 u82 82),(R u1 Z12 1)⟩,⟨(R (R Z888 u20 20) u26 26),Z4572,Z7791,(R (R Z888 u20 20) u26 26)⟩,⟨Z1989,(R Z5155 u78 78),Z1989,Z1989⟩,⟨Z2767,(R Z5956 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R u1 Z206 1),Z3837,Z7150,(R u1 Z206 1)⟩,⟨Z1343,(R (R (R Z4799 u26 26) u72 72) u87 87),Z1343,Z1343⟩,⟨Z2247,(R Z5465 u87 87),Z2247,Z2247⟩,⟨(R u127 Z3062 127),(R Z6196 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4084,Z7365,(R u42 Z472 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4955 u87 87) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u42 Z2360 42),(R Z5557 u26 26),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3257 127),Z6534,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4385 u26 26),(R Z7680 u92 92),(R u79 Z660 79)⟩,⟨Z1846,Z5034,Z1846,Z1846⟩,⟨(R u49 Z2547 49),(R Z5720 u96 96),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R Z6737 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3710,(R Z6980 u92 92),(R u65 Z31 65)⟩,⟨Z1043,(R Z4640 u120 120),(R (R Z7827 u40 40) u104 104),Z1043⟩,⟨(R u42 Z2089 42),(R Z5183 u78 78),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u63 Z2826 63),(R Z6008 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z249,Z3880,(R Z7219 u82 82),Z249⟩,⟨Z1387,(R (R Z4817 u26 26) u72 72),Z1387,Z1387⟩,⟨Z2267,(R Z5494 u87 87),Z2267,Z2267⟩,⟨(R u122 Z3108 122),Z6251,(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4136 u26 26) u78 78),(R (R Z7469 u40 40) u104 104),(R u15 Z529 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4973 u26 26),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5587 u96 96),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3274 63),Z6572,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z697,(R (R Z4419 u26 26) u126 126),(R (R Z7705 u40 40) u104 104),Z697⟩,⟨Z1893,(R (R Z5089 u78 78) u87 87),Z1893,Z1893⟩,⟨(R u113 Z2621 113),(R (R (R Z5751 u96 96) u120 120) u126 126),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3524,(R Z6807 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,Z7012,(R u65 Z70 65)⟩,⟨Z1141,(R Z4710 u120 120),Z1141,Z1141⟩,⟨(R u42 Z2151 42),(R (R Z5427 u26 26) u87 87),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6070,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3980 u72 72) u78 78),(R Z7248 u82 82),(R u15 Z308 15)⟩,⟨Z1453,(R (R Z4850 u72 72) u96 96),Z1453,Z1453⟩,⟨Z2295,(R Z5511 u26 26),Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R (R Z6322 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z574,(R Z4176 u78 78),(R (R Z7614 u40 40) u104 104),Z574⟩,⟨Z1765,(R Z4991 u96 96),Z1765,Z1765⟩,⟨Z2493,Z5630,Z2493,Z2493⟩,⟨Z3357,Z6618,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4470 u96 96),Z7736,(R u79 Z748 79)⟩,⟨Z1922,(R (R Z5106 u26 26) u78 78),Z1922,Z1922⟩,⟨(R Z2671 u20 20),(R Z5783 u120 120),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3581,(R Z6839 u68 68),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z148,Z3799,(R (R Z7100 u40 40) u104 104),Z148⟩,⟨Z1267,(R Z4742 u72 72),Z1267,Z1267⟩,⟨Z2218,(R Z5446 u87 87),Z2218,Z2218⟩,⟨(R (R u122 (R Z3017 u106 106) 122) u126 126),Z6138,(R (R u122 (R Z3017 u106 106) 122) u126 126),(R (R u122 (R Z3017 u106 106) 122) u126 126)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4032 u72 72),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u1 Z414 1)⟩,⟨Z1496,(R (R Z4907 u26 26) u78 78),Z1496,Z1496⟩,⟨Z2343,(R (R Z5537 u26 26) u96 96),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z6460 u92 92),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R Z4356 u87 87),(R Z7648 u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1813,(R (R Z5011 u96 96) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2526 113),(R Z5671 u126 126),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3418,(R (R Z6646 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z766 15),(R Z4520 u96 96),Z7759,(R u15 Z766 15)⟩,⟨Z1955,(R (R Z5135 u78 78) u120 120),Z1955,Z1955⟩,⟨Z2724,Z5853,Z2724,Z2724⟩,⟨Z3620,(R (R (R Z6866 u40 40) u68 68) u104 104),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z6913 u82 82),(R u65 Z19 65)⟩,⟨(R Z938 u20 20),(R Z4585 u126 126),(R (R Z7799 u40 40) u104 104),(R Z938 u20 20)⟩,⟨Z2015,(R Z5160 u78 78),Z2015,Z2015⟩,⟨(R Z2778 u22 22),(R Z5978 u68 68),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z218,Z3861,(R (R Z7156 u40 40) u104 104),Z218⟩,⟨Z1350,(R (R Z4803 u72 72) u87 87),Z1350,Z1350⟩,⟨Z2251,(R Z5471 u87 87),Z2251,Z2251⟩,⟨Z3079,(R Z6203 u82 82),Z3079,Z3079⟩⟩,⟨⟨Z499,Z4092,(R (R Z7379 u40 40) u104 104),Z499⟩,⟨Z1619,(R Z4960 u87 87),Z1619,Z1619⟩,⟨Z2364,(R Z5572 u26 26),Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R (R Z6541 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z679,(R Z4398 u26 26),Z7689,Z679⟩,⟨(R Z1865 u104 104),Z5045,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z5724 u96 96) u126 126),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,⟨Z3493,(R Z6743 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3718,Z6989,(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),Z4676,Z7837,(R u86 Z1057 86)⟩,⟨(R Z2130 u106 106),(R (R Z5189 u78 78) u126 126),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2860,(R Z6024 u68 68),Z2860,Z2860⟩⟩,⟨⟨Z262,Z3884,(R (R Z7228 u82 82) u92 92),Z262⟩,⟨(R Z1392 u92 92),(R (R (R Z4823 u26 26) u72 72) u120 120),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2276,(R Z5499 u87 87),Z2276,Z2276⟩,⟨(R Z3122 u92 92),(R (R Z6267 u40 40) u104 104),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4146 u78 78) u96 96),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u79 Z544 79)⟩,⟨(R u42 Z1726 42),(R (R Z4978 u26 26) u126 126),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5600 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,Z6578,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z731 15),Z4432,(R (R Z7714 u40 40) u104 104),(R u15 Z731 15)⟩,⟨Z1899,(R (R Z5093 u78 78) u87 87),Z1899,Z1899⟩,⟨(R u113 Z2633 113),Z5757,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,(R (R Z6819 u68 68) u92 92),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3760,(R (R Z7018 u40 40) u104 104),(R u1 Z90 1)⟩,⟨(R Z1153 u24 24),(R Z4720 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u42 Z2162 42) u58 58),(R (R Z5432 u87 87) u96 96),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u113 Z2952 113),(R (R Z6075 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z3998 u72 72),(R Z7252 u82 82),(R u15 Z317 15)⟩,⟨Z1465,(R (R Z4857 u72 72) u96 96),Z1465,Z1465⟩,⟨Z2313,(R Z5517 u26 26),Z2313,Z2313⟩,⟨Z3185,Z6410,Z3185,Z3185⟩⟩,⟨⟨Z581,(R (R Z4316 u26 26) u87 87),(R Z7633 u92 92),Z581⟩,⟨Z1786,Z4998,Z1786,Z1786⟩,⟨(R Z2504 u104 104),(R Z5649 u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3373,(R (R Z6633 u40 40) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z752 79),Z4492,(R (R Z7741 u40 40) u104 104),(R u79 Z752 79)⟩,⟨Z1930,(R (R Z5111 u26 26) u78 78),Z1930,Z1930⟩,⟨(R u84 Z2682 84),(R (R Z5787 u120 120) u126 126),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3591,(R Z6844 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z156,Z3811,(R (R Z7121 u40 40) u104 104),Z156⟩,⟨Z1280,(R (R Z4748 u72 72) u120 120),Z1280,Z1280⟩,⟨Z2230,(R Z5452 u87 87),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z6144 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4040 u72 72) u120 120),(R Z7285 u82 82),(R u65 Z434 65)⟩,⟨Z1503,(R Z4911 u78 78),Z1503,Z1503⟩,⟨Z2348,(R (R (R Z5541 u26 26) u96 96) u126 126),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4363 u87 87),(R Z7654 u92 92),(R u15 Z619 15)⟩,⟨Z1818,Z5017,Z1818,Z1818⟩,⟨(R u113 Z2530 113),(R Z5704 u126 126),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3436,Z6660,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R Z4532 u96 96),Z7764,(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨Z1959,(R (R Z5142 u78 78) u96 96),Z1959,Z1959⟩,⟨(R u113 Z2733 113),(R Z5862 u126 126),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R Z6875 u68 68),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R Z6889 u92 92),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4542 u96 96) u120 120),(R (R Z7777 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1970,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1970,Z1970⟩,⟨(R u113 Z2745 113),(R (R Z5872 u120 120) u126 126),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3826,Z7132,(R Z166 u20 20)⟩,⟨Z1287,(R (R Z4756 u72 72) u78 78),Z1287,Z1287⟩,⟨Z2240,(R (R Z5458 u87 87) u96 96),Z2240,Z2240⟩,⟨(R u127 Z3045 127),(R Z6182 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4064 u87 87),Z7344,(R u65 Z447 65)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z4917 u78 78),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u42 Z2353 42),(R Z5547 u26 26),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3249 127),Z6496,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4370 u26 26),(R (R (R Z7667 u40 40) u92 92) u104 104),(R u15 Z631 15)⟩,⟨Z1827,Z5023,Z1827,Z1827⟩,⟨(R u113 Z2536 113),(R Z5711 u96 96),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3456,(R (R Z6714 u68 68) u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3688,Z6969,(R u65 Z24 65)⟩,⟨(R u84 Z953 84),Z4616,(R (R Z7818 u40 40) u104 104),(R u84 Z953 84)⟩,⟨(R Z2027 u104 104),(R Z5166 u78 78),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,(R Z5996 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7165,(R u65 Z232 65)⟩,⟨Z1361,(R (R (R Z4810 u72 72) u87 87) u120 120),Z1361,Z1361⟩,⟨(R u42 Z2256 42),(R Z5477 u87 87),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3093 u58 58),(R (R (R Z6208 u40 40) u82 82) u104 104),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4114,(R (R Z7437 u40 40) u104 104),(R (R Z511 u78 78) u106 106)⟩,⟨Z1659,(R (R Z4965 u87 87) u126 126),Z1659,Z1659⟩,⟨Z2372,(R (R Z5580 u26 26) u126 126),Z2372,Z2372⟩,⟨(R u63 Z3267 63),Z6548,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,(R Z4404 u26 26),Z7694,Z690⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5051 u120 120),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2594,(R (R Z5742 u96 96) u126 126),Z2594,Z2594⟩,⟨Z3501,(R (R Z6754 u68 68) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,Z6997,(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4692 u126 126),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2138 42),(R (R Z5419 u26 26) u87 87),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6042,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3934,(R (R Z7236 u82 82) u92 92),(R Z273 u22 22)⟩,⟨Z1413,(R Z4834 u72 72),Z1413,Z1413⟩,⟨Z2287,(R Z5504 u87 87),Z2287,Z2287⟩,⟨(R u63 Z3128 63),Z6288,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4155 u78 78),(R (R Z7598 u40 40) u104 104),(R u79 Z556 79)⟩,⟨Z1750,Z4983,Z1750,Z1750⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5607 u96 96) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3325,Z6596,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z741 15),Z4452,Z7723,(R u15 Z741 15)⟩,⟨Z1911,(R (R (R Z5099 u78 78) u87 87) u120 120),Z1911,Z1911⟩,⟨Z2647,Z5775,Z2647,Z2647⟩,⟨Z3555,(R Z6830 u68 68),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,Z7032,(R u65 Z126 65)⟩,⟨(R Z1256 u26 26),(R (R Z4733 u72 72) u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2203,(R Z5439 u87 87),Z2203,Z2203⟩,⟨(R u122 Z2995 122),Z6092,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨Z354,(R (R Z4008 u72 72) u96 96),(R (R (R Z7265 u40 40) u82 82) u104 104),Z354⟩,⟨Z1480,(R (R Z4867 u72 72) u126 126),Z1480,Z1480⟩,⟨Z2326,(R Z5522 u26 26),Z2326,Z2326⟩,⟨(R Z3198 u58 58),(R (R Z6423 u40 40) u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨Z588,(R (R Z4327 u87 87) u96 96),(R Z7639 u92 92),Z588⟩,⟨Z1796,(R Z5003 u96 96),Z1796,Z1796⟩,⟨(R u49 Z2514 49),(R Z5658 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3393,(R (R Z6639 u40 40) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z759 15),(R Z4510 u126 126),(R (R Z7749 u40 40) u104 104),(R u15 Z759 15)⟩,⟨Z1941,(R Z5117 u78 78),Z1941,Z1941⟩,⟨(R u84 Z2693 84),(R Z5810 u126 126),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3613,(R Z6851 u68 68),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3661,Z6896,(R u1 Z9 1)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4550 u96 96) u126 126),Z7783,(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R Z1974 u104 104),(R Z5152 u78 78),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2756,(R (R Z5926 u40 40) u104 104),Z2756,Z2756⟩⟩,⟨⟨(R u1 Z199 1),Z3830,(R (R Z7138 u40 40) u104 104),(R u1 Z199 1)⟩,⟨(R u122 Z1333 122),(R (R Z4764 u72 72) u78 78),(R u122 Z1333 122),(R u122 Z1333 122)⟩,⟨(R u42 Z2244 42),(R (R Z5462 u87 87) u96 96),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u127 Z3056 127),(R Z6190 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R Z4078 u96 96),Z7349,Z459⟩,⟨Z1553,(R (R Z4952 u26 26) u87 87),Z1553,Z1553⟩,⟨Z2357,(R Z5553 u26 26),Z2357,Z2357⟩,⟨(R u127 Z3253 127),(R (R Z6506 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4381 u26 26),(R (R (R Z7671 u40 40) u92 92) u104 104),(R u79 Z657 79)⟩,⟨Z1834,Z5027,Z1834,Z1834⟩,⟨(R u49 Z2542 49),(R Z5715 u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3463,(R Z6726 u68 68),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,(R (R (R Z6975 u40 40) u92 92) u104 104),(R u65 Z28 65)⟩,⟨Z1023,Z4634,(R (R Z7823 u40 40) u104 104),Z1023⟩,⟨(R u42 Z2084 42),(R (R Z5180 u78 78) u120 120),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z2815 63),(R (R (R Z6003 u40 40) u68 68) u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3877,(R (R (R Z7181 u40 40) u82 82) u104 104),(R u65 Z239 65)⟩,⟨Z1367,(R (R Z4814 u26 26) u72 72),Z1367,Z1367⟩,⟨Z2260,(R Z5484 u87 87),Z2260,Z2260⟩,⟨(R Z3097 u58 58),(R Z6222 u82 82),(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4133 u26 26) u78 78),Z7451,(R u15 Z518 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4969 u26 26),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R Z5584 u26 26) u120 120),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3271 63),Z6558,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,(R Z4415 u26 26),Z7700,Z694⟩,⟨Z1886,(R (R Z5055 u120 120) u126 126),Z1886,Z1886⟩,⟨(R u49 Z2598 49),(R Z5748 u96 96),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,(R Z6773 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,Z7007,(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z4704,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u42 Z2145 42),(R (R Z5423 u26 26) u87 87),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u49 Z2930 49),Z6064,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,(R Z3975 u72 72),(R Z7243 u82 82),Z300⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z4846 u72 72) u120 120),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R Z2291 u106 106),(R (R Z5508 u87 87) u126 126),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3140 63),Z6311,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z567,(R Z4168 u78 78),Z7609,Z567⟩,⟨Z1761,(R Z4988 u120 120),Z1761,Z1761⟩,⟨(R Z2478 u40 40),(R Z5614 u120 120),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3351,Z6608,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z745 79),Z4462,Z7730,(R u79 Z745 79)⟩,⟨Z1918,(R (R Z5103 u26 26) u78 78),Z1918,Z1918⟩,⟨Z2659,Z5779,Z2659,Z2659⟩,⟨Z3561,(R Z6835 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7047 u82 82),(R u65 Z130 65)⟩,⟨Z1262,(R Z4739 u72 72),Z1262,Z1262⟩,⟨Z2212,(R (R Z5443 u87 87) u96 96),Z2212,Z2212⟩,⟨(R (R u122 (R Z3014 u106 106) 122) u126 126),Z6130,(R (R u122 (R Z3014 u106 106) 122) u126 126),(R (R u122 (R Z3014 u106 106) 122) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4020 u72 72),(R (R (R Z7273 u40 40) u82 82) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1493,(R (R Z4901 u72 72) u120 120),Z1493,Z1493⟩,⟨Z2330,(R (R Z5533 u26 26) u96 96),Z2330,Z2330⟩,⟨(R Z3202 u58 58),(R Z6451 u92 92),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R Z4348 u87 87),(R (R (R Z7645 u40 40) u92 92) u104 104),(R (R Z612 u68 68) u92 92)⟩,⟨Z1800,(R Z5008 u96 96),Z1800,Z1800⟩,⟨(R u49 Z2522 49),(R (R Z5662 u96 96) u126 126),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,(R (R Z6643 u40 40) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z763 15),(R Z4517 u96 96),Z7755,(R u15 Z763 15)⟩,⟨(R Z1945 u40 40),(R Z5128 u78 78),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u49 Z2706 49),(R (R Z5815 u120 120) u126 126),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3617,(R (R (R Z6863 u40 40) u68 68) u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R Z6909 u82 82),(R u1 Z14 1)⟩,⟨(R (R Z889 u22 22) u26 26),Z4576,Z7794,(R (R Z889 u22 22) u26 26)⟩,⟨Z1990,(R (R Z5156 u78 78) u126 126),Z1990,Z1990⟩,⟨(R Z2775 u22 22),(R (R Z5962 u68 68) u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u1 Z211 1),Z3854,(R (R Z7153 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1344,(R (R Z4800 u72 72) u87 87),Z1344,Z1344⟩,⟨Z2248,(R Z5467 u87 87),Z2248,Z2248⟩,⟨(R u127 Z3063 127),(R Z6198 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 Z474 42),Z4085,(R (R Z7370 u40 40) u104 104),(R u42 Z474 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4956 u87 87),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u42 Z2361 42),(R (R Z5558 u26 26) u126 126),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3258 127),Z6536,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4386 u26 26),(R Z7682 u92 92),(R Z669 u78 78)⟩,⟨Z1847,(R Z5035 u126 126),Z1847,Z1847⟩,⟨(R u49 Z2548 49),(R Z5721 u96 96),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R Z6738 u68 68),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R (R Z6985 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R Z1045 u22 22),(R Z4646 u126 126),(R (R Z7828 u40 40) u104 104),(R Z1045 u22 22)⟩,⟨Z2099,(R Z5185 u78 78),Z2099,Z2099⟩,⟨(R u127 Z2846 127),(R Z6014 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z251,Z3881,(R (R (R Z7220 u40 40) u82 82) u104 104),Z251⟩,⟨(R Z1388 u92 92),(R (R Z4820 u26 26) u72 72),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2273,(R Z5495 u87 87),Z2273,Z2273⟩,⟨(R u122 Z3109 122),Z6256,(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4138 u78 78),(R (R Z7470 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4974 u26 26),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2401,Z5596,Z2401,Z2401⟩,⟨(R u127 Z3296 127),(R (R Z6574 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4424,Z7708,(R u15 Z726 15)⟩,⟨Z1894,(R (R Z5090 u78 78) u87 87),Z1894,Z1894⟩,⟨(R u113 Z2622 113),(R (R Z5752 u96 96) u126 126),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3525,(R (R (R Z6811 u40 40) u68 68) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3756,Z7014,(R (R Z87 u68 68) u82 82)⟩,⟨Z1142,(R Z4712 u120 120),Z1142,Z1142⟩,⟨(R u42 Z2154 42),(R (R (R Z5428 u26 26) u87 87) u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6072,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z3992 u72 72) u87 87),(R Z7249 u82 82),(R u15 Z309 15)⟩,⟨Z1455,(R (R Z4854 u72 72) u96 96),Z1455,Z1455⟩,⟨Z2300,(R Z5512 u26 26),Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R (R Z6324 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z577,(R (R Z4178 u78 78) u120 120),(R (R Z7615 u40 40) u104 104),Z577⟩,⟨Z1770,Z4992,Z1770,Z1770⟩,⟨(R Z2501 u104 104),Z5645,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3359,(R (R Z6630 u40 40) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z749 79),(R Z4472 u96 96),Z7737,(R u79 Z749 79)⟩,⟨Z1923,(R (R Z5107 u26 26) u78 78),Z1923,Z1923⟩,⟨(R Z2672 u20 20),Z5784,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3582,(R (R (R Z6841 u40 40) u68 68) u104 104),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z150,Z3800,(R Z7107 u92 92),Z150⟩,⟨Z1268,(R Z4743 u72 72),Z1268,Z1268⟩,⟨Z2219,(R Z5449 u87 87),Z2219,Z2219⟩,⟨Z3018,(R (R Z6141 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R Z4034 u72 72),(R Z7278 u82 82),(R u1 Z415 1)⟩,⟨Z1497,(R Z4908 u78 78),Z1497,Z1497⟩,⟨Z2344,(R (R Z5538 u26 26) u96 96),Z2344,Z2344⟩,⟨(R u63 Z3234 63),(R Z6462 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R Z4358 u87 87) u120 120),(R Z7649 u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1814,Z5012,Z1814,Z1814⟩,⟨(R u113 Z2527 113),(R Z5677 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3432,(R (R Z6647 u40 40) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z767 15),(R Z4522 u96 96),Z7760,(R u15 Z767 15)⟩,⟨Z1956,(R Z5136 u78 78),Z1956,Z1956⟩,⟨(R u113 Z2727 113),Z5858,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R (R (R Z6867 u40 40) u68 68) u104 104),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z6915 u82 82),(R u65 Z20 65)⟩,⟨(R Z940 u20 20),(R Z4587 u126 126),(R (R Z7800 u40 40) u104 104),(R Z940 u20 20)⟩,⟨Z2016,(R Z5161 u78 78),Z2016,Z2016⟩,⟨(R Z2779 u22 22),(R Z5980 u68 68),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u65 Z221 65),Z3863,Z7159,(R u65 Z221 65)⟩,⟨Z1351,(R (R Z4804 u72 72) u87 87),Z1351,Z1351⟩,⟨Z2252,(R (R Z5472 u87 87) u126 126),Z2252,Z2252⟩,⟨Z3080,(R Z6204 u82 82),Z3080,Z3080⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4098,(R (R Z7381 u40 40) u104 104),(R (R Z507 u78 78) u106 106)⟩,⟨(R Z1628 u24 24),(R Z4961 u87 87),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u42 Z2365 42),(R Z5573 u26 26),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3263 127),(R (R Z6542 u40 40) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,(R Z4400 u26 26),(R (R Z7690 u40 40) u104 104),Z682⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5046 u126 126),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2570 113),(R Z5730 u96 96),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,(R Z6744 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3719,Z6992,(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),Z4680,Z7840,(R u86 Z1058 86)⟩,⟨(R Z2131 u106 106),(R (R Z5190 u78 78) u120 120),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2870,Z6030,Z2870,Z2870⟩⟩,⟨⟨(R Z268 u22 22),Z3885,(R (R Z7229 u82 82) u92 92),(R Z268 u22 22)⟩,⟨Z1393,(R (R Z4824 u26 26) u72 72),Z1393,Z1393⟩,⟨Z2277,(R (R Z5500 u87 87) u120 120),Z2277,Z2277⟩,⟨Z3124,(R (R Z6268 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4148 u78 78) u96 96),(R (R Z7581 u40 40) u104 104),(R u79 Z545 79)⟩,⟨(R u42 Z1727 42),Z4979,(R u42 Z1727 42),(R u42 Z1727 42)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5603 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,Z6580,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z732 15),Z4434,(R (R Z7715 u40 40) u104 104),(R u15 Z732 15)⟩,⟨Z1900,(R (R Z5094 u78 78) u87 87),Z1900,Z1900⟩,⟨(R u113 Z2634 113),(R Z5758 u120 120),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3540,(R (R (R (R Z6822 u40 40) u68 68) u92 92) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3761,(R (R Z7019 u40 40) u104 104),(R u1 Z91 1)⟩,⟨(R Z1154 u24 24),(R Z4724 u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2189,(R Z5433 u87 87),Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R (R Z6076 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4000 u72 72),(R Z7253 u82 82),(R u15 Z320 15)⟩,⟨Z1466,(R (R (R Z4858 u72 72) u96 96) u126 126),Z1466,Z1466⟩,⟨Z2316,(R (R Z5518 u26 26) u120 120),Z2316,Z2316⟩,⟨Z3186,Z6411,Z3186,Z3186⟩⟩,⟨⟨Z582,(R Z4320 u87 87),(R Z7634 u92 92),Z582⟩,⟨Z1787,(R Z4999 u120 120),Z1787,Z1787⟩,⟨(R Z2505 u104 104),(R Z5650 u120 120),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3375,(R (R Z6634 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z753 79),Z4494,Z7743,(R u79 Z753 79)⟩,⟨Z1931,(R (R (R Z5112 u26 26) u78 78) u120 120),Z1931,Z1931⟩,⟨(R u84 Z2683 84),(R Z5788 u126 126),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3594,(R Z6845 u68 68),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z159,Z3813,Z7123,Z159⟩,⟨Z1282,(R Z4749 u72 72),Z1282,Z1282⟩,⟨Z2231,(R (R Z5453 u87 87) u126 126),Z2231,Z2231⟩,⟨(R u63 Z3030 63),Z6154,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4046 u72 72) u126 126),(R Z7287 u82 82),(R u65 Z437 65)⟩,⟨Z1504,(R Z4912 u78 78),Z1504,Z1504⟩,⟨(R u42 Z2349 42),(R Z5542 u26 26),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3239 63),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4364 u87 87),(R Z7657 u92 92),(R u15 Z620 15)⟩,⟨Z1820,(R Z5018 u120 120),Z1820,Z1820⟩,⟨(R u113 Z2531 113),(R (R Z5706 u120 120) u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3437,Z6666,Z3437,Z3437⟩⟩,⟨⟨Z811,(R Z4534 u96 96),Z7766,Z811⟩,⟨Z1960,(R (R Z5143 u78 78) u96 96),Z1960,Z1960⟩,⟨(R u113 Z2738 113),(R Z5865 u126 126),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z6876 u68 68),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,Z6891,(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4544 u96 96) u120 120),(R (R Z7778 u40 40) u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1971 u104 104),(R Z5148 u78 78),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2750,Z5883,Z2750,Z2750⟩⟩,⟨⟨(R Z167 u20 20),Z3827,Z7133,(R Z167 u20 20)⟩,⟨Z1320,(R (R (R Z4757 u72 72) u78 78) u96 96),Z1320,Z1320⟩,⟨Z2241,(R (R Z5459 u87 87) u96 96),Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z6183 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4070,(R (R Z7346 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R Z4918 u78 78) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u42 Z2354 42),(R (R Z5548 u26 26) u120 120),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3250 127),Z6498,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4374 u26 26),(R (R (R Z7668 u40 40) u92 92) u104 104),(R u15 Z633 15)⟩,⟨Z1828,Z5024,Z1828,Z1828⟩,⟨(R u113 Z2537 113),(R Z5712 u96 96),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3458,(R (R Z6719 u68 68) u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3697,(R Z6971 u92 92),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R Z4618 u126 126),(R (R Z7819 u40 40) u104 104),(R Z969 u87 87)⟩,⟨(R Z2028 u104 104),(R Z5167 u78 78),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2808 63),(R Z5998 u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,Z7167,(R u65 Z233 65)⟩,⟨Z1363,(R (R Z4811 u72 72) u87 87),Z1363,Z1363⟩,⟨(R u42 Z2257 42),(R (R Z5478 u87 87) u120 120),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R Z3094 u58 58),(R Z6210 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z512,Z4116,Z7444,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4966 u26 26),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2376,(R (R Z5581 u26 26) u120 120),Z2376,Z2376⟩,⟨(R u63 Z3268 63),Z6551,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z691,(R (R Z4410 u26 26) u120 120),Z7695,Z691⟩,⟨Z1871,Z5052,Z1871,Z1871⟩,⟨(R u49 Z2595 49),(R (R Z5744 u96 96) u120 120),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,(R (R (R (R Z6757 u40 40) u68 68) u82 82) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,Z6998,(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z4696,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u42 Z2140 42),(R (R (R Z5420 u26 26) u87 87) u96 96),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6050,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u86 Z283 86),Z3939,(R Z7238 u82 82),(R u86 Z283 86)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4836 u72 72),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2288,(R (R Z5505 u87 87) u126 126),Z2288,Z2288⟩,⟨(R u63 Z3136 63),(R Z6302 u92 92),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4158 u78 78),Z7601,(R u79 Z557 79)⟩,⟨Z1751,Z4985,Z1751,Z1751⟩,⟨Z2454,Z5608,Z2454,Z2454⟩,⟨Z3326,(R (R Z6602 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),Z4456,Z7725,(R u79 Z742 79)⟩,⟨Z1912,(R (R Z5100 u78 78) u87 87),Z1912,Z1912⟩,⟨Z2652,(R Z5776 u120 120),Z2652,Z2652⟩,⟨Z3557,(R (R (R Z6832 u40 40) u68 68) u104 104),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,Z7034,(R u65 Z127 65)⟩,⟨(R Z1257 u26 26),(R (R Z4736 u72 72) u87 87),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2204,(R (R Z5440 u87 87) u120 120),Z2204,Z2204⟩,⟨(R u122 Z3006 122),Z6093,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨Z364,(R Z4012 u72 72),(R Z7267 u82 82),Z364⟩,⟨Z1490,(R Z4874 u72 72),Z1490,Z1490⟩,⟨Z2327,(R Z5523 u26 26),Z2327,Z2327⟩,⟨(R Z3199 u58 58),Z6426,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨Z590,(R (R Z4328 u87 87) u96 96),(R Z7641 u92 92),Z590⟩,⟨Z1797,(R Z5004 u96 96),Z1797,Z1797⟩,⟨(R u49 Z2515 49),(R Z5659 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3394,(R (R Z6640 u40 40) u104 104),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z760 15),(R Z4513 u96 96),(R (R Z7750 u40 40) u104 104),(R u15 Z760 15)⟩,⟨Z1942,(R Z5118 u78 78),Z1942,Z1942⟩,⟨(R Z2694 u120 120),Z5812,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3614,(R Z6852 u68 68),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3663,Z6899,(R u1 Z10 1)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4552 u96 96) u126 126),Z7787,(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R Z1976 u104 104),(R Z5153 u78 78),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2764,(R (R Z5927 u40 40) u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z200 1),Z3831,Z7141,(R u1 Z200 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z4766 u72 72) u78 78),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u42 Z2245 42),(R (R (R Z5463 u87 87) u96 96) u126 126),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u127 Z3057 127),(R Z6191 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4079 u96 96),(R (R Z7355 u40 40) u104 104),(R u42 Z463 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4953 u87 87),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2358,(R Z5555 u26 26),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R (R Z6507 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4383 u26 26),(R Z7678 u92 92),(R u79 Z658 79)⟩,⟨Z1838,(R Z5028 u126 126),Z1838,Z1838⟩,⟨(R u49 Z2544 49),(R (R Z5716 u96 96) u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z6729 u68 68),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,(R Z6977 u92 92),(R u65 Z29 65)⟩,⟨Z1037,Z4636,(R (R Z7824 u40 40) u104 104),Z1037⟩,⟨(R u42 Z2086 42),(R Z5181 u78 78),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u63 Z2820 63),(R (R (R Z6004 u40 40) u68 68) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z244,Z3878,(R (R (R Z7195 u40 40) u82 82) u104 104),Z244⟩,⟨Z1381,(R (R (R Z4815 u26 26) u72 72) u96 96),Z1381,Z1381⟩,⟨Z2261,(R Z5486 u87 87),Z2261,Z2261⟩,⟨(R u122 Z3099 122),(R Z6228 u82 82),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4134 u26 26) u78 78),Z7458,(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z4970 u26 26),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2398 u78 78) u126 126),(R (R (R Z5585 u26 26) u120 120) u126 126),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u63 Z3272 63),Z6561,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R (R Z4417 u26 26) u126 126),Z7701,Z695⟩,⟨Z1887,(R Z5056 u126 126),Z1887,Z1887⟩,⟨(R u49 Z2609 49),(R (R Z5749 u96 96) u126 126),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3521,(R Z6783 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3741,(R (R Z7009 u40 40) u104 104),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4706 u126 126),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u42 Z2147 42),(R (R Z5425 u26 26) u87 87),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u49 Z2932 49),Z6066,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3976 u72 72),(R Z7244 u82 82),(R u15 Z302 15)⟩,⟨Z1447,(R (R Z4848 u72 72) u126 126),Z1447,Z1447⟩,⟨(R Z2292 u106 106),(R Z5509 u26 26),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u127 Z3162 127),Z6314,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z568,(R Z4170 u78 78),(R (R Z7612 u40 40) u104 104),Z568⟩,⟨(R Z1762 u106 106),Z4989,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2479 u40 40),(R Z5616 u126 126),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3352,Z6612,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z746 79),Z4464,(R (R Z7734 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1919,(R (R (R Z5104 u26 26) u78 78) u96 96),Z1919,Z1919⟩,⟨Z2664,(R Z5780 u120 120),Z2664,Z2664⟩,⟨Z3572,(R Z6836 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3793,(R Z7048 u82 82),(R Z139 u68 68)⟩,⟨Z1264,(R (R Z4740 u72 72) u96 96),Z1264,Z1264⟩,⟨Z2214,(R Z5444 u87 87),Z2214,Z2214⟩,⟨(R u122 (R Z3015 u106 106) 122),Z6134,(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨Z406,(R Z4028 u72 72),(R (R (R Z7274 u40 40) u82 82) u104 104),Z406⟩,⟨Z1494,(R (R Z4903 u72 72) u126 126),Z1494,Z1494⟩,⟨Z2338,(R (R Z5534 u26 26) u96 96),Z2338,Z2338⟩,⟨(R Z3203 u58 58),(R Z6454 u92 92),(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4350 u87 87),(R Z7646 u92 92),(R Z613 u68 68)⟩,⟨Z1808,(R (R Z5009 u96 96) u120 120),Z1808,Z1808⟩,⟨(R u49 Z2524 49),Z5668,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3413,(R (R Z6644 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z764 15),(R Z4518 u96 96),Z7756,(R u15 Z764 15)⟩,⟨(R Z1946 u40 40),(R Z5129 u78 78),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u49 Z2707 49),(R Z5816 u126 126),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3618,(R (R (R Z6864 u40 40) u68 68) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R (R (R Z6910 u40 40) u82 82) u104 104),(R u1 Z16 1)⟩,⟨Z917,(R Z4580 u120 120),(R (R Z7797 u40 40) u104 104),Z917⟩,⟨(R Z2001 u40 40),(R Z5157 u78 78),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2776 u22 22),(R Z5968 u68 68),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z212 1),Z3859,(R (R Z7154 u40 40) u104 104),(R u1 Z212 1)⟩,⟨Z1345,(R (R Z4801 u72 72) u87 87),Z1345,Z1345⟩,⟨Z2249,(R Z5469 u87 87),Z2249,Z2249⟩,⟨Z3068,(R Z6200 u82 82),Z3068,Z3068⟩⟩,⟨⟨(R Z480 u26 26),Z4086,(R (R Z7377 u40 40) u104 104),(R Z480 u26 26)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4957 u87 87),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2362,(R Z5560 u26 26),Z2362,Z2362⟩,⟨(R u127 Z3259 127),Z6538,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,(R Z4387 u26 26),(R Z7685 u92 92),Z676⟩,⟨Z1852,Z5043,Z1852,Z1852⟩,⟨(R u49 Z2551 49),(R (R Z5722 u96 96) u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3489,(R (R (R Z6741 u40 40) u68 68) u104 104),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z6987,(R u65 Z34 65)⟩,⟨(R Z1046 u22 22),(R Z4648 u126 126),(R (R Z7830 u40 40) u104 104),(R Z1046 u22 22)⟩,⟨Z2109,(R (R Z5186 u78 78) u126 126),Z2109,Z2109⟩,⟨(R u127 Z2849 127),(R Z6018 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z258,Z3882,(R Z7223 u82 82),Z258⟩,⟨(R Z1389 u92 92),(R (R Z4821 u26 26) u72 72),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2274,(R (R Z5496 u87 87) u120 120),Z2274,Z2274⟩,⟨(R u122 Z3111 122),Z6264,(R u122 Z3111 122),(R u122 Z3111 122)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4140 u78 78),(R (R Z7472 u40 40) u104 104),(R u79 Z539 79)⟩,⟨Z1712,(R (R Z4976 u26 26) u120 120),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5598 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R Z6575 u40 40) u104 104),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4426 u96 96),(R (R Z7712 u40 40) u104 104),(R u15 Z728 15)⟩,⟨Z1896,(R (R (R Z5091 u78 78) u87 87) u96 96),Z1896,Z1896⟩,⟨(R u113 Z2623 113),Z5755,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3536,(R Z6813 u68 68),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3758,(R (R Z7016 u40 40) u104 104),Z88⟩,⟨(R Z1150 u24 24),Z4716,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u42 Z2158 42),(R (R Z5429 u26 26) u87 87),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z6073 u40 40) u104 104),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z3994 u26 26) u72 72),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u15 Z314 15)⟩,⟨Z1456,(R (R Z4855 u72 72) u96 96),Z1456,Z1456⟩,⟨Z2303,(R Z5515 u26 26),Z2303,Z2303⟩,⟨(R u127 Z3166 127),Z6338,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z579,(R Z4184 u78 78),(R (R Z7616 u40 40) u104 104),Z579⟩,⟨Z1774,Z4993,Z1774,Z1774⟩,⟨(R Z2502 u104 104),(R Z5647 u120 120),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3370,(R (R Z6631 u40 40) u104 104),Z3370,Z3370⟩⟩,⟨⟨(R u79 Z750 79),Z4476,Z7738,(R u79 Z750 79)⟩,⟨Z1924,(R (R Z5109 u26 26) u78 78),Z1924,Z1924⟩,⟨(R Z2673 u20 20),(R Z5785 u126 126),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3585,(R Z6842 u68 68),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z152,Z3809,(R Z7108 u92 92),Z152⟩,⟨Z1274,(R Z4746 u72 72),Z1274,Z1274⟩,⟨Z2223,(R Z5450 u87 87),Z2223,Z2223⟩,⟨(R u63 Z3019 63),(R (R Z6142 u40 40) u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4036 u72 72),(R Z7279 u82 82),(R u1 Z424 1)⟩,⟨Z1499,(R Z4909 u78 78),Z1499,Z1499⟩,⟨Z2345,(R (R (R Z5539 u26 26) u96 96) u120 120),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R Z4360 u87 87) u120 120),(R Z7650 u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1815,Z5015,Z1815,Z1815⟩,⟨(R u113 Z2528 113),Z5678,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3433,(R (R Z6648 u40 40) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z768 15),(R Z4524 u96 96),Z7761,(R u15 Z768 15)⟩,⟨Z1957,(R (R Z5138 u78 78) u96 96),Z1957,Z1957⟩,⟨(R u113 Z2731 113),(R Z5859 u126 126),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R Z6869 u68 68),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,(R (R Z6925 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R Z941 u20 20),(R Z4588 u126 126),(R (R Z7801 u40 40) u104 104),(R Z941 u20 20)⟩,⟨Z2019,(R (R Z5162 u78 78) u120 120),Z2019,Z2019⟩,⟨(R u86 Z2789 86),(R Z5990 u68 68),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z225 65),Z3864,Z7160,(R u65 Z225 65)⟩,⟨Z1355,(R (R Z4807 u72 72) u87 87),Z1355,Z1355⟩,⟨(R u42 Z2253 42),(R Z5473 u87 87),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3089,(R (R (R Z6205 u40 40) u82 82) u104 104),Z3089,Z3089⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4100,Z7390,(R (R Z508 u78 78) u106 106)⟩,⟨Z1629,(R Z4962 u87 87),Z1629,Z1629⟩,⟨(R u42 Z2366 42),(R (R Z5576 u26 26) u126 126),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3264,(R (R Z6543 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨Z683,(R Z4401 u26 26),Z7691,Z683⟩,⟨(R (R Z1867 u68 68) u104 104),(R Z5048 u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R Z5738 u96 96),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3496,(R Z6746 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3721,Z6993,(R u1 Z38 1)⟩,⟨(R u86 Z1059 86),(R Z4684 u120 120),Z7843,(R u86 Z1059 86)⟩,⟨(R Z2133 u106 106),(R (R (R Z5191 u78 78) u120 120) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2880 u40 40),(R Z6034 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3886,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R Z270 u22 22)⟩,⟨Z1400,(R (R (R Z4825 u26 26) u72 72) u126 126),Z1400,Z1400⟩,⟨Z2278,(R Z5501 u87 87),Z2278,Z2278⟩,⟨(R u63 Z3125 63),Z6272,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4152 u78 78),(R (R Z7590 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u42 Z1729 42),(R Z4980 u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5604 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3320,Z6584,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z733 15),Z4440,(R (R Z7716 u40 40) u104 104),(R u15 Z733 15)⟩,⟨Z1901,(R (R Z5096 u78 78) u87 87),Z1901,Z1901⟩,⟨(R u113 Z2635 113),Z5759,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R (R Z6823 u68 68) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3762,(R (R Z7020 u40 40) u104 104),(R u1 Z92 1)⟩,⟨Z1235,(R (R Z4726 u120 120) u126 126),Z1235,Z1235⟩,⟨Z2191,(R Z5434 u87 87),Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z6084,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4002 u72 72),(R Z7254 u82 82),(R u79 Z341 79)⟩,⟨Z1470,(R Z4859 u72 72),Z1470,Z1470⟩,⟨Z2317,(R Z5519 u26 26),Z2317,Z2317⟩,⟨Z3191,Z6414,Z3191,Z3191⟩⟩,⟨⟨Z585,(R Z4322 u87 87),(R (R (R Z7636 u40 40) u92 92) u104 104),Z585⟩,⟨Z1788,Z5000,Z1788,Z1788⟩,⟨(R u49 Z2509 49),(R Z5652 u126 126),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3378,(R (R Z6635 u40 40) u104 104),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z754 79),Z4498,Z7744,(R u79 Z754 79)⟩,⟨Z1932,(R (R Z5113 u26 26) u78 78),Z1932,Z1932⟩,⟨Z2687,Z5803,Z2687,Z2687⟩,⟨Z3595,(R Z6846 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3816,Z7129,(R Z162 u20 20)⟩,⟨Z1283,(R (R Z4750 u72 72) u126 126),Z1283,Z1283⟩,⟨Z2236,(R (R Z5454 u87 87) u96 96),Z2236,Z2236⟩,⟨(R u63 Z3031 63),Z6162,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4048 u72 72) u126 126),(R Z7290 u82 82),(R u65 Z440 65)⟩,⟨Z1510,(R Z4913 u78 78),Z1510,Z1510⟩,⟨Z2350,(R Z5543 u26 26),Z2350,Z2350⟩,⟨(R u63 Z3241 63),(R Z6472 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4365 u87 87) u126 126),(R Z7658 u92 92),(R u15 Z621 15)⟩,⟨Z1821,Z5019,Z1821,Z1821⟩,⟨(R u113 Z2532 113),(R Z5707 u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3451,Z6668,Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4536 u96 96),(R (R Z7769 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1967,(R (R Z5144 u78 78) u96 96),Z1967,Z1967⟩,⟨(R u113 Z2739 113),(R Z5866 u120 120),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R Z6878 u68 68),Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33697 ok33697)
