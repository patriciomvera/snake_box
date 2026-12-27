import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s26997 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3547567) (lf 8707755018878469062716) (lf 155653)) (node (lf 1466531) (lf 119854821228611) (lf 1466531) (lf 1466531)) (node (lf 127008023109831) (lf 1080963974181027894) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 127552476479496) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3359103) (lf 9003056064037875679324) (lf 2885787659)) (node (lf 32438747488267) (lf 981863891657768976) (lf 32438747488267) (lf 32438747488267)) (node (lf 130855776862350) (lf 860264503768612872) (lf 130855776862350) (lf 130855776862350)) (node (lf 16309182643) (lf 101164465455116) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 878294296783290396) (lf 5570453523) (lf 5570453523)) (node (lf 16443187349) (lf 7822176177757792567324) (lf 16443187349) (lf 16443187349)) (node (lf 51133398278219) (lf 860285396771553322) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067180221) (lf 6789167521225479897124) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 85837127537679366701088780) (lf 981880387217866798) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 9224227823600260169882) (lf 9298113868637915480104) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7315726437) (lf 1062958370959122502) (lf 7315726437) (lf 7315726437)) (node (lf 3375385) (lf 103366441533496) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597579) (lf 3424599) (lf 111056043720772) (lf 1597579)) (node (lf 56628540203047) (lf 1080943082922508304) (lf 56628540203047) (lf 56628540203047)) (node (lf 7047094281) (lf 8855392024062220468288) (lf 7047094281) (lf 7047094281)) (node (lf 7584211051) (lf 909801896486141960) (lf 7584211051) (lf 7584211051))) (node (node (lf 3020038157) (lf 107212047581200) (lf 3020038157) (lf 3020038157)) (node (lf 59926403964941) (lf 95660598984728) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 860288693293219852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8121147479) (lf 7748479264659274694668) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046451145187346) (lf 981874339434151964) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 65424633258023) (lf 9297978754052024352796) (lf 65424633258023) (lf 65424633258023)) (node (lf 1810525) (lf 12819300408) (lf 1810525) (lf 1810525)) (node (lf 1056887) (lf 93469628776486) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730829) (lf 107214598504502) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115557187741) (lf 864793387331960876) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 1044956072647655516) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 655428) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 1062977062656868420) (lf 11074117765)) (node (lf 31338833174565) (lf 7600815242275805528080) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436432397) (lf 8855401038958056620110) (lf 5436432397) (lf 5436432397)) (node (lf 1974385) (lf 8707773004689676255240) (lf 1974385) (lf 1974385))) (node (node (lf 3154239499) (lf 963859940119330832) (lf 3154239499) (lf 3154239499)) (node (lf 855780147877691534) (lf 927841584031383576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995624981) (lf 1098983321835044876) (lf 51132995624981) (lf 51132995624981)) (node (lf 13872528070710125199416) (lf 945832893065330700) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642887) (lf 1080956277062393896) (lf 14429642887) (lf 14429642887)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 16375513183) (lf 16980353237) (lf 16980353237)) (node (lf 2056383) (lf 1062940778772955174) (lf 2056383) (lf 2056383))) (node (node (lf 86441664369572614215221262) (lf 927847087293972544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 981901273039798316) (lf 1564859) (lf 1564859)) (node (lf 1908841) (lf 630578719991365640) (lf 1908841) (lf 1908841)) (node (lf 3260715) (lf 14764703824) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3375481) (lf 1098989367538090058) (lf 1122313)) (node (lf 128104447402121) (lf 7896071233846752313360) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315628045) (lf 9298239994716249522262) (lf 7315628045) (lf 7315628045)) (node (lf 140753663525096) (lf 6936714439023520940044) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10035389073414974177288) (lf 100066497314840) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8929061901273685835922) (lf 954876376337989656) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14832803989) (lf 1062954525352886292) (lf 14832803989) (lf 14832803989)) (node (lf 2072701) (lf 9002857866071852417044) (lf 2072701) (lf 2072701))) (node (node (lf 10537361547) (lf 131952334995500) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 783718702192640040) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 1062954527768805432) (lf 1892581) (lf 1892581)) (node (lf 2105537) (lf 909820588183814186) (lf 2105537) (lf 2105537))) (node (node (lf 4362346521) (lf 1080977173353726030) (lf 4362346521) (lf 4362346521)) (node (lf 1597507) (lf 7822347324439237607470) (lf 1597507) (lf 1597507)) (node (lf 131957033582760) (lf 8707601867903835865096) (lf 131957033582760) (lf 131957033582760)) (node (lf 3473719) (lf 9003001997752602951730) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 1044938474622943292) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 131954482544752) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 8855301948771138011194) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584194605) (lf 801715505831755784) (lf 7584194605) (lf 7584194605))) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 129205167055019) (lf 837755296490422296) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465169) (lf 74773166587912) (lf 5436465169) (lf 5436465169)) (node (lf 13724936103172250681444) (lf 111060070252556) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161191059) (lf 878297595318222876) (lf 14161191059) (lf 14161191059)) (node (lf 16443023509) (lf 819740897712635932) (lf 16443023509) (lf 16443023509)) (node (lf 104576584825608357357895706) (lf 860290894329774122) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224653533) (lf 97867541135396) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127663781805736230924) (lf 95668451344430) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723839311931) (lf 9298239969427482083368) (lf 68723839311931) (lf 68723839311931)) (node (lf 7852630117) (lf 990902975072010314) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 12348686392) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1098989367538040900) (lf 1409359877)) (node (lf 100617059377319) (lf 6862891436130552741904) (lf 100617059377319) (lf 100617059377319)) (node (lf 6107521035) (lf 8855401031261475225664) (lf 6107521035) (lf 6107521035)) (node (lf 7449960495) (lf 1044909887320522760) (lf 7449960495) (lf 7449960495))) (node (node (lf 86321394720901) (lf 878294295977984016) (lf 86321394720901) (lf 86321394720901)) (node (lf 59927477723149) (lf 113254932512792) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 105012756250636) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880279) (lf 909804095509397516) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537312403) (lf 89620667629596) (lf 10537312403) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 837755300651417628) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369947) (lf 778308) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 8707628905994274553894) (lf 1007727) (lf 1007727))) (node (node (lf 8117414157133615939724) (lf 878307492936286266) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 139100906021021) (lf 1135009369000722476) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927719) (lf 1098999268176199772) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 15838576708) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3408241) (lf 7748542346939895201862) (lf 4764803079)) (node (lf 57728185999399) (lf 864770297587662864) (lf 57728185999399) (lf 57728185999399)) (node (lf 7315628107) (lf 981897976518230094) (lf 7315628107) (lf 7315628107)) (node (lf 13577380161132323242088) (lf 8707809033486695284744) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 100063611633688) (lf 1466419) (lf 1466419)) (node (lf 64327672045637) (lf 860285395295158292) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 1098955282677628940) (lf 8255266907) (lf 8255266907))) (node (node (lf 31338296188949) (lf 107214061027372) (lf 31338296188949) (lf 31338296188949)) (node (lf 31339772715033) (lf 1134992876326813724) (lf 31339772715033) (lf 31339772715033)) (node (lf 1135028616763703452) (lf 105015306485810) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1153058960071049406) (lf 103365502009386) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 1564833) (lf 981890282822516800) (lf 1564833) (lf 1564833)) (node (lf 11806208975238779568160) (lf 1080981565829988396) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584161893) (lf 9002641686692668473352) (lf 7584161893) (lf 7584161893)) (node (lf 3359023) (lf 120960372670546) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2751602697) (lf 3473785) (lf 9003002010946742485066) (lf 2751602697)) (node (lf 128105521160329) (lf 7896134284241535614992) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523139655) (lf 1135039055815180400) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679219) (lf 6936723446222775697420) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 107215269134360) (lf 79724190736521) (lf 79724190736521)) (node (lf 16443187379) (lf 981901273039798296) (lf 16443187379) (lf 16443187379)) (node (lf 12618104422856248672278) (lf 12819136548) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926889492541) (lf 1044916484390289428) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14698111123) (lf 138549404860460) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 819747499211669544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 990895278490615868) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 1044928579018194986) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 963886881576763476) (lf 1319069) (lf 1319069)) (node (lf 680003) (lf 981880384332185646) (lf 680003) (lf 680003)) (node (lf 7315742763) (lf 93467615510536) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 990893079265837112) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3490127) (lf 9003002003250161090620) (lf 1335429)) (node (lf 15369314469) (lf 138551552344184) (lf 15369314469) (lf 15369314469)) (node (lf 7047012421) (lf 8043744288718243676218) (lf 7047012421) (lf 7047012421)) (node (lf 139104396091621) (lf 8560117987306438590472) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 95668450910254) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981793255562) (lf 92361929850904) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 925777) (lf 1098983321566609416) (lf 925777) (lf 925777)) (node (lf 13724936103172250566740) (lf 127552744914956) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 14161240211) (lf 878304192388087836) (lf 14161240211) (lf 14161240211)) (node (lf 1098979476094877844) (lf 963856087935975452) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 121510733373595) (lf 909832139498405930) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104127525053) (lf 108862657576996) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 121506572230797) (lf 878304194132918326) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221912093) (lf 95665565057068) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852564517) (lf 1098989372571549770) (lf 7852564517) (lf 7852564517)) (node (lf 3391773) (lf 12617023548) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 129749620490308) (lf 2483134469)) (node (lf 127005875314855) (lf 8043483056850111528976) (lf 127005875314855) (lf 127005875314855)) (node (lf 1053962173398212802) (lf 9298239982621621616704) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 891787498379329544) (lf 16175194319) (lf 16175194319))) (node (node (lf 85771571798154) (lf 819744752043212816) (lf 85771571798154) (lf 85771571798154)) (node (lf 61026049810471) (lf 131948911886360) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056162730178) (lf 909804096918732812) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577650871) (lf 1044912086343778316) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 92369915838504) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 100617327796375) (lf 8855301932278463594524) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 1564752) (lf 6241820701) (lf 6241820701)) (node (lf 909407) (lf 11140726822) (lf 909407) (lf 909407))) (node (node (lf 270359) (lf 963872585778118714) (lf 270359) (lf 270359)) (node (lf 16980091037) (lf 981890277923356716) (lf 16980091037) (lf 16980091037)) (node (lf 16577798375) (lf 5460866824533992112136) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 127556637229126) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3506545) (lf 1062958370958999622) (lf 10134560903)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 7315529797) (lf 8855401042256591503444) (lf 7315529797) (lf 7315529797)) (node (lf 13577380161132188991568) (lf 9003001974662858768392) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 13892706443) (lf 1134996725959720976) (lf 13892706443) (lf 13892706443)) (node (lf 11289920813158002606098) (lf 981886979388424216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12544308438262509879364) (lf 909832138022010900) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980599003) (lf 103364025614356) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428900450345598984) (lf 107215269134380) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023593) (lf 864783491727196200) (lf 66524816023593) (lf 66524816023593)) (node (lf 2105565) (lf 1098983324385181746) (lf 2105565) (lf 2105565)) (node (lf 8658034801) (lf 127554758180906) (lf 8658034801) (lf 8658034801))) (node (node (lf 1237135) (lf 105564055994432) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705568800) (lf 119854821228588) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121032745) (lf 7305577260705321746440) (lf 8121032745) (lf 8121032745)) (node (lf 3162419) (lf 129757136912476) (lf 3162419) (lf 3162419)))) (node (node (node (lf 92918464454789) (lf 3219847) (lf 1062970465587003472) (lf 92918464454789)) (node (lf 1044936279962468488) (lf 8855391997673941401616) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 100949364644900102929432590) (lf 105014769737770) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 6567806579146423091212) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724123619464) (lf 117660831105048) (lf 79724123619464) (lf 79724123619464)) (node (lf 12013838485) (lf 981902372551442456) (lf 12013838485) (lf 12013838485)) (node (lf 14430134423) (lf 909832139095752740) (lf 14430134423) (lf 14430134423)) (node (lf 68726792364093) (lf 9002920916466635718676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8043618171440365453450) (lf 878304193596047406) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001394393259) (lf 864783495485456424) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892515) (lf 115455096930372) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 1062942977796210730) (lf 3408145) (lf 3408145))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 696389) (lf 7822284278442500816950) (lf 696389) (lf 696389)) (node (lf 16846266603) (lf 8560054936911655288840) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 8707854095871248138296) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335431) (lf 3277139) (lf 108857020432452) (lf 1335431)) (node (lf 56628003282983) (lf 864770297587499024) (lf 56628003282983) (lf 56628003282983)) (node (lf 7047012361) (lf 7822347334334842257472) (lf 7047012361) (lf 7047012361)) (node (lf 138554573168874) (lf 8560136001704948105224) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624500363) (lf 119857706909763) (lf 13624500363) (lf 13624500363)) (node (lf 24741897609229) (lf 981877083783626776) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 860280996711710732) (lf 1728595) (lf 1728595)) (node (lf 16980549845) (lf 8117396131735627300876) (lf 16980549845) (lf 16980549845))) (node (node (lf 15944596496389) (lf 927848736091652124) (lf 15944596496389) (lf 15944596496389)) (node (lf 31339772796967) (lf 6863008536317934354460) (lf 31339772796967) (lf 31339772796967)) (node (lf 990912328639266970) (lf 990896932791222314) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 9445872513899808129212) (lf 129753378816036) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682637) (lf 954870335600754742) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658630518499585654812) (lf 954863182198259756) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 15638241445) (lf 1044950569250971730) (lf 15638241445) (lf 15638241445)) (node (lf 3522845) (lf 127555966140476) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9463472261) (lf 3260771) (lf 1098993765584617540) (lf 9463472261)) (node (lf 8486285992611741450374) (lf 6420223621556246741008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8634058124478159274122) (lf 8855392031758801862734) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 9002902895471056437256) (lf 16040911055) (lf 16040911055))) (node (node (lf 1140973579) (lf 927831143100301328) (lf 1140973579) (lf 1140973579)) (node (lf 11142328850567594819598) (lf 864786790262095896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8929206034056095482002) (lf 990868890211549196) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13872528070710259515496) (lf 7748542315054057996300) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 5838921751) (lf 878304193193394216) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8043708243428550230044) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 15570821224) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 7305757421183091310630) (lf 2105583) (lf 2105583))) (node (node (lf 221199) (lf 1080971125435793466) (lf 221199) (lf 221199)) (node (lf 516155) (lf 954876376337989676) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 6567671468958578475016) (lf 16040911015) (lf 16040911015)) (node (lf 3424553) (lf 120959835799626) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3277173) (lf 9003056051943247773766) (lf 13355835527)) (node (lf 92919941079177) (lf 7896044212248988041232) (lf 92919941079177) (lf 92919941079177)) (node (lf 7315529741) (lf 8855419057754612645974) (lf 7315529741) (lf 7315529741)) (node (lf 1153054011731837160) (lf 666609715228344332) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7600842263877932630150) (lf 92369915805720) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16308953267) (lf 981890277923356696) (lf 16308953267) (lf 16308953267)) (node (lf 134705007206611) (lf 990896931314827284) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846250203) (lf 120956211920916) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 116561319460908) (lf 6107144219) (lf 6107144219)) (node (lf 12416639145) (lf 1080956277062205480) (lf 12416639145) (lf 12416639145)) (node (lf 942181) (lf 909832140437930040) (lf 942181) (lf 942181)) (node (lf 2105597) (lf 8707691958588081111082) (lf 2105597) (lf 2105597))) (node (node (lf 2214830105) (lf 954876383787122766) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231151800) (lf 7822239238048180518958) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131957033582820) (lf 9002677715489687502856) (lf 131957033582820) (lf 131957033582820)) (node (lf 3309875) (lf 134156257230956) (lf 3309875) (lf 3309875)))) (node (node (node (lf 92368171745412) (lf 3441021) (lf 8707854110164899299410) (lf 92368171745412)) (node (lf 25841543503883) (lf 8855401004873196158992) (lf 25841543503883) (lf 25841543503883)) (node (lf 131405532684431) (lf 12818571332) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 765688907835981836) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 13087211544) (lf 1204243) (lf 1204243)) (node (lf 12685090965) (lf 1135026961187029016) (lf 12685090965) (lf 12685090965)) (node (lf 1108003719927611542) (lf 1062954526426628132) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139105067245805) (lf 6272640672762163413028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237020685) (lf 954858789453594670) (lf 51129237020685) (lf 51129237020685)) (node (lf 7010609527555859234970) (lf 927833890268758056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990851) (lf 129755190755396) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 11945934898) (lf 3522833) (lf 3522833))) (node (node (lf 417827) (lf 1135024766928781398) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 9298023804341949300790) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 9127362568) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 990895278289092668) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 9002902924058358759484) (lf 286725)) (node (lf 1351717) (lf 119859854639194) (lf 1351717) (lf 1351717)) (node (lf 118211393151111) (lf 1135007169977974838) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389501035) (lf 129751499767816) (lf 8389501035) (lf 8389501035))) (node (node (lf 5033287691) (lf 3383707) (lf 9003074078436385194076) (lf 5033287691)) (node (lf 90068884532267570048622626) (lf 9298239956233342550032) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1071970524325265550) (lf 860280996443275272) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 9224480056519836713138) (lf 103363488743436) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10134659219) (lf 89620667007004) (lf 10134659219) (lf 10134659219)) (node (lf 12684927125) (lf 8855193845887406506012) (lf 12684927125) (lf 12684927125)) (node (lf 67626206978123) (lf 801734198536060970) (lf 67626206978123) (lf 67626206978123)) (node (lf 141304224719085) (lf 6936741473815424745508) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 85837127663781805736280084) (lf 981891932828155950) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1548349) (lf 963862687287787560) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 111063492853834) (lf 7852597349) (lf 7852597349)) (node (lf 3408153) (lf 12348588088) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3473751) (lf 990902974870536260) (lf 1335443)) (node (lf 88859811120685952419553314) (lf 79172890460176) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1663051) (lf 954868682172563520) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 74772159954952) (lf 7584211047) (lf 7584211047))) (node (node (lf 24740957888517) (lf 734172510832263184) (lf 24740957888517) (lf 24740957888517)) (node (lf 33538124849165) (lf 100059182366744) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438002440724053245970) (lf 860290892316508172) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147447) (lf 8117414146134136815628) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981044251920580612) (lf 981891931620196380) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93694038668630720082395158) (lf 7084387479601361141788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6241869909) (lf 12819333180) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 6567806593440074252326) (lf 1056879) (lf 1056879))) (node (node (lf 6936696433977169445004) (lf 1135007172595253302) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139101174472891) (lf 954865381221548076) (lf 139101174472891) (lf 139101174472891)) (node (lf 7986815079) (lf 1044956066809110620) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 14093533252) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 1099005860212703300) (lf 11074183301)) (node (lf 22542605918217) (lf 8855193839290336739344) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241738821) (lf 963883578008715342) (lf 6241738821) (lf 6241738821)) (node (lf 70926084186217) (lf 1044909887320621064) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 3154239495) (lf 963877532305375248) (lf 3154239495) (lf 3154239495)) (node (lf 1071961176664260774) (lf 954863182198259736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135158341) (lf 860277698713649172) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 990868890010124300) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 92369916461096) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558569) (lf 8855419025868775440412) (lf 35737953558569) (lf 35737953558569)) (node (lf 14832803997) (lf 860290894866645042) (lf 14832803997) (lf 14832803997)) (node (lf 2023663) (lf 9003001991155533185062) (lf 2023663) (lf 2023663))) (node (node (lf 1319067) (lf 927848738507571264) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 1080980466318344236) (lf 1564855) (lf 1564855)) (node (lf 66528037642343) (lf 7748263089678137262088) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375405) (lf 15570108496) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1677795335) (lf 3408249) (lf 8117513259410799607882) (lf 1677795335)) (node (lf 101716168319113) (lf 864770301345923088) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802479684) (lf 1135024762164019286) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1990771) (lf 738667310071709708) (lf 1990771) (lf 1990771))) (node (node (lf 10035389081661512728588) (lf 107214597963800) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12685090995) (lf 981897974504865816) (lf 12685090995) (lf 12685090995)) (node (lf 16443416725) (lf 1062930883168428052) (lf 16443416725) (lf 16443416725)) (node (lf 68727732084845) (lf 891794094777991188) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12550643867) (lf 131954482479148) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 7084369471799921393704) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 105015977476156) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 93463857627178) (lf 3162371) (lf 3162371))) (node (node (lf 4362346513) (lf 113262784872526) (lf 4362346513) (lf 4362346513)) (node (lf 565315) (lf 8855392014166615818286) (lf 565315) (lf 565315)) (node (lf 131957033566376) (lf 6272640657369000624136) (lf 131957033566376) (lf 131957033566376)) (node (lf 3506487) (lf 891813885987291192) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1106053) (lf 3408207) (lf 1062952873400860732) (lf 1106053)) (node (lf 10773348921001831055364) (lf 1135039058432458864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1035945575395639430) (lf 864793391090106426) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8389500973) (lf 8560090965708674318344) (lf 8389500973) (lf 8389500973))) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 129204361715851) (lf 864776894657298456) (lf 129204361715851) (lf 129204361715851)) (node (lf 7583965263) (lf 945860934235734024) (lf 7583965263) (lf 7583965263)) (node (lf 13724936103172250681428) (lf 9395896332) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 12013723795) (lf 819744752848519196) (lf 12013723795) (lf 12013723795)) (node (lf 846777896962130068) (lf 864776894657429532) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 121510733439179) (lf 846770194809847850) (lf 121510733439179) (lf 121510733439179)) (node (lf 139104664527069) (lf 101166076067876) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 86322065875085) (lf 107214061633582) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064438813) (lf 1134999473396580392) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693637) (lf 1044946171204460618) (lf 7315693637) (lf 7315693637)) (node (lf 3522841) (lf 120958627840056) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 115454224498756) (lf 2483101701)) (node (lf 96218610196615) (lf 7084252365015470014480) (lf 96218610196615) (lf 96218610196615)) (node (lf 99740291233317385788735498) (lf 9298122889031309770816) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 1062924286098440200) (lf 7449731119) (lf 7449731119))) (node (node (lf 702640716170477700) (lf 89619861700624) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068532865973856059404) (lf 116553870049304) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605361361107) (lf 76972189843468) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880247) (lf 76971183210508) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525670547) (lf 107212853674012) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 9297996768450533867548) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869853) (lf 13289119814) (lf 6241869853) (lf 6241869853)) (node (lf 1007711) (lf 97867675353126) (lf 1007711) (lf 1007711))) (node (node (lf 8117414155484147122316) (lf 927843788759089210) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559197) (lf 927847081589604396) (lf 12953559197) (lf 12953559197)) (node (lf 7986798631) (lf 1062977062656868447) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 16375513156) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3441009) (lf 8117477228414757322822) (lf 2617368583)) (node (lf 57727112241161) (lf 927820693310373904) (lf 57727112241161) (lf 57727112241161)) (node (lf 6241738765) (lf 9298140911126400680014) (lf 6241738765) (lf 6241738765)) (node (lf 13577312605488510992464) (lf 9002956938666584981512) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11745239183) (lf 1080971122617221136) (lf 11745239183) (lf 11745239183)) (node (lf 32439284424723) (lf 1135007169977434136) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995510293) (lf 846758100181942292) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 8707854071681992327180) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 100066497314860) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 783718697226567720) (lf 66524279136297) (lf 66524279136297)) (node (lf 778331) (lf 945860937054306354) (lf 778331) (lf 778331)) (node (lf 8658067577) (lf 11409063978) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269911) (lf 981891934036115520) (lf 1269911) (lf 1269911)) (node (lf 11806492703664705601592) (lf 117655797940268) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8121098345) (lf 81372987424776) (lf 8121098345) (lf 8121098345)) (node (lf 3408175) (lf 129756465823826) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2751668233) (lf 3506553) (lf 8707908148962381332554) (lf 2751668233)) (node (lf 828755251310133384) (lf 8855364976076177129488) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 61028331806791) (lf 105012488036360) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896947) (lf 747674509326467084) (lf 7986896947) (lf 7986896947))) (node (node (lf 88520417976457) (lf 113262784528408) (lf 88520417976457) (lf 88520417976457)) (node (lf 12685041829) (lf 1080980466318344216) (lf 12685041829) (lf 12685041829)) (node (lf 12618104422856248573974) (lf 860290893927120932) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329366109) (lf 1062930883168206868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550627467) (lf 819750800632234030) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 8855274917277769089064) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 108858027065412) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 1062942977796112426) (lf 3293443) (lf 3293443))) (node (node (lf 12953329809) (lf 981901280086278228) (lf 12953329809) (lf 12953329809)) (node (lf 1630403) (lf 1135002771931463726) (lf 1630403) (lf 1630403)) (node (lf 7449960523) (lf 765686708007419912) (lf 7449960523) (lf 7449960523)) (node (lf 3440955) (lf 1062950674377506872) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3539279) (lf 8707908141265799938108) (lf 1597573)) (node (lf 1026913085091496068) (lf 756683904919994384) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4765294601) (lf 8855419042361449857082) (lf 4765294601) (lf 4765294601)) (node (lf 1135039063399416036) (lf 846751501300236296) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 102265520676922) (lf 13624270987) (lf 13624270987)) (node (lf 1053944578863022218) (lf 819747494782369816) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 663569) (lf 860268902083624972) (lf 663569) (lf 663569)) (node (lf 16980549875) (lf 129751768203276) (lf 16980549875) (lf 16980549875))) (node (node (lf 14161436819) (lf 864780749122306076) (lf 14161436819) (lf 14161436819)) (node (lf 1098981675118133396) (lf 981870486713892892) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 138003407855819) (lf 105014769614890) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445872513900345131228) (lf 11006509092) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 88521223348365) (lf 864791194952532022) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311917) (lf 837769590141796396) (lf 68723839311917) (lf 68723839311917)) (node (lf 6778560549) (lf 115461539381328) (lf 6778560549) (lf 6778560549)) (node (lf 3440925) (lf 108864268189756) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 134148203872324) (lf 2483200005)) (node (lf 100617059360903) (lf 702640714760290320) (lf 100617059360903) (lf 100617059360903)) (node (lf 981897982089117834) (lf 1135012667536113728) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 7748524298456525225992) (lf 16175194287) (lf 16175194287))) (node (node (lf 85771370446980) (lf 837759150552727568) (lf 85771370446980) (lf 85771370446980)) (node (lf 11142112669538808283150) (lf 8053424152) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8043744303020015894674) (lf 76972189941772) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1112522164304265398) (lf 1062926485121695756) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1237015) (lf 107213658357800) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 864776898415689756) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718556701) (lf 778320) (lf 68725718556701) (lf 68725718556701)) (node (lf 115457138689183988937637950) (lf 127554489745446) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270351) (lf 981886984287633466) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 1080969471201902636) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15638257863) (lf 6051162634893771505672) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 129755660517446) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3539313) (lf 8560280150977884684358) (lf 11208302727)) (node (lf 57728185999369) (lf 8043600150440423374864) (lf 57728185999369) (lf 57728185999369)) (node (lf 5436383245) (lf 8855419056655101018196) (lf 5436383245) (lf 5436383245)) (node (lf 132507192107241) (lf 9003056017858387312648) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 1135014318145765392) (lf 11745222791) (lf 11745222791)) (node (lf 11289920815357025861650) (lf 1135009369000722456) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14832804051) (lf 909808494965243924) (lf 14832804051) (lf 14832804051)) (node (lf 16980598971) (lf 9932668948) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345582600) (lf 113260637044780) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 66524816023577) (lf 927833887449907240) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810593) (lf 105015709040696) (lf 1810593) (lf 1810593)) (node (lf 8658034753) (lf 129753781469226) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 107215269593152) (lf 1564815) (lf 1564815)) (node (lf 106115557171361) (lf 131949449314348) (lf 106115557171361) (lf 106115557171361)) (node (lf 108807751488355205487820840) (lf 666607517010395144) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3195187) (lf 134155183489116) (lf 3195187) (lf 3195187)))) (node (node (node (lf 756683911430455428) (lf 3375485) (lf 1062977062656868432) (lf 756683911430455428)) (node (lf 1044936279962452104) (lf 954842293893496848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 131405532717255) (lf 1564767) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 6936741460621285212172) (lf 16846332147) (lf 16846332147))) (node (node (lf 87970662170764) (lf 119859854393368) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443138213) (lf 1080981565829988376) (lf 16443138213) (lf 16443138213)) (node (lf 16577650887) (lf 945860936114782244) (lf 16577650887) (lf 16577650887)) (node (lf 114852675792889672658419804) (lf 1062930883168305172) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1286173) (lf 864786796906020910) (lf 1286173) (lf 1286173)) (node (lf 102816351084699) (lf 9298023796645367906344) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 120959097602116) (lf 1990891) (lf 1990891)) (node (lf 3440913) (lf 9003001993354556440618) (lf 3440913) (lf 3440913))) (node (node (lf 303139) (lf 981902379597906006) (lf 303139) (lf 303139)) (node (lf 827461) (lf 8043645207327418089526) (lf 827461) (lf 827461)) (node (lf 15906726091) (lf 8707628889501600137224) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 909830483788464188) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 1044943972181000260) (lf 1597575)) (node (lf 30239321546759) (lf 954842291477086224) (lf 30239321546759) (lf 30239321546759)) (node (lf 7047094341) (lf 8043708263219759530048) (lf 7047094341) (lf 7047094341)) (node (lf 138554371817700) (lf 8707709954294892953608) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1155085) (lf 131954482479139) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 1080956277062172696) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 765688908842614796) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443547861) (lf 8707691942095406694412) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190542357) (lf 954870333855924252) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796951) (lf 7084369465202851627036) (lf 31339772796951) (lf 31339772796951)) (node (lf 1126020867820241050) (lf 1044940128319766570) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 9335178535360133824700) (lf 8707691955289546227748) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386137229) (lf 963877534855512118) (lf 103914386137229) (lf 103914386137229)) (node (lf 11658900736126696767532) (lf 981884780365135916) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 16443613413) (lf 1062964973599031378) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 129754989428796) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3309923) (lf 1044956066809086020) (lf 10000343173)) (node (lf 8486322021408760414342) (lf 6715371526736136437776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436432453) (lf 954876378753957966) (lf 5436432453) (lf 5436432453)) (node (lf 16040911023) (lf 909801896888844296) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973575) (lf 927848735286345744) (lf 1140973575) (lf 1140973575)) (node (lf 96218744414351) (lf 954858784151683096) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 1044912086343999500) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259515448) (lf 8117477196528920117260) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 878307491728326696) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 8855364982673246896156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 15839256684) (lf 14832853149) (lf 14832853149)) (node (lf 2105535) (lf 909818389160558630) (lf 2105535) (lf 2105535))) (node (node (lf 778267) (lf 102265521111098) (lf 778267) (lf 778267)) (node (lf 516151) (lf 963883575726948396) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 6936606350433440595976) (lf 16577781959) (lf 16577781959)) (node (lf 3522857) (lf 127556905664586) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208417415) (lf 3309941) (lf 945866977925791818) (lf 11208417415)) (node (lf 128104447402149) (lf 9297996761853464100880) (lf 128104447402149) (lf 128104447402149)) (node (lf 7315628101) (lf 981902374564741206) (lf 7315628101) (lf 7315628101)) (node (lf 132507124990184) (lf 6272631652368769122316) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1187857) (lf 10939105304) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1080969471201902616) (lf 12550824083) (lf 12550824083)) (node (lf 121510330785941) (lf 990873288258060308) (lf 121510330785941) (lf 121510330785941)) (node (lf 16846250171) (lf 129752305074196) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107389979) (lf 117658683621420) (lf 6107389979) (lf 6107389979)) (node (lf 106115288719529) (lf 92367030157352) (lf 106115288719529) (lf 106115288719529)) (node (lf 827459) (lf 105015709139000) (lf 827459) (lf 827459)) (node (lf 17249050817) (lf 846770192997908522) (lf 17249050817) (lf 17249050817))) (node (node (lf 2214830097) (lf 963883583041880142) (lf 2214830097) (lf 2214830097)) (node (lf 9445602264933595545760) (lf 7822257252446690033710) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1080992019110461608) (lf 6272631650169745866760) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326259) (lf 97861904138290) (lf 3326259) (lf 3326259)))) (node (node (node (lf 92368641532038) (lf 3473789) (lf 9003002015344788996178) (lf 92368641532038)) (node (lf 58827026571307) (lf 963849493148254224) (lf 58827026571307) (lf 58827026571307)) (node (lf 130855776895174) (lf 115461539487826) (lf 130855776895174) (lf 130855776895174)) (node (lf 16577880243) (lf 8560054939110678544396) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 138549404860440) (lf 3422724115) (lf 3422724115)) (node (lf 16443220153) (lf 131949449314328) (lf 16443220153) (lf 16443220153)) (node (lf 1761493) (lf 765703202493775910) (lf 1761493) (lf 1761493)) (node (lf 139105067245789) (lf 91270471270436) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 51131384569877) (lf 954870335063883822) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150620029098) (lf 8043735271623384268840) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990819) (lf 129749620613188) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 108863597101106) (lf 3178773) (lf 3178773))) (node (node (lf 1351843) (lf 1080983768276009050) (lf 1351843) (lf 1351843)) (node (lf 5839118407) (lf 954863184614424630) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 108860778528776) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 1044938474622844988) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155659) (lf 3457357) (lf 7748542341442337062972) (lf 155659)) (node (lf 24741763391493) (lf 1135026963804553306) (lf 24741763391493) (lf 24741763391493)) (node (lf 1035945575865442498) (lf 7600923351756606799930) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8389533805) (lf 134149546344456) (lf 8389533805) (lf 8389533805))) (node (node (lf 2885902347) (lf 3408255) (lf 9003074085033454960744) (lf 2885902347)) (node (lf 90068884532266470469812234) (lf 1134986279257047056) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 663631) (lf 9127321608) (lf 663631) (lf 663631)) (node (lf 2007157) (lf 9395798028) (lf 2007157) (lf 2007157))) (node (node (lf 10403094675) (lf 107212853051420) (lf 10403094675) (lf 10403094675)) (node (lf 16443220133) (lf 756690507358601244) (lf 16443220133) (lf 16443220133)) (node (lf 51133398212635) (lf 860288695306485802) (lf 51133398212635) (lf 51133398212635)) (node (lf 141304224719069) (lf 765702101975515172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 85837127663781805736280076) (lf 1080959579020197934) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026797) (lf 981877085797302312) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258181) (lf 945866985240674378) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 108863999754296) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3490135) (lf 1044946171204288580) (lf 1597587)) (node (lf 88859811084653856798556166) (lf 1134986279256260624) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6107553867) (lf 9298113881832055013440) (lf 6107553867) (lf 6107553867)) (node (lf 7584211023) (lf 945830694041976840) (lf 7584211023) (lf 7584211023))) (node (node (lf 3020136461) (lf 878287698908119056) (lf 3020136461) (lf 3020136461)) (node (lf 59927477723173) (lf 102258474057752) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020455122562727954) (lf 846753702135431180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986798647) (lf 8707709956493916209164) (lf 7986798647) (lf 7986798647))) (node (node (lf 10182981046450943836164) (lf 1080953531236483100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855654) (lf 7822257242551085383708) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 12617244732) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 6789167522324991524902) (lf 1056863) (lf 1056863))) (node (node (lf 8117288054694580748428) (lf 1135014320695902262) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685107357) (lf 1080966172666970156) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 1062970471157170268) (lf 7047274567) (lf 7047274567)) (node (lf 3178789) (lf 14764703812) (lf 3178789) (lf 3178789)))) (node (node (node (lf 738671712145571973) (lf 3285391) (lf 1099008059235991620) (lf 738671712145571973)) (node (lf 57727112241189) (lf 756683910288834576) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315480645) (lf 9298122896727891165262) (lf 7315480645) (lf 7315480645)) (node (lf 62129722695761) (lf 1098953083654373384) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 981874338628845584) (lf 5301985295) (lf 5301985295)) (node (lf 1071961176664260750) (lf 981884780365135896) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 46734814781461) (lf 860280997248581652) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 1044912086343876620) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 1134999476013858856) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35737953558553) (lf 1080949680529866780) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 97862910771250) (lf 16980353181) (lf 16980353181)) (node (lf 2023615) (lf 97867943788586) (lf 2023615) (lf 2023615))) (node (node (lf 1319063) (lf 954870336271843392) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 116556286296108) (lf 1564847) (lf 1564847)) (node (lf 8121032807) (lf 8117197971152999383048) (lf 8121032807) (lf 8121032807)) (node (lf 3391789) (lf 15838576720) (lf 3391789) (lf 3391789)))) (node (node (node (lf 22541666230281) (lf 3424633) (lf 9002956974950468698186) (lf 22541666230281)) (node (lf 128105521160357) (lf 9298023783451228373008) (lf 128105521160357) (lf 128105521160357)) (node (lf 12249124504285802430476) (lf 1080983765390327898) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 8255348851) (lf 6272640659568023879692) (lf 8255348851) (lf 8255348851))) (node (node (lf 10035389081661512728584) (lf 102265520603160) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 12416606373) (lf 113257751363608) (lf 12416606373) (lf 12416606373)) (node (lf 1098999269653364884) (lf 1098983322371915796) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727732019261) (lf 81369229721620) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698127515) (lf 10939727916) (lf 14698127515) (lf 14698127515)) (node (lf 67624059232307) (lf 8043600163634562908200) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 103360468910140) (lf 1990885) (lf 1990885)) (node (lf 3219847) (lf 945849385739649066) (lf 3219847) (lf 3219847))) (node (node (lf 10805813393) (lf 1135020366734786638) (lf 10805813393) (lf 10805813393)) (node (lf 581699) (lf 954858786567913518) (lf 581699) (lf 581699)) (node (lf 1925227) (lf 91268592222216) (lf 1925227) (lf 1925227)) (node (lf 3522871) (lf 909828284765208632) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 9002956967253887303740) (lf 1138821)) (node (lf 10773348923200854310916) (lf 1135039060579942512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8486466157489704943750) (lf 9298023806540972556346) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110016824881924623630630956) (lf 8707664918298619166728) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476770955) (lf 89619861889040) (lf 11476770955) (lf 11476770955)) (node (lf 837765199679471754) (lf 954848888546885656) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 5436465169) (lf 1044909887320743944) (lf 5436465169) (lf 5436465169)) (node (lf 13724918087124272316500) (lf 115458116829196) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 14161207443) (lf 878301993364799516) (lf 14161207443) (lf 14161207443)) (node (lf 1098981675520901284) (lf 927827290380140572) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 138003542139091) (lf 105014769516586) (lf 138003542139091) (lf 138003542139091)) (node (lf 139104664527037) (lf 103365099356196) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 121506572230805) (lf 1135002774548742190) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860077) (lf 864786790262095916) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 1062960575552520266) (lf 7315693605) (lf 7315693605)) (node (lf 3277083) (lf 127555697705016) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3473755) (lf 120952453726276) (lf 4630585349)) (node (lf 127005338443943) (lf 7822122127965194256400) (lf 127005338443943) (lf 127005338443943)) (node (lf 129207314800843) (lf 8855419045659984740416) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 1098953083654275080) (lf 16175194347) (lf 16175194347))) (node (node (lf 702640716170477700) (lf 107212047745040) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1433647) (lf 117653515894808) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 891789698409218060) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577781975) (lf 945832893065232396) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537312389) (lf 1134996726765027356) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 7600923335263932383260) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725718605853) (lf 13288333382) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 101166210285606) (lf 974959) (lf 974959))) (node (node (lf 8117414157133615890572) (lf 927848738104918074) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 16980123837) (lf 954868679756480556) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 1099005865245966440) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 111063962566726) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3457393) (lf 8707773038774536716358) (lf 4765048839)) (node (lf 31338833158153) (lf 1080943082922672144) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315480589) (lf 9298239990318203011150) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132323242064) (lf 8560280116893024223240) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 13892722831) (lf 89619862323216) (lf 13892722831) (lf 13892722831)) (node (lf 63225878470707) (lf 864793387331960856) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327672045589) (lf 105013293121556) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 8707908114877520871436) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330428900450345598996) (lf 102265520603180) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 66524279136281) (lf 819747494782402600) (lf 66524279136281) (lf 66524279136281)) (node (lf 778327) (lf 990896933328093234) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 108863060230186) (lf 8658067569) (lf 8658067569))) (node (node (lf 1269903) (lf 1080969474624847936) (lf 1269903) (lf 1269903)) (node (lf 96718788228421268288241696) (lf 1135024762163740716) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642281) (lf 6936642379230459625480) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440943) (lf 134154512400466) (lf 3440943) (lf 3440943)))) (node (node (node (lf 79790579942186610048679940) (lf 3539321) (lf 1062964968028782672) (lf 79790579942186610048679940)) (node (lf 1044936279962468516) (lf 7896161305839299887120) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 61028197523471) (lf 105012756471820) (lf 61028197523471) (lf 61028197523471)) (node (lf 8255332403) (lf 8707610877302113878028) (lf 8255332403) (lf 8255332403))) (node (node (lf 720655664502898824) (lf 116561319460888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685041813) (lf 116556286296088) (lf 12685041813) (lf 12685041813)) (node (lf 14430134471) (lf 105014366863396) (lf 14430134471) (lf 14430134471)) (node (lf 68727329366077) (lf 891794095449096212) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698111115) (lf 878301994572759086) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 7822284270745919422504) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990887) (lf 111057050353732) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 8707755008982864412714) (lf 3293449) (lf 3293449))) (node (node (lf 1319057) (lf 1080980471888609364) (lf 1319057) (lf 1319057)) (node (lf 1663171) (lf 7084387493895012302902) (lf 1663171) (lf 1663171)) (node (lf 7181262891) (lf 7453250292487068925960) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 8117477220718175928376) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 9003056046445689634876) (lf 1138823)) (node (lf 1368103) (lf 79167790186512) (lf 1368103) (lf 1368103)) (node (lf 7047094343) (lf 981886981401952314) (lf 7047094343) (lf 7047094343)) (node (lf 1135039063399416036) (lf 846751502105542664) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 105564055560256) (lf 11476885643) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 864783491727163416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7583965201) (lf 666609717040283660) (lf 7583965201) (lf 7583965201)) (node (lf 16443662549) (lf 134149814779916) (lf 16443662549) (lf 16443662549))) (node (node (lf 1220629) (lf 878307490923020316) (lf 1220629) (lf 1220629)) (node (lf 1098981675520786580) (lf 1080949679992438812) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 120410684874907) (lf 93464864358442) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445872513900345131196) (lf 120957285662756) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121506840682645) (lf 878307492667850806) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311901) (lf 864791188308672556) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906709733) (lf 134153237332048) (lf 15906709733) (lf 15906709733)) (node (lf 3473693) (lf 12617121852) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630683653) (lf 3514795) (lf 1044950569250865220) (lf 4630683653)) (node (lf 6715398561535624495238) (lf 9297861653864642740240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053955576127045770) (lf 7896161339924160348238) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 8117459179931387346952) (lf 16040943823) (lf 16040943823))) (node (node (lf 85771571798148) (lf 864780748316999696) (lf 85771571798148) (lf 85771571798148)) (node (lf 11142328850567594852390) (lf 138546786959384) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8929188018558074372242) (lf 945860934504169484) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 70926621122665) (lf 9002902897670079692812) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3691192343) (lf 783718705078321192) (lf 3691192343) (lf 3691192343)) (node (lf 135801968418967) (lf 9298023790048298139676) (lf 135801968418967) (lf 135801968418967)) (node (lf 8389369885) (lf 14094426194) (lf 8389369885) (lf 8389369885)) (node (lf 2105595) (lf 129753513033766) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 981891933633462330) (lf 778273) (lf 778273)) (node (lf 1564735) (lf 105561169854508) (lf 1564735) (lf 1564735)) (node (lf 15638257831) (lf 6272523563778688778248) (lf 15638257831) (lf 15638257831)) (node (lf 3260711) (lf 134153707094086) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355786375) (lf 3178869) (lf 8707854103567829532742) (lf 13355786375)) (node (lf 10920940896786378440712) (lf 819734305072136208) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315628113) (lf 981901275053113428) (lf 7315628113) (lf 7315628113)) (node (lf 141303419347177) (lf 9003074032256896827400) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13892706439) (lf 89620666875928) (lf 13892706439) (lf 13892706439)) (node (lf 12550856883) (lf 927847081589604376) (lf 12550856883) (lf 12550856883)) (node (lf 16443416787) (lf 105013293219860) (lf 16443416787) (lf 16443416787)) (node (lf 16846315739) (lf 9932767252) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269787) (lf 113262784528428) (lf 1269787) (lf 1269787)) (node (lf 66524279021593) (lf 954855485616783400) (lf 66524279021593) (lf 66524279021593)) (node (lf 17181671584) (lf 101161445654584) (lf 17181671584) (lf 17181671584)) (node (lf 8657969217) (lf 134151828045866) (lf 8657969217) (lf 8657969217))) (node (node (lf 855771900466610318) (lf 1135012670153392192) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 141300197728441) (lf 1135039055815114796) (lf 141300197728441) (lf 141300197728441)) (node (lf 132506789404841) (lf 7748299118475156291592) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227955) (lf 129757942218856) (lf 3227955) (lf 3227955)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 1099005860212703312) (lf 79174032212100)) (node (lf 1400875) (lf 9298113855443775946768) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 105015306608690) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 765688907030675468) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 131954482479128) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443138197) (lf 1080983764853276696) (lf 16443138197) (lf 16443138197)) (node (lf 14430036119) (lf 990896932388569124) (lf 14430036119) (lf 14430036119)) (node (lf 114852675792889672658288700) (lf 8560280123490093989908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 33537319477269) (lf 878307492130979886) (lf 33537319477269) (lf 33537319477269)) (node (lf 138001260109995) (lf 7822347321140702724136) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 120952655151172) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 8707908131370195288106) (lf 3457297) (lf 3457297))) (node (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 6778691653) (lf 8855301946572114755638) (lf 6778691653) (lf 6778691653)) (node (lf 15906726059) (lf 97865662087176) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 103359462277180) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3490133) (lf 1062958370958917700) (lf 1204363)) (node (lf 56628540153895) (lf 963849490866044944) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436383241) (lf 9298086860234290741312) (lf 5436383241) (lf 5436383241)) (node (lf 138554573168868) (lf 9002857859474782650376) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 24740957921293) (lf 138549404860483) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898317) (lf 92367030124568) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 12818939916) (lf 63228026216531) (lf 63228026216531)) (node (lf 1135041812513980628) (lf 846753700323491852) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46730922074117) (lf 963859940924637212) (lf 46730922074117) (lf 46730922074117)) (node (lf 31339772698647) (lf 7822239228152575868956) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820175514) (lf 1098983323848310826) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 9445872510601273245884) (lf 8560136017098110894116) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572181645) (lf 981891933365026870) (lf 121506572181645) (lf 121506572181645)) (node (lf 11658900734477227884572) (lf 1080963973643681836) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15906676901) (lf 1062964968028889170) (lf 15906676901) (lf 15906676901)) (node (lf 3440927) (lf 13288128580) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3342691) (lf 1062970465587003460) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 6862945479326081286160) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6241787979) (lf 9298113889528636407886) (lf 6241787979) (lf 6241787979)) (node (lf 16040714415) (lf 8117477194329896861704) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 954852740864573456) (lf 3154255887) (lf 3154255887)) (node (lf 131403384971431) (lf 837769590141796376) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 1062954524816015372) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872496543863466164280) (lf 8707773006888699510796) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642899) (lf 981891932425502760) (lf 14429642899) (lf 14429642899)) (node (lf 9076653869361651826838) (lf 954848890963263516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766869) (lf 15838576735) (lf 139103053766869) (lf 139103053766869)) (node (lf 2056439) (lf 945847186716393510) (lf 2056439) (lf 2056439))) (node (node (lf 188431) (lf 1135009371618508858) (lf 188431) (lf 188431)) (node (lf 516143) (lf 981897974504865836) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 630578719186059272) (lf 16577781927) (lf 16577781927)) (node (lf 3162411) (lf 129755928952906) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355901063) (lf 3342709) (lf 990902974870585418) (lf 13355901063)) (node (lf 101716168335497) (lf 7600923328666862616592) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241689613) (lf 9298140915524447191126) (lf 6241689613) (lf 6241689613)) (node (lf 140753663541484) (lf 90169349013516) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10035172900632860393480) (lf 13086588952) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16308986035) (lf 105561169854488) (lf 16308986035) (lf 16308986035)) (node (lf 134704470319253) (lf 1044940126843371540) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846119099) (lf 134150351650836) (lf 16846119099) (lf 16846119099))) (node (node (lf 85232590957988797898440714) (lf 119857706909740) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953526441) (lf 1134999473395957800) (lf 12953526441) (lf 12953526441)) (node (lf 942183) (lf 945860937456959544) (lf 942183) (lf 942183)) (node (lf 2105585) (lf 7453331375972059414570) (lf 2105585) (lf 2105585))) (node (node (lf 4362346525) (lf 981897981551394894) (lf 4362346525) (lf 4362346525)) (node (lf 1153027620231151776) (lf 7822284274044454305838) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1080992019110461608) (lf 90169080578056) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3359031) (lf 1044932977064706098) (lf 3359031) (lf 3359031)))) (node (node (node (lf 92368641532036) (lf 3506557) (lf 9003074072938827055186) (lf 92368641532036)) (node (lf 32438613270539) (lf 9298122862643030704144) (lf 32438613270539) (lf 32438613270539)) (node (lf 113813011087502) (lf 127556167467103) (lf 113813011087502) (lf 113813011087502)) (node (lf 16846315731) (lf 8707628891700623392780) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570207763) (lf 138551552344088) (lf 5570207763) (lf 5570207763)) (node (lf 12416491669) (lf 1135039055815114776) (lf 12416491669) (lf 12416491669)) (node (lf 1753300) (lf 12819152934) (lf 1753300) (lf 1753300)) (node (lf 139105067245757) (lf 6936723459416915230756) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51131384569869) (lf 963865988708352046) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227824150620029082) (lf 8855392010868080934952) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8929278100447367282850) (lf 134153237332036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 11946033202) (lf 3277077) (lf 3277077))) (node (node (lf 1368227) (lf 1080983770423492698) (lf 1368227) (lf 1368227)) (node (lf 6912925767) (lf 8855419040162426601526) (lf 6912925767) (lf 6912925767)) (node (lf 16846250155) (lf 111059801817096) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 1062952873400762428) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548875) (lf 3539277) (lf 8707773033276978577468) (lf 548875)) (node (lf 55528357437477) (lf 1135026965952036954) (lf 55528357437477) (lf 55528357437477)) (node (lf 963883583311200390) (lf 7822284280641524072506) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930605) (lf 801715505026449416) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 5033517067) (lf 3441023) (lf 5033517067) (lf 5033517067)) (node (lf 102816082649227) (lf 85764859985944) (lf 102816082649227) (lf 102816082649227)) (node (lf 7583965263) (lf 12818907144) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867093) (lf 108861046964236) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 783715955829489692) (lf 12013707411) (lf 12013707411)) (node (lf 16443220117) (lf 783712100156801052) (lf 16443220117) (lf 16443220117)) (node (lf 104576584825608357357961242) (lf 828755796300333098) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719037) (lf 8707628904894762926116) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85837127663780156267462668) (lf 1080971124630487086) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026781) (lf 1080956277599633448) (lf 35738222026781) (lf 35738222026781)) (node (lf 7047258149) (lf 945866978798223434) (lf 7047258149) (lf 7047258149)) (node (lf 3473689) (lf 111063023042616) (lf 3473689) (lf 3473689)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 1062960569982206020) (lf 7158066364012550996100)) (node (lf 88859811120682653817520134) (lf 702640709660016656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7181393995) (lf 8043744292016778559552) (lf 7181393995) (lf 7181393995)) (node (lf 7584210991) (lf 990866690986770440) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 756694357259911184) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 105557411594264) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438020456222074355730) (lf 76970377863180) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 891789696731480076) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182981046451145187332) (lf 1080971123422527516) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 93696104730989123407855638) (lf 8855274910680699322396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 1564740) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 6936741474914936373286) (lf 1007735) (lf 1007735))) (node (node (lf 8117414157133615939732) (lf 864793393975787578) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16980091067) (lf 102262634922028) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 1062970465587028060) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 15570108484) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3375473) (lf 909835981749305414) (lf 2617319431)) (node (lf 31338833174537) (lf 9297915697060171284496) (lf 31338833174537) (lf 31338833174537)) (node (lf 5033730061) (lf 8855419053356566134862) (lf 5033730061) (lf 5033730061)) (node (lf 111225898279995991999184976) (lf 8117513223126915891208) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9731956875) (lf 981891930814890000) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176664227982) (lf 1080963973643681816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327135158293) (lf 12819005460) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 1062926485121794060) (lf 8389615675) (lf 8389615675))) (node (node (lf 13745439023113) (lf 95668450738220) (lf 13745439023113) (lf 13745439023113)) (node (lf 66524816023607) (lf 9298239962830412316700) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053717661) (lf 909832140035276850) (lf 139103053717661) (lf 139103053717661)) (node (lf 1958079) (lf 101166478721066) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 963877535526600768) (lf 1319055) (lf 1319055)) (node (lf 1581121) (lf 1135023662652096556) (lf 1581121) (lf 1581121)) (node (lf 7047274537) (lf 8707493781512778776584) (lf 7047274537) (lf 7047274537)) (node (lf 3457325) (lf 16375513168) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1677860873) (lf 3449251) (lf 8707854105766852788298) (lf 1677860873)) (node (lf 128104447385737) (lf 7822347307946563190800) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 9298239996915272777818) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 91268860657676) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035389081661512712200) (lf 105564055535640) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12416606357) (lf 1135020364117164056) (lf 12416606357) (lf 12416606357)) (node (lf 1761367) (lf 860280998322323492) (lf 1761367) (lf 1761367)) (node (lf 70926889558125) (lf 990873288056537108) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12550627475) (lf 13087211564) (lf 12550627475) (lf 12550627475)) (node (lf 32439015923739) (lf 8855256902879259574312) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 103360469008444) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 990885382684442666) (lf 3260675) (lf 3260675))) (node (node (lf 12953329821) (lf 1135020368882270286) (lf 12953329821) (lf 12953329821)) (node (lf 614467) (lf 9298113871936450363438) (lf 614467) (lf 614467)) (node (lf 7315742795) (lf 6567788562548890320904) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 101160439021624) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 8707854098070271393852) (lf 1204357)) (node (lf 11342749829) (lf 138549404860536) (lf 11342749829) (lf 11342749829)) (node (lf 5436399685) (lf 954865383637680186) (lf 5436399685) (lf 5436399685)) (node (lf 139104396091627) (lf 828737103596027912) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 89620667195420) (lf 13624254603) (lf 13624254603)) (node (lf 1053944579064422562) (lf 1134992876326060056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 62127843434513) (lf 1062924286098661384) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798484) (lf 120955675049996) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 12013756563) (lf 837759151358033948) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675520901268) (lf 954848888547016732) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 138003542139083) (lf 93464864260138) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 11006410788) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 103914386186381) (lf 1135014320159031342) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860061) (lf 1080959575597105196) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 1062960569982378058) (lf 7852564549) (lf 7852564549)) (node (lf 3375389) (lf 129754720993336) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 127550328799300) (lf 1409392645)) (node (lf 100616656707719) (lf 7895909104260166680592) (lf 100616656707719) (lf 100616656707719)) (node (lf 120410416439435) (lf 1080969471739166784) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 7453376393276635529224) (lf 16175194343) (lf 16175194343))) (node (node (lf 79174300680324) (lf 783715955024183312) (lf 79174300680324) (lf 79174300680324)) (node (lf 25841409253391) (lf 119852807585816) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 909832137485139980) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 990868890010025996) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295474325) (lf 1135014318951071772) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 7822284264148849655836) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369941) (lf 655423) (lf 8389369941) (lf 8389369941)) (node (lf 974943) (lf 103365233573926) (lf 974943) (lf 974943))) (node (node (lf 270363) (lf 954870335869190202) (lf 270363) (lf 270363)) (node (lf 139101174472861) (lf 963875879145439276) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040927463) (lf 1099008064269221996) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 13288210502) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3482023) (lf 1044943972181082182) (lf 9597689991)) (node (lf 57728185999397) (lf 79172890624016) (lf 57728185999397) (lf 57728185999397)) (node (lf 6241787973) (lf 1135020364117508174) (lf 6241787973) (lf 6241787973)) (node (lf 13577380161132323209296) (lf 8707854069482969071624) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 11745222795) (lf 107212048367632) (lf 11745222795) (lf 11745222795)) (node (lf 11289668611578869858322) (lf 954865381221548056) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135043605) (lf 81370236354580) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 91269397528596) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428896601853558792) (lf 105564055535660) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953443865) (lf 837761893560320040) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 1062954527366152242) (lf 778319) (lf 778319)) (node (lf 8658067521) (lf 11409162282) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564827) (lf 1080971125838446656) (lf 1564827) (lf 1564827)) (node (lf 11806492703664705601568) (lf 1080983764853276716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7584161833) (lf 666607516205088776) (lf 7584161833) (lf 7584161833)) (node (lf 3506479) (lf 127558113624156) (lf 3506479) (lf 3506479)))) (node (node (node (lf 92918464454791) (lf 3187075) (lf 1098993765584617552) (lf 92918464454791)) (node (lf 1044928033423917192) (lf 8043735258429244735504) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100949364644900102929465358) (lf 105013293342740) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 93467883945996) (lf 7718199347) (lf 7718199347))) (node (node (lf 720655664502898824) (lf 117658683621400) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443220147) (lf 1135023662652096536) (lf 16443220147) (lf 16443220147)) (node (lf 16577650899) (lf 891817740586237988) (lf 16577650899) (lf 16577650899)) (node (lf 68727329235005) (lf 7748542319452104507412) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698373275) (lf 837765199141748782) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 8855301938875533361192) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892547) (lf 115461539381316) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 1044928579018293290) (lf 3375377) (lf 3375377))) (node (node (lf 1581217) (lf 116561319755860) (lf 1581217) (lf 1581217)) (node (lf 1728707) (lf 7822257256844736544822) (lf 1728707) (lf 1728707)) (node (lf 16040960235) (lf 765686708812726280) (lf 16040960235) (lf 16040960235)) (node (lf 3178813) (lf 8707773031077955321912) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3227987) (lf 909835981346619460) (lf 1204359)) (node (lf 30239724216359) (lf 819734300642705424) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436399625) (lf 1135009369001230394) (lf 5436399625) (lf 5436399625)) (node (lf 131957302051044) (lf 8117414143935113560072) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624369291) (lf 113262784528419) (lf 13624369291) (lf 13624369291)) (node (lf 33538124898341) (lf 954855485616750616) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965201) (lf 860277698176778252) (lf 7583965201) (lf 7583965201)) (node (lf 16980549861) (lf 6936777489418304241676) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944596496403) (lf 927831143905607708) (lf 15944596496403) (lf 15944596496403)) (node (lf 1499191) (lf 85769960390684) (lf 1499191) (lf 1499191)) (node (lf 1126020867820241098) (lf 945860936517435434) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 9445872513900345000124) (lf 127554355527716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638221) (lf 927848737836482614) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570745373) (lf 927841584031383596) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 990907379560972370) (lf 16443580645) (lf 16443580645)) (node (lf 3490077) (lf 120958896275516) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 1062964968028782660) (lf 4630814725)) (node (lf 8486322024707362447522) (lf 756683905188560912) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1053962173196812426) (lf 8043735292514105196622) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 8560181037701221892104) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 878307490117713936) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594852366) (lf 819750793317302296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206032956583854226) (lf 990896930777956364) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 66528306077753) (lf 909804095912099852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838675991) (lf 837761900606865448) (lf 5838675991) (lf 5838675991)) (node (lf 7010591510958326464662) (lf 7822347314543632957468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 14765514844) (lf 14832853205) (lf 14832853205)) (node (lf 2105591) (lf 134151559610406) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 1080966176089964602) (lf 221207) (lf 221207)) (node (lf 532543) (lf 1135012667535654956) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 76974940848136) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 13556645962) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3228021) (lf 9003002008747719229510) (lf 11208351879)) (node (lf 101716168335525) (lf 7084387473004291375120) (lf 101716168335525) (lf 101716168335525)) (node (lf 6241787917) (lf 1080980466855444564) (lf 6241787917) (lf 6241787917)) (node (lf 1153054011731837160) (lf 81373255860236) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13892968591) (lf 107212852920344) (lf 13892968591) (lf 13892968591)) (node (lf 12282388627) (lf 954868679756480536) (lf 12282388627) (lf 12282388627)) (node (lf 14295916693) (lf 945860935041040404) (lf 14295916693) (lf 14295916693)) (node (lf 16846315707) (lf 115458653700116) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 116559171977260) (lf 3959660571) (lf 3959660571)) (node (lf 12953526455) (lf 963862685005742120) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 891817741928415288) (lf 843877) (lf 843877)) (node (lf 17249050865) (lf 6789203553321033809962) (lf 17249050865) (lf 17249050865))) (node (node (lf 1318945) (lf 1135014321366990912) (lf 1318945) (lf 1318945)) (node (lf 869299194305118368) (lf 138546787581996) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 132506789388457) (lf 8117233999950018412552) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277107) (lf 134155988795496) (lf 3277107) (lf 3277107)))) (node (node (node (lf 756683911430455428) (lf 3416479) (lf 1099008059235991632) (lf 756683911430455428)) (node (lf 32438747504683) (lf 8043744265628499492880) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532717199) (lf 105015709261880) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 7305676342096147333132) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662154376) (lf 10939727896) (lf 87970662154376) (lf 87970662154376)) (node (lf 12685090981) (lf 119854821228568) (lf 12685090981) (lf 12685090981)) (node (lf 16577650839) (lf 1044940127917113380) (lf 16577650839) (lf 16577650839)) (node (lf 114852675792889672121417788) (lf 9003056024455457079316) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 33537050976269) (lf 927848737299611694) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109979) (lf 8043708250025619996712) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 127550328922180) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 103366038880306) (lf 3490065) (lf 3490065))) (node (node (lf 352291) (lf 117660831383638) (lf 352291) (lf 352291)) (node (lf 5704818693) (lf 864791192066850870) (lf 5704818693) (lf 5704818693)) (node (lf 16040943819) (lf 101164197019656) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 945859281344299068) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 1098987168514752580) (lf 1335435)) (node (lf 30239724199943) (lf 981863889643962384) (lf 30239724199943) (lf 30239724199943)) (node (lf 7046995977) (lf 8043735284817523802176) (lf 7046995977) (lf 7046995977)) (node (lf 1957999) (lf 891787497708224520) (lf 1957999) (lf 1957999))) (node (node (lf 1946296333) (lf 89619861536784) (lf 1946296333) (lf 1946296333)) (node (lf 59927477723179) (lf 1134999473395925016) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 860285394758287372) (lf 50033618214931) (lf 50033618214931)) (node (lf 2023543) (lf 7305757406889440149516) (lf 2023543) (lf 2023543))) (node (node (lf 10182728842672787832836) (lf 963877533110681628) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 30239992635415) (lf 8043600157037493141532) (lf 30239992635415) (lf 30239992635415)) (node (lf 1126020317460381850) (lf 12819251250) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1056891) (lf 1062939679261327396) (lf 1056891) (lf 1056891))) (node (node (lf 121508719730837) (lf 100066497855542) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953559227) (lf 100063611633708) (lf 12953559227) (lf 12953559227)) (node (lf 16443547813) (lf 1098993770618060882) (lf 16443547813) (lf 16443547813)) (node (lf 3473695) (lf 13556596804) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3211625) (lf 1098999263142838340) (lf 10000375941)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 7315529803) (lf 8043744299713359953998) (lf 7315529803) (lf 7315529803)) (node (lf 8855513644349823500462) (lf 8560199052099731406856) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 954870333050617872) (lf 5301739535) (lf 5301739535)) (node (lf 131403384971407) (lf 864791188308672536) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327672045651) (lf 1062926485121916940) (lf 64327672045651) (lf 64327672045651)) (node (lf 13872528070710259417144) (lf 9002920912068589207564) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159239) (lf 1080956277062172707) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 9298113862040845713436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103053766813) (lf 16376127604) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056431) (lf 1062940778772856870) (lf 2056431) (lf 2056431))) (node (node (lf 778263) (lf 1135014320964337722) (lf 778263) (lf 778263)) (node (lf 1581247) (lf 113257751363628) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 7453115184498247565320) (lf 15503777959) (lf 15503777959)) (node (lf 3244331) (lf 14093533264) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13356032135) (lf 3252619) (lf 1062960569982255178) (lf 13356032135)) (node (lf 128105521160359) (lf 7822284257551779889168) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315431437) (lf 1080981566367072342) (lf 7315431437) (lf 7315431437)) (node (lf 140753663541480) (lf 6789140486433576091660) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 82209907356971112272592904) (lf 95668450738200) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 102816619585683) (lf 1135012667535654936) (lf 102816619585683) (lf 102816619585683)) (node (lf 16443482325) (lf 1044916484390510612) (lf 16443482325) (lf 16443482325)) (node (lf 9298289549712696230074) (lf 8117414150532183326740) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361555) (lf 119859854393388) (lf 10537361555) (lf 10537361555)) (node (lf 105565532897448) (lf 7822203205952626606120) (lf 105565532897448) (lf 105565532897448)) (node (lf 106994141370981130044981282) (lf 990896933730746424) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 891806189405896746) (lf 17248952513) (lf 17248952513))) (node (node (lf 2214797329) (lf 1080977171206242382) (lf 2214797329) (lf 2214797329)) (node (lf 1153027620231119008) (lf 9298023799943902789678) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108541542568) (lf 6936714436824497684488) (lf 128108541542568) (lf 128108541542568)) (node (lf 3424567) (lf 1044932977064804402) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1138699) (lf 3539325) (lf 8707908158857985982556) (lf 1138699)) (node (lf 58827831877675) (lf 8855419019271705673744) (lf 58827831877675) (lf 58827831877675)) (node (lf 130855776895118) (lf 129755190755423) (lf 130855776895118) (lf 130855776895118)) (node (lf 16846315699) (lf 9002776796880513089548) (lf 16846315699) (lf 16846315699))) (node (node (lf 3422773267) (lf 756694358065217564) (lf 3422773267) (lf 3422773267)) (node (lf 16443187365) (lf 756690502258327580) (lf 16443187365) (lf 16443187365)) (node (lf 1794139) (lf 12819185706) (lf 1794139) (lf 1794139)) (node (lf 139105067180253) (lf 93469494558756) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85835946946058649289785356) (lf 963877534318641198) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 9224227824150619963546) (lf 954855488033030184) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 1044943972181205062) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 129754318340146) (lf 3293461) (lf 3293461))) (node (node (lf 1400995) (lf 119854821228579) (lf 1400995) (lf 1400995)) (node (lf 5839052807) (lf 981884782378696758) (lf 5839052807) (lf 5839052807)) (node (lf 15772246187) (lf 9127460872) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1098981670956597308) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p26997 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21143f847a390de1e8a3b1c86f0ec5205643788148e67222c399483d910a1cca41dc8890e6520e64438732906f2204399455f9072157a3d1c8370abd1e8641e855e8f3f20ec2af41c18f4207023cec79f03811e6e3d181c08f1b1e740e0476b8f3607020aec78d02b900263b580088ecf1d9c00447638ec600221b4c3b906d10dae1dc836a8a0f152c28344e98a9a13a2275c54d09d511c62a78470894b0fa42524db1878236c289dc3bf22750f7e0f783dea28707f48a1513d878244f28a2c3ef22890cae2df832aa23f17b488f443387da10ca87fc68121fd43761f690dca1df0fb487750ab878a42aa851c53f21450b0e1e282c2851b07fc146429183fe0a42147c1ff051d10e61f6843888630fb4218433987860ce219ec3c306790cfe1e1833e89630fbc258438187820e021bdc3c106f50de61e08378847707f411d423783fa08da11ec1fd04790a4e0ff829289730fbc25c44b387de12ca11ac1fd0469102e1f5840a866f0f0c19b433b87860cea170c20105c10a560ff829488130fac204440587d61012203c3eb080d10d61f68434886f0fb421b44b787de12da1ecc3bf07b10f6e1df83da87af0efc1eb508b87da422a8adc59d21f144b60ff912ca21b079c88650c38786430a330c1fd0cc14566319865ea2af03ec16890f10249455607a805704711e164338784a2a709dc77f42c5846a08ec2dc82c48f73219c3dc4825906a20923efc8670fbd45463198658a29f079c1ee514d8efe216a8a5c057228208e28a4c60f0c2215f28a3c16d00f9450606980cf004d40d600985670169403676c8f9702ee3a3a7e6c3c5019642aa70bc1dd070e055c0c14dcd899e131c81a4dc58b2a177a3ccc8010f3136ee0ad86cb0936141a6d8c6d306f52d8e2da85de957f18bc316857c90cb219c4324a95957e2d8c54a834715252d8e1a9834d16c52afe1aa834b06a22afa56ecadd1b7605ec0be8db09b77375c0bb8dc495bb37346dd81791c2d2b2656e8ac89dc32da45998b29070a2c5a76ecee1201a13147ff4bf79f563b742628fcc96d345045da8387174d0df61e0837c95bb2b741a7834516d12b765b8834917ed2b265648a9d06862b728a2c109096d450e029823a8b7b16f42dc874885a307e4168514187160e44605513f8552397225ac3ef021212d289ec6d306f944ee3ad83daa2730fbc25a476d90661db289bc13f00f144d61f585b308113ad675a8ebf08d23b22899d01f205211a4819480383fa16d411b47c990061f22898c0bd05710dfe1e0837ea25f0f04369837ea25b17fc04c8292858f0f14163512b877e079c1eb51298586449e31d86370af944960fb808105090f7e3b083dea24707ec12b833b0479448622b84530882408a88fc1f7010e0a123bfc8330efd426e2df909aa23b16542da86cea237033423f5119877e1d840f783daa22f1d840f783dca22b189c1de80bd056d444e3a686c50c0a14a437b864d222321d443b8848a21f032c079510d875e442e3ad83dca213189c303864ca20f1d3c1e6510583d60f72881c7bd0f4943c607b877a8fa307b487840f790de1f42078c0f7038e03c2880c0cd01dd43fe08984b8864f0eec19350fd8b3202d2206c3eb00b2035c206432b8656426a87dc59921f3010405a4433811e10ca87bc61d004e057c0ea50f591061f223c8c8770f211b3e36786cd0af943ce0f590f1819603d2109cf131e62090c6ff40b583f6084a058c0b1001a02d211cc1fd047143be0478434a13707f484d50ed9f8a43ae2228fb6a1d343a481890df204143a68748447088a3b1a874d05f08be3ada873c6d50af943961df83dea1c706e407150e182b2142286fc44d088a3aaa40cc0d710314376047843689571b54255851a88c31184818845d1d8d118622d84611d55436e761907108be40b286cc5950be6185a86bc3c10db618b43a450d583de0f7a0d6c0cb03d603b20d5c1ab038606b2869c4cf01f604922c3c58704154346319865ca19f207c44187808dd71bac266868ea19b05cc09250cb83e60a5c106485f86de0752421c85f108543260cb90c781d602aa862c6ed0d1d430e35881430675430632a86530e9142fe26380fd024942f62c8820ca177049485cc7ab0efb21143be50b7826e1a8485ac15121671afc858c789106a21aa857c6310cb942b60e381c5058e1d0c19e50ab8c660b1a854c3bb026a1a8c19486bf0fba220c430407d8da2146a03dc07d001601ea438c08f0be610d424087390e7e194c38b8612820b0fb408246618b6a097c196805b0475196e32d87390cc104162ff80990869040e082810303a920fe3e8886f10a9206631e847e8e3b0f14162471b8e361cd438e48039106211a001c0030002200a402c84f10091ef643787bc902f11247d247698ed220623b2c765107d200e1b1866905a51f5e3b487d68fa7200c42f88168f671ecc43887d285830f1416047b190de1ec2853c7d50f7f217c3df4775909e1dd230ec13d0282009a30cc61d0ac61862852c13f0276009a1eec3bf07b9428e36890a182ca146a84fc0bd01c9427632e85950cbd426e02f823aa1331f9c4418872879f0edc1e7509780de01c40135095813a0372849ce6f054e3d4a848ce5d1e320a8477f508f838a072c0d4508da11a3fa42238feca11b112c22e8fe4a11705840b28436a1131cec39a816306f9421e14f82a51dfd) (q (ReplayFast.packedGroup 6 0x32c0d6927307ba43941cf835724ee0b1c02991430ad60a4c0068078a4ef032c15e91cd24eb003400a8078a4e71c7416087390c7643941ae83572285442e1d6910a858b0d5c162927180160054059526f87860d6c437526d8e9e1b1429491d8a4d70f040b181d4a4d314ec2aa526782c60dfa36dc7350dae1b6c84e857ca4cb019c90c5233852218d491952638c7a035c2405261853233a292fcf0d1d060a647a451a784ee469a92ec08d241f17d414847c78752483a3e1c277070a0aac3e187c721ea1fec15b8723079d48f604e8e5ca3df1b2c91e45e383b61d3404f91ee8bc317842b085e2a1c7076c3bb879721c51e763ce80e2a49718f4925525b80ce054292cc5fd0525495e0db836aa4ab1b1437b5253807601d2928c13b066d493e89180748fcb04dc0e047338fca1cca909c809103e484c238524da2820b1a28cc3ef07da1462925c0d7058d48f613b9115247a0daa924c163034d474640c912d22c120368e8880ca48f04dc3cd8812a48b05a40ea52438ec21552920c7350e7214740e6847ea4730d6c87287370e7248e291fc7970fd948f63f487caa35f055c36391af03091e363c2878ca47721fc37a450782b2141a91bc22905860b043a19236a47308a4163923783a20cf28b0c0d722c1478e0f491e2a3ff0f048ff5235839a03d2919c5ff08fd48c60b2853b035148be0b7837ca45b43b47d0522b816e1daa779cef320ee133c818418182360602914c3cf030a1e5c3fe51ef8c0a47ba8cec7592339489e2cc85dea20b1d7c882522582be058484b5223815243da910c115029947960ab91e4a43f01840a8521d82be0584013521b82ce07528f2c38f23c9486609a8150a21707ac8855217870a475290ac1650351201e3bc8806a4271cb427552118b9e01a4325910701cd1e763ba879c901720a4405515d8b9e01a48ae520f82c644ba906c7370e7a1c62905c74f07264752904ce8f1d0a110c7445207901211ba902c6a90e91480e21292018c5611ba8ffc6d706fa47f633d8748a3f7079c8fcc75f07b947de31582b6a3eb47d422e844b1f3d47d67d284471f7147ce36d837ea3e31b4429c8718a3df02f43139108a3db055c1c38184a3d702f407151e98e7e0dfa8f3c15723cb1b1c1b551e38eba15528f0c5f5051d477e1f89020a3bb1d3c8ec51db8ebe197a8ecc3cf0dee475e42287f6a3ab078c05091b4a3a709dc1b551d1904213aa8e7c06701c9472604e91c8a39b0b0416386370525472e0dc91b4a39302f413b80e3222a471e87a876ea38b0fc42129020a3871b2c2128508a3830f348b58150a37f031423851bd8dba147a8ddc11b0299460e3129182a37302f48da51b7807e02b28dac3cf230e038a8d9c0c901e946c6313918b22de193243ec6050e9a14d40ac86c5084a1bdc43e8508a35f1bdc43fc79910fd46b60f691ab819a03d28d4c2a71cf1469e0ad86cb06d5469612180dca347056c28451a180a608e2871d0e30309467e2da8238a33b07a42a28554a33718c4066865f213a457c240519982ca14728cbc62508dd46562df840a81df0734077519382b214b48c8c6c50a1121f63f9887ca2cf1b1c84a862704ee211c87a87e722ce0ada8c7c11b030546363c588308ca30dac13a871c8c971944391864aa31707748c4c755079d461e3bb87fca30b032c38e51638196458a8c1c0bf08dd46063ba80e4a2ff165c2ef517d909a193a8bdcfa508a63a3a8bcc03922ef023c059517588a23a128b9c62507f611c28b8c71f079d45be3ff8852a2db0d3c1e4516b8f121ff28b4c42507f6411a8b3c1b906d5459688380e4a2c718cc38e51618c7a1c7215cc62b0571457e2d985de8f771eec429515d81ca441c327514b90b21d9a888d1110ded44fe1258f16a2630efc1ef512983ce4392891c04f00a207523cfc0090f3d44760e0883aa213038c32691078ef2214a870c6310901437e3188656a1b71b1443b50d5817e0392869c6310cbd432e2618ed2a19318cc16148718b2a21c285ed12304710b160fe82c4a15b0f1489450a983fa452a84ac74d22111bae2c486ea9b7716448624ac9869a42a2230c46121b52a560ed90949117152c6dd4889854a44fa443c3bd2261221654a8ac8910707f488e4881876e441a43bc54b21c121d60e490ac90df1d7486a4867806642f2427c5912195161e0f98586906b10fc86f483380724322417c03521a50b3e0fc82ce841307cc10443d1876e0f4215bc3bd056d0a0e0fb8282850b07dc142442b87ce10aa400c1e3213d0ca61dd8328844f07d4113422383ea088a112c1f504490ae61de82b885670ef4159432587760c92191c3bb06450ad61de82b4841707cc105420d83e60832169c1f905a50f361db83cc87970edc1e543c9876e0f22251c3e90945129e1f484a689430fa425045098a961422237c54f08dd1e6e400879a8fff20043ff47e590021f923ddc8010f751e2e400878a8ef320043bc41c1906a070240ec83510391e5e41a8796902320d440847f3906a20ba3bbc8350eed1e2641a87888f5f1fcc3d747db8fe61f6a004c83300112136427884c901f213c40747c7909e1f1a410c8671041211643b8874905321dc41447e990ee1fa23e2c8770f8920de44188368ed7220c3b548279106209a40fc883103d202644188088fcf220c3f347dd91061f720aec84502b9216642288588fe3) (ReplayFast.packedGroup 6 0x35cc0a4c4df09f901b669382ed10ee01b464e8cc7029234e23b6c0370eda082a0a4c149098a133c98f8c73803a003c0574149806e4b440a4876d18e6082c3d6877f016205cc85f81271aba052c645803900ea335600a80ae98e71db401b820319fa08541e083c31b36082c3d6877f024a05cc63982e10ada159466a8cc180724b9a639c00f003a02b23b6ccc119f9052617481491a7d1996121820a82930f0c1df835f068200dc968823f04d24c3c645841d1b2501b61768cc719fa31cc12080db1a4e00dc176820325a2082c3d687ab0efe1db442c806d193a052433284c51a69199667e80370482082c3d6877f0cc9366e07c93208ccb00dc10183c10786199494582e11b3603e4866528b8cee34fa6cdc03907820f0c1708d85803a02ca332c34119fa08541e183bf2651052696883c107860efc2678d85191603f433390bf02461a343478149069a0d4c332838f17d9361601c84cf0d0a0d04968820107820f0c1df888500de0c546cd928b024603e407e82e11b2615e421d8027011e3612945c4cf02924a2a6cdc4cf25a20f041e190bf024a364c07c8451089e0b846cd8d970ae61594388861aa5170e0c1e083bf02e6199496586908ccb1a1496882c907820f0c1df834d06a62fb45f8815709ca14840c2878f0fce0da494586650d1d31ce69382ed10ee31ca987c20b0f4a205407e930f0cce1534251532b8e16137c34e530f8106082a982c26907860efc1af4c73998e32746398d3f05d23482639c03725a24c141068d3518e6020a982d2c919fe348414b82e31a45020e33384c701fa0fa467e81f5076a1e943d687ab102a1dfc42c84a3094a42fc091868d0d1e1a8409b86c50a5a05640ec874b0d7e42dc43580470fe607043b180830a1101b6023814b00d94316263866721890bb669382e719fa00dc176885d0f5e082c660c2411a410bb6176930f0aca15cc33182f525a24c1465a8cc11946130c3478dbb0dc2186c65e530585da4c3c08382f525a24c1469f8d230cc61a3c377803f1a6e06742708130a60b00fc25d932b1b3e12f49828da8a65712ec01f84c309924c146cb532984d6221266ac26b0bbd21de1018d2710ee0b9c66a532789861a3266ac41b0b8233f410a826d19a9463635b868c99ab0f0c1df88851ab521de69388771903106c66a48779a4e00dc1f18cfd0b4e091496881f50b0e1e943d687ab0efe216464084cf083e106c6c9881501fa199c85f81230f46128c252868d0d1e076409b84270d8a14ac43b86b7231a0542640ccfd0b82080c10a83c107864c9c6608677083e0b84640800f002e0ba41368078a64f4c9c964841b1a254c9e01b8cfd048a161c10192d1264e106c6c9532799fa169c2e083c1078603f4262841f08364c9c1708d9505d2005c0078cfd042a09b403c8c86a64f198c33b83e319fa07d43d288150f4612942f485ed09fe36bc9748d90a5f70f041e285f525f54c9614d8cfe995f326497b8caea5f3014c92952ed8cba176267eccfd25f2349c1e183c5100609849768d2b0826321a991c19b01654c8607e931f87820f0c96882e10cee367a98ec30b0622165c38792d2a637135489c5319869a0d4c5ca53178ad6184a411c80f10454be697c8cfca62b166c34e85730c254c4e2b093118ad6185a987c3c107864c3608382e0a61704dc0889309a1620532983c4e709f94c160ce8130a607166c980c70b0d394bfe2b5861aa5fb142c25852f9a5f234e297dc08d05294be669392ed082234aa97bc3c1078a4bd62ff809905294bce2c8820aa5e3153c06281c0a5df285c1a38a18a17303ec85c52ed87860f14975c5bf00be08f2974c5f321b94b9e03a92e5802a02b2971c50b21b94b8627692df80aa102a96ec71103420eca96dc1a107820efc96cc70f07654b5e0b992ca97430e3c5d052d582962ae2969c6750d394b461e083c3259f044c34082e0a59b17cc30952cb8dc20eca5facc2f069a2fd255cc3c1078a0efc5668ab904ee2a9a964c3c1078a4af2963cbb5068a2e7a962c3c1078a4782961c66901f64b0416887d901ee1dfc42a812306a61a32960c347068a048c8a6868ca57f0d8c2f49124a5634ac410552bd811a0a3285cc1232172161a95dc03302464ae685c820a896b13b425a52b78b66102a95ac66f0202128a959c20d25631a34957c8590f554ab6334868ca28b19d48a252ab8c4e1932954c3b90d8e20da953c7dd0fe94a963aa91b583c646d2257c56d081212ba951c1ff03fa0b0a257c4af09f14a8624d84250a46418a8fec67f23f94a7e36386f6841300cc104529d813e076c0c2529b8eba4a660f68554a52f189c24b864ea52b17d43095201818a4802949c7370e861962948c6a1026e13aa947c16f0dba146a946c0c70192009a8c3d18707a14a2e0ab86c706d1490e0f7924287bf1abc19f42c58d4e04e419441ad83d60efc06581ad07be1c74160873907ba43941d5835d05894a2609b86a109d14a1e3ef87eaa50302cc93fc3ab222d0f7e0f580cb035a0234940927b077e445c1ef83ab073e0d5c93f528585921a1418951af871e46ba941d0a5004e0b5c19d5281858e1ce41ee839f239949fe149856b0476002c059527d811a02ca93dc35d226106b61df81ad06ba0f7a93cc34d026a1a8c19441ad8ec206b293bc5cb171549ce0a184f882231a8435d410d822204340ea41ad83d6))) (q (q (ReplayFast.packedGroup 6 0xf0c26a84df0a36365c68b852b04ee2e6a10eccfd193e324c65080fb0632090410587a501ee0b4433784d51969020e64e8ce91a4e021425d806d0106331c1da821d1a9a113c6a4421d85f6087469f45ab879a2ea435d421d81f633f4334821d048a090c69c9305190d0ed61e083bf25b9020e96483410b2600dc1f184bb19fa07d41da82fb010633246378cc519c2339414d85e90cd2083464087a50f561e8c42c85ab0b521a3c34686e30dce19b641b832190c21afa041c2fb25920d0425d8083064236bc2288d94864334ec96483830b2600dc67e8321264a0832190c66901f60f8c0fa87a50f5a1eac07b877f10b220bc34786030f46169c33683208107164c01b8cfd03ea31d46808d4f1aa21b9414d88670106352c22d84d31a9919ae5cf8cd8810b0214693457f8afe1e9410585590aae0b443d982228aff1ec407b857e843b00cc2c886e9041502160428ce900da19ac64e421b83ea086c10e879e8f271dac3fa466b87820efc33587a91992132c2678d4d0f2635423d4c66b0fd61ea45ca84cb099212f466e8ce519ae165c33a869d0e1a2e7e22d8ce0972b19ac3f587a9070633f41e083c3077e331c26284cf181e36a46d08d970b2e19d434e82fb07621c346af8da506320a6c5c98b9516122e7c1b381dd0ea648a2607c4cf098a03ec3f58593006e0f8c67e81f50e8e074c607820b0f4a322c6d68d9f06224c1464880470ec6021c6c8850b25c610cc2b984b109da1202645c4c505f634e498e8d34981f33f41208d3f05f634823d4ccc70996133c3d481a11a6d1ea667e82450b2600dc10587a910860e0c1e083c3077e0ecc3708d3f05f61c3c3868d5f1b4a0c6414d85e90c1a2e4c5ca8b090c860d9c5f7c1dd24511fae96483c1077e331426584cf1a3234743c9c1a125b119ae3358c8a8dd30f041df87ad0f561dfc42c812525ae1a3a190c66905a20b4c347868d06320c848f386e70d7e21943f5466b8cd6347a372c41b1a9119ae3358593006e0f8c67e81f5198e03ec37282450b4e42e410587a50f5a1eac07b877f10b204940ec841b1b2a19a4347868d0f460b4c29a874b0bd246ba372ccc707061b943358d3e8dcb03ec2c9803707c633f40fa83c1078a19a4336886704161b9410d821d042e2f6c13e827f0f3d19b633480fb0f4a1eb43d580f70efe216416882d3105e048c347868d06320c841b381d90a6a1d2c0c286bf10ca1e4a335c66b19fa0f041df84450cda1b9418c82fb1ac21c341d981a10886357a372c3c107860f145f78bd904ee2e62336c3c1077e353c38683b30342110c6a6466b8cd6351c66880fb0cda36342288d828cdb164c01b8cfd07820efc38683b305f605cc3368d588cd719ac1cc8d3a8cdb049412092b887331c341cc466b853619ac664866d0f4a205422d8cd903421c3c2a484ff0a16335c1cdc101073519b62c98037041919ae14d8593006e08343d2881508a2116c69b81a10e1e152427f850b1b2603f46a4839b8cde1292042c0851a4503fe978883a810b33a403680ff1952327c64980370b2603ec0ba820d0f4a1eb43d587a90f5e03dc3bf87f110860c2c189839b05a6198c0428cbd0b364c0c34e8cb70dc205ec1ce408581ee1ef46368085088a32ba1cdc0fb06c632bc1418125098a132c65a8cb70cea4c0c2228cbc85070d8c6578c9901f60f8c1e183c5077e05ec1c78387196e111465e870b17f22f7c166822199fa07d41e083c50442087c3d087630bca01fc14a4175852e0a9464c92c5197903fe674806d181e349a042c7f1068203ec67e83b506c617a40ba82d3059e0a0c14286e90dca19ac18f82b1055e021441d8cc30382076407f417581f633f41da83630bd20a0c14282d307360e74167860d05620abc042866b0cda1d540ba831f2239303e18583131a3e1a141f88c0e800b001416943998b3605762f9861a81ff0d8c3f8839903c21d3c1e887fd0fea070441b80ff010a1b140ae4cc387820efc08f83951599325e10682971915303e6638c0f19174b2467f4c0f81f60d042c9803719fa0f041e183bf052e0d8c1068bef180e1eb4190877f024a05d46078c838ea61aec1e88ba98ffe21b25b4c2d30fb61e823f7c0f70fdd2ae63a983d0956f0e545d448778b664b822bfc2230ab7157416842098d320eca036c06d041233a213cc173016508261048d2708a234c2104c2f31a7e349c69d820904f23272176c6b71dc109e696292d107820efc8ad82f105d60b9413c8cc51a2e34146848035099e03f417690bf0246052c64182671a361adc5b442ed81fa199c267877b102a129427f92e91a2210ec68942799a42348c8ad83e307820efc6638d35006a133c33380fd04f2099c69c86b716d21a348a6812484f3331c67e81f507860f1464380470296048c55c877b25821d8c5518279156d0826104858f1a4d082603692d107820f0c1048d3f0cee0b8417982f501f233cc66184c5006a16142c5857f0ab2156c67e81f507820f0c33b82e1002e0bbc1798ceb19ee325c67c92fb19ce0bb43bd88150946129427384ff25d233c40438763009a4adc67742ed824a05ec9958cf4841333b41798d7c80db4b4467e806d0ab215fc2c985910b1a32a46b78d7d1af20ba417782f50cee4bec6a98d63199a343412080331b360a5c10487a50f5a20543bf82ed097613049808d7285db128c09284e702f6) (ReplayFast.packedGroup 6 0x1ccc162480d8aaa070c28d4471901a11c2600c353068a3002995c1372636433e8678150a6530fc427d8b54a64b0d1c8b6532183da443c8ce91e701654c7e1f885311d5d4c76114835904d94c6e09b92f0a61f0b545ca530585aa2e54980c1cb067d4bfe09a8d60a5f7147428b81692271480e0f09202a5e30fec35084ea90c7211443152e7826a0532972c5390a394b8e0de8470844b172c11252dd86ba4632729ce5303a94b6e081814486e70dcc0ea52d98d460d3435f410f821e0752968c0cd25a14b5e351813521694b46045808f1a6a3bdc23e4e7b82a242c435d4e7782860cf2564cdb51cee106473d42258ea22b2210ec037041506c600b8074835f1a1c36041898b5a08920c3c187035e06220a9c73f0e7208720a7c1530362053a965c2fb226106de0db8182a5830eac8a752bf8812034c16051b18ac6158488791b0a573059c84b51c18ea647028d8d1b101e547060f091c0a4d3022c93452b780a213e2958c0cb1a094abe1ac823ca463017c11c405b80b648c2859c6a3216638c28f3c0cf23cd4a9e0f08ccca3eb0d742f051958e7e1ce48ca4e53839a47d41604e399c72394c2088e2c9def017427a840a9dd33ba46a38ef6a51719840ea527380164b92934c18f015549969548860a4630cb411d522980be1022904c08b031e02ca862c00d2189480e95383cca3ef0d1c55151b983da158c2b087d1237147d61b78095239947b60358b50999b0f3466687f8a3cf023416051d987f613aa8e5c5d116b1470e0e880eca37303d48d8c0cd0c7d46562a08712a31b07ac872517d834202c28b9c1ed01d945b635186bea2cf015489a514d82c60df28a2c60516b944f6351866ca24b2194425511d81960b0287fcb590b962d6a878c0cb21c3079407a50cd811a02ba862c01500e942ee1bf926702d602ca85cc1e50345413e5ac860b1711406e02a84089deb19a407d82d29dc307940764cf781f633da36dc73f0db5390e2c1918c8aaf00dc2ab42838b120a0a71bc033217138c60ef92648bc712542f14e298eaa46c2711c38d22cd36be0f191b89b5b00cc1054da9853e4afa6d2c0c5240536860ad91c29b3f078c8f54d9b891645ca6cbc1df22d936563af90e49b270e448c544b589ae12d26c8c1e924d136360f4923090df0efc4374d37807a34da26ec4dd2289360e06690e09afb0d741d94d79838607340794d738022004c55f4d6f8a1610da6b1c5af0b621d226b0c6a3064d357e135859904e1357629d91e29ab30234044871c9aa71d0c39f8683157d35462b785670bb112be02e8406827b005c09e84ae9a9f09a403d4d4d8b6e10226a5c05903a935260f280c903a9351e26484cf1de9350e6a58d431a9210646a34d439a96350c71184151c51352e6a68d491a96351a6a6cd431c3d352e6a484212031351e6a3902e9a93107420f8413209d351e21084172035350e6a18e43082238c26a1c41b081e38da69bc26721f934d606681d49a3b07840a648f183fa0fac2df86ce91df23bc478857c9a3718d42be4d198aaa070c0e3851d0e7e11fa68bc6070e9a1932689c6770d39344604b8511086d343604682929a131ce439f87129a0b07b40794d0183ce0f6a328c155039a194267cc1dd23d933de33482d099eb00cc85d820a99e7207c430468d84c601e22e3c3b101611716263868c8aaf155c2ae85c50b8e4ac2678d2af041533be2b985650c3533b6046829099d704bc0584ce78cde0c641684ce58bea0a4a282c78102a1140e28285032239338602980788ed31da43b34cdd8cd21a3a66cc355216d335e2b092fe99a30ec438a4ccd90ca1afa091c123199345343474cc58e320bec3894cc386760cf416c8cbd846215f265bc0c523ed32a665484e4996b0f448be87fa995f475c37a4ca987de43fa651c5f30861328602a8406993f14d424a809f03b61d341ca91cb2451326635081370ea60d4c1e887f90f0a2084432815109d6325e20c86be99271b740b7837e99170e541c78acc99031d3c36291d8981f47d49044b9f83fa07ec1364b9b80be46525cac3a72279219e87882d28fd7043498d40ef838603ba112c04d04491ece14c8df28f530b4c85382208edb1b4428b47418bea186a374c5f50c2d1b962f984348cd717fc21b457f82ca147a26cc7590e290e663998328850743140bb885b0efe42fa110c5e905424492031c0630245087634b8714839f025c04c837e82eb1ac4939408580660d8c07d82850f821ef43eb87a505a61564106408399d201b404284bb1a4e00dc2c980830626073c64f8c93194605d407d820d0f4a1eb43d780f70efe04940bd8283196e0b4c26c866f1969073e69180370b26325c3d6877f0f4a1ef43d7821d04424b24662829706c6447c6688741039e135426f851b25d219aa110c69901ee0f8c25d83c5077e03ec092817b09be13546cb866f05a60b441b1838f070e34641108bde843b164c01b8cc91a86325c3d6877f0dd205ec3b6420985a620bc1c7868e8107349c0428ce900da020c1888593006e087410492db19b219ac221839919a1082601b86e50f5a1dfc96483c1077e15fc374817304111db626f8d4c8dd312ec09280fd09aa352a372c5930ed915fe07d8037097633f43d287ad01ee20543bf81250dca0c64120857f05a11b9625d84d509be35746af852b073515fe33780fb19fa15fc1678741039e)) (q (ReplayFast.packedGroup 6 0x10561768633082a17bc30b81ed2361238e471835327492ee63aa864c882b105407582ed019618cc2f787390aaa15048b987110e16185c0388211062a097499044158bde0bb431986170c7a18ec108859523310bb68ce940b0c6218bca08901b0c2201c432993830e724b742f7874303da15542a087110e1614e427e843105da4e149b842ed8e7215542a084fd0a7218c439f936501664f2c85d801f1ca613c46a98bb905da10547d3843b1f750bb67ca8fc71f860bb47c44bb985ca2ee4a09c4152825432e8658ed6882b105420d8f9ca8273e9c2078fb097733d3c7ca8fc71e263edc7d08ed5052e133c5dc5411a816194c971938701e2083c05981ed1ca5503e2ca8616a81717bca0586170762079466687470e7e1ce42b4821127ae1a5c8d880cd0e2e029c0c8819d01ea075484b810b062550360838130a81717bc30b82110b2a4b8c03893d70ac24cbaa04cf8d08363e0a997c74727e207b499752e384de09cc078835924e24b8aa03c41d1ed106060ec818091c30d4c1a388e0a6af21343244cc387220e1c5d24cbd86b24dcc6614c1786b24dcc0a18e7726ae32f243fc87f0ded26864d088f89653305c1c483951651305e5a48387182d2ea65148a648d7b2ea435e5405884a3ada8c7c04d044d295e09781aa945714cc8c74a29945228ac1c78a56a807181494f5099a1324792a00c5410e2d28a61c4839514514dfe39f87390a824dfa9ffc113096d4f3e16a93cf06f94bbe351834715b5295601c807494a329549778353069a294252aca6314460d1452a53fd8a86478a9fdc1c30aa94fe61ca8adaa7ef004400f80aca7eb4f0427e534b8e7e1d0c9a548e3a74a0d1c47149a193a60d144d053f38b36184a087c10b021d4ae60b592b8a7e307b49f7c0cd01e54fb619d825d067d18fe2b885770c7d4fae3a983cc999b0fac66653e9821204c29bfc6990e2d33361f6937f1803033423e4adb8ea63332563cac7068e2b6a5facc0117e94a9e3a992a6a7cf165c9b753e58b6e10128e1c1c523854f5e2b093d6a7c741ac2219040a17b42f413853e182e234d29efc48513c54f7624289c2a70f07149c353db8b2a4dba9ecc7470e7e1ce46b1936f27af158c31f537f8ade4dfa971c7470e7e1ce49e850538bee10d2726c5cb1c9a414c209903a9ca71d1c045c08b0112075215fc747057a0afc729485f8e8e4ecc9a6885e80b3016420444eb8d420fec97184eaa6b3022c9ac44e9893213a29eac5f905214f4e04a81d4a7a316f411e537189f24dc4011857b096d48d60e19234a79f072c19d53cd8bee43ba9c1c62d051e0a441d3809527054f2e01f80b327930074098537183da18bc31887431a0a35e407881d1018e406c27c83ef26e14f1e2428c18a6e318c43a38743157e187409e9370a78b137c2698d52a7870d349d653c18a864a6a9dfc35d0bbd4ef62a2929aa777150494d5385838a4e129c7c353271d426684c929ea773005420453b7875a445a9dac133067d4ece2fc828ea763005406991cca75f18cc9b65309a6121afa82fc487084a417a9d6c74b03b2046c343938ca75707648dd53a9874a45329d3c2e305d609ca8a6c2dd22994e96474834d132948e63a18143247205d41f5912703fa080419f52398c6e18ec3a183ef2472449c0fe833ea70312149c053a38b5e17729d0c01908114e7e385861aa73b07f40fd826aa73712b4341539983ba0e544408ba926cd4c7e04f931ea72f12148ef5395890a36929c9c56d0ae618fa9c8c54f1b421b2c41441b783b206dc1e64bc1975610945d84bb9977210945e0538f823607841ca8533110206de3fc87fd0f0a1e5c0db538d826a1a8c99d47ef8fde0e72917c2dd245d4e2e87c80b5007a03c29c4c33b067204fc11c538783a203d29c2c1d101e54e0e316873f06fa0dfc10082dd0522008455f538182360fc4772517383da4d8c01f807122e54dfe2ba863ea6fb046c99d537b8b961afa9bcc5ef0c294dde0b183a526eb0b541be51958d3246529b9c1fd04020ce2684c5f919d933469b68d08836f06dc0a6483d8e7e1ce46684829905220f29b8d28d03a94dbe2d785d8a6db17bc30b536b86b6463268dc6391a354cfe0ef933ea6d30b741be53678e961a1c35d53658026008405953638e8e040c09853618a8a0ec438c50b1a16234729afc16317290c86190931aa6330d641149318a6bb00fc098531985b20ce2963d319258d48e610083ef0d0215f243ac35b247208a443a535b86ba0eb41ec48dd91b623742be496792ca259c2be5359832202ca9abc2d90675472e01c807886431a8440f83208e43172c8e546c183fe07f488e46bd8d821c8435e53558d421afa9a9c0a519f14d461c486c7269f1a1c37a534d81220a42405cda1101636929a5c51f039613e2238c0c5027211c243fc87f03054d262428c3aa68f002c00a81e5016549961c98353110145b6351926522d911c61fd86a708e14d162428aa8a68703f467a534187e240ca914c485175545568d09154a333350c914826e88cb14bc1f88464830f046c0c3453f8a7e466299fc06726554cf61ae886ea6774c2435d436d86da0a3a99cc7770fd94cde16a90c29ec73dbc20f8f62a66b050c19f51fb875647ea999c13909d14cc638892429027479c8e6479b902605643cd532fa5a202ca6e0cdc11d8a107c755532da2161862399c3bb0d4e) (ReplayFast.packedGroup 6 0x1d442e5864f10962144410881109d54bfe7d08fc109963b5297dcdfb0b661762972c57127414ade2b680589f47132c7d152478ac24c5a122cf8d048a3c2a91ccb7f0b962df276ccfa51f92131476c52318bf610c2917c6250916193a8dfc73f0e6a19628cac73f0e6a19728aeccb7240220443e741278baa175c36741218b26131407e92ba8003049c0008120a29b16cc2ee4ed184be1782602c4250c4a1d3430285290d8a191c42887f3102214240dc846e82f305e40be8ed0965b2cb4602838f18393d4674882991ea10a0e017828289b7067426d4df18eb237c289bc6d125c943a632993daa1971b5c8a650938eb64d6a848c6ab2631414e1a692fe9ee31b749174f638c5646fa09ec6a902793d6636b93a88a7f1b4429f4e778d6239da78fc5bf246121c61f688708a07152c2814b6983f22da2763c49722b918ee02a92b685db3d8c31d82ed24ea376c93a93f120a61a5a75ecf8d1f0a10447c14ddb8072376a70ccf3304823c5a31dc2ed0c763d8c05a873903da4a646f8919d0e221c2c70c830d00765032730c30b0e1a0c4270cc7110e160c52122c2451e59376e8ce80b29ae750247c44697a1d239842288459087e3aa2349c63d07da376c829463b8c763d8c1768633284a4bec3a18d730d2e1a4a6b9c73f0e723af438a863b0c663af41768f63284a3862349c6931ae63d6489b835e9d7b18ec7b186531ce718bc3188ce1a0364cba666c7112535331606280a50f852686227843d1f3d20f68488f0321260a64749463b85da3d8ca108ce10c7a18ec34b8693199a346a31dc63b198a338441e873f0e721c541d380cd03da14e44d093f09c330eb43a18e19232a13f2670cce11ec61a6431d82ed09fa442c349869706be050c91c9425248d338667093d705da4e8c7b193ff265d398e7318f711d8e0a6478f4ce185da3d8c39f87390c761c541d380cb19c249d48e682ed1ec6014c0f690ca99c300e46708812854b27d44fe849b13d90a6e152829a9cc339842208453204d3986759843b1d79376e00f9126854b0aa414f82a51cb50a6e6ed8e61053639ca6edc2a71bb55086008801900f14ffe02a8d4c816b00f405a463ba842508c1768f630c7a18ec80d93ff265d50960298e4aa84717bc30b93f127ad4c86276932ea197443c7254bf7a642432c5fb40b58b3a02d222ec45708ba3e82a10cf6305da00e403c919d24e14d8e27093629cbf397c74d52fb875a44127b1cf6301e13dc67318f70a48f1cfc39c87431eb20cfc1718714a28f4bec372801d2272451a8d4c0c50a9e36940ac9246a20307b48804f599eb20d7a2dcc5b9046d3c1616a8db09e0337dc7c6824b1e59397e78082a11cbd398e731829b2351398e73182a11e09507e1518e7c9eb30ba419f41b7823606da78dcb5115220d4c5ad4e9b9e363a6c14c8f589e07424414d90929bb70a841548f029b6736cc15082a71bb52ee65dc9188a83b3e347c1841f1bed506e0358150a0b3107c2099058a2df17442e78c569933078464c4bb9a2de2ee2a0ccb271765505e5d68b0f070e2e8aa0ac10d22714fa60f583ad2275392e2dc823889af135c9f441f5809a07d4043879e9bb3392c6e78dd509863762725d415099e131472554159c5a131c71244db807e136c9f451f7a27e38048fb8ddca27f505489f8efaa82b09441218f32a6432fdc26384cf1f4536160078d84a3ef09441228de4a373199c3474ffb9c063e766ee829b1bd137ee6fd8fa11f3a37e26fdcffb1f3a103c6fd4ffba64237fa7cec417083a3e727b1d1b91ff63d8c316863121de47daa09cf2d1bee090c78554119bca37741208df6a3734e9417685af23721772a05cfc505363d3aa03c16f17293d8e3188f631a9a0ec49384ffb8e8e3fec31786310ca6350c9c193471a994ffe2d785950bb94f867a88f99052e3c5a9d2d3a527b337fc7e193d5883e3e829d2d3a5083610846fc53a59c0210747d35383a70e48d407a8d3500b13fee0f685ef0e8e48d49c387d11a6a4f5c30b4f638c620fac6a6801902a71cfc39c871502a61a4c55f4e1986be0b8c99a4df18a8215526f7ce191bd637c420d8dee9c333d8c21094069bc3378470c8e13083638526f0cde10842107c7fa4de19ff610748044db39b6a0a6c6d947b39b8e1ecc6f05371857a4f529b0c68127fd404e2c6820a9ca7386c809841f1ff90bb61768e530c6218bc9b0901b0c5a4a6c29c843123ef47dc91653619ca60bb4318862f0c5a07b494d8539086203d402c936123ef3eec8fb53619bfe3e84990c4131f5d4b1e7d48fb30826380a8fbcfa91f66103c7e24e53a58e01c4729863d0c76406c9908261265d421e84391f6a58f1f447294fd59e2e3d4414d8fd49f7710fc2288f9e9e9b3d2c14d8f0e9e233c4414d8f4c9ca70bb47dd8e5300e201bc9638d4d27b24cbea0992e39f423ebc2088fc2a58f18e49975087a10e3d4c14b8f18a3ef3d247cd829b1e19394e1768fbb1ca546c69638aa6998b1cfc39c8cc49ca707b49c392350e8e34d40788e5327b202cc10792e2967712442428b3aa33307ec107802699874b1c8fb8ab28d7b1d4c35e83d0964f330c58a8385164d45ce008801f016542ee2e5864e9f771cfc39c936093431d1c31a863921ba4b4423e80b31dee003c9f0441591c62682176c5ef05da18cc20a861707621cfc39c86970a8a1c5a6a9c75507a1)))) (q (q (ReplayFast.packedGroup 6 0x12fe61d84910926315ca248a72895b13ec0499447248a153c248849310e229e425f85552532071c538863108fd024ea239245012628bc27d924315e612b465d854f0922124c289887194ce4a6c61c451387da367421684bf0aaa4a640e181c9117a29c428985d521ce146a25fc7390eba29c42ec80cd19c512b66a08093248a28bc85a8af307da124424983f11aea333c25f845508ae35c46bd8cab09da04242f992e9287600fc43890ef095a0334a1a88c9289d30a62c884bf0dde46e2579d44714f3368c2278d76945f511c620809324864d8c1f692451a821cbc2a581b50a9a12442498af30aaa4a640e181e918da29e453b88c114c228742558a2f286a10b42be8a7b0b660d4c6d18d7f02f62b6a579c72f0a9606d42a6875d0eb2317c62c8c2918c210b43098af306a62b6c3769308a6c712ec27e53098dde369a620c09314d315342a784910926310494d8a68a18f0d4c6bf451387da144c2569452a16b133c2668d749b3b17842ef85b3286935fe39781b5037e1c949844cbb89f6152c61b8c5515d2307c1a98cbb00c2019c8d68a6e88ef01ac23b4c8f819a1202341cda3099235da23bc3551975024e049854f0a9615343418477187e12442498c591b0629da23bc0931a82153c2a685370a7211dc61a8c450d0e310a23bc0930d06142c29b92451a8214e429d85530a9a10b4647863108ee184c6bf8c51892231426bfcd7f08a211646b88cab098e333c01f93629aff35ec2618d9c991f153424080cd18da124c53eca7d0d0e29ea636c49314d931aea238d7f081e35da341c6830a22143c04994470aa61544636847508e6323c77b92df03aa31ac63c4c8f8b6616ec63e874898db10149ed85b318f91a0e049854f0a96153461f84730aa212442498c5914ee1a0c2f9865c8d0715342a5854f187e11d486e8d048127511c9228c8f0d0631b485a8431086e024c6bb8c79218e12042a98caca18f1ce439f8631275142d63418c8f012d338e2d9848098db1a0c647855318da025e04b843699771cbc0da81bf0e4a42d2656c4f508ea0752636c683191e31b261bc54f0a9613ec61b4c6da1ba10dc049845318da075427a840f19591a0e64794470a16143c2888d2928aa10bc27d85530aa214e429d868318fa32ea64ac41d19191a0e1f69245192a4f246c08683007631ac9d486310e9131ae20e8c6a8d074f246c0861d026213e408385b30d0532566a083ed248a114464a84cf0926338c30d8c7e99c74ea4318874909ee360469a88bc992b31bc9d48c6f08a2114c6718c95218213cc6c08d8327ed32ee229840f083a32ec6bf8c8d09ea431aa2ad245288e323c694850f07da10d4877801f08a2114c65f8cbb18da360486085390c251a0e341857ca8a7358c2be53c98022008c09852ed801a4f226b5c4171ad536062d886a90af9323ea2392450ad617cc2fb9453085a323c228855125da35da647d4471b5635ec207841d1b02459c64754538bee17cca299245288e36ac2b59454a8a715aca2b9452a8b331243438c4aa8af1904a2392450bb25142a29d4530bee17cc2b5924528ab154497654538bee17cc2fd94471a82152c63e84fb0aa2195c3a48c5309de36642618d76a8a311446bb544b89da134c2858d6f0ae612c225ad44b0969513e68d847b0902023c06a8026a89b17cc2be544b8ada4b82215c54f0a96021c2f6842aa89318c488d5447883634a2346c03d0d19511600b8130a87700fca1d52458ac615849228d29083a106c2078c8d1afe406c77b8055288e31f4229844f087632ec6d18d8b288a144486e544794aa114c65d544581d634d2863c03921ba11d40478511218e0752922d2451a51510e0478026a883022c0758a54a48b165420e840f0ad2159c2b1856108a6114421d8cbf18fe36046478d8f21de11d401c80551dee43740478027248a03ac03a40898112023c23f543f8212009aa1ec353267550ee0cd9176a87319bc16854378eb60f629d9c6ed0b121832958d3b325ea11fa66cc1df00ca3362868c75d22c64ac4868909d0fa235646ed87408cd7026433553bf80be4efaa1ac75d0c6215540e38480a85f004400f80aea77f16fc2045103a2060832945c75f0c664a2c8a8911722620d5c1ae83ad073e335ca178ce528694a762b585630bbd48fe0ab91e5247e4a72959c59125654a2e9df85610ac6175ca1b50aba51642aaa1bd117226218cc1ab839f285e0a4ca1ac2c30e3a034c11d542f802a033c11d90aa8cf319f433c8748a77f44c43af83bf285e358c9df542fa22e18cc8989435285e42ac067925986e24962a1ad42f058550ce30090d0a86319cc3388748a85f097c5b1542d87260f3aa15c1e3070a0f3a52cca7d0712296215cc0c505714dee350937aa853193c39686bea20f125c3aa8801220e4a5aa13c3d1037a1fe43c2925aa84b1894247864ca30f078c8c380e4a84718c4a10c75d0cbd496e0ef925aa2d745ac6a950a383ca033485180f2a1c3007c21b50a3a1c203346c1863108fe1d5c32e865f25d216cc97090a2a1c30334870540d8ebe4f9631880cd213a19740ae847e9c33163c4178669199109161228e19049e092477d53db880a4f949ebc5bb0e914ea66b185d8a747104c7d553a197360b1c31e93e4a6b74a8c013914100a60b1a98cc011003201da98bc1e3177142ee0f183ce8c9f1d4485d44eb8c4a) (q (ReplayFast.packedGroup 6 0x14e42a98a71262a033488d8533090214446564281892218c41408a71019a12b2253c0930d3a15cc30d407d812e024c342872f0a9606d40df87252532490c03e84fb092629bc50d8a7314be0d4c73d811d097e1244030841d0b3610042898d6c80fb490c94c80930d0a1cbc2a581b5037e1c942a6807d14ee309c5788067094e316a03ec55503864a6404b849300f9129e1a98e7a80fb490c04986850e5e06d40df87250a9a29b45308a1d09aa29ec03e928f06a6296425349ff8a961534613835315e122f61a39398903b046c239933b07060d0488c47d386ae44623b4c6730cea4282338c16f0dba0df204bc09726c5195e36885390e9207242aa44d1872a11ca23cc5b325bd087e2488c58812f152c04b80cd043e11e451744998b36165c32b447988f2025c0e385550a42035406681d303a2024c342872f0e4a1da42e086b910d620743e98499081e34b224cc5970d0a1344644849900ea13e443880110e7a19c43568c39215e4ea23e9c41d1ad51da604b821f21a622f223cc097038e155410f80cd03a612ec049854b08f213cca18874926061bec34e85970cae28b2200c401192a35da10fc09703a6071c25d8093043e50c42aa85390d3a165c61a847518d5100e2298cbe843f025c23c80930c62087a200c41b084232221a5c5690af61a7208ec4031aea11446d34097812e12ec0498401095a0a0424084ed09e60d2c201811d0a6731e42288c7e895b11fc5798c350c624de45ba44a79cf6108495344738a6648ec5154401812e14e420084da8857046ca1e44018aaa070c03e84ed0801100e22784551af5100614084808697166c34e943118f631e426287d2823b024ca18869d0e92165c2878da3083635d204bc34b023a025c23f847d0c6a18c41f5854b186a12444fd857c812f0fb408e84bb0126025c25b84ed0046120468d859718d50dde2cb869c869718e42008480812f0a042408401012d0a06049863108e6087e9f38c6a812f12ec1f68093090213cc27a821f07861d242fd8097050235dc6cc841d08550a062cb8cbd0bbd025e24084f307861d242fd8403083610846b88c890696025c656421f8902100c10f841b084235c464482810697154c0f68d7500ea130401d8cce85031204279841b18f21d242fd85c109ea047425d80930a96155465693030df6195c6bd86df0c8a49ac1bb8af518ca2d0c5fe8c6706964eb210fc48109e60474049821f18f235dc1408748843f120427984bb023a024c20e821f0e920a046cc842b991a131425e8cdf1b4600ec2a98cad0206063409842818bf60fb42cb8a78843f072463e85550b2e176498190ae823b10ac2a580930cea19dc331854d095a27fc5008af7143e50c41e283c3078233f497b8c7b18ea31c43e98be917fe305410f8101094e04741408768943f152c318881989223192256c725037e06d42a5872f012619d433b8685095a1f4ca18863108e605d41a5933b09222bd21a5c34b06aa0d4c1a68bf316ca2ff496e849714a51f4e33a86770cc6152c2a68cfd18f631d46378101094e0c0440d8c770fb6339a256c54b012619dc2b984ad21ba4fc453a434b8682430c562834706962b6454c92dd10de287c24b8af4895b04542a5811b095a0d041a9834d21862fcc8948b1e895b024c342872f0a9606d40df87250d7621ac3c4815124b6018420e84ad1462437488044ad83d243748458d5505f6068a215c81908fe18c4579856526de12b404986750cee198c20d8d6d1a8a10ac2208caa8857152c2a68c3b1ada35c46878101094e1f4c2154c3ba4ba34f261cc3ed0b36513261ac0930b362bcc5bacd8f087635ea579c43f08a235b20b4c169004d29fe0e684750a3d29f61a690b294f343842be4a758926287a517c493150128b6249849114fd22f6248854f0a96311c066849314fd21c623d847d0e861b660e884f88d0705bc8de44db8eb21a0a25fc43b087a35d2256cd8b087635da049c4ad0126153c2a684bf0aa2136c29c85370db230d4636887122351b6645e8d410d0e1b6245ec54f0a9a310c4388493223629ea36ccd410a9e1534622849310e2446c53e44db8a9a152c2a78c3f0922124c62c944914ed12fe256854b0a9a12fc248849318b24a6c53b44bf812612fc9208d18897f29a4256c4ad097e46743ac84da8d0714e49fd913689b7024ca238d4109b635dc6b6868321d210fc6bd44db889e130c229843b099e36246588cd309b6361a341c093288e49146bb8c791ada10fc220843d1af632ac6ba86ff1ac61d249d4917326ca1aa48a444bfa48a12b404994471a82153c25f87390aa21d7434185d90b6611ec24883f1189a14bc6ba44bfa48a13ec2568093288e35042a7854b07e235dc6b6843f088210f46bd8cab1aea43a425f8549033a333c2638d7109da11eca2c44bf89f631e46c8861b27961b646678749098e13bc6b844ad89f612b42a88a2d0a9e024c25f8a2f248a0efc2a58491092622f431888710a72314a45ec4fb0a9611ec88d83eb09e6100453788bd0e921b5636a86d90af928bea23854f15c211dc2498b7525ba299a516c4ad09f6024ca23872f0a9e06d465d85390a7612fc5168c1915c230f45178b36945b153c04984fb095a511c65d84bf0a7614e42a8872f036a124c438911b14be286c53a8a2d145f0d4c9fc4871a88e491439f87470c624de49d494511b55) (ReplayFast.packedGroup 6 0xe1c8c54a3182ae0e3c0c24a2f851a03449584a2d8ae612da515c56d0aca177a50fd1fd05c128762b28612943702945f74a01a26235f41ee487b83da023c88d87470c724b4240bc26121d20b1a0d9cbf515f5039e01d943e81c303840d980e68fc31d443fc87fb10ca2134a1447c983960df21b4c74f02b214b45f74329888a205a08ec11d15d906e63938368823b0ca457581b914362aac08e927f151a02740ed927b0c12484454b432986524cf454b43298372286c93f8a8d15560274058823f143601ec0348db6823b0ca4577874b0372286c93f8a8d155602740ed9117023a1f22194c1b914360ca424a8aea86531d6c1948ae1215e4cc488b43298372122450d43258ebe0f6215ac6d726d106e655581ad15da06e413a927f151a2aec13b8acf140244146498aeb15d21d44313832515de0ad41cb86070652495454b887b0b9a4d5a192d10515d6189c5768751037209d40f5875b1e0a1b4c6d8913b25ba2b0c16482e906822a5c10b86a30e2a1734192860126ae1f82500c1b9157609dc3e4c39f159d19263a6940283732aac3e483830c922bbc15a81b924fe2a34576874b06ae0e7c56791e50fce21cc94f860715d6200e3af918c8f9306e40f5835707ad19261d681b903d60d5c89d41b98372442c57741b983722aaa15ad27f0a6a2a320dccac303722bac1948a970c0e1d340d68aed1576173410b8627056a1f2432443298ec24b720dcc75f25ba2aac3af918d068244145618a97073e06b45768acf15761a8c10b81b8856716e4401865e83730e343638277056606e40de836b250e0ca245ec28d0f9b02449e942b3871a09dc36382b30f9a1f2c3ef87e9103b495c194481986ae39da286c1db239112c628684b0901b4d840ba47698b9a0952397d0c309f91cae299869688af115c22a8eb28e4b0404a1c470f8e1e114c22f90728e1f410422c902e8db317cc21b4677a5b60752339c5770ad2186a32bc5710ad21762230c45108c113769b084dd0619134626891b08b17162c2c2858f2109176e2b885690bb516ae2bb85690c2514ce2ba85670c2514962b585630bb1144e1e2875d0c661d22288c2d7066d141e3a9813721624d52268c3c7198511862308453089e3b2a238c62b08e107de1a182171e5905e60bc8e5702f63a0a040c1f701021d8a256c59119e246e223bc03f264511ce385870d1d4510ae07e84c70807199c25244018ebe1962183c16503d214ec0d342818a4a222a0dfc5270a0d06ee05e879c836b0714872411d8a6a182c8d74093957e197a03ec54d0e4a06fc0da81bb0a96153c395872f01261a1403e811d187e30dc5718c4905022ce49be834106a6306c921881d22321c3c62542818a9e047403e854b18922b8c23b8b770502306c177c3ab06ba4462140c54b00fa153c08e919d1896312457181b506a6100443687ff24ca2ef210fc2ef218505b62d98404823b05b408e84fb080504760b6807d012604740f4919d1b2205943b487350a3a1a742b190ef1b1a0c1c0d2411d82da01f4049842b0eb21b4426d855525320fb40e1851b0cea11cc08e859b0e1a451c37285f309de007c047857d0502195c10f862f167614c466d8177197111ce97683070dca1c62215c16d012604742cd93150d3a1d7433986751019100e03e8a6882db14dc2a7807d0a7605b459b83f11a5105b629b853b0a7213f4049854f0e5e01f40b692451a26100c5708ae715ca2b549cc88bd0682430c5604403812614e429b8725037e06d40dd854f0e561cbc342807d0a7605b4922869d0a42100c21593c726920e541a984ac8857134423983831ee22cb2201cc3d189e10ac60e428180fa153c2498a6682db024c03e8551077e491434e857328620a0430d80b102d90a060d69393259644120b6c281080635ea0b4c16d02d1126601c9442850311642288caa843f35a46b284cb199501f610f807d01261d743ac8551248210b49f9811c843f01f424c821f0ec20a0427d89fe850301f43ac828101261a742cd8551023912fe0f583d68803024c342872f0e4a1aea10fc07d0a9615343ae821f00fa1d843ac84990502024c342872f0a9606d40df872509f61aec34e886d0b2e1ffc25f840115b112fe0da872507a1126603e854b0eba2062140c07d0a960a043ae881901261a1403e867705021d643b084bf0a9612641a090c30a220d4c1a38ac48a232b641a68bf2893301f43ac80930d0a19dc1408761097e13ec24c875d0ada15942ec85510a9614442488c2c8a2319d42a5851318ce144457c45138e5e1c9434286bb10da1ffc0da93eb070619d42a5939907260e2428990cb1625144e2a58ad1182614462e590c71b3213046d144bf8e5e152c0da87250a9a31746138c5b097e27fc2d544bf8a9615341c1839507122d048448c10895b1bd48eb93ea850301f439a8739012619d425682810aca1d743ac92cd0239100673d8061080112b623d8a7f08fd129e04f8bee8503154403e40978db2120203ec09300fa137c14080970a9a314414080970a9a129c53680cd03da360c86985b325be03d2253c54d012e0a0406d8c6c8503124c03e809309be025c2a5828115d229bc62a847716f64b7424cc54b18aa2ba404986850e5e06d40df8725183e126465d44778ba211da24cc353084239ea140c09300fa14e404b8491050212b424c869d094e14cca1844ad8126))) (q (q (ReplayFast.packedGroup 6 0x1d7428c89c30cba4f741f686510c92272c2128fb68ca30fac1f6904720321114828464987d60fb41f7934b168514661f583ed15f1118e06f897507d60fb42f188b708c630044e1446381be25d4313874d0a6a0fb41f7854f10fa272c34189a90c9221cc9548b4113a5037e1f583ed07de2c4c06f865108c606b44e1891513ae2d944e7874d12a22dd44d485330a6a181443e9099139609d428c91850a6e4d2c4e289c707e20fec80e4b7592a2118c06f8651035a275c5b289cf1626270c48a83ed07de1a0c43e89ca92a3037c3288463035a275c48a839712a12d965de80de88c7037c0d68651122a2c4c4e183eb07da21244e584250a56118c58989c31092272c2128541138a24ee1f693dd23bd212629c851e8ca3037c5de80df035a254432889d7139e181c58989c30ace15d430a83ed07de21243418b74909325444eb89cf0e9a18944d4838d090e345c889884913962114578852116c919462b3857516ee185c06f80cb0ca224ec010857517d12dde06f80cb0ca224ec010857516ee2fa68b1937705252dde58980df035a270c4a88b77139d24ee06f893b177b18cc868493b81be06b44a88b131386159c2ba89cf1276185c5bbc60907da14fc5bac9cb084a3ef249dc0df035a273c49d85670aea275c30a80df035a2c4c4e189510c0e0fac1f683ef16ea0e344d4868313961094538904d0822409a5bac0df035a2c4c4e180210aea0fb41f7900716ee0a4c8c2873f0afe2dd25bbcb1301be06b44e183ed07de1a0c5bac425139524ee06f80cb003600842b7893b04760e948e6493b804215d449d83a5052524ee06f81ad12a2032c8b182c1127607942b38575034203b412c883d0e22185249dc0df035a0fb41f791850e7e15fc4e59163139e25442b3857505da275c30a893a915b4154208907e81bf037c5ba88ac920302ac41e48ada5164edc4568b13177a49fc48c892f124e1d3493d8b7712012ef693f88d696ef077c05f86251d8d2dd606f81730042004c94580ad0ace15d41f686170d2d28061f68696915b1d8494588ad25822292456d117115a0eb446948ad8042004c0b980ab115a445c2b385750dc218541cf876103de00842ba8a01052640d441e4b658c0e4a7a59dc1c307b52c7e1d6943695eb0cbc3a44a3187da2bd4607493b8c0e3ef47e585011fa12016222905c8f2b24340ba891e8a330fb41f785190a2e073439f871c87bb1cd41ee476d8ea2173466c4651804215d439f86d305261c7228fc3ed07de1db2247c5670aea186a06fc0df0c66123a06fcb131386037c4d483ef07da1a0c4e58425116e122459d8af51d6d037e45b8b131386122406f8b1f13ad037e06f88b71626270c010801307da1b1c28f8915015a076c04f8535071e28c475d878f084a1f9c32885191395147e1f583ed165a272c212852908c7408c82583f107f6271427d89c681bf22dc58989c30912123c1f682c313ae037c0ed8915165a150c4e591c513890b0e45b802100260fb42a285390a82245405689cb138a027c21283f11d51037e29083b91626270c24480bf0a9e0fac1f683ef0d8e118c48a809f02ae0e3c91f8a3104ea1e3c3ca87e7104e1dac3ba8da10266037c4e586510586147c39e84f9138e04e44ca822900d224ea231c5210eba2c4c4e18489165a150c4e589c5084a368441688052866118a518c09f14612d0e1fd89c696830fac1f786a30d4226540ba89c688c70fc42314b3b8142254259cc12f09c92cde16a830c963f22dc010801307da467426d8915015a272c04f9404891f22dc58989c3139e123c7d08b1f0ea2274a596c53b15e12c7e58989c3139e189424780bf07da2c7ca1288511022465c2128443088e272c88484db03b614cc48a853b20e12c7e1f690ea962718f41f583ed01ae120a57dc1cb038a069a57cc63108f52bce47680250036004c94d91e3114a01d446b813100ce2bcc57c8e27098a375a57cc4c1097a373a579c3ef1baa391c2658e2495e3059428c49e98a5e148c50348ed87da246c607871b02c626bc2b3857515ea4a6c4f689590c2e23b430483851f351c6e38d88eda22e271238dc51913d61c6c4f8852915e51c6e47681e9034e04545788afb13d22be438d49e983c20fac1f789e895f3159c2ba86170042004c57c4afb95e20084009875513da2be69de80ae95ef2e5436982f50e2d2bd60108013015d2bce4f885670aea256430d83930c16403a578c1e9035127a634289ef06a64e349858999933205d44f44aef82be04a40d34aeb86aa0d4456f4ae9a496353416346ff8e121bfc3a44ae5871e4262571c679096d2b8656b833c867f0b5419f4ad98eae335a56bc5bb0d624b7a56ac70119ad2b461c4929e959f1be43094ac58c624ffa2f7c5ef0be21d22560c2bb2436339254cd1270afa17d438e4a8da43a07940ea80f3014e429231bd25907aa1d22145c28b0c6e4612387c70f1d9a1c3c762870f08a23ac2048c5f5012129fe1d5912a94f73564059411d823a2b5a53cc7370e86197a002c363000a0a12048cce5051e02441634a77826e433c9484a7581960b1a539c075007a09b2538c487180929be2fa8d0c94db1254955488991123c641518e92946f29b451b806b142929b60348067152129a6358933494cf0bfc17990c28a1f17ec287843694c315b42b285d894bf117c22c8fda94b340442678ff894a7) (ReplayFast.packedGroup 6 0x1e423688cf11f20fcc29e8a030036004c1f583ed0a8213ec4fb807500ce0fec1fe8e2e85870b0c4b3448385da29d2236c17107e50b0e03c83f30722151c4954189902a4ad203cc07907e614f42bc801b0ace15d42b7801307da13ec4f988ef03124eec28c88c300ea276c2468067084a38ea0c4c3f31aa237c400d801307d607b424f407980f2225c46b83f30a7a23cc01080130a8214ac0b888a1015a124c04f8ec282e3150405bc759253101e644b83f30a7a0fbc09b869900f2248c0ec80b70f021504272811502e2053205bc3f30a7a225c03c892303b204dc2a687dd103e02dc98d89dd1626260c1de876b02aa055c4da930f172a2674164834d1ac105c61aa8353115a24f205bc3f300f202dc34c853d0ace0fac1f685412636277428c8cd1090501e61f98699026e225c350854d07d60fb4161807910fa05c41db875306a647040a88a7707061e043c287dd0eb215049bf87170d861b4c41c81890ed602dc2368483135a0e1c48c418982b2234a0b8c87d026e04e41d681710f0205441a0943680f30b0c1f9890d122204dc350854d0dc212ec1f083b70ea607840a88e7b14ee42dc3c087850b06169440f9289093a46e442a88590f62172c2e8841100f2157c9dd889a80f3006c00983ed0d9220e42f586291c423f940c4807904ba3cea161c8970d420fcc49d87810f12207c4359291058624344888753192d0b0e40f92910d4205c43a98353192d05c643e87dd0d3204dc2a684e70a7a009400d802107de037c09c83bf0eb60eb42a081ef2232139438b83570da60b0c0b889390cee056c915493b87e61a6409b889707de258c43e893b02720eb42a0911909ca0d04910493b8d320fbc1a9893a92c70fcc34c813707de2434488893b9a3a04542a084e492230fcc8858138921b0d041a993e90271234e0aa815b12222e5498782c920a62432456d093027114f629e851e912f0fcc2a3c54707de1a6459c487d83b2077c452450387d60fbc35085028d7302ac280cf471e160a6474044678ebe44a215cc21505710fce4c883eb07da1ae41f985011aa2119c49589270b9621f429b8923180229c448c487d924e0fb4299860527c641fa233cd510aea0fbc596812f0a8613949f984670c0a21f4820903d0b9614a4501487d87d622b41f685290886280c2e5906a88cf2cb41f589fd0a52258c305846720fd14064c886b907e6006c00983eb1aa2127e03a8d4288530e9492444278a9a152c4f943ff8b9629f21fec3eb07de38d42808e3287e70fac1f6851907e60ffc45288bb165a150c27d88c707fa230a1ffc51907d60fb49e0929b123214dc27d8485124645a448f43f38a3215e42b385750ade0fac1f683f311ae23ac27d8b2d0a8623bc47983fd87f61094294904a87e7036c28c84bb00360f8400983eb07da0fbc03a84fb10fa254448c89db112e2cb4097806713ba14a471e8e471c6a375c7138429084e127c24e83fd07fe00d41f9879e90fb12ec1f583ed00ce234c1fd887d1c3e38bc49d84431c69234e27d83ed123e2cb42a189f3084a14a471e487d80ce077c995834106a621f235cc9910036004c1f583ed07de23f4508892f165a04bc2a18a0709ca1a1427d89f90d72283428c93c113ce234c03a83fb00ce109471746b98d420fac1f687510b961ae44358869104a213498d89e71626263c94b8c0111a51cae1f6872a938f1d7432e499182e625c62b3857507da186c9b2869692730f1c06f897106ae0d744c88939042e49e24e2c2d5061d265e1f583ef132e05d44ed45038d46140a3cac3eb07de1a84351879481ff18ac07f49c393e605d44ce49a99f063e1c2228f8e932b1d3c8c3497587f63d8a4b6c291107925464ec85431231184e28c8612927727bc2a1892a922b445c09c48e9848637d245bc1dd02b2060a3cec09f0f3921f6898813890bb02745f7421d8b260872416c58f0cd21c943ed885d264d203e1b182d3214e447a3e4c2ed23091dc616a8339066e1cf43e446518b5a463a324c73d0e29140e4d2817513f111a604d84638c023c0a161c3bb077a25b209cc46313ae21244e5813903da0fac1f68c011be2270c40789c48273140c09c84690586273c00d83eb14aa274c6a88e4c8a07118c4eb81390a3e272c23480df12ea0b0c4e78627116e02f41de801b07da148c4e284fb13a635444748a55138e2d043a885cb00ce077c09b85031c7d04e6234809b027111a645b846313ae192423485450ca1192623189d71092272c1f683ef0c923a242808e8c8c933a3c09cc46313ae21244e5854b01be0b0c4e78975116e02f41de85210a8a150448a89c5092a076c0ac80e30f3a1dbc3b8864921ea209c3c889c7222a0614445813904ea0e0c4d48f051329194604f8914858728c423189d70a320b0c4e1446987da303a231c463122a2cb44e584690a86271432885191386203e212893a8ca3118c48a84690a86271459689cb0dc20fac1f683ef139e14cc302905f138621c460089c7116e126c24a906c88d3118c48a8b2d139614a40f486e107d60fb42aa91e30e72273c299847b0c0a41544e1907108d2419a324c3eb07de05d44ca813511d1118e370848f08c5119e82a84112079118e06f897507d60fb41f78463071e26a43418467138614644e785e3180222da233c9cb0a6a037c4ba8467084a436c416880f27ba3692231c463139e)) (q (ReplayFast.packedGroup 6 0x109c1dc80df02720a5411e846d20d241ec81f90571fc23dcc7a1866f02020fd41fb85ad0bda07d2236c7610ace15d41f6846d08fb186c34b446d8342453a213c52f0d0e1d2c36383eb07da0fbc35086a308da266c0ad8427226621c44cb43b98a5e1d2c1e3935110f2219447193668503126c14083eb07de05d420a852f05861a1c3a586c707e615e42b3807903061a741dc8b2d123e153423e88370c3e0fac1f6847b12320fc4899449b85020b0c1f98b2d0f290a0618b84150a5e0b0c343874b0d8e15e42b3807903061a741f682810d4211b40ad8427205210944cb90330a3210fc2999044884f0fb42139191104e21cc83084510de5109e2b38575084a111421d89970c2641da140c4150a5e0b0c34385790ace01e40c1869d0aea0fb41409069207e111430d908285030fac1f78175082a0b0c34385790ace01e40c1869d0a920a0439581a1033a3b742a8838902720d5c6804281884e14bc3a586c70772146414089dd13e611f441b862b1306037c5de8389118e122405f91d512bd11f6343874b0d8e2184439811126a21bd41a0813907064462140c52f0d0e1d2c1dc828113b636849c8862b104e25fc439935101bd0a0629786c707da0fbc24d828120724194413844510e61bca20ac18307d60fbc20a817513f20fcc49782c300f227c4235847d140e222c24d882b10424a2447e447d83060fcc596892e88d7148457889e8882b060c1f9892f165a281c16183b900f227c420a89a508d6279c239c42507da4e5a235c54b0a060fac1f683ef162614644c78a0d08d61d4441d88250a7a21c44fc446b8c56189c4f38519141910561f683ef0d861b2c2bf8a0681ff153c07f43ff8a6a14c44f843f382e625c40c1c84903050f363a883fe837f04d41a6878d1c61060e239875900f2008400983eb07da46740df85552532071c056847d0306246c48c88a50a461094244905c8307490c03c852b030622fc4ec809f09123b0a0c1c139070e14ac16185790ace15d42b78183036e23bc1f988ea836f1d4c1a981b6837f18a42a08521233a11cc365854b07720b0c03c83eb07da0fbc1e68b1301be0f1c3a981bf124e27840c184251b4227d415287f30d42412482d846b107506fe16183cd01be1d4c58983c50c5214848ce847300f215e4010801307da2ef431980ad0d2e1c4498186ff037e24644528905091202fc90b41bf86c200842ba82930586037c3a983c7162615e42b781dd070e060c0df86b30ffa4fac1a08351246e24cca1588a8879b1504290919d08e60f344c389090a3225dc6d088310f32151c09c935312910f362a08521233a11cc1dc82c307da0f3449387950a32246431593910ea617aa1e6c6290a82148423982c30a8e04e40ee8387094e14640c183cd0cee276a1e6c753111620c43ff83ce830704e41c381dd05861d4c0ad83eb07de05d420a83cd0ffa1e5c3f981831b42046c47544a782720e1c3a9815b07d60fb42538c0113c219de242880a894f04e425388ca8a8f46741f685468c531504290919d08e61b2c2a583b9058601e41f689ed1236127c28c89d91b4220c43f987990c5225ec315880b107612243a988bf02724d9488287110d2d18a606f935312b11506290919d08e60b0c03c83eb07da1d442a0849f0c52187c312847b13b1127e161807907d60fbc24f46298d96152c1dc802100260fac1f6883b106e4e443f9884713b2468c5898c0112f622fc056883514d9150616187510a42467423986cb0a960ee41f583ed07de15043ca862910764e443f98919111621c448f462987d60fb430f862508f624622a0d19d07da15042f5c1390a8f4d9434b8711222d1276755849d1d811506290919d08e601e42bc802100260fb40ee83870a8202b434b8711260606fc3fe9188837f0e1c36583ef037d15061f583ed18020e1c0ee852108e60b0c2a0809b19f21e3c3c888270fee368444593eb068e265a2a0c3870a4211cc36580790af20fb41f786970e224c0c8c587fd037f1e5c3f98e17037e04542638edc88e7008400983ed233a11cc059869688e711cc2b385750c2d11ce03c89eb0586257c28c89dd07d60fb48ce892302ae0e2c9b28531014a1a5c2398eb50a820eb4388813925361d4c42e88c68a830fbc74e84c31d4114f624d9332893f1a84351899888db0fac1f786a10d46270a161c07913de0fc416143fd899e3ae40ce8eee85870b0c28c89e300f227bc2bc80250ace004c1f583ed07de0ff45018849165a1a7489993df2056131c0988ee487fb0b0c28c89e307da10949ef9020858701e44f785790042004c1f683ef14120b0c1fe8a11233a24ac23688cf015a125404f86971d823aac981849d89863b22236c3fd142221245018a0900f227bc1f583ed1802278c24391c487fb282403c89ef0af2159c1f583ed07de1b84302869d0a660ff460089e3090e41dc81884c320d90ff62bc856700f21b8434e89ef0a662824302872b0586008400988cf015a12540ce8ef28587282403c89ef0042004c16187591092467494c8a03125602b44678523013e125476142c380f215e42b3869d05850fce1f683ef25410b0e504807913de0fbc50885330a5e181483c903d0986420a03cc3f300f204e42a0924280f301e42bc85670aea15bc161807911f211b446781df07fa278c589898b0a3228248c4849700ce1ff43bb880087fb) (ReplayFast.packedGroup 6 0x6d493d8934836b08fc46f846b003207ec00882a1036a0c9c882843f115d06d6150846b03fe3d24102820711220f744b7846b036a25ac150827f04fa0d2423682cd0596086a236c2011eed0d2623581fd1e5d0a860da896b11be0d240fd801f03fe00441d582a105f611b40f586b88543237c23583ad075626341508906836b0d5c10081fd06720cdc39b81b488db07ec0fe823f1b2a176c122446b87ba25bc4a3838d071626348868906887f01cc0328dde864f24d44c481fb130a176c2e68f1c837306e419342a18a6a07644c4874b07ba25bc3638157040207ec150893506ba0c4408a89470c1621fa150c1d913121d2c1ee896f040207ec0fe8355128e0a8421f896b14d20d5c4be8311026e488221fc3dd12de26243a581d9128e0a841aa806b24310a8636381570f021e0c3f38791108a47940c282a10ded0f7610081ff073e0de40e183dd06f5109e339883c858705bc1614415840207fc1d38db087ff1d4c8c343fd86ae44a21fdc73d0e6e0e7c59d837c87ef0fec90943f58d4604d43c287df10ca053482986bb022a4a121f9c5b504c2450a1f7c4ed17350fb61be83790bfa33b21f5d35519e64a421dcc74f195e0f2a1d0c3a113423ee421d8fa487433edc7e084431f4105e60bc900c858708040ff86dd07010a960ee81db11690a567448f9f08be3ef20c1c755196904e63fd83c881bf1a9c29e4079813a009613b8e6e804336cc3d9401b9002471c443401380360fb41f7802501be14640098683090a26b2009c183004a037c2bc856700f20a9434e83b90026146416183ed07de1524010813908a60a5483283a11d7d0a561f683ef09860ff209cc3ed20521a1c24289e680430a9403c8183004a037c2bc85670d3a14641618575087610fc09c86870c364112009c02100260fb489082952536478c21d80ad1d5d0f8622983ea854b0f8415243eb89863afa152c2a501be0094010801307da44848ce929b015a3aec21d8eae874313140ce8ef0852b0fb41f7902320c6130c83440df81be00940c183ed054a0fcc1f583a1233a4174385829487d70fb41f783ea87e7037c0c180790af2159c1f683ef0d3a0e841f5d0210986416a1d0c3ed20c1037e0c1801b058601e42bc856707da0fbc06f868310921a744df86872681037e012851903060b0c03c85790ace037c34e81390d0e123c83b8445206504e6503842513cd037e00d80250a3204e40c180790af2037c2a283f314020fac981842512460e844af43f38a8a4d921f5c0250a32151448c818300f215e4500930312aa0e8605283f2827326d421289ac81bf0e9c15280210026009494d80790306478c05686d30eba146438b8af301be109498f88ba81bf00842ba88c712be04e404f82911d460e4406f42a5804a060c00d80790a42148c29883b915e6147c4da83a91245009601283ef07da006c1d089b90d06060c16180790af2159c1f582a5233a1a7450685330d0e41f4837845120710fae1d083eb07ea27821f5c3a107de0fb400d89b90d0627f42398182804b060c1d0807907d627844938025002604c49c088f487d70e841f783ed003626e4341807907ee0fb41f58c0087ef249c010801307da0fbc05688cb013e0fd41528ead1d7210ec76043f587d60fb41f7887087e70fbc24e43b987fe14bc235892e8273060c3e3851f124614c43698db1225e070c1dc813905860fb41748f05133a0d1c8468e9887731d6c89d82e90e2d0e860c1801b0ace15d41f983a107c2147c4da852307710e861f9818300360b0c03c85790ace1a7429983a1137d0f860c183ef07c20fda1f9c3f307ea10541f0c70b07c110561fa83f307de060c1fbcbf700f20094009854502610fd61f983ef07da1a0c0c180790af2159c34e854917ee067439543f387de0fb4341818300f215e42b383f50d3a27a41f943f58306159c2ba83f50773185c1dc43f5874e0fbc1f686830a4614c4491875903d2058c57b81a687e70fbc7e98fc909863e921f0c3ed07c23e7c7de845121d90f861f08fa908763f121f0c3ed1f7611147d043b987da3f441948fb887431a1c3028fd8852b1d5c010801307da1a5c05681f585da19720c1c2c303ea1d4c03c83ef07da006c4d7868313d625640c182811235060e03c818313e2006c4d781630752151438d428182b214ac1c88a1a83eb01e40c189f1003626bc09c83a3222d060e03c801b135e07d4140891b030607a414a83b902720e848fc43b980f2006c4d7849f05861d2c0fa828103060a5428c89d9077222fc24480bf241625621dcc3b70a3227641f783ed0d0627ac362854b177a25ec315883b10224e5214ac91b0dc20fb4299872b03420a544ac83931ffa402c21d9006852b246c370872b03422452140c6e11321060e03c801b135e246c1d288ec803701e420a801b03ea105400d807907e60b0c3a5818312362cb44f5852905020ee414a85670aea186c4ac838d1ff90a562b3857507da0a521dcc5670aea186c81e428192362cb44f585290ace15d41f682810c36419c21d90708503246c2b3857507da0a0414ac1a108f90a0648d8b2d13d614a436382812346209c4398ad112290a0648d8b2d13d610ec2128951162614644bd89ed1c4625620fac60b12b1006e1618183082a0a044b88b2d06c200942bc82e10a5e1a1c2b380790d3a006c010857507c215bc1f583ed07de))))) (q (q (q (ReplayFast.packedGroup 6 0x39a24cc01309311b5600986d48d9f004c6c04169802605a2049c01301251b26009935a8d77004c91146b980264872093c013024d054e00981528d27004c65e46838026305a33ec013233119de00992b88c53004c912461d8026346a309c013278917e6009928c8bdb004c94145eb8026449a2edc0130db516b600990a88b57004c8a4457f80262afa2bec013215915e600988828aeb004c87b456f80261b3a2b3c0132149152e009861c8a8f004c84b40278026009a2a0c0130af906e63fc87f50fbe1f9c0dc453d875a25a229ac57b0ad215dc2b888dc8a6703ec3348b688a47223c44a83691131147e0fd81ff1cbd14661af88850a01144639f865e8a1315a42b885de8a071d3c5684369872a0da2243c75126f50afe15f8486896319f425844b782761442254c3a71e09129e03e8d32893f01f468a449d80fa32ca24dc013055a01348a044878bf2217a239c54d0e6510f63a79350835f1d2c0d743e18cea1faa1e5c34d1c610e6e3a9932486f3502c789434b887a3a22158c3ab129d0abe77f8f21048601de03b8de88537056c8f7427f83f607fc77f427d9cde0a5c72e400384fa467400141f791c207dc4cf427d84fa09fc1bc890284fb08040ff80031b6209fc487804d03f615a42bb82af04fa244c882890322e6185c14d8277069509f610081ff000636c413e42af840207fc0018db104fe0abc13e8912855f09fc451820103fe000c6d8890f009a07f488c87d306ba4c6448588d5079623fa13fc2af040207fc0018db1003e004488b827f11560e6c239427fa22e08040ff80031b6201342bd8023003e15dc8b9827f129a253c13e93f112a610d415893bb2536255c29085390d2e257425b870b084a202c7f983e120090ac610081ff000636c44a6804d0ad215dc30b8961093a121c4ae852b101509fe0019173222e08040ff8db10562269c13e827e855f445c15743f5840207f4254894b14d21422157c49b07ea036c00f8011093e02ac2538503055e252c254c13511b50abe24d84a902ae127c02683f503b602f406d83bd0402007c0fe80110156252c04f8e971cd2329418c82ae8953036c00f80110156140a24fc49b07ea076c06d820103fe000c6d8804d003e07f40088a69015612a428c849f0a9a342c4d8827712b5146625385030a13256c09b88da8a07076c02680bd03f607fc04e829b0f85129e001820103fe36c425344a9800608040ff8db102ae129e13f894c893f013405e83bd0ed607043fa87cf21761c8c3a982b7137609dc4b2449d8eb247c224dc0db040207fc0018db1134e007c00880ab0562253a1fad11707ea0e1c1c5894e87eb08040ff80031b62445c13e89a68797085c03283cb06c6379a1e5c04d03fa07fc10b80651bc50ee64d3815712250de68b9827e869707ec0ff941f1e0d0ac61c5827e8007000c0fd81ff0ce6421a157c793079107de1a2834711ed000e88b820103fe0abc4b4800303ee0e541bc81631205000e1a58969055e000c2bd85690aee15c446e8359129625941a0874f03f6078415888808697236c4b482af040207ec4b283531f020c2c1868395069604bc48142b187ea1fe2157d117129d00c603e8d668007445c4a789310006445c2bd81fb0ad215dc0fe857112d225340fb874f1e5e3494786824107961ff43fa803103c22372150c42512a507de150894e806301341de820103fa07fc7978f491eee085c15882af06ce252c95481c10d3e4ed2001d117040207fc161837b06f2126c361815502c600c44ea894513462814496834303ba000c0fb852b0a1107de41887ff07a202163a98a0e800700c44a2849b13460d840268217222e275410081fb03fa07fc0fb8f2f1df63c84795911f0bda021c04287c10f7a3b3c3eb87a50602000c79b4031840207fc1bc81630062240a001c003109d00c688b8031072a253a018c04d077200c410b89308773126c4a5403183fa07ec77e820103fe3c9c1bc816306f61b0c1618361222e00c2110c1dd23b900c64a7893112ba240c1a1852d03ba0da41dc8c81006216448818220893708040fe81ff06f60de439e930087b707141ed448f83ce485223ec90f013a22ca010d42f0ce60082239c0ab04fd11b60fd81fd23ed11ae0fd801f03fe0044480443f86b20cda1eecf7d06c63d3a1cdc8b511660e1c45142a18712253213ec27d12060e1c4a6427d870a0e44487402183f607fc01041b580d201ac44f404d8ad2013436081fd03fe4324951857b0d2606d49fb86970ad215dc30b421b8a9605640ed879c836b46742d5942f0d2d0136100801903f615a42bb81f103fa15c40ff8891128e06d415089850c2e182410d9173033606841ee8173131a3f4478c8f531e6a3dfc76d85290a5e00cc07d898112f20494161877b12de205413e839b0ec63f2c02684a908163eca10dc947054215dc2b4861704350f760da83b122e50d262bb85690c2e07ec0ff942f10790a864a383dd115e02841a482a11d150f761a482a1036a251c0fd81ff2536398c388867286930d240da42a1836a0a841a4d173064f06848f142a1854206d433987112536124c45742a1928e086e0fd81ff107906d60da894703f607fc13f821b210d09fe0fd81ff24bd086e2b485770436185a0dac947036a25cc1c2839312de10544c6421b8436241c33993bd285d086e0b99172829f01940a741b5928e) (q (ReplayFast.packedGroup 6 0xd641e488b10fee06e43e282cb059a037472d818502fe39fc155803322961baa06ec02501b2234400188ab076202944514085804a000c06c88d1075a22ac1d888a3082a22cc0ab804d04ee22d40ee81b507060ef4158808506820d641e4889f11621fd409a90f503821cc415b4085804a000c06c88d10762228c20a88b302ae0eb445582b1009a09dc45a81dd077a08040fe81ff010a22c406e8f231a063d5c18e81c081bb01341de81fd03fe03740e0831f06363c9206ec1fd03fe33ec18c8d06810b009400180d911a20ec445184151166055c1d688ab056222d40ee804d077a08040fe8a69066e2304099854d0381009606c804d017a06d40018383003e004404283ad082a0ec4055815b004a240c06e849323a9037600183b10ea624a2012c1b501b2000c04283ad082a0ec400f80110156056c1c1857b0ad215dc2b8802501ba1ff485d875312cd037620a894d02ae000c1d683b102b2007c00880ab013e1ddc3cb804d017a000c1c183bd02fe037424e81c1028e236a012c1b501b2000c04283ad082a0ec400f80110156056c026809d004a076c3fe87770926367a0edc003070642ec3a989ba804b027400180850762007c00880ab009a07fc012415b82b2013405e83bd040207f40ff821b0772244c4d3809d04ee0ac464d8e711cca070418f8133087e264a0acc1e303b6244a042c0d9000602140f181db13aa0eac496408581b2000c0ad89bd05860e941cf8a05125a05644b4809d13aa000c1c180850ffa1e5c14d408580060e0c04290ba853714ac0c2415b81b225a40da829b02ae056c4968a051aba0d244b4429b809a09dc05e81ff0562127c02683bd040207f40e08133053610fc4d142b1809a09dc00183830f9e1fb415b872923a50a6e09a88fa8437000c29e894e81c70ac400140d9836a036407188c90dc2013400185690aee07fc45586150c0e11ac7a983a504ee22ca071c6e1074650bc14d40d98dc250bc06c829b04361254071429b8ce6000c00f85770d2e10dc1618d5d07650366370867301b20a6c3af90ae8537000c026821b0bc612541d5829a874700640fd81fd00220d7403a826a81c70134313800307060d24071894e8537000c14d839f009a240c711890e85370d244a7829b120506d600c801112620e8c03981b500410e8e49888a7009a000c00f81ff002210541d88937015601e447f41b5836a229c03388d885371d540018383009a125404f8dae852b236c032893084370d244b040d981b2124c45c848501b1038e302931681b3036400f8577086a50bc3c740d9809a038c05e821b01b20ab4320863f00060e0c14a83bf075e0e8c3ad89171206243c14d82771242457488a86d10a72108c3e787490a2e20442778d9b12390a5602680e3017a086c3138003070607ec0ff829513824c5c952846912a50a5602680e3017a086c06c862700060e0c14a83a912250a56370804d017a086c313800307060a541d4c755262e4a9485d87fd102211348c140e3843619041a488aa81b30134156821b0c8218fc00f801901b20ea407188b9116622ac0ab804d0c4e000c1c18e2304ee23448ae8cb70eb2108c3e590f50fd21fd4423836b14a61c7c36186cb116a193446283bf03de180429c85170e921c4c27783e081c7086c1d483f5013e076c02680bd0c4e15ec2b485770ae2038c3bb88510c9e259a1fac1db009a189c04e850d23d61ddc428864f13750ea6026821b07520fd405e80030706109c4b483a3129e027c952442784360ea41fa81db009a0b0c04e91eb0ede202420a89e51b4a28121fac17300060e0c02681fb003e07fc00888d1074602ac45588b508c638a21d4c2c304360ea402685e304350ea63a680030706013446288ab0d8a14b4303911121290a864a682c312b90a560018383009a27044ea83a9134e253c13b915d196e108c3e5853f0fd2469c4e4421b884e086c14a8a0b119224940ed804d00060e0c15089fb058626dc363815712c202748e9933923d50a864648925009a02f4001838302b21b1429682a1139a1d3c3c189608543000c1c1804d073e25844db809d23a6438c3f6429584362324213892503b6277c001804d12c202748f5876f21ea32dc13b83a7136d086e213829503fe07ec00f80110156086c73189031156027c745421b803e0044055875d000608042bb81ff0c021c0438884350aaa490c26d81d703860e0410d804d0542228c45c88b3198a22d2150c003070601340ff80a11cf209dc4d589a70e4626ca10dc04d077a22ac481895d017a0fd410d429583f607f415082952632084c4534295884e4cf414a42a1884e11b414ac00303f6007c2bb81ff002202ac1d982c3087219cc41e829505422572236c003073e4cf400c85710812007c00880ab009a07fc98c850908da24dc47f893104ee0274564442783f607fca178791233a109a3c8c577003e10d43c888ab12a6253c3c9919d12d11e4e026800307061d3c6d790bb0ffa1fdc40888451b4a48044ae844d08960b0c281894c8f2350bc00183af0f1f19cc34b478d80ba352a3c1c09d23691cce1cf91048bff02642ff82908e4702fc0f180a123aa10940718723240e1dba054c0a921711cae93880ec8e370e944e244a581fa129237bc74d0c0a495237ac1df00ce459432746f38b6e4f5a009c01315311b760098a8c8db7004c92640e78026) (ReplayFast.packedGroup 6 0x3bc85c43b9820a1a5a1d8cbf9069a2b7a199c21519fa47f419985ef0a810406001821102010ebe0cc819103a90ea61d4839307222cfa1d4cc25072e2cba085c6331ab200e436483c5000629bc56081670ace042c1f9837d0e6a197a1d1c055277e2ba21b7d43123fa0c4a1b4c14503a90d9e2cd939e838316542fa8261038249d41494349a40a16aa197c70328610b2e329920f0bea024404a82ca863b335c80d431b99ae08f216fc65305950b0e01c805319da02342b582c305190b4632a80eb0072459c23c84f509e6512469a85ef211645da166c59526221762165c0030baa165432a91ff0a810b0e0018027047a059c16f83ec856f2a8c5508aa908e22ab20b4c1690a350ad63808d62856307240e980f283ef07dc4e888e7069a264a157c7370e861972155c01714a90a96085814483672fd456381b285433c447d9429b8b2236b214ac96d09a109fe17683b284f73a2c78982991e9d09de0b3802684870fac20b90b68483352493842279d0a3e842208f9e84434cbc9ff93a4843f084430d421ba45a3eec7de843b1f5108669c18dfa842f16cc77b407785aa0e7c03b4207850e05ac8f4871c840b16548a641f1899e00cc2c8820b024212b43d2874b102a0fac0edc667002107062da83f30caa176c2a086ab0e9106e6319875f077e07ac882880301963f340dc81d52156016c20085610ad616f4380861a8373458c882875f06de02546728293253a45420dac3bf065e0cb49e98636830b3a44742841f082236dc9ff8e8682ff1d0c2dd911b0811056e3a5934e82b31e34204413980a609848cf411f8cd20c6467b883f1c85040615a854081c700ac12684ac81bb0c6439240d98b223372061c5cb0b9e2c12060c00b19a902ae1e087590da61bca051c539253102166458a8907122a2a03ec2fb043d01e698e82292122083c10884b70bd61b6a03bc35707f64f3c19d873507b501ce8aa9347047101960f0875325ad00961a0880311090086539807a803f19a42c486ed0bd21a3c42a87bd01ee001200cc03914aa009c075808a802303f426284a2800301dc0018021014600041cf88e4800301e406080a100f20044026827b004201dc042806500fa000400f4011804a08fc100801903f607f40088f2b1e1201cc474401f804201e403b8025000607ec00f81fd03fe004406180ab074a2392061ce5d1cce395c12082f90a0101f6010807900ee009400181fb003e07f40ff801111ca0e940558e5d1cce3a5412082fb0a01000607d8025009a000c0fd801f03e207f4008866905a61f643ed877f00fa02ac0d08173023e000410284cd1e2901f672e8e67040e08643d040658006224c44e82c3074a148a010c079004a0304042823f003200440328073004101e603b80c1010a000c4b4894d05420e941cf8903129e027c1b44077804a0134060823f003e07fc008807702e602ac03c8295009a0094008823f003207f403e8217018501f60ff804d004a030403b801f002205cc0558079000602141b083b3047e00640fd81fd12960d5c039941080ef009402680c1047e00640ff801101b201f406e827700ed0376071890280fb0094060807d01b301340fd81ff00ca036412191530a69036602681fd03fe3c8413b853480fb009411f801903fa004403e80c380e6379203ec025047e00640fd801100fa01cc6ee407d804a013406081e3047e000c1c18201003207fc008824107921ff40398de91bea09dc1b3807c8183028c04288d100060e0c02681fb003e07fc00888ab04ee22cc16183a5073e231445180ab116a1b1429684630441028e012823f003207ec0fe81ff00220aba042c085004a08fc001804d003207ec0fe81ff002210541d889030182243a042c02500060e0c0fd801f03fa00440b983ad082a02ac152808502ae0ee4459894d08fa028c91e8e670eea090409c4085804a08fc026801903f607f40ff8011082a021445588b3018309dc15740858dc2000c1d68415010a1ddc00f8173002202ac012804d03f607f405e809f018101f602680bd0eee0ef410081fd042e090c29a894b01ca29a403e87e512b5030672e91a51ccd028e02680bd003e05cc00880ab004a07ec0fe894d08fa48f454a82431ccd021600f8173002202ac0128003070601340fd81fd0ffa021405e80a3247a02741588e67134e09041e440a380060e0c10d8d970a6902163fe87ed00060e0c02688ab116a028c459402580060e0c02680d9004a23441d68415076222d445988a3115607740ab80850fda1ff4051d17123a5021601280d911a21054459820103fa1e5c41280a3010a0b2c08088b114d2230444f92891199028e01280d911a222ac0268415116609dc10081ff1e8902160f8802501b2234400188ab0762228c0ff81fb04020e0c446801f002202ac1d688b503ba013420a88b304ee055c04280c3018203740ac80a300121f643db87630f4a07f40ad817f25e6082c2ac82d1030a3a6c18c8f28830b009400180d911a222ac0268415116609dc0ff870d1ea905fe01280d911a222ac0268415116609dc13f415b83f607f40ff8601054e3be428f83190ab6089a0acce5b1ce205fc08a803301f639843b18e7d0f4a404a06ec04d010a030406181bd004a000c06c88d1075a22ac1d888a3082a22cc0ab8277116a077400f8011015622340da838303f607c40ff834105f6))) (q (q (ReplayFast.packedGroup 6 0x9046fd91350c62178a165c3310032099c037865b0af64cbc562865f0e760104165433587220e5c1c58c0c8663006407882670cb615ec2ce861b0846006407882670cb615ec10f431b851e0a342b593b885bf1d5c38a42db99fe0a7c69d429d88223a1a13fc4111f31006613f8019274909fe00c85d5043310e40bfc1ed04310066038806f003205fc13f829d04ba196c7e6925d27c215ec15182970cb60b2e66b821f058703a40758d8328924b7c2bb9176854f087c32d42a385463e5214ec17f04fe196c07480eb00e201bc00c800304da085467e810b054e1b748bb829c854f458c10a8cfd0cb61444339410b82160b0a151c41b1f2109fe0bf80e901d601c403780190006175c2ea826904c209fc32a865305460f0c36e8e770272156c30d85ef066a4a6c27e84df06190a8e13f86530caa05fc1308fcd24ba17542eb80e901d601c400c800305460a5c94d93590792075415384f708da186a14bccff052e33a2151cf951a463e441519167057f103c7c942a385a2360a13fc2611f9a05fc00c8637210d05fe0bf83590032049c13e827f02fe09b411485ff053b512429e427f84c23f34165417f803209f40bf826904ba09fa13ed25f04fa0a8c14e8efe84ff3f342bd81270bfe512410fccd719c105fe1588019024e000c0bf87350e7e17c4288909d0baa1504a1881cf8cfe0c320bfc0191af2049c001817f01963f34116881719c251248e881cf06fa0b6c2a3417f8032049c037821f02fe09ec00c82b1024e000c2eb90c104fe10ea153c60f27761b3c27e427f9b06512423c85f30d9d087e00c8d79024e01bc2fa91e105be05fe136857b0635059e96285008273183c308856f0a35049e4448f0d1d060a9c7cd4019824e0afc8b18019027207ec0208167241210e49c3865b0482167417b93a70af6087c66b85730c9a1cdc0494167824e10fc09cc019024e0afc8b1813904e609bc91a93870cb615ec10a8cfd0482335c9574139827219540938019270e10e491a85d70482059c30d85f30bde05fc6fd4167999a04e600c81390baa049c15f9195087248d40b3875f0eae176c0f2821882cf4e1c91a84390482465485784951bf504e600c9387246a09ac10a8cfd273a17542eb8127057e458c120823d02721954329833321862e6c6fd4139803209ac2ea82bf22c608f49c385d7138e1d0c31686928033049c15f806f003234dc28881670af60c9c28f4019857e049c00c813906ba01c40939209057e006409c865b0a224a6c0d087110bb504e607480eb00e201bc5cf880304da085467e85110cb6458c90481d502721d5c66b823d066214d209cc21519fa144432d91630cbe04e436e833104fd006609380710bae17541b686550ca64a6c0d08711076a482428f9173003211021b6c127253606840fad179043504f63ab81f4824f03c41b68071024e07ec2ce8d3705d61d74682929b27e2197c04985f90c2604f427e457b8eae0bb432f4127824e1d749f885698442197a29ed3bf265d140667f9261193904e610a8cfd047a2b549e8412786da0afc8b18269027209ec28081270877341406386e503ef089c229843b1d11049e13488030baa4e1415886530caa175c6c1944927de11e457085f303ca07dc093854086db03c415f883d1a6e196a15fc2bf06da2ef492e436d81e20afc1b6825d1f9a15a21b6c0f1177a01bc32c82bf23c20db413683a70af50db62fa836d0a7a4b140ff93850c6a19ce11e8ad927a118d619d86350e6e1d0c84e4659857e17d432980f104c229d49a68d04857f2ef415f464da17a09ca31fd1351bf5148e0758522857f18dc68281ed138e074415f46379a12271a31ac47d067518562ca861a824f049c90245fb80ce2912251d4310945049e2eb85d50e7a049c27283b28bb7176c1d943df96c60f7a15ac595253a177c15a861a8af31d4435f452381d2040c2a343498296048213fc38104fd0a2615e826a803319549388d8522e6175c144929b076a0f2427b80188513195493891730bae175421c9235051229d4135925d05c60d2429144e587821d2486b84e48693049c1a4444189de0e9c3a0852305aa1102144c6550bae1754144851f0af20d22144c4ef21821b3c358823d0512458a2f1cd37087248d49c3824100824e0c0f29135011202ca21fc0411a6e10e49c3929b034210fa2a6c7570a9a1d222edc2e3070115ee66b86730b3a1d0427781668aef029c33986ba8ad3483c0638d048acf029c35d453d8bfa14f20b3c2eb070205ac0b3867c8ab7022c05945358786072c0e893850dba497429a4463802a118a2a6c6f308161aa42d5453fa5d6430c5cd453d86e20a3a29ac3810765074e0e481d301d9148e28f8cd709de0e0228fc3b31afa200a288c7350a21146e23e87488477015c11d451780ce290a0dac3d303691436319942089df17c4272c6d70a81136e90286ad0a81128e33c84e4881b0f14379840c893f1b549cd449d8082433224ac6f3081111f635786ab0a8111c62fd874888db15cc359446b8ac63432234c4cf099a40f2231c01d028911063a4838123fa1aca21fc0b303da022a21cc1c903a603d2213cb3107163022211c5f3289110560368a1e87f7332409243f58eb21c5a16bcd4304ae08449758b9b277e017c86186b10d0618d404482d70cf90fce30d86cd0a810f6e3ae8658879317bc37f861a81df) (ReplayFast.packedGroup 6 0x39da032c019004a2a445ad80ff10062d440f080930b8201cc09a806507364bbc030886b10c20e0c3c487dd029a414c08a82c9061e0c2c34c90fb16aa03bc8dd8afe818b18443ab85ab0ade4812049c57b00e72ef403980ff1006006494d81ed0eba4f9404982b702ea4fd427e8537048603c41228aa7176a2e345d58bc1175e2c2c5d889ff077a0314315846f026e07643cd4245876e09140f0835317222efc5e58b1723522f42122c2d1076e2acc55a8aa115522ab45438aaf13fe18ac35086c5084a20a48c940f181e24d141a99228848703fc7c480ff00e6024c0f6875d27ca0adc0ba88030032090c914417587861d740f68e770d62430c27d817503fa16d48aa93610d02175c36a857f0e91090e00c875d27ca4d140f082d101e201cc2e08243090a2eea049c0ff100600642688f890eba4f9407f8803003248a400c875d27ca03c403981ed056e03fc40184d101261704161824500c90b0e2428b96856f44d48b391b2848b107420b8fe281e312145df4093a68a0adc7f384fb07e22aaa039c09300e603fc122827305ae03c2122c07303da1d74122856880e7196c04982c301e2335c03942c38cb6024c66b91a08127196c07f82c304da167407f8b9f0eba33bc04942c381fe200c012801916a22a445ad82d1003203fc401802516a20d4c0f08a791f120f447c687f90f0a0b0c19e8b4d026a10840a842c38266487c9c342b189b61d2207fc0ff0562097c12e93a4856303fc10cc1ed177a1d7428d91550b6a15a20d7d44927de46ac851917882ff0f0c3ab81390cb903fe0bf80ff035e09a42eb82ed0eae10e409e80f10c1e4a6c9dd8545079213f48b986ce835f442c1af8019004a24c494e83c305da1d5c09e909d08fa0ac207fc17f0b820d0407f835706b2009400c8b5d16b61d2c5488b51253607b4290851b16a60c845ab81430d6213ec19f8b55169e06bc431843c81ff3f340bf80ff0baa09a410c429797ae0e245d341b988762a9a0bfc57b03da05fc8d580f50cb6335c02c8d4282ff07b42bd817f06b206e2122c24527dd06e6030802500322d6c5ae874b1522196c3008a7906820d5c5a881e1253614841e887f90fee1e1442281510a0604cc19f8b4e82ff3f340dc80ff02fe091632d807100de512431891770cbe428c39d8cd7058506e69f7817f8442508207fc02500322d2c012801906be03fc885940d16a503fe00c802515222d3409a83bd16b60d7c3518733221647ec5a78b5d15fe1b1c3a581d902ae03fa085c311074e0b82012c10b05da08fc0858757004a0f0c32f865d213a142494e847d0dfe4a6a085c0250786042c317817f047e00941e1929b03da06e401c935906f106e611f927502162b14318862d265e194c21a86968217508411f929d0c2a271a012c1b9004a44140f583ad281a042c11bc0f5019218fa085c1b9004a1d7c88283ad281a0efc11f9275253a0ad421a821a804b06e411f8025048a00641af810b03da37dc7c4851b052d06e611f8025048a00641a1875f220a46340dc82f7075a08dc8fb8e7323b508de2dc823719ae10021a1c23f06be2ed42e88f8c856705042b34245847e07b400c8343078e0d7c5de875d0566146c1228f89052e08fc07890fb28250a5e8b385771f09091611f865b052e09122decf851f1215de2078f828a374fbc6c1851b23550d0e1a78343154514f658b839517ad14d61c38ab688772ad41c48aa487672c441ca8bcc866b04a4096802685a31d4c3a78bd6857f0afc5da834f15650afe1a88355154d0a9e67e85bc821747b4553401980320cd408582978b3a4e2a0b3cc0707162cba085c3350032042c0b38dc5038316cc6fd4167a74a042e19a81c10c221d5c00c810b02ce0a5c15386531b8a16c4158c3c925350a9e3ab82a38cbe087e318822082cf042c1588f9502ce3e4420d93e0838300640e0833519ae37120b3c2b11a463e447ca82bf066a0b440b341c1a74a042c0e0829702ce0cd401c8cd7043e4cbc02a82c28383042c15882a327c1042e0b380eb05620cd492e810b1f99059e0788335056209f40b38003003207041538757056210ec13e42a7866a0ac413e8167000600640e082b1220a35e413e8511066a006466b82a7289249d48969375076510ee19a801922b249d490741c18ca607047e6843a8a3f000c0d481ab00761ae228cc59b0d390da68918368887f10246a143b5a8621a72158c3b505624e921dac3b5056239ca1dac2b128410ece19a80190a32450c7e6920e85630cd415883b30336026c00c865501060ad21d9c3350caa00641d9843905690ece15892710032472a14cce851e1e0a647a542b1866a0ac432a801905690cd619a865a87030ecc16a838086f3448c8e54335803210fc87d83350a3e0de47fd841d0769147e19a8019087e43ec1bc83b5081e0a8428dc05523950cd600c929d087e2ef467642cb866a0b2c591838d1669140614f8e74892b01240238f3888db0f0c2a0847d23fa4e22220c5fd0e9110fe0788d37107a00645de843b81e24a7493a829086e70f0c0a183732185108e20f8e02876b3d347d4436d85424b1c7a684131f390cc62098dfc85970e141c98b2a84830214547401985964e1c91a84390662090400c836d0b3a0ed430d85f3289218fc9d243b586620064165857b05da17542f18dfa86db006419882cb270e48d432d85d50872)) (q (ReplayFast.packedGroup 6 0x10405945eda1fe1c842f64683a0ea3dbc8398fdf003e4022265c73d0e6a132a29ec53d07260e445a4467d8b961f82236c619262611b2339c44f1f5106ee0ef81ba8a03140475946719caa116c72846659c5638842268dbc8cb33d4478b464d8452492a1dac59b0769191e1f183e5202d06262738188849f3f0c789824f1f110a9e153823c8c7f1d64a004425858610921d9c591076501e61618078803f0a7c00f463b8e9e50b2311c359032d0cce10083328b8f125c37a42dd8032171a13bc2dd04ed188631086230f45053e1aa814e870b0e1459246398d7206a231bc17b1f2918d61148e7689df15b4355938887bb0f747ca437f89de0dfa317cb1d167a0d1c597447d88fa1a4a315c7510c8d0e1e5d48a2914b60e1c51a443d887a3f02309cfc70dde3f022b7c7590ade50020d8c269032d003e00781b08bff18ec27e45d1892212142498a6a8b731a8c09a8e7a8b5707dc22e85390db115e67da93a31c0915ce2e88e8481af035c97542d19ffe400c2098e1c81af458416840d3a742034c06b840685a30b449df8561257d04ae0c9812a89cb1be438193a889833b642608fa28563136c38482b0877b06341de42d1a2c24efc16892b70581117622e917b1f81117622e8e85089e3a2a0e6c1cd038e068a128cf131f8609446ff449b89361c72240c5cb0c9644942bc40d18902034436c419599520c4a0c6c195031a0752257c5b10dfd11b62b78716885b1f842b44415a4ee2e22205ca591dbd0ef6005944483770ef40dd40e1813e0382158c73d0e861d1415843b79c72416480f8419208508662f485e71eb905663c681d502b2034401341538eae054c32e41c19a4e34c420e8c8682db47fc2d54139827209c40b6813900320704898821902ea02842498dc0838305b400c80b12262221473b93fd09f905b6a0e81398c2605b42ea826b038217fc89885950ca61d7400c80011bf6102c1e18e77027212bc06a861b19de10b41db440b89a2294405084931d1507062ca86530eba006404d80b118e616e424e93fd233a478c0d0819d0ae60ddc27e84e5061e39dc20a416d8bfe184c89885950ca61d7431581c108d903560b6840b002a035436c847e8c574a7430980190b7302c48ce8614843308642dc461381fe00643098041015e023c10d461384d617fc3099131110a39dc27e461d97f60d146114331869a0d4c5f84329a58e0ca47cf83311f59184e9fe8019016203fa304c40f1ba10d4626f8350876f11fc1db80d508151776543834516110dd61ba85dc88e311c486e41cf839e09022e8ce91083e36da236c019000222142e890c908da17cc0fb45d1803200042fa85d1012117fe7c185ff1bed110696484411a1917fe20e8f888bef292452783531429110e8fe9431061d03c622185f708b603c2095c12b03161e3401344439fd63fc42218fee89cb006400084e50e7a499a2bec57d15be0e34566410b82160c522fbcfe908923f921a8d43106ed08661a8834f04310d4650c835114450906186930d06290216042824115be0e1c569438f96520e3a2f6c5cf17a5178e2f18f8a8bd745145ac45e38a7610ca2eec5fd0dbd176e0ce80b08baf4efc25745bb9ac61502257ce77080a12bc2dd833c8ba311f427245b9942629141a98a3e8b5747cc2a0457d87260e14569457b873e06b495e457782064d722acc6910ab21a2a2b4c1e11aa51516303864a8a0701a4511447b81964d32230c609209d0ede30e847a84ef0dec1be828704ed0e3e1db8c0b071e30ca22bc46108ae40f422c8eae87530ea45e38bad072a2c3a0bec17d1d5e05ec72c43b796522cca0bec17d02ee3b9a0e5c1cb076d065e03d85032396015400c85e1265d063e0cb818f03a914a61e1810f24a1109e59384272831142600c84db0c31100620085088997166c2f78ace897b3b4c25e8ed6886f11c421b43df9dd2132c1ef44718bee11c2259c50b0965146e65092df0c72446a237c46f0bfd112e7458fb708963f02200c5d1080230ba284c40116dd132e7748d4709964202283c72923b9140e03d927503ee03fc9f886e48773498c1dc44eb85aa501a26dc2ed0dfd11be9318104888f0154346443d9daa13347e3443b80aa4cba21cc66b0ce24bd221ac5950bba15aca0740c381862d142e88b02884b17ac16344018b9e172c5b843dfa086133481d43bf8ae628721dbc1c503450ece015866480f30d6403c40138586004a1cdc5290ded0de61a98506848b1d541224343891613aa19fc4cf1c310b5e358868285a30b0c2be4207819e081a051c75901450b0e3608000857f1844307801900021502153c215054d0ade00a9440848b173c9174243a6e617b20a9c00302a5089e26a92d283ef07dc1138fb7088e3a2a10cc35514c506be29e8bb482ff0ecc5d74175857e3c6a0a6c45b1f8104f61ef85de81ff03fc74991751d1503fe07f8fa108be3f1207fc45908a63ea2078c4451fd903be69d845f1939024e00185f880e701c42a3854b021a13e2032c0651b7e11146e3406588be111c72040258eba0a8a00cc0ff1006009400c8073012601942688f1b0baa0bb40bf88db12ca0d4c4a7406580e604f404980650baa01cc07f8653253607b49dd8711035e0adc27e8003018a356c693840f1aad0196012801900ca2d345ad80ff10062d443a98a9101261704039875723362d4c1908b570432) (ReplayFast.packedGroup 6 0x2f421a5c44b01420d2a2bac6530caa15540e3847f0e7a070c28e83830d3e07140eb924323c617542ca85c1003200041c0810305ba29442ba8adb146614ac540457594ba121422543818e7a33bc3a083810d65110ea18831304ca110a294c019000219542aa81c90ca61d242ca8528835706ac03045298baa0d2211dc1d1067608ea057c0b1007e14a40574569827e0cda294c19d011e0e82277c18b0326139401f924e837315f40dc44e58e7607242728555033a4f2a272c73b039213842aa41b58b3606d427244b78b2a491c2ec449b8196031a243d037208a131c775447d8b1e1a3a231c2d909dd112637682c4885b118c3e643ff8cce171206ac70b09be33bc98140d181aa034465143f3875a0d7a1a4c5f107e50936126834887f7165c2ec43f78bc22d8c09c420b8b2200ac126820a86732b5c19c43eb8076135a1e5d19d0c310ed61308196873b006451b40d79736430c06b436f8a1619aa197c59904ca457a190c26521f50b7e131819684bb09740cb42c784c608da14ac59709be0a541bb42c59b520d8c3e087f107390b0e21b801d15c50ace39b8648852b1c1437d94310b750a168ca82de84ef09941b7426980322d8c03d813884ab09b40cb41ff80060acc84741ef8e160ed20dac7570b2e1be43078653065e16ea046c59d0586456c02081ef036a29bc2fa808d0da60e9c0ff8483015d07fe115822d04ee15020f7c0410b3a07bc6ac8619003202ba0f7c63326f106d6020859d0f9231cc9d7849a82d306742bb406180c22a1a081c60f0c2211f2072c66901f60fea05fc13724b5018658b8061160e02fc5138151162a019c05e81df01ca2c4409b8c991616040c92d8787092646020a8c0bd0c4e171a05fc061160e03945888137017e006458a815115fe2c5c2e5875102d22c3464783f907d60d4c1a68b0b16121d849b54169a5e2122c411897482a32c5c00c8b150b9e039458880bf06aa1d4419083eb161a0fe4647406182d22c2c0308353162d01860728b1100c2289c09b925b0f02207c0699263162e4c6c586406182d22c2c0f080e51622006458a806115fe0d3c2b487f90f0a04dca0d406182d22c2c0f080e5162204dc05f8a750452085458485dd0d4e0b143f188250f1247640a88b0d00c246b20b4c0bf03de1d849458b15162e05a451380cb222e0b1c38e90e5042a06d41128b0882d34a2c58a8b1701ca2c443b68aff10ea0f3458440e5962e03940b480190926289a081c34110dd039608181ff144e019c0ef80f51616095458a928b160e02f407287730f0a0f2c584926f15fe01ec1ab83551c1d095651380670c82172c1e6862716122c1c43a8aff00f617841aa83571c2107fe00c8b150b96189c5838183161643cc0118fc283070d4c21641038206289c00c8b150c9e172c42587b910ca060c00c8b150ea2172c96c8b090ec24dac57f806b06aa07fc3b4410380ce077c07a8b0b02062c241e683cb162a1e1c9458775213e2c1a081c0f51616040c0ffc2151031040e07a8b0b00ce040c05e8b07251621d458a8aff0bda193c1aa87bb04a9040e07a8b0b03be019c2e380e5162a1dbc94590f5020503d60ef80670ea60d4c078d427230d02fe30f8b1701e203d458a80190c6218cc5138b0d160e02fc543806703be43543b9876f0f0a208487a83cb2636221c5848b11042a39dc1a083ff10322c2a07aca8703fe289c0788b170c3e193c428877700ce077c2e390d5017a03d20ffcb170b9603c430f8a8703fe060e58581e106a6060a0ffc0f1162e187c327884b10ca172c3a88a8725b22c243dc873926d62bfc03583550ed2121c10a8819162103c60788b0d0c6205a62488b1481e3123424580f0821b02fc86a83f70edd040e4438b0681eb2c1c31e8b0c81e32c5400c8a26818f065c07a40b38bd20a12011c0231a0a031c9f891670206065c134913104c201bc13380710032149432b8027096e031c88e8019281e0a542de40238046023c00c8525281e086a011c1970032008c32b85468047065c133806f01e2008c03880b301d2026c0f68543033a13f4041857481e307fc0f6819704d209840748529004644c403780710032155439a873b021a14940b490dd003203c40d984910bf240c48108449205917e67e2845b100907fe00c8ddb0c31040e0f6819704d209840ff85eb0bf203a413380190bfe0f1453a8103021e4f9c18845ff8bf200642928cec8bf300642f086570bd6007429281ed221e0a422f5c0710bf2151c0468d048a2317fc03a436f84b6099c09c414589ea051210fd3a5043e43142d58618843f144453c875d043e1d22170c05524a505b6189836f05c205b48978cd681db470c07680cb1179118623085ea8193032439546afa49618f457a46ad9f56381420f8fd6884738747ff841f202906a62118fa8812707940d48129025a024a11bd3a5235a07b411b46a1811a48ca1bfd247252a0dfa29ec53d18660e5c599469d8ae23f6a0adc15b0e4e4d9a0a2c05d02890a8620c82a089e313c4a0a4375a3fa0dd43a4469397422eda0c6cdb914be3832049c19f01260632332c7390e7e1c52032c0650cc91a468b792388b17203486141fd83fa017c013437f80060dfa2c1c59d0c2d16062c585812086162482045818b02160c822468d88263bb22b8c5711c16106c7034571884210747ee4499a5be146c2b884988d17)))) (q (q (q (ReplayFast.packedGroup 6 0x179c9d987a30c8618842d38472815b0b7c17f86ad065e15e2018c03105ee0bfc16f842305fe0bdc01882df065e0b42018c2f7006202b422f8f90815b019416f80b505ee3ff40568e5280630bdc05a803105be394c17b80b500620c8475240ad88260cbc800403185ee0e3c0c68669057a0194018832f02e60d2c13285990b1200a407d81f906f22d8c2f085a1092a006402084a3015a01fc047821904ee1e7a1bcc38705790d2e74e84131d3d0af617b82df1bc100c601885e904ea0af417b8f90857b16240c68669071e01940fc80b505ee0b9417f83e3099e20bc3bd841f083a1e8c2d083870d0500c60c68669071e019401482f706820d2c2679157077600c415e434b871e0194014818d01f60d2c092877b01ee3bd41b082f71d3a11ac7ad434b871e0bdc17f82fd09761334263840b1a4e3a747ad8ff70702127425185630aca12ba15ec5890cd200a40fc83e3099e0cfc41791570dce1b8c3bd877d0efe107c30180f70abe216c77a86a5255a19b435f85a910c21f743f3881c80cb0f2417b806505be384c2288e1480cb0f241c7818d05be0bdc17f82fd00ca0af471684511c890af62c486ed057a133c19f801f005e05cc6da8041088a45dc6f642bd8dda19a407d8deb0696007c1b182bd099a37643d4844b1c42389c2858dbd02e610ca032c3c9071e063416f80b505ee0bfc17e806506f21bb41db833f08850ede0b984a315b90de63388e2c80cb0f2416f82ff00ca38b41bc845f1b910de616f82ff19220e0424e84a3064215842b1847b075e3bdc1db40658792063416f80b5071e0bdc17f82fd0cd2162437684ab10aa1a3c25d84cf1bb2349c1b7806506f211ac1c0849d1eb2158c257c47b033112ae1e4818d05be02d41c780f7102a3bd41b0846b095e36f414184ab1c4912be22f84451b7e19ac1b784ff0856370a1e4c18d05be02d41c782f705fe395470d8e2b079237cc257833f105e1bbc3bd8e4f01ee205477a836108d60194335836f09fe10ac72443c985fe02d416f8e55071e38ac267818d0cd20bdc70d836307923bd46e387d901ee01043bf8855105e11f40b98397057a45dc72044af82e605dc2518dc689570dbc0324379894637ac1a582bd06f23882221c6ed0b12063416f838f1c4e133422144a3808249f2017c02f02ee0392235c46b0701063616f82e5095602d4251826521f60632255c2e509460cbc7bc84131ef5128e17282df09461a72219c0410866023c8d680ac894715c47ef841f0ae2382224fc4d309660074a25444b8fde3bd212bc25721351126273866f00210826267820888870cfc07280291bf1068e0f381a2885b40747af84491d4d0fd675581771fe90f2e0ee8ab882bf057c28a8a2d21150f260bb802f01f619a41b1886702490e9e00f82bd204d08262c780fb0cd2082205ac3a704c602d21d3d3a5065e37ea102d3a5040a37ea1c7c2df274a0bf40d8832f071e3b9477184171b9d0e3e19781b105fa0e3c20e868c871f18246e9438784ca489a002c7bd01ee19a40024381893a0b1c87c4379808245da1a5ce13053e37aa15fc6671c8508362c6881b102a1ebc42a82bf04190b768858460857f182c8dc412381f619a409142bd81f619a44074199833213c41d742b789ca148a151c4e5056d0a463ae90ae84ef0f9c323409580320252095c03f025507be0f2856683af000c31c40f38cbe021432e40958c3207b404a849b012a120c04a823700e2032c0f683cb057a29ec07940958c3247841d381d7012a478436983f4812b07bc2fa8291012a4c3c8f041ef8bea4b1414881ef03da10b20f7d2c50bea0a4426d84f703da1f320ebc59b0dd1072611f819683830d740cb417f804209c20b6c5b51b89057612c81968263165487485d9095e491a062c019010a031410f40d194aa33040278051075d031639d87470cbd025e3ab82a3010b021406280970032150c05840c5812e026c04282770032176c041917d0baa16543298655000207bc27e80c5079202c4639861b0d6206442fa816c812f021413b801901a2025c0e0874509c2353c01d800f026214440cf853b09b903460ae8097810a17542ca86530caa006400081f70be634442a0809701a214dc27e4097a3fa50c433c86a9240a127c918850f012e003400e8ef70aa605620aec2771a4e020c081c4531a6102162ea85950ca6195400c80010aaa072404284fd018a05748f180190162303a042c6550aaa07240e1924323c61754329801909f60214081834b05ba303a081c5d50b2a195400c80010a820afc1c085ee810b19542aa81c90baa1654329801900020214a18856f19dd021608184fb0caa15540e485d50b2a00640008541057e17bc0428f968207006400086550aaa0724294873d0206112c67780190002478c2ea859502fd021632a85550392070c0eb924323c617542ca865300320004042817f8a8202c42f98c0e810b17048fe86ab23fe110c165838f070e021408a817f09a2019c1bc90b70e962eda225c1b50c7d040e2ea8103069713ec32a8555038616543298019000217cc2a084ab01a1040e29484fb0caa15540e1924323c617542ca810307010b7667584a2820713ec29485750ca619542aa81c708fe1cf40e1851d07061a7c0e281d72486478c2e080190002040c16e844b069613445da8baf154e4cfc5d5444b869601842688adb0a56) (ReplayFast.packedGroup 6 0xb0404a8813225a1a5a0c6c38301960064114822b050607941448295001a007414580a702c2075c770825d04b2063412081cf0aca0a7c0ea84d8853f0e0c1df812717460e245e34295815218a411b4289850608ac1c180cb040e058c054c1e5066a02a402d810f004d0a0e1c183c7075209e436987c9012a136213cc3c7282e0e441c24265819629d416080950cc9095e5f2801917c6172c55d8041030600642488be2823b008c11b404184ae047402081ad24f62d7c1aa801917c617343a8819722162f9c8989117235a0d5c1cf8be117b22f6c2a7862522d9010608e801917ba30843a885cb04ca09dc5f892d9044a21a410a884d249629d42418c190c3e122c020862a84ef032c114909106b201e453a82c1084a008c2cc828884cb04745b6806b003217840cb8e0084af308c0d68be4803f1c34001801e836b06d4229845f1e8106d673684511cd5007e00f81b481a3007c0684131803e04c20b4c01f02d1092e00f87cc8493007c14a41ff803e07fa049c01f0125091e00f8576843f007c10f4219803e1aba076c01f01d907e600f83748257007c09541ef803e0ef20eac01f0561074e00f84708397007c1a841bf803e0eba0acc01f02b106ae00f8436821f007c08741a3803e07ba0ccc01f0995063e00f818e8323007c2844073803e01ca0c6c01f06d105e600f855a82db007c15a415f803e15320a3c01f0f1904f600f85ee8117007c0454123803e50c2081c01f1a9103be00f8d6281cb007c89140b5803e4302059c01f0e9102b600f81d481372d5c5ac8b5306862d6a048c1df239d023e16580610a6a1a4a043c1d925cd020e12f816c80ff077c0df406d824e05e40d54065803e13b41f04063847e065c8fb806500c6094c1238f3280cb47dc6f28e010492018e0028f0080b70c4c002830e809301ec9d2404783be45ac92d4041984a1814610403180620cc45618347023900c630e8aec805f1c2c98a401f9a4e007c20d8d30803f007c6918cfd042a0f043a38031012234e4017806d19fa0f041e18cff193a347c27283630106331c0028d371a42321c18c814b157900c61e083c50082026c27292bd00da020c16d8cfd07820f0c0028cff0062347a020c0ef1a4d00c61b18d2106322e4a00fc01f1a72349c6638035005e327403680832592347c182800519fe34fc69b8d210b1e133c96192d5190d00be0818d26803f139469c801f1a4e34c420e840f190e0b84695401f8046074a003c4cf023d00160038005016a3ea2003c0b5000e09942cc800500ca104c2ef85b31f6500160038265000a19042f04009877644f2002c0ad00620634004829f0bd200140a34009871e063403280ad00621bb400382650cd20024267847d067e215407b8ef507160e742f040098012001c19080b505ee0b941978697077210e2004cd27071e06340328029006202b402086ed0b1202d417b82ff1ece002473a8283089a00bc7b28f610976142c00f85490aa2199415982c2803f001c2cc826505ee0b9417e81cb02be068c09e835e80130c84003c18d015a00c41c780650052048c00485890dda007c20f8007008e03940b984a31e95001e37685890cd20a7c1b185e91dea00143ea884110aa1efc30686890166170c0038532808f011c032801f083e3d2a023c38f015a131c25d80650012007c20f8d2702460bdc17282fd09461274235838100320b1c0f2816326be3d641f6856108c210a4065824b075e066402d8f3c803f007c7d340418dda1624266817b01c9007e01880ad00121bb4091818d05be0e3c267833f003e05cc2518dee8013048c02080ad031a0e3c004804700fe012477a87d90efe09e44174049824606340188065016a0d841b1846b083e3dd2023c0ad071e00c40328029031a03ec05a84130092011c03180f719ee3bd418b8363010e0d8423540879eda095c7944063899e00a43bd806280930f8c07d81f90ec61d9c3bd88550fae0822004c0b505fe1604091818d015a19a40fc838f05fa41041548ef50fb21f5c10c8469090e021c004808f02fa35bc80e85e50b4a0f942af4009871e0194014818d01f607e405a902707ce002402380491e7e0fbc80e408785fa0bfc05a8487015a0e3c23484bb00ca01fc3458191010e106480e4087816a0bdc172817d09da409c258808706fa09da10cc38f015a063409182a91dea03dc05a82ff0b0200c410c8064855300c40c680b506c20d8c13bc46b1ed508660208669005203ec3bd8855024a1a3c0b9839709463dac8bb83a6824702d409180650432410421090308433107c3874123806202b437680b505fe1604032818d05be0e3c17e8123043205dc154802f058a113419f8dcd07be3da41b7902484333ac420e8dc0824700c405686ed016a0bfc2c0818d00ca0e3c17b81230432107c73a850106c617a4002844b10824ecc32283f484331bb40bb82a9050600bc162833f099a3d947b38219089a3d8210cc17d083210b20bec4ed093d048e01880ad0dda06341c7812302ee0aa42258361225a02d434b414790824eca091c031015a02d417f8581031a0e3c03282fd0682048c2678e8482471bb4334802901f607e407281230d1e107c0be814710aa215c6558ca701ee210c67b8ef506ca0e2c10c8ead06de3aa41f385e727661e8c32186210b46169c1cc4219902a19a40fc83e908064ad427f866b1d52)) (q (ReplayFast.packedGroup 6 0xcdc0ac8afb011d02367c4808d18062c841778acb06a60ec2046c3051f2a167c7e08f890de23f140b1808d00c20e4c1c68b1b16320f5c19281c306fd02367e083051f2a1bc47e28a5700160bbc046925d033213441bd83dd07262fb20b1cb1d00164c5208fc1151f8e10f408f415986b60f641eb8737038a4fb20a3c2f90005027e04f80a100c104fe21d8074827b165402b412d83ea03fa087c54701d2043a094c56b0ac6015a077c0ef00ad04063a9874f18d1033e24984911505032e7df8fc71e26083476a40a38eba437a03ec27902cd01e629e81ae80af177c07985d8809b2b9c60e8c4f19323112022c36b147900562d9801387f603cc8bf400d834a1412005c34108ce003400c85f70016078c0ef8aa68017002c00980190682119c00685f7002a29e43ae94231b2204f45d58bc1086212247db4015a33a0d04233804500260134300800d06a62a9455a81b900290136009860100320d04233800d0bee46740228ab317ae2ed45d3829703be005636391dd0a42478a009c00b0cb50036006800b002a0d0402280790032004c1368273045e2954862828d0532196420d827a8027003400a834100ae004c17590c304520064000800d0016083c35c81e9284601d40268d428027002c1a08013001a084400a801900020c3c16c857f2841015e1a08015025e0bc43974045802a002c02291bf26ed01160b18015002600341a083a526ee1dc459b85f10462040200ac0150682119c268801914a2002c8ce942319ae02840228e910ae63a1480d829c808b030452a843e802b0d0423384d100322944006800b252646fc3ae83db2846144c05080cb0309004e005801307b6467467793fd0a31004e318800d001600641a0801509fa004c2eb8a6700fa162c0c6830680270054319873f0e7200340058341037e0c2400940158032000434a869b0afd004e0098633001a1cfc39c834108ce002c8ce81bf0062167c9698146802718b400583670cb500360cb83410272002c00681971e3e350a006c50d001703cc1a084670456065c09c85b5003200040ba800b0e7e18cc31686531c964ddc2318541051e04fc02b85990089002e079834108ce05d41158197027216d400682390016005409f805721fa004c16a828d008a165432a8332808b20f40c79086802703cc0cb8341027216d40068239001643f402b822b027e04a48ce833b06220c2c39b81cb031e1172006c0f3032e0d0411581390b6a003439b86ab213a197400980f3032e08ac00687370e7a1ac42068dfa801b03cc1158197068204e4119846702ea04a42da800d0e3a4584067823b226a090c02290fb0eba0db42da8595066501765758a9f06a62dca022c04503990036079822b001a02d49bb912d043500360798197068208ac09481390b6a0064000919d0e6a17f402e871b08820a4c00690fd0622028c0fc404585d60112094c0f3032e0d0409c8b630b324a742da8dc5045647ec0978129025a16b40ba84fd032207a40a1837302b108ae1a08a7f110908a61178568821b04dc0ef806702190886079865a821b123408641ef875a1f4a028cfc304a637fa027c04f00a207ba0a0c0f304dd048e7c48dff1daa3e841268fbe80b3102402c8141024502162778cc0802f02142ea8019002e0a4489a420d80660a6c3d6877f0f4a2054256842b0a5a42fa072c20d2569009e0008039218a49a441980e50556009a0ebc1b10b2e09a4079c75d03ae03ca103c2d709f9075e318808504364f3407f41d5a7ce14945308248839f124c048880708c906fe136827300a60a9a03fc4a700fd002625380088377129c0dd41a5894e1daa0c9c7070dfa02ca0c8c83d0336421a0a6c14d1f8a19cc7e8414d829a3e8422a8fa4829b11440a6418d84da4be41394183810a0b320acc24b0525051e26084bd1db104ce12c8f12824706fc93940cb81820a9c0bf405d8b2e048c2a04017802a00048db805d002e00fc0c5819302b102a600f84b6814714ec0b281e9034901ce1a08a7e809b051c2034041808201340548a9703c200645be807301961fec42680a3170212443488544814700645be8755233a2c0414080a316f5032e31d8d931702467458040a98032010402680a915762f8c0f0834f032e354c8d687fb17c2213412240a983da126a039c019008201345e18b551556173c5e28491030501360208257009a02a40398019019604cc11683fb283904ce00c8a7527ce09c2065c019019629d49f3800504dd032e116822b04be46b421f40a98152097453a924b00460882054c073004635ca039c3c704ee00c2026c2570082013405480cb1a0a1f44011813300e6097412c818d10f60e8c75e418d83da091c0c6854680e71f4403780cb1a0a07b453a8ae923ce1d0c03984fc826702a41e383410fa2032c6828d850bd648dc01840a98152079406581331026443a099c13303ca032c114822b21e2443c12e8259031e066c0d182a5062106360878310826702a40f2818d0196006413b81cf042a08ac14a80a702c23b8428f80ad04ba0964099830d04820b2433d8191024e2f0c5cc8aab0eaa0d149018322839f032c40993b115d23e4c770802304fe3e42054c0cb02c6073c11583a5040e02a20e7c3a501960b041438a750e7e058c0f2837d021e151c11b418d81960f1c1c1818d04ca0ea40e78207052a01bc11b41cf8196) (ReplayFast.packedGroup 6 0x13149908fbe800f3e240188ed51f42003c0088fc3006e3df401a8fc7000e0574798403580623b5401b800f00223f0c0cb8fa1006a08fc046800c806f00c476a800f002200dc1798fc6806f3e840188ed5001e3f0c01a84cf03920032018c03b032e00c401180411f8e01bc02881471f42014c35c803709923f0417c819d270a024a01bc04f1e2600c40cb80231f4200dc7e1823f0019014e0278f130062065c01180411f8e3e8401b8fc3047e0fac7df84c300190146027803100460042027c1970062008c0208fc71f8605741318f311f123e8499786b705e23df418c882d096a3efa020c30106120042018c03b00ea00c4042845c80631384027401180224e940cb8255173e014c99792530b7e4efc77b80cd1a0a0a8c15b4011849e004476a402d843605f40a640219f42009c2ca8fc51bfe16cc0098fc71e263b449df83ef1f123efc09184c301c6116c37086ed1f82086c07f8f9509c2067c2a4842f08ed00767d08dff0b8200b40028f8900a200367d085c1003a3b549d2841f265e01047e3800d1f12004435b81fb040600f40cb81331e62039403e80cb1f2a01540cb8021097e0194018807900aa05c401040658d72079485c80a7021d01062e08fa1003a3b549d2932f00aa1614020800505d20bec7898f7d1f2a161c07d87a519ea20540bd80a91f82295426f80eb01d213f403284e7256a3efa020cf890022080c1798197026601f4798401d8b824e9499782e10b8200747e3830109c60bd4184804104aa0ab429f932e803b065c0378019007617047d0801d1f122e7c35b932f01023c4c099830305e23cc47be8339063220b47df810901ce135c0a282a302c2024a040cf890b82080c2c382550f560fbc42c82bf1f7d007600282f905ce3c4c7ca8f7d0b0e19a43d5885901b236ec370801c801b37fc12e8fa1099e00d42e08dff0b1e3cc403185a7001a020402584471e25012e2c387ab10b24ab402540819f42133c01a858f1f2a111c78985870f561e9c42c87650ab2174c37086ed0c82007630c8fc4801b03942e080631e623e8426780351bfe01542c78685088e3c4c0cb8587001a1e943d687ab00063e542e580f70efe21641048f7d010205dc7458a5501d6043c00e8145011502067ca8115268633d47df80f925c21a0427692cf2272328425c84d3284602ac1838613168d00367d080370b0e1eb43bf800d105e012e1718f7c801b37fc0b9800d08ba45e41d0400d9f42133c35a80370b0e1eac42c87a501ee155c1a081f30b1e0f8c697852105c63df407d866901b233dc1698e370f460c7c0ab81d90c0600348d78ae500960202072c5c100c637fc0728623002103967d084111f5e111c02a85c11cee065c570817f027612649c240cb9f42001c1758f7c81533a2c0bb82fb1f29028e0078dfa80af3efc0078057014616547e28dfb1f8e00141a08fa1001e17041fc80cb047e02a2065cfc71e26199c7d084c5006a07c4256860b256502a678984c5006a084c1958b9b1efa139c07240a3801e023e0138dfa80af04540918f13005f37ec2cc80278b66015a007c00f004e065c7d08fc70b1e3efc2628023022a08fc079826701963c4c7e09343026205cc66080fe804f008c00081d703aa02a40a6400f83623e240118001022a003c2cb801303ae13542b585af0b62089c0ea85e1233a424c0c98fc125fe081c31b862e801f34dc0e48f131f4206c47c488771f5e045410e800f0f4a15842b5856d0b6a1ec4798808f0ca23df418b8113259e042c18a83a50c3604b2007cfa11e263e240098fc7043a1e9440a802f1f5e028c7df87b1004604541da8197001e3cc40a580f30ca21a0418b810b062a186401380fe8147087426787ab10b21e943d880230b264d0c1ff812102e60d34660813d076a19440da402f88f221dc27381db1f7d00469d281591e263e8410e87ab10b2058c7e3802f002213147df92e1265d00467c48fa11f8608743d288150b26172c997901b25c24b7c7df84e701fa04849a184a100220d4c29586631f82137c981913101463082017cf131f4208743d588591f86058c7e387a70eca1e9440a859325c64b8477b92df1f7e139c27980fd098a12840088cf509fe15740b9852b0ba63f0432084df005e152407f821b0aa61d6404581aa82c73f0c7c48fa11e26164c35b83ff25c63efc97093d882b34b8c2df825482973df411f807d1e6209840a585bf25c5052e7898fa1043a1e9440a92e325c22e6c2248fbe823f01f47988f7d068203ec11f8dff0296047c1398f1301e616d47d085932576133c1fd8fc6823f01f4798825b274901f61a0821500fa09c46af80f325f501f67be8215068208fc03e826d1e26023e18c8fa1043a1e943d880f70ca21c947d788771f7d01f67be82671f8601f404783051f8d01f67be807d1f8e023e0038fa080fb17041a0821504e209b40468f9500fa169c7be831901f608fc26f8fa1006a10447d783391732023c11182ad023e1f64167836107ba28bc18d411f806a1dfc0928391222e2fc2047c0fb0f6e1ed43bf87d7024a0e2c167408d80fa099c01e84bb1f4213147df8675265e015497084ed00ea16dc97e911b194101f608a92ff04c63e241338fc304b23cc47be811f1f820c6408a83051f2a05ec046919d0d322c7c0308b1d0ee201f2046c3051f2a096479882631f123df418c808d0ee2))) (q (q (ReplayFast.packedGroup 6 0x18401d8bb3271e00da01dd131001e2f540308357173a2f4c9e18036801f00dc5e980610236003c5ce834d007e1e143fc83cb276e2eca007c75917a600ec03081d9008607bc5d9800f084e01141e785270ff22f3c3c28040808b2c9c0db40438da64c3c98284a9016605ac9b8404182862f4c030811b0eb200ec36884eb01662e9430f82ed149a053c5ac83590c6a0cf45c78215110e1f3c3cb853100c2055c04f8180807f0d34043403b80c21ac45ce8bd3026a0d349db8bb307961fe43c293ab006f13ec5e14035892603d2006c3ab03ce059424781a7025e13f40cd8003033a062c057800d014e040c19a403382521852018c599000a0fda006c1c5001900be3aa8100805b000c23640298b5603fa00ec18302d900360e881fe801300245ad800d160a0064014400d96b600348ce8a9d1716182c00e8b8700324a2c5228b61014202f40e793fd16fd00763208009801200365b8802d170e1d54006919d160a077400e83cf0ffa1e5c019802f16fe148429c8b85116e046c54e402f803a00348ce8b05006200cc5bf853107e23fe200ec00d233a2c145b8839116b500365b88b8b001a0e4c5ad400d96e200b454e81e1171600bc5c3800d0c0a00da006cb71005a007454e81e1170e1d541e787fb109a1fdc4228b8b006200bc4a186050a5e0e6c5dc864b16fe2e1430f8625001a36341838b79148a029c0958c8e806300b40178b71170e0e0c0188b7f006a2e2c54e81e10c0a14bc01bc507177100d61c18b71005a2e1c8ce8b0523161ff43cb8531153a061c0528b5a80630e0c018803396e200b45c3919d160a462c3fe8777153a00bc0b88a450bf60382018c383005a00742a181e91716155427d873517062a7409b8b71005a2e1c3aa81e1079e1fdc42287f9104200bc302839b17722e1439684e9214100be0168491170d00b60168b05233a2e2c5b88019148a078c5ad860b072649b46ae8b84805b2d6c00c8173005302c4522809d153a01ec2fd8db6803b2c145b88b8b003a29145c3839503da12443028e2909362d8200ecc9f170d00362e58009080200bc8ce841501b601ec033800d16b6181c0148e02801b125c0338995037a011a004d117226200245c3801d075600b2004c009005e003403d83ab005a0be46e585cb0bf500b6004802f001a01ec0618357000a0bec1cf8119022e046c01685fb148a2e1c7028ddd092e1724025402d801a01ec2e5893f1282290c0168b6716d632146ee81570b0e01fc3d280bb01721d8a017ca9b0b962a7200ec00d0012172c016800d00f60be46e54009832e178470083ad0bc20024031800d068228dc1ab909b1f6201ac281801d00d2288200ec069144a285c20b801c801300341a0802d0012284c54e849706ae0eb45498a9f146e007635186070901002600685fb00ce0074006802d0ea20d041ab83f314760e7c52380090d8e28f200ec00d005a1d441e983d506820e0c39687290c4a189c35f88610fce019c51c8a4122c2492c13a8215044a28ec10c801d06e20554022402d8a2e2a6a015c00d231900a68ce800b0c31009e01c91771982009c011932e804f03ac28d803909ea05e200ec32d057602b200bc00d2261005633b854b0159003e3a987511765003600281eb0ec20704007800d047e47dc1ab92c1035a032411a400f803247d2006c00f001a00641ae85ed1f4e4ca404d400f83d603348d693f110f6031c0389280801b445c006857b06ba065c006809503d6049c1cf80ec801b0d740e0800d0032178400782dd03523f52007c00d003217847ea81c11ff644fc0d68f1f0541003600c932c800f0054007800d000e00cc0798dfb026200b200ac00727b200840a640118b2a009a007c00d0066003c2d984ed080a178409e8290801f001c6fd400d800e003c25d80111f8e00342cf801d1f8600541fb8007001e00447e384e31daa00547c4800d05e6047a00ac005001b001c6ff800f00223f1c2718ed5005212ec00a8fc304a2003200ac00f00223f1c2718ed5002a028a008c011002e1a14007800700563b5402b93d88057001c9ec84e11f82001c6ff8f1304163e247d0821d08b6084c0418fc4802f005c3d280f70d0a003c25d8fbf000e00747e1805700623b5200bc7ab10b21a140078fbf1e2600cc02b8ed509c23f0422e83a1185250ec7ca400f9f7e001c6ff800f1f8e199c0178f130056164400b8ed501fa131c01a87a50f5a1eac40a877f10b2129409291b909fe05cc29686e10a923f0201ac0171daa00bc789800f1f8e001c14d805704a1005e00b80339f86001c9ea8dfe802f001c6ff802f1e26003c7e38fbf1f42130c00b8f7d00663cc41d987a5102a4c1c95a4033800e3efc0078fc7005e005c7be8035006619842da8ed1023a04f427e814d055e0a4402c84f8806b3e842618f131bfe3e241058dfb0f4a06245cd4033800e03fc010c595011d005e7df800f005e00cc2da8017040203fc0fb85950be6150433d867f016a436200bc107000e00fc6fd802100be4efc0fe8017233e18f404440339f8e3e842618f13000e37fc10982e71f1204e413580e316fa18141028fc480630bf47c4804321fa0bc412d8f7d01ba3cc2017c00f1f8e00460038fbf1f42130c00e802f1f85003e00393d9002a37ea003c0311daa001c0e481b1032e3f0c1318f130066003425d84fd000e00c476a81b11f42) (ReplayFast.packedGroup 5 0x1bc05382fb0006151c0d1814915dd006600a8005003a007c17c801301d603a427081688027001c0098018803f00540098005032e001c0378071003e000c02d8065004e00660938018803f0054009801d01fe0684013401d802a004c0a64019803212440064015800e0054011932f25ca406c650805503da006498984f501fe03a40d1803902f1005606681ed00464cbc9f88197007221ec5cf810f002a1a8406b83390039005606691d1002a034a00ec01d2262006424881b2803b008ca04401780021862008c2210003006400080130eba00442ca80f301de065c00b834880234cbc0098011277e04e4008801d063900460089422803b006400080130c22007c318801d0272017c478815e803f004c9df8139003b025c0cb40178b6a04e2009c005003e467466b8021002e0064009801d06b2031452a823d0281007600b801901820072010c013002e03cc286401f802e0064058801d802e03140094017802e18648ce801d0162165410f401d8c3208dc176801d233a446c8bc93f0802f4db430b85f3002e446c00ed313046e0b3467040178c32467405886170be6005c3858c0e802f18648ce80b1002e1d640168131043d005e30c861726da1d6438885f3016e15540e3847f0ba2001a009c017002610d40244013804a1d740094017832e00641024013803a003e002800f002603cc00381b1002e006451b8e03016211646db400f806606c401085c1001e0a1200bc129233a478c3ae853b0c2a42bc218821a8027421c0938129232a33b41578512801f005c079800f0eae007c38c920d00261b442d981d3032e0ca200fc7570b2e1bec0774017801e005c0a987570b2e1bf40774017801e03cc5158301000a0bec03684df06ed003e00780d51f9e3e9c2278006801f166c094801f0c3500360068173001e2f2455881370056005c526809f17a60d4c1a6835517662e745ac807710ea2e945c78157092606ea015c00d1562003c5e48017149a019c05f84930f0e1dd4070401797a62ac40078bc91932005c5d9400d97a6003c5e48ab1001a32645d9400d80c201cc030802b0a760032015c0610ec246745ea800f179e0eac894800500561a143438bc30a8604bc0ca402b80c21d841fe8b9d233a2f543a5800f17920444435882501be2f0c2a19242801f2ac400780370ec213ec8ce803b0056293201dcbc317aa2f4c343874b03be019c01d83fd173900ee1a685b8806f13ec5d981e1001e46745ea8bc3006e0e245d28bd306a61a1c35e8c830d462e7499b83590bd900de01b800f233a2f543a781e1079e1fdc42287f910ca2f4c1a9815a806f003c8ce852f17a9003e5e9800f17aa)) (q (ReplayFast.packedGroup 4 0x264019827c8007467493f800d0006007c0058c330eaa019c24b80130016007c24b806706820d3c1a280091806003c627864d17d6189c883801b0b820854015400f8016007c24b806703be043486a8c630ede18d473b90f505722faa001c00d24fe4674001800f003205441e6849717be2fe4018834100ba18d4326804d021a30aa001c003233a00341a9801d03c20f4433e8010802707840784003a33a000a008d19d001a00d4009400da33a00440108497000d0006000800c803b000401740038002000a009c001003900460008afc801f0004618400b800231a2002c00b1c0600147d4400b81fe004c0a64005883a001a000c001000a002c34b4005805a00140118006800b004400780050049003e012800b000220f4082846f225a19ac23a816f000e002c0008217015a154c22b400b804e002c007802480170054000800b1f1e3e0c01689a908b6178a011c493090a008a018c5cb0ea200c4429886d285100c63bc878b012206f492d4005800a00c2019c0010b0500b60008290805709b40028270804f0c9c00a40038006033a011c003149500860018a24803f000c542401d80062a0a00cc00314c900560588003800608da009c00301a10016001807b04ce00f409f400380320054002800305f6004a001c02701d207b400c8015032e) (ReplayFast.packedGroup 1 0x6001c24880008007002400b80ff000a00543058002801300248ce801501fd00268ce801503ee117401485f30e22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26997 : (runProg 6 (evenMask 217) (s26997,get4 s26997 0) p26997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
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
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h76 h86 h88 h90 h98 h100 h102 h104 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s26997 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3620,Z7703,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4703 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1808,(R Z5650 u124 124),Z1808,Z1808⟩,⟨Z2753,(R (R Z6803 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z200 1),Z3880,Z7850,(R u1 Z200 1)⟩,⟨Z1037,(R Z4896 u124 124),Z1037,Z1037⟩,⟨(R (R Z2028 u104 104) u111 111),Z5954,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u113 Z2958 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4124,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1330 90),Z5066,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2300,Z6298,Z2300,Z2300⟩,⟨Z3212,Z7190,Z3212,Z3212⟩⟩,⟨⟨Z693,Z4350,Z693,Z693⟩,⟨Z1499,Z5297,Z1499,Z1499⟩,⟨(R u49 Z2542 49),Z6595,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3432,(R (R Z7501 u24 24) u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,(R (R Z7741 u98 98) u104 104),(R u65 Z30 65)⟩,⟨Z935,(R Z4748 u76 76),Z935,Z935⟩,⟨(R u36 Z1837 36),Z5735,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u63 Z2808 63),(R Z6840 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3976 u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1086,(R (R Z4937 u76 76) u86 86),Z1086,Z1086⟩,⟨Z2105,Z6054,Z2105,Z2105⟩,⟨(R u63 Z3024 63),Z6986,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4170,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1356,Z5126,Z1356,Z1356⟩,⟨Z2348,(R (R Z6354 u24 24) u88 88),Z2348,Z2348⟩,⟨(R u63 Z3233 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z717,(R Z4464 u124 124),Z717,Z717⟩,⟨Z1529,(R Z5352 u86 86),Z1529,Z1529⟩,⟨Z2594,Z6690,Z2594,Z2594⟩,⟨Z3465,(R (R (R (R Z7524 u24 24) u88 88) u98 98) u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R Z7766 u98 98),(R u65 Z67 65)⟩,⟨Z972,Z4776,Z972,Z972⟩,⟨(R u38 Z1928 38),Z5825,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2859,Z6861,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z314 15),Z4026,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1176 u88 88),(R Z4983 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2143,Z6098,Z2143,Z2143⟩,⟨(R Z3097 u44 44),(R Z7016 u104 104),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4243,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨(R u112 Z2386 112),(R (R Z6399 u24 24) u88 88),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3256 127),(R Z7381 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4522,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5398 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2647,(R Z6724 u104 104),Z2647,Z2647⟩,⟨Z3522,(R (R (R Z7548 u24 24) u88 88) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3858,(R Z7802 u104 104),Z141⟩,⟨Z1006,Z4853,Z1006,Z1006⟩,⟨(R u38 Z1944 38),Z5861,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2911 u88 88) u104 104),Z6906,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4070 u76 76),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1287,(R Z5029 u76 76),Z1287,Z1287⟩,⟨(R u108 Z2175 108),Z6162,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3177,Z7127,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z646 79),(R Z4302 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R Z5220 u124 124),Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6486,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R Z7445 u98 98),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4640,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1659,Z5481,Z1659,Z1659⟩,⟨(R (R Z2698 u100 100) u124 124),Z6762,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3577,Z7629,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,(R Z7715 u104 104),(R u1 Z18 1)⟩,⟨(R Z885 u26 26),(R Z4724 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1814 u100 100),Z5660,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u38 Z2769 38),(R Z6811 u104 104),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1064,(R Z4909 u76 76),Z1064,Z1064⟩,⟨(R u38 Z2034 38),(R Z5991 u98 98),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R Z2987 u26 26),(R (R Z6951 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u65 Z441 65),Z4132,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u90 Z1334 90),(R Z5075 u86 86),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2319,Z6306,Z2319,Z2319⟩,⟨Z3217,(R (R Z7202 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z697,(R Z4362 u124 124),Z697,Z697⟩,⟨Z1504,Z5311,Z1504,Z1504⟩,⟨(R u49 Z2546 49),Z6615,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R Z7747 u98 98),(R u1 Z37 1)⟩,⟨Z948,Z4756,Z948,Z948⟩,⟨(R u38 Z1880 38),Z5740,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u63 Z2821 63),(R Z6845 u98 98),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z284,Z3984,Z284,Z284⟩,⟨Z1096,(R (R Z4944 u76 76) u86 86),Z1096,Z1096⟩,⟨Z2110,(R Z6062 u98 98),Z2110,Z2110⟩,⟨(R u127 Z3056 127),(R Z6993 u98 98),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4182 u124 124),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1366,(R Z5136 u124 124),Z1366,Z1366⟩,⟨(R u38 Z2356 38),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3238 63),Z7305,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z721,Z4472,Z721,Z721⟩,⟨Z1536,(R Z5362 u86 86),Z1536,Z1536⟩,⟨(R u49 Z2607 49),Z6698,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3491,(R (R (R Z7529 u24 24) u88 88) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3827,Z7770,(R u1 Z92 1)⟩,⟨Z979,(R Z4788 u86 86),Z979,Z979⟩,⟨(R u38 Z1932 38),(R Z5830 u124 124),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2881 u24 24),Z6872,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,(R (R Z4989 u76 76) u124 124),Z1235,Z1235⟩,⟨Z2153,Z6118,Z2153,Z2153⟩,⟨(R u63 Z3138 63),(R Z7021 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z577,(R Z4256 u86 86),Z577,Z577⟩,⟨Z1402,(R Z5192 u124 124),Z1402,Z1402⟩,⟨(R Z2399 u102 102),(R Z6422 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7400 u24 24) u88 88),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4534,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1627 u24 24),(R Z5405 u86 86),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u36 Z2659 36),Z6730,(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3536,(R (R Z7553 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3862,Z7814,(R u36 Z160 36)⟩,⟨Z1016,Z4877,Z1016,Z1016⟩,⟨Z1978,(R Z5872 u124 124),Z1978,Z1978⟩,⟨(R u49 Z2921 49),Z6921,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,(R Z4080 u76 76),Z380,Z380⟩,⟨(R u90 Z1318 90),(R Z5037 u76 76),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2212 u44 44),(R (R Z6178 u24 24) u88 88),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3192,(R Z7134 u98 98),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z657 79),(R Z4310 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,(R Z5245 u124 124),Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6519,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R Z7450 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z4652,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5501 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2707 49),(R (R Z6779 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R Z7648 u98 98),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3686,Z7729,(R u65 Z22 65)⟩,⟨(R u90 Z905 90),(R Z4732 u124 124),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u36 Z1821 36),Z5693,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2790,Z6826,Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3915,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R (R Z4921 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u38 (R u36 Z2042 36) 38),Z6026,(R u38 (R u36 Z2042 36) 38),(R u38 (R u36 Z2042 36) 38)⟩,⟨(R Z2991 u26 26),(R (R Z6956 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u65 Z450 65),Z4144,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u90 Z1338 90),(R Z5082 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2330,Z6318,Z2330,Z2330⟩,⟨Z3223,(R (R Z7206 u24 24) u88 88),Z3223,Z3223⟩⟩,⟨⟨Z706,Z4424,Z706,Z706⟩,⟨Z1514,(R (R Z5325 u86 86) u124 124),Z1514,Z1514⟩,⟨(R u49 Z2550 49),Z6626,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3452,(R (R (R Z7512 u24 24) u88 88) u98 98),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,(R (R Z7752 u98 98) u104 104),(R u1 Z41 1)⟩,⟨Z952,Z4763,Z952,Z952⟩,⟨(R Z1918 u102 102),Z5751,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6849 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3998,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1142,(R (R Z4949 u76 76) u86 86),Z1142,Z1142⟩,⟨Z2130,Z6071,Z2130,Z2130⟩,⟨(R u127 Z3063 127),(R Z6998 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4190 u86 86),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1381,Z5145,Z1381,Z1381⟩,⟨(R u38 Z2366 38),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3244 63),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4490,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u90 Z1545 90),(R Z5368 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2622 113),Z6713,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3498,(R (R Z7536 u24 24) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3831,(R Z7780 u104 104),(R u65 Z116 65)⟩,⟨Z986,Z4827,Z986,Z986⟩,⟨(R u38 Z1936 38),Z5840,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2885 u24 24),Z6880,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z341 79),Z4046,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1259 u26 26),(R Z4997 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2157 u44 44),Z6138,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3153 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4272 u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1412,(R Z5197 u86 86),Z1412,Z1412⟩,⟨(R u112 (R u108 Z2492 108) 112),Z6446,(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨(R u63 Z3269 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4546 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),(R (R Z5410 u86 86) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u36 Z2667 36),Z6739,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3553,(R (R Z7562 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z179,Z3868,(R Z7828 u104 104),Z179⟩,⟨(R Z1021 u88 88),Z4886,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2002,Z5895,Z2002,Z2002⟩,⟨(R u113 Z2940 113),Z6933,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4100 u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1322 90),(R Z5042 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u108 Z2219 108),Z6202,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3197,Z7151,Z3197,Z3197⟩⟩,⟨⟨Z669,Z4324,Z669,Z669⟩,⟨Z1482,(R Z5266 u124 124),Z1482,Z1482⟩,⟨(R u113 Z2533 113),(R Z6547 u98 98),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3393,(R Z7472 u104 104),Z3393,Z3393⟩⟩,⟨⟨Z811,Z4672,Z811,Z811⟩,⟨(R u38 (R u36 Z1723 36) 38),Z5601,(R u38 (R u36 Z1723 36) 38),(R u38 (R u36 Z1723 36) 38)⟩,⟨(R u113 Z2731 113),Z6790,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3602,Z7683,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3703,(R (R Z7734 u98 98) u104 104),(R u65 Z26 65)⟩,⟨Z924,(R Z4740 u76 76),Z924,Z924⟩,⟨(R u36 Z1828 36),Z5725,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6836,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3955,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1082,(R Z4932 u76 76),Z1082,Z1082⟩,⟨Z2083,Z6042,Z2083,Z2083⟩,⟨(R u90 Z3010 90),Z6978,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z470,Z4160,Z470,Z470⟩,⟨Z1343,Z5115,Z1343,Z1343⟩,⟨(R Z2343 u111 111),Z6334,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3227,(R (R Z7213 u24 24) u88 88),Z3227,Z3227⟩⟩,⟨⟨Z712,Z4444,Z712,Z712⟩,⟨(R Z1521 u26 26),(R Z5345 u86 86),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2571 113),Z6663,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3458,(R (R Z7519 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3771,(R Z7758 u98 98),(R u65 Z62 65)⟩,⟨Z966,Z4769,Z966,Z966⟩,⟨Z1923,Z5820,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z6855,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4018,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R Z1154 u24 24),(R Z4955 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2135,Z6087,Z2135,Z2135⟩,⟨(R Z3092 u44 44),Z7010,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4208,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1389,Z5167,Z1389,Z1389⟩,⟨(R u112 Z2377 112),(R (R Z6390 u24 24) u88 88),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3250 127),Z7344,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4504,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5390 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6718,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3510,(R (R Z7542 u24 24) u88 88),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3847,Z7795,(R u65 Z127 65)⟩,⟨Z999,Z4843,Z999,Z999⟩,⟨(R u38 Z1940 38),Z5854,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2907 u88 88),(R Z6891 u98 98),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z349,(R Z4054 u76 76),Z349,Z349⟩,⟨(R u90 Z1265 90),(R Z5007 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2168,Z6154,Z2168,Z2168⟩,⟨(R u127 Z3164 127),(R (R Z7091 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4288 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1422 90),(R Z5205 u86 86),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2511 49),Z6462,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7432,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4624,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1654 u88 88),Z5436,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6747,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3560,(R (R Z7566 u24 24) u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3876,Z7838,(R (R Z191 u76 76) u100 100)⟩,⟨Z1026,Z4891,Z1026,Z1026⟩,⟨Z2022,(R Z5915 u98 98),Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z6939 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,(R (R Z4116 u76 76) u124 124),Z406,Z406⟩,⟨(R u90 Z1326 90),(R Z5050 u76 76),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R Z2241 u111 111),Z6226,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3208,Z7173,Z3208,Z3208⟩⟩,⟨⟨Z689,Z4342,Z689,Z689⟩,⟨Z1494,(R Z5290 u124 124),Z1494,Z1494⟩,⟨(R u113 Z2537 113),(R Z6562 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R (R Z7491 u24 24) u88 88) u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4692,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1765,Z5607,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7693 u98 98),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7704,(R u1 Z6 1)⟩,⟨Z864,(R Z4704 u124 124),Z864,Z864⟩,⟨Z1809,(R Z5652 u124 124),Z1809,Z1809⟩,⟨(R u38 Z2761 38),(R (R Z6804 u24 24) u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u1 Z207 1),Z3881,Z7851,(R u1 Z207 1)⟩,⟨Z1045,Z4902,Z1045,Z1045⟩,⟨(R Z2029 u111 111),Z5970,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2961,(R (R Z6948 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z434 65),(R Z4126 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1331 90),Z5070,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2303,Z6299,Z2303,Z2303⟩,⟨Z3214,Z7191,Z3214,Z3214⟩⟩,⟨⟨Z694,Z4352,Z694,Z694⟩,⟨Z1500,(R Z5301 u124 124),Z1500,Z1500⟩,⟨(R u49 Z2543 49),(R Z6602 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3433,(R (R (R Z7502 u24 24) u88 88) u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,(R Z7744 u98 98),(R u65 Z31 65)⟩,⟨Z939,(R (R Z4749 u76 76) u124 124),Z939,Z939⟩,⟨Z1871,(R Z5736 u124 124),Z1871,Z1871⟩,⟨(R u63 Z2811 63),(R (R Z6841 u98 98) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z264,Z3978,Z264,Z264⟩,⟨Z1093,(R (R Z4939 u76 76) u86 86),Z1093,Z1093⟩,⟨Z2107,Z6058,Z2107,Z2107⟩,⟨(R u63 Z3025 63),Z6988,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4172,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1362,Z5127,Z1362,Z1362⟩,⟨(R u38 Z2353 38),(R (R Z6358 u24 24) u88 88),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3234 63),Z7294,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z718,Z4466,Z718,Z718⟩,⟨Z1530,(R Z5356 u86 86),Z1530,Z1530⟩,⟨(R u49 Z2596 49),Z6691,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R (R (R Z7525 u24 24) u88 88) u98 98),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R Z7767 u98 98),(R u65 Z69 65)⟩,⟨Z973,Z4781,Z973,Z973⟩,⟨(R u38 Z1929 38),(R Z5826 u124 124),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2870,(R Z6866 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z317 15),Z4028,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R Z1177 u88 88),(R Z4984 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2144,Z6102,Z2144,Z2144⟩,⟨Z3124,(R Z7018 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),(R Z4246 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1399,Z5184,Z1399,Z1399⟩,⟨(R u112 Z2387 112),Z6406,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3257 127),Z7394,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4524,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5400 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2652,Z6725,Z2652,Z2652⟩,⟨Z3527,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3859,Z7804,(R u36 Z150 36)⟩,⟨Z1010,(R Z4857 u124 124),Z1010,Z1010⟩,⟨(R u38 Z1945 38),(R Z5862 u124 124),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2912,(R Z6910 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R Z377 u24 24),(R Z4072 u76 76),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1315 90),(R Z5031 u76 76),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u108 Z2178 108),Z6163,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3182,(R Z7128 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z647 79),(R Z4304 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,Z5236,Z1452,Z1452⟩,⟨(R u113 Z2526 113),(R Z6494 u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R (R Z7446 u98 98) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z766 15),(R Z4644 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5491,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6764,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3578,(R Z7643 u98 98),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3682,(R Z7716 u104 104),(R u65 Z19 65)⟩,⟨(R Z888 u26 26),Z4726,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1815 u100 100),(R Z5661 u124 124),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u38 Z2773 38),Z6815,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1065,(R Z4910 u76 76),Z1065,Z1065⟩,⟨(R u36 Z2036 36),Z6006,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2988 u26 26),(R (R (R Z6952 u24 24) u88 88) u104 104),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u65 Z446 65),Z4138,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1335 90),(R Z5077 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2326,Z6307,Z2326,Z2326⟩,⟨Z3220,(R (R Z7203 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z702,(R Z4364 u124 124),Z702,Z702⟩,⟨Z1508,(R Z5312 u124 124),Z1508,Z1508⟩,⟨(R u49 Z2547 49),Z6619,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3439,(R (R Z7508 u24 24) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R (R Z7748 u98 98) u104 104),(R u1 Z38 1)⟩,⟨Z949,Z4757,Z949,Z949⟩,⟨Z1897,Z5742,Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R Z6846 u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3986 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1100 u24 24),(R (R Z4945 u76 76) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2115,(R Z6063 u98 98),Z2115,Z2115⟩,⟨(R u127 Z3057 127),(R (R Z6994 u98 98) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z492,(R Z4184 u124 124),Z492,Z492⟩,⟨Z1369,Z5137,Z1369,Z1369⟩,⟨(R u38 Z2357 38),(R (R Z6366 u24 24) u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3239 63),(R (R Z7307 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z722,Z4482,Z722,Z722⟩,⟨(R u90 Z1538 90),(R Z5365 u86 86),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2609 49),Z6703,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3493,(R (R (R Z7530 u24 24) u88 88) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3828,Z7772,(R u1 Z100 1)⟩,⟨Z980,(R Z4791 u86 86),Z980,Z980⟩,⟨(R u38 Z1933 38),Z5831,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2882 u24 24),Z6873,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4040,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1247,(R Z4990 u76 76),Z1247,Z1247⟩,⟨Z2154,Z6127,Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z7032,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4262 u86 86),Z579,Z579⟩,⟨Z1403,(R Z5193 u86 86),Z1403,Z1403⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6426,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3265 63),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4536,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1628 u24 24),(R (R Z5406 u86 86) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u36 Z2664 36),(R (R Z6734 u24 24) u88 88),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3538,(R (R Z7555 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3863,Z7815,(R u36 Z161 36)⟩,⟨(R Z1017 u88 88),Z4880,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z1983,Z5875,Z1983,Z1983⟩,⟨(R u49 Z2927 49),(R Z6925 u104 104),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z390,(R Z4092 u76 76),Z390,Z390⟩,⟨(R u90 Z1319 90),(R Z5039 u76 76),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2214 u44 44),Z6190,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3194,(R Z7135 u98 98),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z658 79),Z4318,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,Z5255,Z1471,Z1471⟩,⟨(R u113 Z2530 113),(R Z6535 u98 98),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7451 u98 98),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z792 79),Z4656,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5508 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6783 u98 98),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3593,(R Z7650 u98 98),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3688,Z7730,(R u65 Z23 65)⟩,⟨(R Z913 u86 86),(R Z4734 u76 76),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u36 Z1822 36),Z5699,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2800 u102 102),(R Z6829 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3927,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R Z4924 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u38 (R u36 Z2043 36) 38),Z6030,(R u38 (R u36 Z2043 36) 38),(R u38 (R u36 Z2043 36) 38)⟩,⟨(R u90 Z2998 90),(R (R Z6957 u24 24) u88 88),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z452 65),Z4146,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1339 90),(R Z5083 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2338,(R Z6322 u104 104),Z2338,Z2338⟩,⟨Z3224,(R (R (R Z7208 u24 24) u88 88) u104 104),Z3224,Z3224⟩⟩,⟨⟨Z708,Z4426,Z708,Z708⟩,⟨Z1515,(R Z5340 u86 86),Z1515,Z1515⟩,⟨(R u49 Z2551 49),(R Z6630 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3454,(R (R Z7513 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z7753 u98 98) u104 104),(R u1 Z43 1)⟩,⟨Z960,(R Z4766 u124 124),Z960,Z960⟩,⟨(R Z1919 u102 102),(R Z5752 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),Z6850,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4002,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R (R (R Z4950 u76 76) u86 86) u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2131,(R Z6075 u104 104),Z2131,Z2131⟩,⟨(R Z3068 u124 124),(R Z6999 u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z512,(R Z4192 u86 86),Z512,Z512⟩,⟨Z1382,(R Z5146 u124 124),Z1382,Z1382⟩,⟨Z2367,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2367,Z2367⟩,⟨(R u63 Z3247 63),(R (R Z7317 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4494,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u86 86),(R Z5370 u86 86),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2623 113),Z6714,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3500,(R (R Z7537 u24 24) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3832,Z7791,(R u65 Z117 65)⟩,⟨Z990,Z4833,Z990,Z990⟩,⟨(R u38 Z1937 38),Z5844,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2886,Z6882,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z343 79),Z4048,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1260 u26 26),(R Z5001 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u108 Z2163 108),Z6139,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4282 u86 86),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1413,(R Z5200 u86 86),Z1413,Z1413⟩,⟨(R u112 (R u108 Z2493 108) 112),(R Z6454 u98 98),(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,⟨(R u63 Z3271 63),(R (R Z7409 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4548 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1644,(R (R Z5415 u86 86) u124 124),Z1644,Z1644⟩,⟨Z2669,(R Z6741 u104 104),Z2669,Z2669⟩,⟨Z3555,(R (R Z7563 u24 24) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3873,(R Z7830 u104 104),(R Z188 u76 76)⟩,⟨(R Z1022 u88 88),(R Z4887 u124 124),(R Z1022 u88 88),(R Z1022 u88 88)⟩,⟨Z2015,(R (R Z5899 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u113 Z2943 113),Z6935,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4104 u76 76),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1323 90),(R Z5044 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u108 Z2223 108),Z6210,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3198,(R Z7156 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z671,Z4326,Z671,Z671⟩,⟨Z1490,Z5267,Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R Z6554 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3394,Z7485,Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4676,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 (R u36 Z1724 36) 38),Z5603,(R u38 (R u36 Z1724 36) 38),(R u38 (R u36 Z1724 36) 38)⟩,⟨(R u113 Z2732 113),Z6791,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R Z7689 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,(R Z7738 u98 98),(R u65 Z27 65)⟩,⟨Z925,(R Z4744 u76 76),Z925,Z925⟩,⟨(R u36 Z1830 36),Z5727,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6837,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3962,Z247,Z247⟩,⟨Z1083,(R Z4934 u76 76),Z1083,Z1083⟩,⟨Z2084,Z6043,Z2084,Z2084⟩,⟨(R u90 Z3011 90),Z6980,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z472,Z4164,Z472,Z472⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨(R Z2344 u111 111),Z6338,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3228,Z7236,Z3228,Z3228⟩⟩,⟨⟨Z714,Z4448,Z714,Z714⟩,⟨(R Z1522 u26 26),(R Z5347 u86 86),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2572 113),Z6666,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,(R (R Z7520 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3773,(R Z7763 u98 98),(R u65 Z63 65)⟩,⟨Z967,Z4771,Z967,Z967⟩,⟨(R u38 Z1925 38),(R Z5821 u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2850 127),(R Z6856 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4020,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1167,(R Z4959 u76 76),Z1167,Z1167⟩,⟨Z2136,Z6091,Z2136,Z2136⟩,⟨(R Z3094 u44 44),Z7012,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4212,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1390,Z5169,Z1390,Z1390⟩,⟨(R u112 Z2378 112),(R (R Z6394 u24 24) u88 88),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3252 127),(R Z7354 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4506 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5391 u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6720,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3515,(R (R Z7543 u24 24) u88 88),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3848,(R Z7797 u104 104),(R u65 Z128 65)⟩,⟨Z1000,Z4848,Z1000,Z1000⟩,⟨(R u38 Z1941 38),(R Z5855 u124 124),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2908 u88 88) u104 104),Z6902,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z353,(R (R Z4058 u76 76) u86 86),Z353,Z353⟩,⟨(R u90 Z1267 90),(R Z5009 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2169,Z6155,Z2169,Z2169⟩,⟨(R u127 Z3165 127),(R (R Z7093 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4290 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1425,(R (R Z5206 u86 86) u124 124),Z1425,Z1425⟩,⟨(R u49 Z2512 49),(R Z6466 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3294 127),(R Z7434 u98 98),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4628,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1655,Z5447,Z1655,Z1655⟩,⟨(R Z2695 u124 124),Z6749,(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3561,(R (R Z7590 u98 98) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3877,Z7839,(R (R Z192 u76 76) u100 100)⟩,⟨Z1027,(R Z4892 u124 124),Z1027,Z1027⟩,⟨(R (R Z2024 u104 104) u111 111),Z5931,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u113 Z2953 113),Z6943,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4118 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1327 90),(R (R Z5054 u76 76) u124 124),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z6235,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨Z3209,(R (R Z7174 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨Z690,Z4344,Z690,Z690⟩,⟨Z1495,Z5293,Z1495,Z1495⟩,⟨(R u113 Z2538 113),(R Z6563 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R (R Z7492 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4698,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u36 Z1770 36),(R Z5636 u124 124),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),(R (R Z6797 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7694 u98 98),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3675,Z7706,(R u1 Z12 1)⟩,⟨Z876,Z4706,Z876,Z876⟩,⟨(R Z1812 u100 100),Z5655,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u38 Z2767 38),(R (R Z6805 u24 24) u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u1 Z211 1),Z3882,Z7852,(R u1 Z211 1)⟩,⟨Z1048,(R Z4903 u124 124),Z1048,Z1048⟩,⟨(R u38 (R u36 Z2031 36) 38),(R (R Z5973 u24 24) u88 88),(R u38 (R u36 Z2031 36) 38),(R u38 (R u36 Z2031 36) 38)⟩,⟨Z2965,(R (R (R Z6949 u24 24) u88 88) u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z437 65),(R Z4128 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1332 90),(R Z5071 u124 124),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2304,Z6302,Z2304,Z2304⟩,⟨Z3215,(R Z7195 u104 104),Z3215,Z3215⟩⟩,⟨⟨Z695,Z4358,Z695,Z695⟩,⟨Z1502,(R Z5305 u124 124),Z1502,Z1502⟩,⟨(R u49 Z2544 49),Z6606,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R (R Z7503 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,(R Z7745 u98 98),(R u65 Z32 65)⟩,⟨Z940,(R Z4750 u76 76),Z940,Z940⟩,⟨(R u38 Z1873 38),Z5737,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2814 63),(R Z6842 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u38 Z267 38),Z3980,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1094,(R (R Z4940 u76 76) u86 86),Z1094,Z1094⟩,⟨Z2108,Z6059,Z2108,Z2108⟩,⟨(R u63 Z3036 63),Z6990,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4178,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1363,Z5131,Z1363,Z1363⟩,⟨Z2354,(R (R Z6359 u24 24) u88 88),Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z7295,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z719,Z4468,Z719,Z719⟩,⟨(R u90 Z1532 90),(R Z5360 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2597 49),Z6694,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3488,(R (R (R Z7527 u24 24) u88 88) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3823,(R Z7768 u98 98),(R Z87 u98 98)⟩,⟨Z974,(R Z4782 u124 124),Z974,Z974⟩,⟨(R u38 Z1930 38),Z5827,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2871,(R Z6868 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z4030,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1179 u88 88),(R Z4986 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2145,Z6110,Z2145,Z2145⟩,⟨(R u63 Z3127 63),(R Z7019 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4250,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1400,(R Z5190 u124 124),Z1400,Z1400⟩,⟨(R u112 Z2390 112),(R Z6411 u98 98),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u127 Z3259 127),(R (R Z7398 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4528,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5401 u86 86) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u36 Z2655 36),Z6727,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3528,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z158,Z3860,Z7807,Z158⟩,⟨Z1011,Z4858,Z1011,Z1011⟩,⟨(R u38 Z1950 38),(R Z5866 u124 124),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u49 Z2917 49),Z6917,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4074 u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1316 90),(R (R Z5034 u76 76) u124 124),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2187 u98 98),Z6166,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3186,(R (R Z7130 u98 98) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4306 u86 86) u124 124),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1454,Z5242,Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z6495 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3320,(R Z7447 u98 98),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z786 79),Z4646,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5492 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2700,(R (R Z6765 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3579,(R Z7644 u98 98),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,Z7722,(R u65 Z20 65)⟩,⟨(R Z889 u26 26),Z4728,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1817,Z5662,Z1817,Z1817⟩,⟨Z2775,Z6816,Z2775,Z2775⟩⟩,⟨⟨(R u65 Z226 65),Z3895,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R Z4914 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u36 Z2037 36),Z6019,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R Z2989 u26 26),(R (R Z6953 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u65 Z447 65),Z4140,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1336 90),(R Z5080 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2327,(R Z6310 u98 98),Z2327,Z2327⟩,⟨Z3221,(R (R Z7204 u24 24) u88 88),Z3221,Z3221⟩⟩,⟨⟨Z704,Z4366,Z704,Z704⟩,⟨Z1509,(R Z5316 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2548 49),Z6622,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3446,(R (R Z7509 u24 24) u88 88),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3738,(R (R Z7750 u98 98) u104 104),(R u1 Z39 1)⟩,⟨Z950,Z4761,Z950,Z950⟩,⟨Z1911,Z5744,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z6847 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z295 u102 102),(R Z3988 u86 86),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1129,(R (R Z4946 u76 76) u86 86),Z1129,Z1129⟩,⟨Z2121,Z6067,Z2121,Z2121⟩,⟨(R u127 Z3061 127),(R Z6995 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4186,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1375,Z5140,Z1375,Z1375⟩,⟨Z2358,(R (R Z6367 u24 24) u88 88),Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R (R Z7308 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z723,Z4484,Z723,Z723⟩,⟨(R u90 Z1539 90),(R Z5366 u86 86),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2610 49),Z6706,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3495,(R (R Z7531 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3829,Z7774,(R u1 Z104 1)⟩,⟨Z984,(R Z4796 u86 86),Z984,Z984⟩,⟨(R u38 Z1934 38),Z5836,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2883 u24 24),Z6878,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4042 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1248,(R Z4991 u76 76),Z1248,Z1248⟩,⟨Z2155,(R Z6130 u98 98),Z2155,Z2155⟩,⟨(R u127 Z3151 127),Z7034,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4266 u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1404,(R Z5195 u86 86),Z1404,Z1404⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6434,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R (R Z7402 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4542,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1629,(R Z5407 u86 86),Z1629,Z1629⟩,⟨Z2665,Z6737,Z2665,Z2665⟩,⟨Z3539,(R (R Z7556 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z162,Z3864,(R Z7821 u104 104),Z162⟩,⟨(R Z1018 u88 88),Z4883,(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1996,Z5879,Z1996,Z1996⟩,⟨(R u49 Z2930 49),Z6930,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4096 u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1320 90),(R (R Z5040 u76 76) u124 124),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u108 Z2217 108),(R Z6194 u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3195,(R Z7138 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z659 79),Z4320,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,Z5261,Z1478,Z1478⟩,⟨(R u113 Z2531 113),(R Z6539 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,Z7459,Z3357,Z3357⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z4664,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5587,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2719 49),Z6785,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,Z7663,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,Z7731,(R u65 Z24 65)⟩,⟨Z917,(R (R Z4735 u76 76) u86 86),Z917,Z917⟩,⟨(R u36 Z1824 36),(R Z5700 u124 124),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R Z2801 u86 86),(R Z6832 u104 104),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3931,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1075,(R Z4926 u76 76),Z1075,Z1075⟩,⟨(R u38 Z2046 38),Z6031,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u90 Z3001 90),(R (R Z6958 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z459,Z4148,Z459,Z459⟩,⟨(R u90 Z1340 90),(R Z5085 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2339,(R Z6323 u104 104),Z2339,Z2339⟩,⟨Z3225,(R (R Z7211 u24 24) u88 88),Z3225,Z3225⟩⟩,⟨⟨Z710,Z4428,Z710,Z710⟩,⟨Z1516,(R Z5341 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2568 113),(R Z6650 u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3455,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3763,(R Z7756 u98 98),(R u1 Z44 1)⟩,⟨Z964,Z4767,Z964,Z964⟩,⟨(R Z1920 u102 102),Z5817,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z6852,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4006,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1151 u24 24),(R (R Z4951 u76 76) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2133,Z6078,Z2133,Z2133⟩,⟨Z3082,Z7008,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z518 15),Z4194,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1383,Z5147,Z1383,Z1383⟩,⟨(R u38 Z2368 38),(R (R Z6378 u24 24) u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3248 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4496,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1553,(R (R Z5371 u86 86) u124 124),Z1553,Z1553⟩,⟨(R u113 Z2624 113),Z6716,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3503,(R (R Z7538 u24 24) u88 88),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,Z7792,(R u65 Z118 65)⟩,⟨(R Z995 u24 24),(R Z4836 u124 124),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u38 Z1938 38),(R Z5845 u124 124),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2896,Z6883,Z2896,Z2896⟩⟩,⟨⟨(R u79 Z344 79),(R Z4050 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1262 90),(R Z5004 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u108 Z2165 108),(R Z6142 u104 104),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3162 127),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z618,(R Z4284 u86 86),Z618,Z618⟩,⟨Z1414,(R Z5201 u86 86),Z1414,Z1414⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6455 u98 98),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u63 Z3273 63),(R (R Z7410 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4550,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1645,(R Z5416 u86 86),Z1645,Z1645⟩,⟨Z2680,Z6742,Z2680,Z2680⟩,⟨Z3557,(R (R Z7564 u24 24) u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3874,(R Z7831 u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z1023,Z4888,Z1023,Z1023⟩,⟨Z2016,Z5903,Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z6936 u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4112 u76 76),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1324 90),(R Z5048 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u108 Z2224 108),Z6218,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3200,Z7167,Z3200,Z3200⟩⟩,⟨⟨Z683,Z4328,Z683,Z683⟩,⟨Z1491,Z5285,Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R Z6555 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z7486,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4684,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1729 38),Z5605,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2733 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R (R Z7690 u98 98) u104 104),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3713,(R Z7739 u98 98),(R u65 Z28 65)⟩,⟨Z926,(R Z4745 u76 76),Z926,Z926⟩,⟨(R u36 Z1831 36),Z5731,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6838,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z261,Z3971,Z261,Z261⟩,⟨Z1084,(R (R Z4935 u76 76) u124 124),Z1084,Z1084⟩,⟨Z2095,(R (R Z6046 u24 24) u88 88),Z2095,Z2095⟩,⟨(R Z3012 u124 124),(R Z6982 u98 98),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z474,Z4166,Z474,Z474⟩,⟨Z1349,Z5120,Z1349,Z1349⟩,⟨(R Z2345 u111 111),Z6346,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3229,Z7245,Z3229,Z3229⟩⟩,⟨⟨Z715,Z4452,Z715,Z715⟩,⟨(R Z1525 u26 26),(R Z5349 u86 86),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2574 113),Z6667,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3463,(R (R (R Z7522 u24 24) u88 88) u98 98),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3774,(R Z7764 u98 98),(R u65 Z64 65)⟩,⟨Z969,Z4772,Z969,Z969⟩,⟨(R u38 Z1926 38),Z5822,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2852 127),Z6859,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4022,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1168,(R Z4979 u76 76),Z1168,Z1168⟩,⟨Z2141,Z6094,Z2141,Z2141⟩,⟨(R Z3095 u44 44),Z7014,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4236,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1392,(R Z5176 u124 124),Z1392,Z1392⟩,⟨Z2380,(R (R Z6395 u24 24) u88 88),Z2380,Z2380⟩,⟨(R u127 Z3253 127),(R Z7356 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4510,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5392 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),(R Z6721 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3517,(R (R Z7544 u24 24) u88 88),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3849,(R Z7799 u104 104),(R u65 Z129 65)⟩,⟨Z1004,Z4851,Z1004,Z1004⟩,⟨(R u38 Z1942 38),Z5856,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z6903 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4060 u76 76) u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1268 90),(R (R Z5010 u76 76) u124 124),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2172,Z6158,Z2172,Z2172⟩,⟨(R u127 Z3166 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z643,(R Z4294 u86 86),Z643,Z643⟩,⟨(R u90 Z1431 90),(R Z5207 u86 86),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u49 Z2515 49),Z6470,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7436,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4632,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1656 u88 88),Z5457,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2696 u100 100),(R (R Z6750 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3572,(R Z7594 u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3878,Z7842,(R (R Z193 u76 76) u100 100)⟩,⟨Z1031,Z4893,Z1031,Z1031⟩,⟨(R (R Z2025 u104 104) u111 111),Z5943,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u113 Z2955 113),Z6944,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4120 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1328 90),(R Z5055 u76 76),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R Z6238 u24 24) u88 88),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,⟨Z3210,Z7177,Z3210,Z3210⟩⟩,⟨⟨Z691,Z4346,Z691,Z691⟩,⟨Z1496,Z5295,Z1496,Z1496⟩,⟨(R u113 Z2540 113),(R Z6566 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4700,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1773 36),Z5644,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u113 Z2744 113),(R (R Z6798 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R Z7695 u98 98),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3679,Z7710,(R u1 Z14 1)⟩,⟨Z877,Z4708,Z877,Z877⟩,⟨(R Z1813 u100 100),Z5656,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2768,(R Z6808 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R u1 Z213 1),Z3883,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1063,(R (R Z4905 u76 76) u86 86),Z1063,Z1063⟩,⟨(R u38 Z2033 38),(R (R Z5974 u24 24) u88 88),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2977,(R (R Z6950 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),Z4130,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1333 90),(R Z5073 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2318,Z6303,Z2318,Z2318⟩,⟨Z3216,Z7200,Z3216,Z3216⟩⟩,⟨⟨Z696,Z4360,Z696,Z696⟩,⟨Z1503,(R Z5310 u124 124),Z1503,Z1503⟩,⟨(R u49 Z2545 49),Z6607,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3436,(R (R Z7504 u24 24) u88 88),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R Z7746 u98 98),(R u65 Z34 65)⟩,⟨Z941,(R Z4752 u86 86),Z941,Z941⟩,⟨(R u38 Z1879 38),Z5738,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u63 Z2815 63),(R Z6844 u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,Z3982,Z275,Z275⟩,⟨Z1095,(R (R Z4941 u76 76) u86 86),Z1095,Z1095⟩,⟨Z2109,(R Z6061 u98 98),Z2109,Z2109⟩,⟨(R u63 Z3037 63),(R Z6992 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z485 u26 26),Z4180,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1364,Z5135,Z1364,Z1364⟩,⟨Z2355,(R (R (R Z6362 u24 24) u88 88) u98 98),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z7296,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z720,Z4470,Z720,Z720⟩,⟨(R u90 Z1533 90),(R (R Z5361 u86 86) u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2598 49),Z6695,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3489,(R (R (R Z7528 u24 24) u88 88) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3826,(R Z7769 u104 104),(R u1 Z91 1)⟩,⟨Z978,Z4783,Z978,Z978⟩,⟨(R u38 Z1931 38),Z5829,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2880,Z6870,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z328 79),Z4032,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1180 u88 88),(R Z4988 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2146,(R (R Z6114 u24 24) u88 88),Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z7020 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z567,(R Z4254 u86 86),Z567,Z567⟩,⟨Z1401,Z5191,Z1401,Z1401⟩,⟨Z2393,Z6418,Z2393,Z2393⟩,⟨(R u127 Z3261 127),(R (R Z7399 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4532,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1606,(R Z5402 u86 86),Z1606,Z1606⟩,⟨(R u36 Z2657 36),Z6729,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3531,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3861,Z7813,(R u36 Z159 36)⟩,⟨Z1012,Z4876,Z1012,Z1012⟩,⟨Z1977,Z5867,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z379 u24 24),(R Z4078 u76 76),(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u90 Z1317 90),(R Z5035 u76 76),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2189,Z6174,Z2189,Z2189⟩,⟨Z3188,(R Z7133 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4308 u86 86) u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1464,Z5244,Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z6507 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R Z7449 u98 98),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z787 79),Z4648,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5493,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2706 49),Z6766,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R Z7645 u98 98) u104 104),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,Z7728,(R u65 Z21 65)⟩,⟨(R u90 Z904 90),(R Z4730 u124 124),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u36 Z1819 36),(R Z5691 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2781,(R Z6822 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3903,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R Z4920 u76 76),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2040,Z6023,Z2040,Z2040⟩,⟨(R Z2990 u26 26),(R (R Z6955 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u65 Z449 65),Z4142,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1337 90),(R Z5081 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2329,(R Z6311 u98 98),Z2329,Z2329⟩,⟨Z3222,(R (R (R Z7205 u24 24) u88 88) u98 98),Z3222,Z3222⟩⟩,⟨⟨Z705,Z4368,Z705,Z705⟩,⟨Z1510,(R Z5324 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6623,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3451,(R (R Z7510 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,(R (R Z7751 u98 98) u104 104),(R u1 Z40 1)⟩,⟨Z951,Z4762,Z951,Z951⟩,⟨Z1912,(R Z5750 u124 124),Z1912,Z1912⟩,⟨(R u127 Z2837 127),Z6848,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3990,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1141,(R (R Z4947 u76 76) u86 86),Z1141,Z1141⟩,⟨Z2125,Z6070,Z2125,Z2125⟩,⟨(R u127 Z3062 127),(R Z6997 u98 98),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4188,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1376,Z5141,Z1376,Z1376⟩,⟨(R u38 Z2365 38),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3242 63),(R (R Z7309 u24 24) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4488,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1542,(R Z5367 u86 86),Z1542,Z1542⟩,⟨(R u113 Z2621 113),Z6710,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3496,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3830,(R Z7779 u104 104),(R u65 Z115 65)⟩,⟨Z985,(R (R Z4797 u86 86) u124 124),Z985,Z985⟩,⟨(R u38 Z1935 38),(R Z5837 u124 124),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2884 u24 24),Z6879,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4044 u124 124),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1256 u26 26),(R Z4995 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2156,(R Z6131 u98 98),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R (R Z7054 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4270 u86 86),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1411,(R Z5196 u86 86),Z1411,Z1411⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6442,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3268 63),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4544,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1630 u24 24),(R Z5409 u86 86),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u36 Z2666 36),(R Z6738 u98 98),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3542,(R (R Z7561 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z173,Z3866,(R Z7822 u104 104),Z173⟩,⟨(R Z1019 u88 88),Z4884,(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2001,Z5883,Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R (R Z6932 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4098 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1321 90),(R Z5041 u76 76),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u108 Z2218 108),Z6198,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3196,Z7146,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z660 79),Z4322,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,Z5265,Z1481,Z1481⟩,⟨(R u113 Z2532 113),(R Z6546 u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3392,(R Z7471 u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4668 u124 124),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5591,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2727 113),(R Z6786 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3598,Z7665,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3701,(R Z7733 u98 98),(R u65 Z25 65)⟩,⟨Z922,(R Z4738 u76 76),Z922,Z922⟩,⟨(R u36 Z1825 36),(R Z5707 u124 124),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6835,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3942,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1081,(R Z4930 u76 76),Z1081,Z1081⟩,⟨(R u36 Z2049 36),Z6034,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u90 Z3009 90),Z6960,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z460,Z4158,Z460,Z460⟩,⟨Z1341,(R (R Z5086 u86 86) u124 124),Z1341,Z1341⟩,⟨(R Z2342 u111 111),Z6326,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3226,(R (R Z7212 u24 24) u88 88),Z3226,Z3226⟩⟩,⟨⟨Z711,Z4440,Z711,Z711⟩,⟨Z1520,(R Z5344 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2569 113),Z6658,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3456,(R (R Z7518 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R Z7757 u98 98),(R u1 Z45 1)⟩,⟨Z965,(R Z4768 u86 86),Z965,Z965⟩,⟨(R Z1922 u102 102),Z5818,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),Z6853,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z300,Z4008,Z300,Z300⟩,⟨(R Z1153 u24 24),(R Z4953 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2134,Z6086,Z2134,Z2134⟩,⟨Z3086,(R Z7009 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z519 15),Z4206,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1388,Z5165,Z1388,Z1388⟩,⟨(R u112 Z2375 112),(R (R Z6386 u24 24) u88 88),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3249 127),(R (R Z7319 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4502,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5372 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6717 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3845,Z7793,(R u65 Z126 65)⟩,⟨Z998,Z4838,Z998,Z998⟩,⟨(R u38 Z1939 38),(R Z5850 u124 124),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z2906 u104 104),(R (R Z6887 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4052 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1264 90),(R Z5005 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2166 108),Z6146,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3163 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4286 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1421 90),(R Z5202 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2509 49),Z6458,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3292 127),Z7411,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z758,Z4552,Z758,Z758⟩,⟨(R Z1653 u88 88),(R (R Z5417 u86 86) u124 124),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2686,Z6744,Z2686,Z2686⟩,⟨Z3559,(R (R Z7565 u24 24) u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3875,(R Z7832 u104 104),(R Z190 u100 100)⟩,⟨Z1025,Z4889,Z1025,Z1025⟩,⟨Z2019,Z5907,Z2019,Z2019⟩,⟨(R u113 Z2947 113),Z6937,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4114 u76 76) u124 124),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 Z1325 90),(R (R Z5049 u76 76) u124 124),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u108 Z2225 108),Z6222,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3201,Z7171,Z3201,Z3201⟩⟩,⟨⟨Z688,Z4340,Z688,Z688⟩,⟨Z1492,Z5287,Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R Z6559 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7490 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4688 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1730 38),(R Z5606 u124 124),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2738 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z7691 u98 98),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R Z7740 u98 98),(R u65 Z29 65)⟩,⟨Z934,(R Z4746 u76 76),Z934,Z934⟩,⟨(R u36 Z1834 36),Z5733,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2806,(R Z6839 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u38 Z262 38),(R Z3974 u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1085,(R Z4936 u76 76),Z1085,Z1085⟩,⟨Z2096,Z6050,Z2096,Z2096⟩,⟨Z3018,Z6983,Z3018,Z3018⟩⟩,⟨⟨(R Z480 u26 26),Z4168,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1355,Z5122,Z1355,Z1355⟩,⟨(R Z2347 u111 111),(R (R Z6350 u24 24) u88 88),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3232 63),(R Z7276 u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z716,(R Z4462 u124 124),Z716,Z716⟩,⟨(R u90 Z1527 90),(R (R Z5350 u86 86) u124 124),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2576 113),Z6670,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3464,(R (R (R Z7523 u24 24) u88 88) u98 98),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R Z7765 u98 98),(R u65 Z66 65)⟩,⟨Z970,Z4773,Z970,Z970⟩,⟨(R u38 Z1927 38),Z5823,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2855,Z6860,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z4024,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1171,(R Z4980 u76 76),Z1171,Z1171⟩,⟨Z2142,Z6095,Z2142,Z2142⟩,⟨(R Z3096 u44 44),Z7015,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4241,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1393,Z5177,Z1393,Z1393⟩,⟨Z2384,(R (R Z6398 u24 24) u88 88),Z2384,Z2384⟩,⟨(R u127 Z3254 127),(R Z7360 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4512,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5395 u86 86) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6723,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3521,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R Z7801 u104 104),(R u65 Z130 65)⟩,⟨Z1005,Z4852,Z1005,Z1005⟩,⟨(R u38 Z1943 38),(R Z5860 u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6905,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z375,(R Z4062 u76 76),Z375,Z375⟩,⟨Z1273,(R Z5011 u76 76),Z1273,Z1273⟩,⟨(R u108 Z2174 108),Z6159,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3175,Z7124,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z645 79),(R Z4296 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5215,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R Z7444 u98 98),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4638,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1657 u88 88),Z5463,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6753,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3575,(R Z7615 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z194,Z3879,Z7849,Z194⟩,⟨Z1032,Z4895,Z1032,Z1032⟩,⟨(R (R Z2027 u104 104) u111 111),Z5947,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u113 Z2956 113),Z6945,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4122,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1329 90),(R Z5057 u86 86),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨Z2295,(R (R Z6294 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3211,(R (R Z7188 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z692,Z4348,Z692,Z692⟩,⟨Z1497,(R Z5296 u124 124),Z1497,Z1497⟩,⟨Z2541,Z6591,Z2541,Z2541⟩,⟨Z3418,(R (R Z7499 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4701 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1774 36),(R Z5645 u124 124),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2745 113),(R (R (R Z6799 u24 24) u88 88) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7696 u98 98),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26997 ok26997)
