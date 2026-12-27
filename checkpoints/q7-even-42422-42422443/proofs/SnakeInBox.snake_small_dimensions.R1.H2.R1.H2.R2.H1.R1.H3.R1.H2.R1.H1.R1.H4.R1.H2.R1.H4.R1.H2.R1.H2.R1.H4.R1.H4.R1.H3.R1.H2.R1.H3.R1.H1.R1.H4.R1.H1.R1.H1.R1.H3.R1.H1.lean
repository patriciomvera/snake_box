import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s33626 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 8707746006181656166450) (lf 57349)) (node (lf 1368103) (lf 7084252365015470014480) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918146) (lf 12885491776) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726093) (lf 9002893888271801679880) (lf 15906726093) (lf 15906726093))) (node (node (lf 11476770955) (lf 3178861) (lf 8117477227315245695044) (lf 11476770955)) (node (lf 1433745) (lf 6641611578635998052380) (lf 1433745) (lf 1433745)) (node (lf 48934106587207) (lf 1080976068808933452) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329300533) (lf 134149814779916) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161240211) (lf 878301993364799516) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 7527082325669036064814) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103322218653) (lf 134153237331988) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067245805) (lf 828755793682972708) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 85837127663781805736280076) (lf 981890282822516800) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 113261777895476) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 16376127604) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 9002776811174164250662) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597575) (lf 3227975) (lf 108863999754296) (lf 1597575)) (node (lf 8486322024707295297670) (lf 7084360451406527102992) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 119859653066816) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449927759) (lf 747674506507747340) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246859) (lf 3342709) (lf 9003074065242245660740) (lf 10537246859)) (node (lf 92487031301390908245950482) (lf 8855247889082935050268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1777753) (lf 131956428636256) (lf 1777753) (lf 1777753)) (node (lf 8121147447) (lf 11140382740) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237127) (lf 1080971123422527516) (lf 1237127) (lf 1237127)) (node (lf 8120639543) (lf 95665565270062) (lf 8120639543) (lf 8120639543)) (node (lf 53332555800609) (lf 11409285162) (lf 53332555800609) (lf 53332555800609)) (node (lf 1007735) (lf 990893079265738788) (lf 1007735) (lf 1007735))) (node (node (lf 221199) (lf 13691543628) (lf 221199) (lf 221199)) (node (lf 680003) (lf 105565330604086) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 882780298318872584) (lf 16040911047) (lf 16040911047)) (node (lf 3326229) (lf 882796790993616934) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 990899676335603772) (lf 4630683653)) (node (lf 32438747488267) (lf 102264245534736) (lf 32438747488267) (lf 32438747488267)) (node (lf 130305886822541) (lf 1008918473160097864) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380161132323242088) (lf 6789149493632830849036) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9731956875) (lf 3359103) (lf 129755928952906) (lf 9731956875)) (node (lf 64325255864371) (lf 7896071240443822080028) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139091) (lf 891817738707189768) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643749955258445950943288) (lf 120952453562388) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 118757994446984) (lf 1008905283517022260) (lf 118757994446984) (lf 118757994446984)) (node (lf 67623924949035) (lf 6863008549512073887796) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 891820491177246788) (lf 942181) (lf 942181)) (node (lf 1958111) (lf 1062957271447273508) (lf 1958111) (lf 1958111))) (node (node (lf 1564823) (lf 14362894422) (lf 1564823) (lf 1564823)) (node (lf 1026932878448541828) (lf 138550679928886) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957033582820) (lf 1044909887320260616) (lf 131957033582820) (lf 131957033582820)) (node (lf 3506473) (lf 120957419880486) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 14496235580) (lf 13355901063)) (node (lf 25841409253391) (lf 7896125277042280857616) (lf 25841409253391) (lf 25841409253391)) (node (lf 999912930287337614) (lf 123153356161096) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7718199347) (lf 1062926485121630220) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971768328) (lf 837759150552727568) (lf 129757942218856) (lf 1224996691971768328)) (node (lf 93091568025198314593337380) (lf 113260167282716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 51133398229021) (lf 990896930777956364) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315707) (lf 15838576660) (lf 16846315707) (lf 16846315707))) (node (node (lf 14698127515) (lf 918836589504331834) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504349) (lf 8265006135112823734324) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925283) (lf 1044946177043005514) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 1044953867785797668) (lf 17249050817) (lf 17249050817))) (node (node (lf 1581217) (lf 1008926176385433690) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 112162668904506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846250187) (lf 97865662087176) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 7969876238833885413418) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548869) (lf 3473729) (lf 127555295051826) (lf 548869)) (node (lf 3691307015) (lf 7895909104260166680592) (lf 3691307015) (lf 3691307015)) (node (lf 120410416455883) (lf 105561169920064) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177933) (lf 118756383326216) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476885643) (lf 3285391) (lf 118760409858116) (lf 11476885643)) (node (lf 1974465) (lf 8264925057125391384604) (lf 1974465) (lf 1974465)) (node (lf 135804250415315) (lf 138552290541646) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936103172250566708) (lf 9003056020057410568204) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 29139004465157) (lf 89620667236380) (lf 29139004465157) (lf 29139004465157)) (node (lf 135801968418983) (lf 102266258800686) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232520860) (lf 107764957872164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 1044928579017981988) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 121506840682637) (lf 1080969474624847936) (lf 121506840682637) (lf 121506840682637)) (node (lf 11806208975238779568160) (lf 123157382692916) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547845) (lf 630578715964833800) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 7453286337776762372134) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335443) (lf 3457353) (lf 120958627840056) (lf 1335443)) (node (lf 3825524745) (lf 98965710602256) (lf 3825524745) (lf 3825524745)) (node (lf 59929625468997) (lf 138551351017536) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 1062926485121302540) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 3449251) (lf 118760544075846) (lf 112710479126669)) (node (lf 133602945179827) (lf 8264961085922410414108) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769417) (lf 138554572243056) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577880279) (lf 97860561813524) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 11677319203) (lf 14429642899) (lf 14429642899)) (node (lf 8120705081) (lf 113261375242286) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 11946156082) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138689183988937637950) (lf 107756703416356) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 778255) (lf 1008918477656555596) (lf 778255) (lf 778255)) (node (lf 1728707) (lf 918834384642572342) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1062924286098046984) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 990883183661121574) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 909835981346619452) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 864770298124697616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062970472097464460) (lf 13825065032) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1657395039200706664) (lf 8117315066942334484492) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11745222795) (lf 3473791) (lf 118761349382226) (lf 11745222795)) (node (lf 29140480991253) (lf 864776898415689756) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139035) (lf 1044940126038065160) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955257345633878072) (lf 13153894420) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 118759605141640) (lf 864791194952532022) (lf 118759605141640) (lf 118759605141640)) (node (lf 102816351084699) (lf 100067638165556) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 14966882372) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067577) (lf 13556596772) (lf 8658067577) (lf 8658067577))) (node (node (lf 1318945) (lf 15033983072) (lf 1318945) (lf 1318945)) (node (lf 98530627489893313900199942) (lf 7527136375461634375738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16108036324) (lf 6789149491433807593480) (lf 16108036324) (lf 16108036324)) (node (lf 3309867) (lf 8117540261217354580006) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1140924423) (lf 3440993) (lf 16375513148) (lf 1140924423)) (node (lf 11142328850567594852366) (lf 119856431841296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1728595) (lf 138546787582024) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 8117450174931155845132) (lf 16443662547) (lf 16443662547))) (node (node (lf 10805715085) (lf 13087408144) (lf 8707908156658962727000) (lf 10805715085)) (node (lf 12349513906) (lf 131951865233436) (lf 12349513906) (lf 12349513906)) (node (lf 68725987057693) (lf 1098983321835044876) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072701) (lf 1098997064119549972) (lf 2072701) (lf 2072701))) (node (node (lf 14698111115) (lf 981886984287633466) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311925) (lf 927840484519903284) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876069) (lf 14497079384) (lf 1876069) (lf 1876069)) (node (lf 1157563658807279808) (lf 1062977062656868388) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 15101075617) (lf 1135026963804553306) (lf 15101075617) (lf 15101075617)) (node (lf 57730333745223) (lf 123157785346106) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941613) (lf 8560117987306438590472) (lf 1941613) (lf 1941613)) (node (lf 3424567) (lf 129753781469226) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 9003001997752602951730) (lf 1106053)) (node (lf 56628540137479) (lf 9297861653864642740240) (lf 56628540137479) (lf 56628540137479)) (node (lf 8634058124478226456770) (lf 8265060184905422045248) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9298240007368016167116) (lf 134149546344456) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 3457393) (lf 134153572876356) (lf 1155085)) (node (lf 1466419) (lf 6715425576528734748700) (lf 1466419) (lf 1466419)) (node (lf 135804116164807) (lf 123159664394326) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135041812513980596) (lf 107756703219732) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1243022085866012676) (lf 13087506460) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076653869361651826838) (lf 7527136368864564609070) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1826852) (lf 778331) (lf 778331)) (node (lf 1153060609606975708) (lf 972875381952888868) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 990879889489084556) (lf 113262784528456) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705568800) (lf 8855401024664405458996) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 7231754255613330292744) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 8707664934791293583398) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3293515) (lf 8560262128882793775160) (lf 872488965)) (node (lf 7046897701) (lf 7084369458605781860368) (lf 7046897701) (lf 7046897701)) (node (lf 121509793849541) (lf 1008911877701107776) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943791) (lf 882782497342259212) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758603405) (lf 3187075) (lf 134153707094086) (lf 13758603405)) (node (lf 6863008549520194945170) (lf 102265050841116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101272279) (lf 9298240000213807661152) (lf 15101272279) (lf 15101272279)) (node (lf 16577650871) (lf 1098976173398310932) (lf 16577650871) (lf 16577650871))) (node (node (lf 12416376969) (lf 963877534318641198) (lf 12416376969) (lf 12416376969)) (node (lf 12953526453) (lf 123156980039726) (lf 12953526453) (lf 12953526453)) (node (lf 141302345474209) (lf 12348809272) (lf 141302345474209) (lf 141302345474209)) (node (lf 2105567) (lf 120952453562404) (lf 2105567) (lf 2105567))) (node (node (lf 1319055) (lf 1135019267223158860) (lf 1319055) (lf 1319055)) (node (lf 97926681079912863791333380) (lf 100063611781174) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8121032807) (lf 828737101985251336) (lf 8121032807) (lf 8121032807)) (node (lf 3178789) (lf 107763280150566) (lf 3178789) (lf 3178789)))) (node (node (node (lf 79187223900077411688054791) (lf 3277145) (lf 1098987168514752572) (lf 79187223900077411688054791)) (node (lf 12550758539) (lf 9298023783451228373008) (lf 12550758539) (lf 12550758539)) (node (lf 61028197556239) (lf 15033172040) (lf 61028197556239) (lf 61028197556239)) (node (lf 16175177961) (lf 801717703512834060) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892968591) (lf 105564055560256) (lf 134154512400466) (lf 13892968591)) (node (lf 64325524332597) (lf 10469572636) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675162) (lf 860285394758287372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 13288128532) (lf 8389615707) (lf 8389615707))) (node (node (lf 3959660571) (lf 981884785264377910) (lf 3959660571) (lf 3959660571)) (node (lf 855786745484361882) (lf 7527109350565335220276) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876163) (lf 1062957277017636932) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 14093533220) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346513) (lf 16107724912) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 8855301948771138011194) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 8117315064743311228936) (lf 7315742763) (lf 7315742763)) (node (lf 3457327) (lf 9003001991155533185062) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9731907717) (lf 3539297) (lf 1098997064119550012) (lf 9731907717)) (node (lf 16040452267) (lf 138548129792016) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 123158993305676) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846315731) (lf 111060070252556) (lf 16846315731) (lf 16846315731))) (node (node (lf 3422724115) (lf 1008895936393117712) (lf 3422724115) (lf 3422724115)) (node (lf 16376045746) (lf 1008892086491807772) (lf 16376045746) (lf 16376045746)) (node (lf 123709890977997) (lf 105015306240020) (lf 123709890977997) (lf 123709890977997)) (node (lf 68727329366077) (lf 91263491948580) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384602653) (lf 102265521111098) (lf 51131384602653) (lf 51131384602653)) (node (lf 11658900734477227950108) (lf 1080962874132201524) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7047258149) (lf 14967079004) (lf 7047258149) (lf 7047258149)) (node (lf 3227907) (lf 765703200144965670) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 1135030262339436640) (lf 352291) (lf 352291)) (node (lf 48933166948361) (lf 981886981401952314) (lf 48933166948361) (lf 48933166948361)) (node (lf 13429788193594314408036) (lf 909801896486076424) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359035) (lf 8560118010396182773810) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1044936275599523896) (lf 1597573)) (node (lf 819750800901554310) (lf 8264925050528321617936) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8634058124478159274122) (lf 8265069192104676802624) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 9003001974662858768392) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797105876965343236) (lf 3539315) (lf 8560280149878373056580) (lf 9887797105876965343236)) (node (lf 63225878454323) (lf 7527082315773431414812) (lf 63225878454323) (lf 63225878454323)) (node (lf 8191327264458147414166) (lf 123159932829786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 138554908639412) (lf 134148203511828) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3691175955) (lf 1008895937198424092) (lf 3691175955) (lf 3691175955)) (node (lf 3825655861) (lf 9298023799943902789678) (lf 3825655861) (lf 3825655861)) (node (lf 1827035) (lf 11140849702) (lf 1827035) (lf 1827035)) (node (lf 1056891) (lf 1098976173398310948) (lf 1056891) (lf 1056891))) (node (node (lf 270359) (lf 123156241842248) (lf 270359) (lf 270359)) (node (lf 1597507) (lf 8264979114614571089974) (lf 1597507) (lf 1597507)) (node (lf 16040927463) (lf 8559919828922833928200) (lf 16040927463) (lf 16040927463)) (node (lf 3195157) (lf 101166210285606) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 891820483057057852) (lf 1409392645)) (node (lf 1333122666856742920) (lf 819734305072136208) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 121509793849485) (lf 1135012667536113728) (lf 121509793849485) (lf 121509793849485)) (node (lf 8855513644349823500462) (lf 1062926485121433612) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 3416479) (lf 115462277578826) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 9297996768450533867548) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104576584825608357357961290) (lf 860285394489851912) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66528306077753) (lf 111055640952852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14563942537) (lf 864790095440904244) (lf 14563942537) (lf 14563942537)) (node (lf 67624059232307) (lf 9298122879135705120814) (lf 67624059232307) (lf 67624059232307)) (node (lf 1153045214564941984) (lf 778300) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2056415) (lf 909834881834975268) (lf 2056415) (lf 2056415))) (node (node (lf 1269903) (lf 981897979403911246) (lf 1269903) (lf 1269903)) (node (lf 125358017388738) (lf 119858981978166) (lf 125358017388738) (lf 125358017388738)) (node (lf 7584161865) (lf 9127100424) (lf 7584161865) (lf 7584161865)) (node (lf 3326245) (lf 108862791794726) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 1044946171204288572) (lf 13355786375)) (node (lf 1941675) (lf 1008885487811231760) (lf 1941675) (lf 1941675)) (node (lf 100949364644899552838074382) (lf 117655797940296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1990771) (lf 882782497342455820) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 734172510832263184) (lf 134154915053656) (lf 10035172900632860393480)) (node (lf 33538661720085) (lf 1080949679992668188) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332555817037) (lf 909832137485139980) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 14093533204) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107389979) (lf 100066497855542) (lf 6107389979) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 9297996781644673400884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892547) (lf 14966898758) (lf 1892547) (lf 1892547)) (node (lf 8657969217) (lf 15838576676) (lf 8657969217) (lf 8657969217))) (node (node (lf 10805813393) (lf 981902379597906006) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 1008908577555415098) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906726091) (lf 765686707470549000) (lf 15906726091) (lf 15906726091)) (node (lf 3227955) (lf 909820588183748650) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5033271307) (lf 3309923) (lf 1099005860212703292) (lf 5033271307)) (node (lf 96218744414351) (lf 1008885489422041104) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 8265105227498765598796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727597867123) (lf 118756651761676) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 5570453523) (lf 1135014318145765392) (lf 5570453523) (lf 5570453523)) (node (lf 93696104730989123407855654) (lf 1134992876326813724) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733389981) (lf 1564692) (lf 121510733389981) (lf 121510733389981)) (node (lf 114852675792889672658419772) (lf 972868784883023908) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51131384569869) (lf 927847087293972544) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 7896125296833490157620) (lf 516151) (lf 516151)) (node (lf 7852564549) (lf 15571083368) (lf 7852564549) (lf 7852564549)) (node (lf 3326211) (lf 7748398214159633039398) (lf 3326211) (lf 3326211))) (node (node (lf 1466531) (lf 6420169578360718196752) (lf 1466531) (lf 1466531)) (node (lf 12101532535098123517960) (lf 9298239979323086733370) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13429788193594314358860) (lf 1044909887320457224) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3178813) (lf 1044932977064640562) (lf 3178813) (lf 3178813)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 111062620389426) (lf 90117)) (node (lf 3691372583) (lf 702640711539064848) (lf 3691372583) (lf 3691372583)) (node (lf 99739700883462732043010058) (lf 963875879145504832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175177957) (lf 108860778528776) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624254603) (lf 3244397) (lf 8707773037675025088580) (lf 13624254603)) (node (lf 1974447) (lf 783712101901647900) (lf 1974447) (lf 1974447)) (node (lf 65426780905495) (lf 123159127523406) (lf 65426780905495) (lf 65426780905495)) (node (lf 13724936103172250681396) (lf 8117540246923703418892) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 14161436819) (lf 837759151358033948) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669491) (lf 98967723868206) (lf 135802102669491) (lf 135802102669491)) (node (lf 139103053652125) (lf 105015306240036) (lf 139103053652125) (lf 139103053652125)) (node (lf 139105067245789) (lf 93462515236900) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 85837127663780156267462668) (lf 1008911876090232867) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564847) (lf 9298086853637220974644) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 16375513183) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 6789203551122010554406) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204363) (lf 3260743) (lf 111063023042616) (lf 1204363)) (node (lf 3825524773) (lf 810727102596153360) (lf 3825524773) (lf 3825524773)) (node (lf 59929625469003) (lf 123158187999296) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449927727) (lf 882782497342128140) (lf 7449927727) (lf 7449927727))) (node (node (lf 13758472331) (lf 3252619) (lf 111063962566726) (lf 13758472331)) (node (lf 92487031319405306755432466) (lf 9297969746852769595420) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53332287348809) (lf 15033368672) (lf 53332287348809) (lf 53332287348809)) (node (lf 7986896951) (lf 990883183660941332) (lf 7986896951) (lf 7986896951))) (node (node (lf 1499287) (lf 89620667629596) (lf 1499287) (lf 1499287)) (node (lf 4362543157) (lf 1135002771931070510) (lf 4362543157) (lf 4362543157)) (node (lf 12987084341976450695256) (lf 1044940128319766570) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1007727) (lf 1044936275599491108) (lf 1007727) (lf 1007727))) (node (node (lf 778267) (lf 13690830915) (lf 778267) (lf 778267)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 9126969352) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 909818389160493094) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 1044942872669356092) (lf 4630814725)) (node (lf 58827831894059) (lf 8264979093723850162192) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464516) (lf 1080976068271767624) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657386792662171752) (lf 747674507984289804) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956871) (lf 3383707) (lf 134153975529546) (lf 9731956871)) (node (lf 33538661834789) (lf 8043645193033766928412) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733439131) (lf 12818907144) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950812216) (lf 127550328635412) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118759605141654) (lf 1080962877555081268) (lf 118759605141654) (lf 118759605141654)) (node (lf 94905178124558541550665770) (lf 7084369478396991160372) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 876647) (lf 909834889686761540) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 1098986069003108388) (lf 1958079) (lf 1958079))) (node (node (lf 1826967) (lf 14631067738) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 1008906380142968886) (lf 1630279) (lf 1630279)) (node (lf 131957033582820) (lf 1062924286098178056) (lf 131957033582820) (lf 131957033582820)) (node (lf 3162411) (lf 127554489745446) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 14764703804) (lf 13356032135)) (node (lf 61026049810471) (lf 113259361976336) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998050958) (lf 1135030259721961544) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 111830139851395719213236274) (lf 7453367388276404027404) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9731956877) (lf 864780748316999696) (lf 134155988795496) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 117658213859356) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 68725718605853) (lf 1044940126306500620) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 16375513108) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550627475) (lf 927843788759089210) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 8855301945472603127860) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990851) (lf 1062960575552520266) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 1098997064119549988) (lf 17248952545) (lf 17248952545))) (node (node (lf 1843361) (lf 1080983768276009050) (lf 1843361) (lf 1843361)) (node (lf 48933166964805) (lf 8265060181606887161914) (lf 48933166964805) (lf 48933166964805)) (node (lf 16846250155) (lf 7748434226463977652232) (lf 16846250155) (lf 16846250155)) (node (lf 3424565) (lf 8707746001783609655338) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 129754318340146) (lf 155655)) (node (lf 6912663591) (lf 8264843985735028801552) (lf 6912663591) (lf 6912663591)) (node (lf 129206509478091) (lf 1135012667535720512) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980484325) (lf 120955406614536) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624369291) (lf 3375473) (lf 120959433146436) (lf 13624369291)) (node (lf 1974417) (lf 8855220867485170778140) (lf 1974417) (lf 1974417)) (node (lf 119311441748119) (lf 1008919574282502222) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 91262015537172) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182836931262867980292) (lf 918823944650850332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 8264979110216524578862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135028616763637916) (lf 108864469516324) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304224653533) (lf 828760191729549348) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 87971467575436) (lf 1080969471201927232) (lf 87971467575436) (lf 87971467575436)) (node (lf 11806492703664705601592) (lf 131953475846196) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008067021611204) (lf 630578717038575624) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 97867675353126) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3162443) (lf 127555697705016) (lf 1597587)) (node (lf 7046897703) (lf 8043591143241168617488) (lf 7046897703) (lf 7046897703)) (node (lf 51132458639373) (lf 981890279936835648) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 747674506507878412) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758505101) (lf 3473785) (lf 120959567364166) (lf 13758505101)) (node (lf 102816485367955) (lf 819740902141902876) (lf 102816485367955) (lf 102816485367955)) (node (lf 1549291054346977352) (lf 16912449656) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577880247) (lf 11945787412) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 11678277678) (lf 12282159239) (lf 12282159239)) (node (lf 106115288719541) (lf 927837188803641390) (lf 106115288719541) (lf 106115288719541)) (node (lf 12987084341976450662432) (lf 1044940128856637490) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2105595) (lf 111055640952868) (lf 2105595) (lf 2105595))) (node (node (lf 86441664369572614215221262) (lf 1008918479804039244) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1613893) (lf 12214403126) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 1098953083653881864) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 1044926379994873894) (lf 3522845) (lf 3522845)))) (node (node (node (lf 107761535877253) (lf 3490135) (lf 13288128572) (lf 107761535877253)) (node (lf 10994736881380117200906) (lf 105562780467216) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097415308) (lf 113257751363656) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107241) (lf 8560036924712169029644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 13892706443) (lf 3506559) (lf 120960372670546) (lf 13892706443)) (node (lf 64324987412517) (lf 9298023790048298139676) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410684874907) (lf 1098983321566609416) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056315) (lf 1044942872669356052) (lf 2056315) (lf 2056315))) (node (node (lf 1269787) (lf 918834390481076278) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 9297978767246163886132) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 945863686705791044) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 972888576092618788) (lf 8658067569) (lf 8658067569))) (node (node (lf 2214830097) (lf 16107044899) (lf 2214830097) (lf 2214830097)) (node (lf 98531217785703672605851654) (lf 7600923351756606799930) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 747672308961034248) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 8560262118987189125158) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1140924421) (lf 3473761) (lf 1044950569250865212) (lf 1140924421)) (node (lf 11142328850567594819598) (lf 123154966773776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470512453668972421186) (lf 113263388508236) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16443662515) (lf 8560172032700990390284) (lf 16443662515) (lf 16443662515))) (node (node (lf 720655664502898824) (lf 963877532305375248) (lf 9003056061838852423768) (lf 720655664502898824)) (node (lf 134152768102578) (lf 10469965852) (lf 134152768102578) (lf 134152768102578)) (node (lf 68725718491165) (lf 12818087956) (lf 68725718491165) (lf 68725718491165)) (node (lf 68727732019261) (lf 1099005860212703252) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14698373275) (lf 1008908582051905594) (lf 14698373275) (lf 14698373275)) (node (lf 68723839311901) (lf 12080185396) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 14496292952) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 1099005860212703268) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 1080987066810892384) (lf 1335331) (lf 1335331)) (node (lf 48933166964745) (lf 131953878499386) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792478797) (lf 9002839845076273135624) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473719) (lf 9003056036550084984874) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 9003056040948131495986) (lf 1138821)) (node (lf 100617059360903) (lf 6641611572038928285712) (lf 100617059360903) (lf 100617059360903)) (node (lf 8043708269824413548682) (lf 918839885153534016) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1957999) (lf 8117540244724680163336) (lf 1957999) (lf 1957999))) (node (node (lf 42333143932939) (lf 3482023) (lf 7969939303522319876164) (lf 42333143932939)) (node (lf 32439284441139) (lf 6862999529118679597084) (lf 32439284441139) (lf 32439284441139)) (node (lf 118211661586583) (lf 131955757547606) (lf 118211661586583) (lf 118211661586583)) (node (lf 138554908754100) (lf 294932) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10182836931262867980292) (lf 963859940924637212) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653868811560468630) (lf 105564793733166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 127556167467044) (lf 778327) (lf 778327)) (node (lf 1153060609606910172) (lf 990889780730806308) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 120956816408716) (lf 589859) (lf 120956816408716) (lf 120956816408716)) (node (lf 12953526433) (lf 8855446060660679245876) (lf 12953526433) (lf 12953526433)) (node (lf 7449927751) (lf 76974940848136) (lf 7449927751) (lf 7449927751)) (node (lf 3490065) (lf 9002812839971183280166) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 8560280143281303289912) (lf 1409359877)) (node (lf 7046733833) (lf 819734301850910736) (lf 7046733833) (lf 7046733833)) (node (lf 130305886871749) (lf 9298167925027583557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 909804095509135372) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 3219847) (lf 8560235114981610897478) (lf 7526974222789667537028)) (node (lf 8929061901273753084066) (lf 8264979100320919928860) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 15034163414) (lf 1135030259722158176) (lf 15034163414) (lf 15034163414)) (node (lf 1112522164304265398) (lf 12348489748) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14563860617) (lf 1080971124630487086) (lf 14563860617) (lf 14563860617)) (node (lf 105565532897460) (lf 131953073193006) (lf 105565532897460) (lf 105565532897460)) (node (lf 1153045214564942040) (lf 1044940129259290680) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105535) (lf 127550328635428) (lf 2105535) (lf 2105535))) (node (node (lf 1564833) (lf 1135019269370642508) (lf 1564833) (lf 1564833)) (node (lf 11953940559313576148996) (lf 112162400469046) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7584161893) (lf 74770817515528) (lf 7584161893) (lf 7584161893)) (node (lf 3227941) (lf 8560172046994641551398) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 13556596796) (lf 9597689991)) (node (lf 15772115115) (lf 918813493921644560) (lf 15772115115) (lf 15772115115)) (node (lf 12322848423038629232654) (lf 16107044936) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 17248952557) (lf 97865930522636) (lf 17248952557) (lf 17248952557))) (node (node (lf 7600842263877932630150) (lf 112161125400643) (lf 120960775323736) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 963856087936204828) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029609626) (lf 860288693293219852) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 1044943972181000212) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107144219) (lf 1008906383028650038) (lf 6107144219) (lf 6107144219)) (node (lf 1126004372998078634) (lf 102266661453876) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876131) (lf 1062972120760156228) (lf 1876131) (lf 1876131)) (node (lf 8658034785) (lf 14496235556) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830161) (lf 1597560) (lf 6509830161) (lf 6509830161)) (node (lf 118211393151111) (lf 864793391090106426) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 8560036922513145774088) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 8707908129171172032550) (lf 3506479) (lf 3506479)))) (node (node (node (lf 79174032212100) (lf 3162467) (lf 1044956066809086012) (lf 79174032212100)) (node (lf 11745419407) (lf 9298122862643030704144) (lf 11745419407) (lf 11745419407)) (node (lf 133605361377491) (lf 131955086458956) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 8117477196528920117260) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 5570207763) (lf 5570207763)) (node (lf 16376070325) (lf 9298167905236374257692) (lf 16376070325) (lf 16376070325)) (node (lf 139103322218715) (lf 12818284564) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727329235005) (lf 882796790993436708) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 33537050976269) (lf 1135009371618508858) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658900736126696718364) (lf 1135006070465953844) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 7852630117) (lf 15570108479) (lf 7852630117) (lf 7852630117)) (node (lf 3285391) (lf 7231889380094826070054) (lf 3285391) (lf 3285391))) (node (node (lf 417827) (lf 131954482544752) (lf 417827) (lf 417827)) (node (lf 57729259970569) (lf 1008908579166224442) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429734148749317144652) (lf 9127297032) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3391803) (lf 9002839868166017318962) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3342661) (lf 1098979471933276216) (lf 1138823)) (node (lf 1035927981531652258) (lf 783705508053106704) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1679437) (lf 927847084408291392) (lf 1679437) (lf 1679437)) (node (lf 7584210991) (lf 8707908112678497615880) (lf 7584210991) (lf 7584210991))) (node (node (lf 9887797112474035109892) (lf 3178869) (lf 8707854102468317904964) (lf 9887797112474035109892)) (node (lf 32439284424723) (lf 7600869292068403839004) (lf 32439284424723) (lf 32439284424723)) (node (lf 9076798002144061571222) (lf 131956025983066) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 801731996492808212) (lf 2023543) (lf 2023543))) (node (node (lf 3691175943) (lf 1008892084880957468) (lf 3691175943) (lf 3691175943)) (node (lf 66524279136309) (lf 918829986596061230) (lf 66524279136309) (lf 66524279136309)) (node (lf 1827031) (lf 14966636582) (lf 1827031) (lf 1827031)) (node (lf 1056887) (lf 101159096746020) (lf 1056887) (lf 1056887))) (node (node (lf 270351) (lf 123158389325896) (lf 270351) (lf 270351)) (node (lf 565315) (lf 864791188845625398) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 74769206771720) (lf 16577798375) (lf 16577798375)) (node (lf 3227925) (lf 8117396146029278461990) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 909834881834975292) (lf 2483134469)) (node (lf 1333122668064718856) (lf 9297978747454954586128) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 130305886871693) (lf 927853678659469384) (lf 130305886871693) (lf 130305886871693)) (node (lf 1974385) (lf 1098955282677268492) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 3441021) (lf 118760812511306) (lf 5301739535)) (node (lf 1482805) (lf 864776895194464284) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 860288693024784392) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528305946681) (lf 491540) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14564139169) (lf 918833290969448500) (lf 14564139169) (lf 14564139169)) (node (lf 33539064422427) (lf 981880384332185646) (lf 33539064422427) (lf 33539064422427)) (node (lf 1153045214564909216) (lf 1826876) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 13153894436) (lf 2056383) (lf 2056383))) (node (node (lf 1564827) (lf 1008919577168183374) (lf 1564827) (lf 1564827)) (node (lf 112163408068740) (lf 123157516910646) (lf 112163408068740) (lf 112163408068740)) (node (lf 8121032777) (lf 945830694041714696) (lf 8121032777) (lf 8121032777)) (node (lf 3375401) (lf 111061815083046) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 1062960569982206012) (lf 11208351879)) (node (lf 1941645) (lf 79172890853392) (lf 1941645) (lf 1941645)) (node (lf 131405532717255) (lf 1135024762163740744) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255348851) (lf 909804095509331980) (lf 8255348851) (lf 8255348851))) (node (node (lf 1224988445433233416) (lf 810737552788455440) (lf 127558113624156) (lf 1224988445433233416)) (node (lf 64325524299813) (lf 85769960620060) (lf 64325524299813) (lf 64325524299813)) (node (lf 68725987057755) (lf 9396019212) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 14496235540) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537361555) (lf 1135007172595253302) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026805) (lf 864790089333997620) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892515) (lf 1044943978019749958) (lf 1892515) (lf 1892515)) (node (lf 8657838145) (lf 16375513124) (lf 8657838145) (lf 8657838145))) (node (node (lf 12953329821) (lf 1008923977362178134) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 1080966172667084858) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726059) (lf 93467615510536) (lf 15906726059) (lf 15906726059)) (node (lf 3277107) (lf 11408998442) (lf 3277107) (lf 3277107)))) (node (node (node (lf 5033517067) (lf 3342691) (lf 108864805060676) (lf 5033517067)) (node (lf 131403384971431) (lf 9298167898639304491024) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 963882478497087564) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 66528306159669) (lf 120955675049996) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 12013723795) (lf 878297595318222876) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 6862999539014284247086) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053766813) (lf 778260) (lf 139103053766813) (lf 139103053766813)) (node (lf 114852675792889672658288700) (lf 990883183660941348) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85835946946058649289785356) (lf 12886237248) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 8265060178308352278580) (lf 516143) (lf 516143)) (node (lf 7852564517) (lf 15839256684) (lf 7852564517) (lf 7852564517)) (node (lf 3482023) (lf 8117333095634495160358) (lf 3482023) (lf 3482023))) (node (node (lf 3557072901) (lf 6641530507245635469328) (lf 3557072901) (lf 3557072901)) (node (lf 1663051) (lf 1135009369001230394) (lf 1663051) (lf 1663051)) (node (lf 139104396091627) (lf 1098953083654209544) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244349) (lf 1098976173398392882) (lf 3244349) (lf 3244349)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 115460666966066) (lf 155653)) (node (lf 3154436103) (lf 7600761199080276983824) (lf 3154436103) (lf 3154436103)) (node (lf 99740291179273090748661770) (lf 1008911876090298432) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091597) (lf 111059801817096) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11476787339) (lf 3260781) (lf 9002920942854914785348) (lf 11476787339)) (node (lf 16174669969) (lf 7600842270470639566876) (lf 16174669969) (lf 16174669969)) (node (lf 103367511432038939215052822) (lf 131955220676686) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 13724918087124272316468) (lf 8560262104693537964044) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 945853788618670227) (lf 864780749122306076) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 101717107859607) (lf 9297969756748374245422) (lf 101717107859607) (lf 101717107859607)) (node (lf 1135030266232520908) (lf 105015708942372) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 139105067180253) (lf 11408850980) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 85837127663781805736230924) (lf 1008911880586788928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1581121) (lf 117659824472116) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1062964973599031378) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 801731997163995174) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335435) (lf 3342663) (lf 115461069619256) (lf 1335435)) (node (lf 2617548809) (lf 7527082309176361648144) (lf 2617548809) (lf 2617548809)) (node (lf 51132458688525) (lf 131954281152576) (lf 51132458688525) (lf 51132458688525)) (node (lf 7449731119) (lf 909804095509004300) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940485) (lf 3375481) (lf 8560199086184591867974) (lf 9731940485)) (node (lf 102816619602099) (lf 7084369465202851627036) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526963769431) (lf 138553498501216) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798647) (lf 1044926379994693652) (lf 7986798647) (lf 7986798647))) (node (node (lf 1761431) (lf 1134996726765027356) (lf 1761431) (lf 1761431)) (node (lf 66524816023605) (lf 112161863598126) (lf 66524816023605) (lf 66524816023605)) (node (lf 12986944728738600517664) (lf 882810542271004722) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 974959) (lf 1062950674377408548) (lf 974959) (lf 974959))) (node (node (lf 188431) (lf 13691805772) (lf 188431) (lf 188431)) (node (lf 1630403) (lf 864791192066850870) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 990866690986377224) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 11140562982) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3293523) (lf 1062957271447273532) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 837748703581650960) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990904631520952460) (lf 112158239719496) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200723052) (lf 7231871351402665394188) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11745239183) (lf 3408255) (lf 8707854105766852788298) (lf 11745239183)) (node (lf 33538661834773) (lf 8265006121918684200988) (lf 33538661834773) (lf 33538661834773)) (node (lf 138003542139083) (lf 9127583752) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643491687329514818043960) (lf 134148203708436) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 118759605059720) (lf 1135006073083625524) (lf 118759605059720) (lf 118759605059720)) (node (lf 94905178124558541550665754) (lf 819754093060210740) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942183) (lf 13154902084) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 13288128548) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1564815) (lf 14631329882) (lf 1564815) (lf 1564815)) (node (lf 47834058006599) (lf 1080963974181027894) (lf 47834058006599) (lf 47834058006599)) (node (lf 15638249700) (lf 1098953083654012936) (lf 15638249700) (lf 15638249700)) (node (lf 3244331) (lf 129753513033766) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 15570108476) (lf 7305658333200028598407)) (node (lf 11142112669538808283150) (lf 9298086833846011674640) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1071978770998018190) (lf 131949449314376) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577896691) (lf 107761535320076) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956873) (lf 107212047974416) (lf 134156257230956) (lf 9731956873)) (node (lf 93091568025198314593222676) (lf 119857237147676) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725987057741) (lf 1062954524816015372) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846119099) (lf 990910671452045332) (lf 16846119099) (lf 16846119099))) (node (node (lf 14698111123) (lf 12483584058) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860061) (lf 9298023803242437673012) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 14093639762) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 1044956066809085988) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329809) (lf 1080983770423492698) (lf 12953329809) (lf 12953329809)) (node (lf 57729259987013) (lf 9298077849736501100602) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772246187) (lf 8117369107938839773192) (lf 15772246187) (lf 15772246187)) (node (lf 3359031) (lf 120957688315946) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 134152364916786) (lf 155659)) (node (lf 30239724199943) (lf 8855139796094808195088) (lf 30239724199943) (lf 30239724199943)) (node (lf 113813212455051) (lf 112163071557696) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906676941) (lf 127552476479496) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624500363) (lf 3408241) (lf 127556503011396) (lf 13624500363)) (node (lf 16174817425) (lf 783712105122873372) (lf 16174817425) (lf 16174817425)) (node (lf 135804250415303) (lf 1080977168320561230) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104664461493) (lf 97859890610196) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243008891726479364) (lf 927831143905607708) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925158) (lf 837765196256067630) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1135030266232406172) (lf 1564708) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 139104664527069) (lf 97860561813540) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 990879889489084556) (lf 105564055994432) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 96718788228421268288241696) (lf 12080578612) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 6124949611188743929864) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 8117369124431514189862) (lf 3408145) (lf 3408145)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 129754720993336) (lf 7158066364012550996100)) (node (lf 7046750217) (lf 8264952072126085890064) (lf 7046750217) (lf 7046750217)) (node (lf 59928551661581) (lf 9298140903429819285568) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 828739301008506892) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537246853) (lf 3506553) (lf 127556637229126) (lf 10537246853)) (node (lf 133603213615283) (lf 7084387479601361141788) (lf 133603213615283) (lf 133603213615283)) (node (lf 1549304248486510664) (lf 1080983765390327898) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781975) (lf 972875381952888852) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 11677491246) (lf 14429642887) (lf 14429642887)) (node (lf 12416639157) (lf 9298086850338686091310) (lf 12416639157) (lf 12416639157)) (node (lf 141302345474265) (lf 882810542673657912) (lf 141302345474265) (lf 141302345474265)) (node (lf 2105591) (lf 491556) (lf 2105591) (lf 2105591))) (node (node (lf 1319067) (lf 1080976071694614604) (lf 1319067) (lf 1319067)) (node (lf 11953940561512800755778) (lf 1008906378532159542) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1908841) (lf 747672307484622856) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1062940778772791334) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3178841) (lf 972886377069330492) (lf 4764803079)) (node (lf 12550791339) (lf 8265006115321614434320) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 14362001480) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 9002758782482003574796) (lf 16175194349) (lf 16175194349))) (node (node (lf 11745222791) (lf 3539327) (lf 127557442535506) (lf 11745222791)) (node (lf 64324987412501) (lf 918820090991411228) (lf 64324987412501) (lf 64324987412501)) (node (lf 9224371956933029675210) (lf 105012755857420) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 1062957271447273492) (lf 8389615731) (lf 8389615731))) (node (node (lf 1946378259) (lf 13087719478) (lf 1946378259) (lf 1946378259)) (node (lf 138001260109979) (lf 7084387492795500675124) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 990899682979577924) (lf 1925349) (lf 1925349)) (node (lf 8658067553) (lf 1044946171204288548) (lf 8658067553) (lf 8658067553))) (node (node (lf 4362346525) (lf 16107462768) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821732469624815622) (lf 105565599039546) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449976939) (lf 91268592222216) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 8560280133385698639910) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4899086345) (lf 3490145) (lf 990910671452045372) (lf 4899086345)) (node (lf 11745452199) (lf 131951059927056) (lf 11745452199) (lf 11745452199)) (node (lf 12470404365078690807826) (lf 117661435084876) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880275) (lf 8707745985290935238668) (lf 16577880275) (lf 16577880275))) (node (node (lf 1204243) (lf 981874338628845584) (lf 9003056064037875679324) (lf 1204243)) (node (lf 134152768102578) (lf 138548935098396) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839492374438441861196) (lf 91265840758804) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727731888189) (lf 765703198936973348) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810909) (lf 981883680853655604) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852597349) (lf 14967046232) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 6567806593440074252326) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 1080987068958376032) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 12483231802) (lf 57729259986953) (lf 57729259986953)) (node (lf 68727060930661) (lf 882780298319200264) (lf 68727060930661) (lf 68727060930661)) (node (lf 3506487) (lf 828760191998033970) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 12348522552) (lf 1204357)) (node (lf 127005875364007) (lf 783705504831881232) (lf 127005875364007) (lf 127005875364007)) (node (lf 8634004080183119200394) (lf 9298077853035035983936) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584211051) (lf 8560262102494514708488) (lf 7584211051) (lf 7584211051))) (node (node (lf 42333143965709) (lf 3506545) (lf 8560235113882099269700) (lf 42333143965709)) (node (lf 30240126951443) (lf 7084360458003596869660) (lf 30240126951443) (lf 30240126951443)) (node (lf 135804116066455) (lf 14362280022) (lf 135804116066455) (lf 135804116066455)) (node (lf 134706416615604) (lf 118753161674772) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1243022086335799300) (lf 963877533110681628) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 1515577) (lf 8265006131814288850990) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 801731999512805414) (lf 778319) (lf 778319)) (node (lf 1139548161054703836) (lf 1044932977064558628) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 120957017759884) (lf 1335368) (lf 120957017759884) (lf 120957017759884)) (node (lf 17248559289) (lf 9298167918430513791028) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 7969624018563054534664) (lf 6912794663) (lf 6912794663)) (node (lf 3522833) (lf 828753594928267302) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 8707908139066776682552) (lf 2483101701)) (node (lf 7046897673) (lf 100065222246416) (lf 7046897673) (lf 7046897673)) (node (lf 112713566560397) (lf 1080969471739166784) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911023) (lf 9395535884) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3375485) (lf 8560280150977884684358) (lf 1171471)) (node (lf 8929043885775664726162) (lf 8855274910680699322396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 1135039055815180400) (lf 1794139) (lf 1794139)) (node (lf 70926621122649) (lf 1044936275599491092) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 14564139159) (lf 819754099167117364) (lf 14564139159) (lf 14564139159)) (node (lf 1531963) (lf 11677925422) (lf 1531963) (lf 1531963)) (node (lf 1013431976714764448) (lf 107764957872188) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056439) (lf 129749620326436) (lf 2056439) (lf 2056439))) (node (node (lf 1826977) (lf 13826023502) (lf 1826977) (lf 1826977)) (node (lf 11953940561512599404548) (lf 918834387595395126) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 66528037642313) (lf 882780298319003656) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 8707745999584586399782) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 945866977925742652) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 9664266256) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12322920488879339945998) (lf 983112) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 101164465455116) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 1597475) (lf 127557845188696) (lf 1187857)) (node (lf 64325255864357) (lf 981870486714122268) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956382669815962) (lf 882810539720867852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 13556596756) (lf 8255135803) (lf 8255135803))) (node (node (lf 3959644179) (lf 1008913531129298998) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078618) (lf 8264979113515059462196) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925351) (lf 1098986074036666436) (lf 1925351) (lf 1925351)) (node (lf 8658034753) (lf 14764703780) (lf 8658034753) (lf 8658034753))) (node (node (lf 6510092321) (lf 16912769148) (lf 6510092321) (lf 6510092321)) (node (lf 127007486173319) (lf 918836583665827898) (lf 127007486173319) (lf 127007486173319)) (node (lf 16040960235) (lf 8707610875103090622472) (lf 16040960235) (lf 16040960235)) (node (lf 3522863) (lf 9003056034351061729318) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3228003) (lf 1098999263142838332) (lf 1138699)) (node (lf 16040452263) (lf 981863891657768976) (lf 16040452263) (lf 16040452263)) (node (lf 1089990970954113218) (lf 13691191372) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 8707773006888699510796) (lf 16309182643) (lf 16309182643))) (node (node (lf 3422740499) (lf 89619862323216) (lf 3422740499) (lf 3422740499)) (node (lf 1499191) (lf 1080949680529866780) (lf 1499191) (lf 1499191)) (node (lf 123709890977949) (lf 107764957872148) (lf 123709890977949) (lf 123709890977949)) (node (lf 68726792364093) (lf 909818389160312868) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 51129237020685) (lf 105564055601216) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 7600977391653600460852) (lf 532543) (lf 532543)) (node (lf 7315693637) (lf 15570821224) (lf 7315693637) (lf 7315693637)) (node (lf 3293443) (lf 7453250308979743342630) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1135039058432458864) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 9298167921729048674362) (lf 57730333745161) (lf 57730333745161)) (node (lf 13429788193594314408012) (lf 972852292208787464) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3440955) (lf 11945869362) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204359) (lf 3162439) (lf 107764488110136) (lf 1204359)) (node (lf 1035923583015338118) (lf 9297942718657935556624) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 9298086860234290741312) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449960527) (lf 9003056017858387312648) (lf 7449960527) (lf 7449960527))) (node (node (lf 9887797112474236461060) (lf 3277173) (lf 8707908145663846449220) (lf 9887797112474236461060)) (node (lf 63225878470707) (lf 98966515908636) (lf 63225878470707) (lf 63225878470707)) (node (lf 9076798002144061472918) (lf 14630715482) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147507) (lf 91263491948564) (lf 8121147507) (lf 8121147507))) (node (node (lf 5838921751) (lf 1008913529384468508) (lf 5838921751) (lf 5838921751)) (node (lf 4362543159) (lf 11677532206) (lf 4362543159) (lf 4362543159)) (node (lf 1827023) (lf 882810541734133802) (lf 1827023) (lf 1827023)) (node (lf 1056879) (lf 882806686598234148) (lf 1056879) (lf 1056879))) (node (node (lf 778273) (lf 131954482479176) (lf 778273) (lf 778273)) (node (lf 581699) (lf 7527136373262611120182) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 801715503818244104) (lf 15638257863) (lf 15638257863)) (node (lf 3277077) (lf 8707691956389057855526) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 13153894460) (lf 4630618117)) (node (lf 1333122668064702472) (lf 7084387473004291375120) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 130306960629957) (lf 13690830920) (lf 130306960629957) (lf 130306960629957)) (node (lf 62129856946281) (lf 6272640659568023879692) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3154239495) (lf 3506557) (lf 120959835799626) (lf 3154239495)) (node (lf 33538930286643) (lf 7600923335263932383260) (lf 33538930286643) (lf 33538930286643)) (node (lf 104576584825608357357895706) (lf 105012487749640) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66527500640313) (lf 115454224334868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14564139145) (lf 13087703092) (lf 14564139145) (lf 14564139145)) (node (lf 67624059232299) (lf 1008901982096457774) (lf 67624059232299) (lf 67624059232299)) (node (lf 843877) (lf 115461539381308) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 972885277557686308) (lf 2023663) (lf 2023663))) (node (node (lf 1826971) (lf 1008919579315667022) (lf 1826971) (lf 1826971)) (node (lf 1026932878448541828) (lf 131953610063926) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487820872) (lf 972852292208590856) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424553) (lf 8707773021182350671910) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 1098989367538040892) (lf 13355835527)) (node (lf 15839084684) (lf 1134986279256653840) (lf 15839084684) (lf 15839084684)) (node (lf 113813078204559) (lf 1008926169741606984) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679251) (lf 9395732492) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 819744752043212816) (lf 129757136912476) (lf 1224996691971784716)) (node (lf 64325524299797) (lf 1134992876326420508) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555816989) (lf 14966423564) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 14764703764) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537361547) (lf 864793393975787578) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 7527136372163099492404) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 13556768842) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 972892974139195428) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813469) (lf 1080981569252753494) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 102262635036730) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040943819) (lf 8560054936911655288840) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 1044928579018129450) (lf 3309875) (lf 3309875)))) (node (node (node (lf 9597722763) (lf 3539303) (lf 111063828348996) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1080943083460100112) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056095482002) (lf 1008918474770874444) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867109) (lf 127552744914956) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161207443) (lf 810737553593761820) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 7084360467899201519662) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218701) (lf 1826836) (lf 139103322218701) (lf 139103322218701)) (node (lf 114852675792889672121417788) (lf 1062940778772611108) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127537679366701088780) (lf 13087801408) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 8855355988668131672116) (lf 1581247) (lf 1581247)) (node (lf 6778560549) (lf 15838576735) (lf 6778560549) (lf 6778560549)) (node (lf 3383707) (lf 8560054953404329705510) (lf 3383707) (lf 3383707))) (node (node (lf 6778429477) (lf 6715317483540607893520) (lf 6778429477) (lf 6778429477)) (node (lf 50033081294923) (lf 918839882200711232) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177963) (lf 7305793433487435923464) (lf 16175177963) (lf 16175177963)) (node (lf 3277117) (lf 107764085456946) (lf 3277117) (lf 3277117)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 120958225186866) (lf 286725)) (node (lf 6912598055) (lf 85771570872336) (lf 6912598055) (lf 6912598055)) (node (lf 99740291233316286277107722) (lf 1080969471201968192) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16980517101) (lf 115457848393736) (lf 16980517101) (lf 16980517101))) (node (node (lf 13624270987) (lf 3342701) (lf 115461874925636) (lf 13624270987)) (node (lf 1581201) (lf 95667980976156) (lf 1581201) (lf 1581201)) (node (lf 119311441748167) (lf 13825409102) (lf 119311441748167) (lf 119311441748167)) (node (lf 13724936101522781798452) (lf 8707854071681992327180) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 29139004465171) (lf 864776894858919964) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669479) (lf 100067235512366) (lf 135802102669479) (lf 135802102669479)) (node (lf 1008927827197264028) (lf 12818284580) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 141304224719085) (lf 972870983906312228) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 121506572230797) (lf 1008911876090257472) (lf 121506572230797) (lf 121506572230797)) (node (lf 70922862567457) (lf 119858847760436) (lf 70922862567457) (lf 70922862567457)) (node (lf 15906676933) (lf 1098993770618060882) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 7231925408891845099558) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3424585) (lf 118759604551736) (lf 1597579)) (node (lf 7046750245) (lf 7600869285471334072336) (lf 7046750245) (lf 7046750245)) (node (lf 59928551710733) (lf 12885884992) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194347) (lf 9395404812) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537279629) (lf 3424633) (lf 115462009143366) (lf 10537279629)) (node (lf 100617462112403) (lf 100066027552796) (lf 100617462112403) (lf 100617462112403)) (node (lf 66526426882121) (lf 16107110512) (lf 66526426882121) (lf 66526426882121)) (node (lf 7986667575) (lf 1062940778772611092) (lf 7986667575) (lf 7986667575))) (node (node (lf 12282159251) (lf 878301994572759086) (lf 12282159251) (lf 12282159251)) (node (lf 8120639541) (lf 918829989548884014) (lf 8120639541) (lf 8120639541)) (node (lf 106390194929471084095537184) (lf 12819251250) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 909407) (lf 1098979471933243428) (lf 909407) (lf 909407))) (node (node (lf 778263) (lf 963882481382768716) (lf 778263) (lf 778263)) (node (lf 1663171) (lf 9298023804341949300790) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1044909887320129544) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 972868784883204134) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 1098986069003108412) (lf 13221568645)) (node (lf 10994736881380318601250) (lf 9297996761853464100880) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1062962225558880396) (lf 1135019264605519944) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1657395039200723048) (lf 91268860657676) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892722831) (lf 3441023) (lf 9003074068540780544074) (lf 13892722831)) (node (lf 64325524299827) (lf 8855301932278463594524) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733373595) (lf 945860934235734024) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445145505848) (lf 909834881834975252) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 972878685320429704) (lf 837769597188259894) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 94905178124558541550600218) (lf 7527091336166825705524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 13154115652) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 1044943972181000228) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627507527822) (lf 15033720928) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768226848834) (lf 864793387868880954) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16108036326) (lf 6272640657369000624136) (lf 16108036326) (lf 16108036326)) (node (lf 3260715) (lf 134151559610406) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3408225) (lf 15838576700) (lf 1122313)) (node (lf 11142328850567594852390) (lf 117657408552976) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 1135039055815114824) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 7969876222341210996748) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 918823943845543952) (lf 9003074072938827055186) (lf 9731940489)) (node (lf 134702591025331) (lf 123155772080156) (lf 134702591025331) (lf 134702591025331)) (node (lf 53332555702301) (lf 1062972117002059788) (lf 53332555702301) (lf 53332555702301)) (node (lf 9298289549712696230074) (lf 1044953867785797652) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12550627467) (lf 13087752250) (lf 12550627467) (lf 12550627467)) (node (lf 35738221977629) (lf 918833285130944564) (lf 35738221977629) (lf 35738221977629)) (node (lf 8929278100447367282850) (lf 14966997074) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17248821441) (lf 1098999263142838308) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813457) (lf 119854821228611) (lf 15100813457) (lf 15100813457)) (node (lf 40136939708425) (lf 117660227125306) (lf 40136939708425) (lf 40136939708425)) (node (lf 9224444023324234301610) (lf 101164197019656) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408183) (lf 127554758180906) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9002983983354093436978) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 702640714760290320) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410416439435) (lf 8043699256020504772672) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980484301) (lf 129751499767816) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 3441009) (lf 129755526299716) (lf 7453250302387237781643)) (node (lf 131954281660560) (lf 9297942725255005323292) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441649815) (lf 119861129461846) (lf 119311441649815) (lf 119311441649815)) (node (lf 138554908754148) (lf 4026826772) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1243022086335799314) (lf 10940022812) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 9076653869361651925142) (lf 864786790799114286) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 778276) (lf 794719) (lf 794719)) (node (lf 1153060609606975724) (lf 11945787428) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 120957017759898) (lf 1135012670153392192) (lf 120957017759898) (lf 120957017759898)) (node (lf 11806492703664705601568) (lf 138550545711156) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 630578718649188360) (lf 7449944167) (lf 7449944167)) (node (lf 3440913) (lf 8560090982201348735014) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1089541) (lf 3260747) (lf 134152767569976) (lf 1089541)) (node (lf 3825508361) (lf 9297969740255699828752) (lf 3825508361) (lf 3825508361)) (node (lf 59929625468941) (lf 8855446067257749012544) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 76969840771084) (lf 16040943823) (lf 16040943823))) (node (node (lf 13758472325) (lf 3539321) (lf 129755660517446) (lf 13758472325)) (node (lf 133603213631667) (lf 837755297430192156) (lf 133603213631667) (lf 133603213631667)) (node (lf 1549304248956297288) (lf 1080987063925211232) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 16577781943) (lf 1044932977064558612) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 13087653934) (lf 14429905047) (lf 14429905047)) (node (lf 12953526455) (lf 117659421818926) (lf 12953526455) (lf 12953526455)) (node (lf 123709890961569) (lf 12819300408) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105583) (lf 118753161871396) (lf 2105583) (lf 2105583))) (node (node (lf 1319063) (lf 112161125761100) (lf 1319063) (lf 1319063)) (node (lf 11953832472922519257092) (lf 1080963973643829302) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7584161895) (lf 765686706262540296) (lf 7584161895) (lf 7584161895)) (node (lf 3490079) (lf 1098969576328626214) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3211609) (lf 1044943972181000252) (lf 4765048839)) (node (lf 15772016811) (lf 864770301345923088) (lf 15772016811) (lf 15772016811)) (node (lf 61028197556295) (lf 14630469704) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194345) (lf 765688906493804556) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892706439) (lf 102265520676922) (lf 129756465823826) (lf 13892706439)) (node (lf 33538930286629) (lf 927827290380369948) (lf 33538930286629) (lf 33538930286629)) (node (lf 8191345281055680184474) (lf 860280996711710732) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 1098986069003108372) (lf 8389615723) (lf 8389615723))) (node (node (lf 1946378251) (lf 963870386754863158) (lf 1946378251) (lf 1946378251)) (node (lf 138001260044443) (lf 837768491569725492) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990885) (lf 1044942878508122180) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 1062960569982205988) (lf 8658067521) (lf 8658067521))) (node (node (lf 6509830173) (lf 16107044931) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 8265006138411358617658) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742795) (lf 7969741112153366380552) (lf 7315742795) (lf 7315742795)) (node (lf 3440943) (lf 8707854085975643488294) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9731907719) (lf 3514795) (lf 1044953867785797692) (lf 9731907719)) (node (lf 11745452175) (lf 9664659472) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 119860458373196) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577880243) (lf 108861046964236) (lf 16577880243) (lf 16577880243))) (node (node (lf 1543675923) (lf 981891930814890000) (lf 9003074085033454960744) (lf 1543675923)) (node (lf 134152768102578) (lf 9298122869240100470812) (lf 134152768102578) (lf 134152768102578)) (node (lf 12839366271999406604316) (lf 105014769303572) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366109) (lf 801731996492808228) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1286173) (lf 1080966176089964602) (lf 1286173) (lf 1286173)) (node (lf 11658900736126696767540) (lf 1008905279020531764) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7047258181) (lf 14764728412) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 6789167522324991524902) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 123158389522528) (lf 319523) (lf 319523)) (node (lf 57730333745221) (lf 138550948364346) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930637) (lf 891787497708158984) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522871) (lf 101167015591986) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3260741) (lf 972878680487854136) (lf 1335429)) (node (lf 127005338427527) (lf 95667175669776) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058123378647646346) (lf 113262583201856) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211047) (lf 8560280116893024223240) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887580933094851559428) (lf 3539313) (lf 8560262135479863541828) (lf 9887580933094851559428)) (node (lf 63225610018867) (lf 810733699665920028) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798002144061571270) (lf 138552827412566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135041812513980596) (lf 127550328438804) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1237015) (lf 981874339434151964) (lf 1237015) (lf 1237015)) (node (lf 35737953558581) (lf 864786794020339758) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 12819152934) (lf 1843423) (lf 1843423)) (node (lf 1153060609204256988) (lf 1062947375842476068) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 270363) (lf 1597512) (lf 270363) (lf 270363)) (node (lf 1153027620231119008) (lf 9298239976024551850036) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118569510) (lf 8117197971152999383048) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3178773) (lf 7231952430489609371686) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 9003056044246666379320) (lf 4630585349)) (node (lf 1333122668064718884) (lf 8264961079325340647440) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 130306960629963) (lf 9298239982621621616704) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040714415) (lf 1044912086343516172) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973579) (lf 3391869) (lf 9003056051943247773766) (lf 1140973579)) (node (lf 8929061900174174208146) (lf 837755300651417628) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51133398278219) (lf 105012487421960) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077785) (lf 107756703416340) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12416458889) (lf 837768497676632116) (lf 12416458889) (lf 12416458889)) (node (lf 33539064487979) (lf 138550143057966) (lf 33539064487979) (lf 33539064487979)) (node (lf 9445746397716005191840) (lf 1564732) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 134148203708452) (lf 2056431) (lf 2056431))) (node (node (lf 1269911) (lf 963883583041880142) (lf 1269911) (lf 1269911)) (node (lf 125907840311429) (lf 927841586850152502) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121098345) (lf 909801896485879816) (lf 8121098345) (lf 8121098345)) (node (lf 3309861) (lf 9002893904764476096550) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208302727) (lf 3473755) (lf 990902974870536252) (lf 11208302727)) (node (lf 1400973) (lf 963849490866438160) (lf 1400973) (lf 1400973)) (node (lf 12322920488879339913230) (lf 16912449608) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1153054011731837160) (lf 8560117989505461846028) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035172900632860393480) (lf 123156241842243) (lf 129756868477016) (lf 10035172900632860393480)) (node (lf 64325255864341) (lf 1008892084880998428) (lf 64325255864341) (lf 64325255864341)) (node (lf 1810525) (lf 1004410478438940684) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 1062960569982205972) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644171) (lf 1080963977066709046) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998013082) (lf 8855274923874838855732) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1990887) (lf 13288333382) (lf 1990887) (lf 1990887)) (node (lf 8657969249) (lf 15570108452) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319069) (lf 16913031292) (lf 1319069) (lf 1319069)) (node (lf 127008023044231) (lf 12482838586) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 9002758780282980319240) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 101166478721066) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885787659) (lf 3260771) (lf 1062977062656868412) (lf 2885787659)) (node (lf 16040452239) (lf 8855446040869469945872) (lf 16040452239) (lf 16040452239)) (node (lf 981902380672499858) (lf 138552156323916) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 115458116829196) (lf 2007157) (lf 2007157))) (node (node (lf 5570256915) (lf 1134996725959720976) (lf 5570256915) (lf 5570256915)) (node (lf 93694038668630720082395158) (lf 9298239962830412316700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 139103053766861) (lf 111063492804628) (lf 139103053766861) (lf 139103053766861)) (node (lf 114852675792889672658419804) (lf 11140382756) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 51131384569877) (lf 918839888039215168) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 112162266251316) (lf 516155) (lf 516155)) (node (lf 7315693605) (lf 15570108511) (lf 7315693605) (lf 7315693605)) (node (lf 3318163) (lf 93469628776486) (lf 3318163) (lf 3318163))) (node (node (lf 1400995) (lf 138549404860536) (lf 1400995) (lf 1400995)) (node (lf 12101532535098123534344) (lf 1080966173204283450) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 13429788191944845590604) (lf 990866690986704904) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3522875) (lf 990889780730888242) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3211591) (lf 8560172056890246201400) (lf 1335431)) (node (lf 1035927981061849222) (lf 6862999522521609830416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928551710789) (lf 117660629778496) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960495) (lf 76968230027276) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731940491) (lf 3309941) (lf 9003056050843736145988) (lf 9731940491)) (node (lf 92484965266054652776169490) (lf 8264952078723155656732) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9076798001593970114710) (lf 138553095848026) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147479) (lf 882796790993436692) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237139) (lf 1080953531236483100) (lf 1237139) (lf 1237139)) (node (lf 66524816023607) (lf 1008901980485648430) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843297) (lf 12819185706) (lf 1843297) (lf 1843297)) (node (lf 1056863) (lf 12348489764) (lf 1056863) (lf 1056863))) (node (node (lf 221207) (lf 138549404860488) (lf 221207) (lf 221207)) (node (lf 614467) (lf 7600923349557583544374) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 74770817384456) (lf 15638257831) (lf 15638257831)) (node (lf 3293461) (lf 9002839861568947552294) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 972885277557686332) (lf 2483200005)) (node (lf 1400875) (lf 837748700360425488) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 963882476215304264) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161132323242088) (lf 6567788564747913576460) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5301985295) (lf 3539325) (lf 127556905664586) (lf 5301985295)) (node (lf 31339638579237) (lf 105563585773596) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510733439179) (lf 882810539452432392) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950943320) (lf 118753161871380) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 101165808402568) (lf 963869287243235380) (lf 101165808402568) (lf 101165808402568)) (node (lf 32439015923739) (lf 1080959576134516782) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 127556167467068) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 1044942872669356068) (lf 2023615) (lf 2023615))) (node (node (lf 1237135) (lf 1080977171206242382) (lf 1237135) (lf 1237135)) (node (lf 125357547602052) (lf 12214796342) (lf 125357547602052) (lf 125357547602052)) (node (lf 131957033582820) (lf 990866690986508296) (lf 131957033582820) (lf 131957033582820)) (node (lf 3457321) (lf 118758396592166) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 14093533244) (lf 11208417415)) (node (lf 1433647) (lf 112159850332176) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 1080987063388209224) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7852679219) (lf 1044912086343712780) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 134155183489116) (lf 1224996691971784712)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 68725718605901) (lf 945860934504169484) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315739) (lf 15570108436) (lf 16846315739) (lf 16846315739))) (node (node (lf 12550643867) (lf 102265520717882) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 105565196386356) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 14966931530) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 990910671452045348) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319057) (lf 1008926174237950042) (lf 1319057) (lf 1319057)) (node (lf 1035945575395639430) (lf 1135009369000837178) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 7453286321284087955464) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 107763548586026) (lf 3326259) (lf 3326259)))) (node (node (node (lf 10403029131) (lf 3211625) (lf 7969903274725300846660) (lf 10403029131)) (node (lf 1581231) (lf 1134986279257047056) (lf 1581231) (lf 1581231)) (node (lf 1761367) (lf 9298167931624653324364) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 129751768203276) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013756563) (lf 819744752848519196) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 810743595270570030) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709890863261) (lf 129755190755348) (lf 123709890863261) (lf 123709890863261)) (node (lf 114852675792886373586534460) (lf 1098969576328445988) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 85837127663781805736280084) (lf 963875884313002048) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 9298077846437966217268) (lf 1564859) (lf 1564859)) (node (lf 15906709733) (lf 15839518828) (lf 15906709733) (lf 15906709733)) (node (lf 3457287) (lf 8707628905994274553894) (lf 3457287) (lf 3457287))) (node (node (lf 10773348927598900822020) (lf 6862891436130552741904) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979639883) (lf 927847081589669952) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484331) (lf 107761266884616) (lf 16980484331) (lf 16980484331)) (node (lf 3326269) (lf 7969876243231931924530) (lf 3326269) (lf 3326269)))))))
set_option maxRecDepth 524288 in
private def p33626 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37da91bc39b008204448f883b288f319d423c523582ba02840c552338eba181c38752318a3643ec91086ad093911e60818478a45f143c3ad8527230a0e3a751c3a70bca159a724cea31c9205cc7d443c180920f021aac37f06a948b60d681b7027d48ae2e880770a92092443d87cb90021f2a914d219244f075c0db818ea44b4874910522382ce0d5a910c057043d487e28c851b08e948762d385a30e89486e1268352854307cc150521983ae04fa5f6caeb17da0d7461352178dba0d528bcc75d22f10e5e3b08396a42b0ea423c521382460c42908c1f50b3e086a907c37d03c20e5a88dc0b906f2186c3ab918f0c8e1f3688d87cca41b02e4135435786fe0d5a905c37f0dba0d5a743c15f032139d63a4867f0df539b60f88077048918c631a86310acd39a624084ac8a771d8c29d4e639cc639b4734841f1d0d39b67318e75083a39b2904c3f30ade0eca73ac4231cc739d473984291cc5481e3e18780a40b049424d509b884a108484d5203807a47ea900c1ad036e05028ffc37f0cce19ac1a951fd83e201ec12551fb8aea0ed240cc863103147e6079803f05be44e48fbd131022147d6431879ea3e719543278744a3e3206c3d0c8010f4147be2aa85570dcd21b63ad835d06ee219443688c310de1fc4405917b21e20a4418a82eca1f716a487d42178e761cdc10b827c88c7145c0638462a3db0df43b381e9072d47ae3b38538a3d31d8438951e78c360dec05c8268a3cb1914446c8b7117222328f1c74f0719478628787570a51477e2b9803522b147762b986f10bed476e2bb85d103e201dc0ff824923b31f0c3d851d78cbe03c408882a123ab1f5c3cb51cf8ece473a8e9c27d010e034420a51d180f609223ebc8b10fad473e28b81e90a7547360ef91cb818e03aa0a4c149211e15e487241498ae615d48484145828a06bc0a4447d820611f217dc37905f545fe1ba917ea39300dc1d8421d83ea018c13a821ca38f0bfc87d51c5a11210b473c51c38106104a8e0c16102ba104a8dfc51b220600b40ad81c6a37b200c8ddc8c30f9946e60d981c501d546de43387a591721e928dac1e1236704940a3517d8d4245f28d8d11b106946be36c86d70acd46b62ee8638a35707d410e51a98106105287dc1f521f5469e8d2908f232641f28d2d1a50842107c73f51a5a18210b473851a3844a3d228d0c2251eb1467e6ff8e0f083e38128cec37d072d466e2c085c0a333068406e51978db613ec389519582a612f28c9c427083e39928c8c61b0c8d463e30d820304d5445628e80d1222946360418416a317462c847842b1cfd462e214842f1cc9462673d90dd085a422a8c3c50f03aa45fc29491859016460e437886ca3030de418e917f83aa0e428bec3790406186c13581a505f945ee36a8159068945e63138744a2ef14641bf86e50e8945d633a81030569065633286948327064c0d68194a2bf15248af85f6a2e70b348b8c0f102250f362ca804f079945be0ef80eaa2db02242ad85590aaa09540b1802ca2d71b743a2516991061eca8b3c6ef085e17da8b2c76d1021458e2f991618a92457e44088b110e54576377868683ff07b401d81fea2b7173c2f9515983da455e16d81fea2ab17442f951538de214fa8a8c1d70285453e1d8914d8bee452e40a88839146220a8a4c2db228f1bc434347738ee6227434351458d6204bc187514383da07fa415c82b116220428a0c01b002601ca89fc02700260efa89ec57900820ed21e0c43f078144ee0798112a27315ec16f81fea26f1ac4097849a8f5b073c0d585270f5a230c4325135874219740798470a267044c898c7b50f3b22243ce512f905622c43c043bd80920ef204ec175085e0272896c6c722571f9446188a4a24f1b6c26845f98a2e14ea2fac3a7224d14fe2fc853f0be944a62e784230bed449e2f2808d082944962b386390cce1d1288ac63708c51c5e28e863708cd0eee1d183ba8e2b1c543958716801300240019114a247048c196813ea2431474231511fa202071a88ec7290c8e230488dc8c311154466458882a903b0e8c1e0476d8eda2072418c3a310611f0e45887c2800f001c00185d10491445e09281c690871dcc421487f887a0f023b7c76f10fd1f6e3b987da903f1dbc40f51158b9e1012889c2571e0944461d183bea21f1ddc3e4510d8bee442e41588b1110144263a58646906316241e047778eee20c23ecc7d90f8b228c3e2510781c24416435879191261e42881c129025a00b2093c12b024e00b2880c121023e00b287fc6db02c2134287ec0b901bd43ee031821e8efb1fc446188b4871f0dd41c7477b8c361d5c28880b903a614a4432886b0efa1dec4298791112212f406e84270c891a66042826f04a91a4e34c854f0d2543e6191832706322e927f7c1af036e06427f6c15d02c2105a168c3a707460b4482d8f0b885a40ea168c42708424112160c1b10372064215fc2d105823fb215ecfef057e0af41678f0e857f3fd415f8f2c85830b0479b82bf1ff50b4678582d1057a0b3c78c4ff38e661cac0af835485830b0416a8f0c9fdb3fb4785cff3058e0b6c7854ff39e4e0b0c7f94fed9e363fb4165901a9fdf3fbc78f82c3202943de02d805f038d43ce02490f2875f0e6c1d750f5a1ea43dc01880351c3d43de87a8d9b0076362287ac033007200fc6c550f3886a0f02878c1d50719) (ReplayFast.packedGroup 6 0x1c8c1a352958f26202a943c501250d4a4e3ad838ea4d71d6c9355291828a048c199528f8b021712946c8910c8d46de0c091b70a51225e4068896a517079c29c5289a50214aa943c1dd0a714a169098072a50714a4940d18311291e563ca80dea4ff1894135527d81be1e5432347a78f221e9a93dc843102d49e62108f3aa4ef1bf493ac89910cd49ce8fe9271a20a037a937c1e30bf149b60ee85f8a4d70e3c925c80b230614a2918c8190ef148ae3e5877ea44b112c22384090a11486e43a8864a427014c02a81c6a41b1dd43bc52098b3a480e2bf85c0a20f441c8fe51fb835621e28fcc0dd0c8a1e563ca8896a3d715fc91c51e38c56195a8ebc6d11145474e05d80dea3a31d342748526a39322443225195820619d415b518b8df615cc37e511f814a447a8c4c1f124551eb628787aca29f0e6c8a7477b89b21dea8c3c1f5246146061c09212a2fb07d4912517983e6475a8b9c3a723a5459e190917ca2bb00cc088409d807202728acc57322b945262bd9148a27315cc8b350fd86ea461a878d18b2311426e28c924a919b109c84d48cb885a480a464c0372411231e36c9178918b0dec90648c38706486a460c51723d522e61ba91e2916f07b48fc48b3873647ea458c39b239122a62e991d0914714448ca489d807e44e2449c57b22b121be3ad918090c701048b9429f83e60a7a1c8c375072109a61bd8268848f07c4123424b83e2092a124c1f1049121660e890fc8a53143c29443c7873a0f1a17ec37905f909ae1bd826a84cb0dec1324405873e101217cc37905f10bde1bc82f686870ddc1a1426786f6099a122c1f104890a8e0f982a2901f0dd4878438d86ea0e321c5c37507150e261ba838887630e6c1d843ad87360eb21dac39b076911be1d0846e87930e741e443cb873a0f2a1e7c39d079d11ae1d0846a88db0e8423644bd8a2212f222ac51508a912e628884b8901b203c40647f7901e1fda3f7c80f0fdd1f5640787d48f2b203c3ca41ab90de06aa3d4c86f0f5120ee437883a900321bc42c479390de1e4a007c801001d1ffe40087fe8f7320043dc478990021e223efc8010fbd1dd643187748f0f218c3c3484590c62112028c89300a1224644988909073224c41c4829912620a23e8c8930fa11efe44987be8fc722a43f1484991522122413c8a9104d226645c88b690ab22e442a47f391721fca43ac8c310e9214e4618852906b230c41a47f191861fc23f2c8c30fc92226444889c90c322244304851911221423fec8890ff9217e451885e905b228c41647fb91461fea3c1c8a30f05213e459884e8f5f22c43d7476b91621daa41ec8b110791ca6464872890fb2334394487b918a1ca243cc8cb0e5121de463872890eb230439446639132198a2cbc87d0b2d152643b854890e721d42a447af90e615223bfc87b0a911de643c854883571ebc0d540518efe0142007c779001d1dd63ba800e8ee31dc4007476b8ed6003a8abc1ed0ae6455a1a2c37706890d1e1bb83468977144425d44858a261212229c51508a5116628a845888af145422b4403873e100a203c39f080d10061cf840088e30e8423845278a1e149a291c50f0a451496287852490ff0e8c43f524f83aa493a921c37f24850efe1d183bea24f1464893453b8a2e14ea1cbc37d072d48860fa922087830e8c1e052058a364812751c1f71d45485e1bf9216a41f0cc490751c78b52471a8fec1d323c145fe3ad917e842f174c8fe40cd819a085a8e0c3a72381470e1d391c288fb19d423e518d874e463289ec39b227949a62bb81fea2f70ddc8bd51a9874e46a21e6c39d07990ef61d183bca1ff13ec87f427d870609f2233c51d08cd43ce1d390f2899b146426643b987460ee220cc3a70831104e1d3841288230e9c20844618a3a118222fc51d08bd119628e8464861b0e04186431187020c42189c381062511d61d4847486b30dfc1ac435386fe0d4a1a8c37f06a1087e0fa821e843707d410d422183ea088234cc1f70d310ac60fc82b0856b07e415a4477875211da10cc1f504310f7e1d283de893f146c24f449d8a36127224dc51b09350c2e1c0830a861f0e0418742b983f20ae2159c1f905650ade0fc82b684ab07dc12a43e1874a0f821eec3a507b90f661d283d887b70e941ed4415874e105220bc3a7082d11ee1d4847a892f146c24b44998a36126229bc5170a6d135628c84d489a3146426844cf8a32133a269c51909a53fb61d38fec8a6b145c29a45338a2e14ca29cc5170a71495e1d29256a43f0ea490f51378a3644da8bac1f922e945161c09144843b16a410e526780820eca932c11324c747c41d952618aae1a423dec8a90f7948c609292310281212e437884a8fd322a43f4525f82be062a92ec819113d496e07892368f3f218c3cf8114a4b347d444f487f8b0e21fa92bc0630b520f8292ac1f90dba1b5c15c511f83be027c071911ea4a70334064802c87670e6c1d952518ab200848d5524f8a1e1d6c2934479875211e2926c15102fd492e0b492498182071a923c57f0b891eae40787aaa45f0754917524583be04fa921c6dd06a514ae287852a877f011c1df52418a36145c259523f8b3e171291ec6290c4e159a91dc38102460c2a6d3c869114f22a44534d979bf236640b98da69b1f363c6cb817702f236226cbcda502e6365a91cc59f0b81363e6cf8d8f02ea)) (q (ReplayFast.packedGroup 6 0x341a679c2bb28960b0c1648cf2a89b4f6465e544ba88a34ac11993d9197151262f587aea88f0dfc1c083830432007415c8557043551161bf838107060acc15885572883007411053f386fe0e046aa93f31a493506a228d4107da5102a22d42b19830f941f98cc08103020412a544380ee0262a20d3d9197d33069ec8cc0a87f0dfc1c1943d8bca023412a542d9a2e0e041c1942d0a96086aa1dc5d10f5d50e6a138d16a86f004440e54358ba61012a19c035006633aaa16d42d1a2d457692c915c9047210c41154318a2a02fc0d5542f908a1edaa16c381070620740088218a8570e041c194298b52018c110542787020e0c90854258bb24632a11c01b01654f7e1da93df103550862b8804307de4cdc8a145918b220f1aa0fc4bf23195076243941b80b20f7aa0cc07b0ba6101aa0bc079013550561ae836b17dd504e15d9142a82316241e0540f8cd21a3aa06c03f0221502e2c183b8a8130dfc1c09407820619d415c54058bb21842a01c047103950062c183bca7ff220c2f853fd8f0602629fdc44110394fe6001800504961f6415153f78cbe03c43ee831f27eb044492c8684a7e719ac1594b5986ba2d629f8c07701351a5e37486968f071e0c3d94a93952a2a4c1af8aa2a7df1adc5c653ed8b0e10f41dc53eb8b3a0f7a9f4c66101f211ba9f3c589077d4f9644487b48fbb0a843ee93e3a3ea04429f0c1110f3a1ed48a153df8f72450a9eec583077d4f6e88293a2a7b30e041c193d780ae08629eac61b0c894f4e1b488b8a7a30ddc3698874a79f4f3c5ad835f169d4f3e1b18369178d4f363ac92d183a24b42337c6730cdd4f2e36986fca7933acc81782df1e3d4f1e04a81cb03014f163b1928aa787078c09285370e5a12729e0c1e70a754efe3cb8110a77b04940a053bb815207640c853b98182030c01653b782ba056c9dac07100de00b29a3c75f268d4ece94a8390a76305443698344918307a446053af8c1e1c4a9d6c6af06254eae26c83fd21794ea60ee8536a74f079c2fc53a58eb64e8a99dc1d326754e8e0e9852aa7431a9c08e82fca73f13a40c0539d8fd21fd2966c36525994e6e093802d054e0c3a9ccc4e319494e5e097849ea18b1a7c36150819cc62334840842d218903f608080fd038d4e562dc83f6a72713942738aeca7230cc409f538f86fe057c0e3538d82be0d5a9c5c63701a211929b6c11d26d94e261a393878fe62012949c1d525254c9e0af92168b9321d499345c78b8e152c2e4519983961e4c3d49198a70b441406e538382be4cba9c0c84308e14dee9bd816505614dfe2c28690a6f745d49bd82b2a607073c981537d8da21bf29bdc67309a14de6149917aa6ef04bc24e5375824a12729b9c7ef10f949de3a69276a6e30ea41d384cea6df057c0c7536d8d4e0bea9b4c40926d14dae0b281c6a6d31cac39784d3037244829b3c6d30da22fc29b2d2cb03014b360a886d3259a06029b1c20104754d863c4881a8edf1dbc409535f8e761c4a9aec1dd25f94d6e6fb8fa9044a3cc29acc04707754d5e2d283dea54b1b6c95253559f5a089479a4267a376099a9a9c12302854d460b084f503214d3e0b58354a69b15342ae8694a69738346dc82271b994d262c08694a68f13f429c53458a524414982534182c24d029a1c85510cd4d060eb8190a67f0cbc8f6533d871e06043d4880aa5471d7c951533b8176037299cc24d04b94cde97683b2a50f1d7c943533583b201c4016933382b6062a998c125093d4cbe126920aa5ff054497f532d8c36463c3e68644a657056c0ae802ca5ff0d9497f532982c2064241bc855106d4c9e4458644a64b16e4036927ca647057c905477b82b21b543bd53218e5a1cd4389531f8f12221a743c0b10c1e3a1c0c8871302ba4c7636c825504b94c6e3a7835f25a14c663548744a62f0ff431284548cdf19bc3a253159fda119a989c80b230614aa3bbc7770ef14c4601e809aa61f178c12a530d8db613cc389530b8f62450a984c0b90c3647e2983c15106ba060295cc36b25714b661b292d8a60b02e406e530389d21d34294530190d622443c88865237602e430d9191118a08b406f52e386d64b8a97fc6d3068d4bf63b18538a5f7162488851178a36445a97cc74f25ef0e3c97ac6fd25e722644024829905221aa8d9c4b1236549ae0ea926aa5134a2432252f180920eea967c759259d4bbe3af84fd25154bb63dc881aa5d7441429552e9a3761e2a973c1bf027d4b9636a83fd09794b8e0e684e924d54b8637284d4a5bf029404f802ca5bb143426952db8d4e047424252d98da605441bb84e90e9a073c287886510ce1fc43d28899068e0d140bf81810dfa1bec8c580770ba2197c07880950be622043e187d70f5e092415086a50c4621d296bc123061d4b5605d845707da191a969c0b925a30e3c94a80dca59f4a7444b8644a59b1bf4965c7ab117d4b260c087a701b94b1e0ac84bca58b06c40df8140a587167c960c057235549de93b8528a33346640c052bf8c5a195a95ec59f23554aee2c383b8a5731d3c1c752b782c2134a95ac61908a94ace03680dea56316a41ef52af837203aa956c1e30a694aae0a984e325531b4425e52a78466383a952c40909a54a8e27e929ea54315dc93491690bed4a7e0f185388c931cf424e46438c921c74321529d839a4a6e3ac838ea5331bf43918644a52f) (ReplayFast.packedGroup 6 0x36a46cd8dab1b1219740f992690f6a22248a48d9e83e70b6c6cf4093805e00446778093116e36e2049c56919c233dc119865d01e615a42a583a11e1e07cc16685b123ea211489d8cf107da013461e80930ee916c644f87dd0cba0e8434386851a561e5c2d885bb1326512461e47dd8cba03cc78b82cd045a3bf410f82f50fb933de2a58233046a08b467b8f2519fe3bf267bc22d046a15a46808cf70a96087c7784d0185ba347c0b9889f23ea44ea67bcef105fe3c6a678c46f08fe0f7c7a24ce1846633c471c8ce119ed33fe17f821e99ef228468f8e2e99c333c40798ce099eb1b743874cf185be0b747174cef9c2208cc7ad4405884e1012672c2ff0569338e2f78c5299ab3b7c67190ef1ed63a2466a82d920f13356079802f19a933460f68cd099c722dc7ab4847908e33863d0811099ab47dc9344cd1a85e2272667c1250931333621683b0996f1cd43968ba78d1a1c3a58cc6b1272d2c3600d841495f701e42e78427221a10123fdd14306e21fec3d94a91807600d46c847db84a2059c1a845db81f20b0c15185db22851f1e01f833701e2092c3e387c30fb61ec4151854122851e7e3ad85288d2f0d9434346598afa010c8a145db8fae1ec2104c1ef0412082c906429f883e3392107c1cd267902060408d36841b1c349bf40819a1a32dc0d981bb010233546688ccd0316010c2be82c301e2450c3d887b70f6a1ecc3dc87d723ea20643fe88830d2e0bc410782a30cb20834672858528961a3c67086e902ee0dc2106c7d701e20a8c32c8547053e1f0c1cd8cb903de0dfc1c185db199e48ac20f877f076217cc374868f0a9a160412a8ce300ea16d43b5820d1619083e0788113066e48ac66780f107360e041c1837d02ee0d941ae8ce10efe33943868ba716320a74107477f883e173c2fb420f997207bc1bf8383041d1a5e078839b152245c43bf83370d2e333a3bfccb906fe2bea34bccb903de0dfc1c1837d053a0d7457e820f841e08343bf876b0b9601d412a40819a1a32dc0408cf5007e3494161825b1aa215dc8a187b10f861f5c68e85db81e232e419b85d10bb60a7a040c0811a4e010c2be82bb22861ec43eb87c30d2e1e7c12b8cee8f3f0cdc3cf8247048a151c660c00d05451e7e19b825b19fe17443cf824b001a0a7a3cfc20319711a5e021857d0576450c3d887d70f8632e40788cc1066e0a7c15185470bb7080c123408186fe176c67882c316a60cdc04045db8afa010c1bf837d05b22d4c5af835d22861e7c3db40818afa010c677943f0bb6020467b8cff0b9615342ae841f22861ecc44191dd0bee1a5c68048af901a22ba57dc38304062bea69ac889110934ce21c941e9a5b1d541c84ce9897e34f423d4cdf885222ca669c4bf08252d062a6855d0d1d2a461bf838106fa2d045a1835d152132fe05c81d1263532ee1b28bcc996f34341488cb9196e15f42bd8d2c996f32e465f8cb71976337c6748d350446334a66fccbf196e32ec666804305be502466f8cb903de350a65dccbb19f134261118d32997732ec6844d4b8aae153c2e24d3d802a008c0594d099972088c6974cc7876a452c2f94cbb80860e041be8cc719760ccc15d93e0998f50241bf83811a12196432e82b9002a007465c8073044a331a684c043281222dc69e825b1b0a45249f29156996f32e41118cb6997703b46844cb7997e32e41128cbb199a039c65b4cbb9972010ca0481ef1976337c6698d3519d20b7c6a1cd4b113934d61bf8381199532ee65c822519760b7c69a4cbb81ce32ea665c66b05ce0aca65dc38106fa32ec66582e7066534d665c8225008650248a180e71a96331a65fc2911972335467a8d431a6a089465f4d4b81e647da696d3f31aaa0b9c1118d2c997f039c65f4d4385760b7c9f94d3584b6354469a803f2812352c1bf838122861ec43db87b50f661f0c8fa88891106347c6aa866b05720054011913b02de05dc0598d4d083610e46a18d4f1a3b095c68e4d4f8ba217dc1b282169a3f19748a34d17890a0f0c232408186fe0e0c0404cc184ae347a21dc43b2849176e1bf83830bb60202203c4b7080d32e6660942d1a1a345c11993d9288e32e2675d1690be533066758cc11a9e11043a187332872195c1c1837d2865353e6c38ceb1a2e4f648dc838306fa18241474cc19a8a3434a1682331a9e3434a1685711a2e33048a182c328993306686942d0ae233ac20d8d1728561edc40c8cc10761353e68b93d91a9e3432a19c0ab051d50b6a1c8d74a7f30cdc9fc522b999e50fc66c4d879a2e50e49ec87430e660e0c1be91b91ac3195c1474d5b87060df48dc828e9a9f00fca198cb69a8319a490a4d2b81e60442675cd17284e33aa691c55d04a93426079837f0702502415c866b1b0d33ce2e9922b042d33aea168ceb19e615c42b78d0899e7353c2be8d1299d750b468b8cf319d635049ec942b1ab6353c66483e7009a010c1c083830432086ca23801b0aaa1634695837f0706095469191431a7e1ec419b87c30eda085c1e58d61089a1052a27c5550c21350668b942d2856350468b942d19d633cc11993d9288e32fc65c925b196d342e2c2868f0aba1842681d3d50f9a2312675cceb1a1233cc689942b1a160f941c083830436155c681544b8b0a1c343474d0386fe0e0491b80ed01e20ae46815445897e11d2679ccf3057651146818ceb058a))) (q (q (ReplayFast.packedGroup 6 0x1d5c29555118eae148aa87ceeb1d2d54363f482fc88af069422b550b9b723cec1f98f56aa13010c1da50afa15e383aa83c0ff038d16562ca83ceaa0b05ac0b1847aaa0704bc18853ffa7fe1eca857d08f07ce42baa80d10501b144b689693a0a9ff20ec22b54fd8fca0bf2a7dc1cd06d622e2a7cc85510094d9607e847a830b054c9b2937c8307060c0cb8184974f1cdc3978ba6a9ef0b7c9b554f580be087aa79c43f07753d3e8ca83129c733d0471c84211e9d53c602a849ea9df1d4ca2654ed9ea63cec1f88db8a9d7018c8d554df80be537aa74d4e7071953666dc94d91e75539e45786c6a9a32d8ca688b92a9cb19fc654448f80c2123c1ef54e38e9219fc36148b1883e22c2a70d14b1165537e182821ea9bb04f4098849ca9a30754a6854db89624dd2a6cc3e71e8920a6414852aa9af00cc6da54d5878a1212a69d24f230a203aa68c75b2626203aa67c6d524355136254944d0a55533635086c6a46348c489e54cb80b2349aa64c15f06a921de43b86c68c7f18fc36394c7914e223a79cc86b112218fa72dce5b083e3962719ce331e72109c7184e33885a107c7194e6188423982a62c1d90315530e02c83dca983044ca5fc00d013552f607882a08bb719842ed4d43a3ee350a3e3c2c50f8d33ce1cf8cf2a7ef0b5c9fb514f8aea453a8dec1d12379526ea4d908ca8c701dca3154bb85ba347a678c03b19e1361e20f8d869a07186c681539f839e4e7a969c1d125a545f69ec917ca2f30b348bc5173870645caa4ac0ff2929523e0e7948ea90f074ca435439807a50e2a3cc56f28f135461bf8d50a75300f49d4477f8aea1dfaa18c37b28614e6626e9398a72307849c85317817e4c5a972c15925c94c160e89304a31f0dec8c753c38afa52ea548c04315214ec625893c2a6a30d949d852b9839a4ae2952c1dd26a146ce27b92a49197078c8d9439b8736232a464c39b119122a60f888a8901f1d6c407520f8ec2483a87fc51921fd52ee02183b0a97352e4a5d897306ba2492a5dc35f06d6240aa5cc95d131e0d94482536b8afa4daaa5bc0770ba20922a5ac57907e20ecaa59c4bf082d4dde3589376a963160491f54af8b32166c3a254ad8cd60b9c34a54ab8b06500aa54c6a105f5529e1268da8a94b13d49ae453583ba14d2a51c5590aa216faa50c06107b5527e27c847aa93b16841ee549980ba071a8dec389237a23126fecdfd2932526c1f6908ca93352646ff4dfda93a52646fe549da93641ea809c3e51e89403685883e521c516c62d882c905be40322d8c5b11dc53bae775901305be3aba775c2cb05923baaa4dc3f307ce42b2a4cce0d07ca380a684ccb9044e3422a4bd21d21ee087aa4ac1bd0376524e33782b6a923147406381c6a91f1374293547b894a51ea82bc85f108140ee81d8429083e415a81dd041084640eaa46cb3d017229e2a45c35b06ba2a7a171c29305c54b5630c80bb101620243c9883b11224b5406f54898c5e159a9b4c4f108124da429c81ad0362134c39b9120a90f02e49c291fca1fb1d6c87e54858176186422b548383d21d9c29b54818cd61a3a9efc08b098e105a9b5c04327bd426e0ef909b276a14649b5547f83b64672958c619256151f60e7817ea60f0734983547b8ea64312150c65f054151e61f29266a8ef0b9c15a523781e20b2491b5475865e050a238cf1715cd101e25b8471080d51ce00a9110a8e300041d9544ba822512a44ec1ed113a4764454546f8e1e1422a36c35d022551ae17f83329a37356428e851b24ae346aa34c04501ce01ca0e1c1c3036a050267fc2ff056a007467f4cf7883a33daa33c2ff056551960249110a20f074c883543b83e215aca1d546382f2026aa30c4e328bf13a464c476f8ede0ec2a2ec2ff0431516e3c49442a8b3024412e469786c21a5a9b0c3b526c2026a106c66b0419515e0ea875b07224614927527783a649da64ecc9d1946137457554558176074c975d2eb01bd514e940864483ff15c40ff54518d7e21de4538876a277197492c913aa7f701242c393faa897012443f944aa89b369c363544b8e721cc428b8519087e1c3c282538181e64e02a24c5cf084612dc200543f8ee6205aa1cc421076950be00a8476a85b155c15a542b8a2e14645768c9f09ba3292a12c32f2339507e04685e50831502633582b6a7e700e407983a123e2232a9f2c5190a3a104c20880130a9a20729f0c01b08314ea621583b4a72f044492cd2590d0d4cf60e792af0a5147c68f8810c9027213c409531b8eb218640e892f7a4560e42958c75723fa4abe9408646a51b1d641c5522ba51a202290fd2f30df547de334921e88fb0ea423e51d58a3214748b5c5d90821451e02c83da8dff1d3437f510d8ebe14049d44f1795da36ae26d8ae49b531b940b583569b131d3c36892f69b0f173c663c575198d361603192b09aab369c3614d518eba45aa6a6d1d50545350e07e92149a5706b4957440780f2109420347f38fe60d12238c54708e1349e2ce83dc8f3b1e743c24d25822611c441e87969a3b1cf432b4d018db6133267bc4b718dd33c616c817319df44cc8a14ce18bb2105266ac1ed11390ede2f284168127012402385890b0e0edc2c18092932701e421380988fbb05cc0854685827604d40e341f38a0a0584286409399aa024c0f982331d2516c61658eaa880b01e42e7840483e7) (ReplayFast.packedGroup 6 0x2e9c345923ca23f096c39b872f2aaa027c05382810e1e1c4cace95890a0e589cb0a956f223d54b61ae960ca23f03a407187430e8258a4a969201223d382670482331ea554b6a9684b2ac5308749a5562783ea4d2ab10ce091ea608947df561fac3e5882aaac2812aa95896b12823504523f0ab12d02b045a3e62b0fd6252c3e36e2b12c229045e3bdab10cf991e3e08946f355558e5e03a429c84f3274e096caaa87430e6e1d04ace8257174e029404f870f2b1212c4b1096230c72447c8809245295a0cb4921816d003a08649a556238c5e4634acd56218b42561c1ef801f2c294d2eb0c934aac3f088c6e6561d805207e4921816cac3716ec2dc8c809e133c2411682331dd93c2678482251ef95866b0c822d04663bdab0ccf57044a3f0aa92d5251bb5585e6f9906507e640f28d6c45b2359051e8808146ab8b07e4ae255c38cea570a6d0c03f1b4125b61ae896c88e70ea42398630ac2b1cdc397870f174e1a2ca4456138eae4aba915c75924564a72b08c4dd18dd583e0ef95f3027d58360a8820eaa5b1d0c88b84c32a59582e09f8145024a12caaf2c7552bca0e42b04c0fd08ed581ea8985b5255d58162da8646aaab1cdc3979554aa871cf42d095432b0d4d963a1874126c9580e3ac8390ac031a8417c55ff8eb21912940d2810c8557f6989917ea5131d5c94455fb83aa1d6c2959185252557e63ac8640abef1d6432095f5912e4a6aaf9c1af037e03aaaf8d5f106be0dac55955f197ea0d7457955ef8156111a965c6d302a24b2aaf6c6d102a6138c25d52cba5961bf2ae5c2b905e12fee31a8bfb0d16572a5fdc7370e5e1c3c5d3868b0c612be61ad8bfa956f2be41af836b156d2be657c835d17f5408e2109022abd71fcc52855e9856a158c880408f836e06fc04791008fcf1f9ca5455e78e861d042ef82552b4e02140e351b786ee1a8418d829310fa1fbc3fb9083a95242060cf83449cc7074c8db48cd9cc64204466842f0856420a5e4c363179146de04a84e7236d579645786c4abc722bca7155e194a20db45104bd186d22f424ffc7370e5e140c9d747f393fe28041b28a3c8fcf1fcc3f3477d8efa4bfaaefc68b05e157761b083631595576e1b4836317a556b63aa95acabb31f443f555d7808a02ca4ffc35f06d627fa862c8af218957562588142aba70b6477155d1a0561adc81755cfa04e436435c90d49587136c56155cd8c1e47a25e8c36317a1572e2ea95c98c16159aae3c8990ded5716a83802ca4971d6c9255501aa0214a23d3c7372a82181c5d3923c81b31e9c06c55c3820611eaae0d09121620f9c7085567854a559c1aa55bf8d420c7ca744595809e1652adec1d329dd56eeadd836906d627eaaddca1106ce28baadcc1ad0a7144962ef9124ab6f0f4c03255b5839a0d9ca7455b3a112435c20f90baab63005c01280b2a8470044a1155af8ba2453aa96c7370e7a54b20c2c36b030956b63a48c32ab570d845e355078e861d0407d9506ab5356a481a52498e861d04ac795a7249156a672b842d203d569e044958e905320a41fb46398ab6158431c55a58eaa0e32acec3a52b39568e5628bcf06ca30caad0c35f155d31669d08c5887c316841f04ecd88423b32acfc66b056956761d395512b37031c23055998ea61d546174c2b89ba30aaa74c75529d1565e0618064ab2b56541f783f51bd9565682183f11bf1564e1b68c38ab2341bc81f83f31be9563e2ef8254a153382484483e72151563626e8c4eab17382484483f321a956262c09548ab0f16841ec55758a9655d2ac2cc37158e0d945e855839daa3b8420f8ec8aa831a2c919471baa821c6a55cc35b06ce0da455c5581864a2ec2abfc7550eb23192abed0bb2112432467b90d2aaf7307c61384a7180155e61aa8254980712a42528c02aaef15fcaa455758a9a18e2ab9c36706d22be2ab8ca8106d62c12aa8c5592aa155be2ee8414a16b16d470b90b507ce4262ab6c07f00fa071aab5c0110026034a242c05d07b9115e34f83c508ae1212a6ed4c329b955a69409510aacf06dc1874d9587e636523bec77d2795533e28794cf291d5596a6386c4aac7212c40554c9855a5322ab0c1f90625557e10193a0aabb20ec405555b803e0f72aacd12b29990aa619682a8aaaf36a428355558a021c4aaa9c5570aba18e242ac51525ca1b5442a534f855a4d3aaa8c55f0c71553e0af954d854a0d52186c1f503f20c32aa5d3d10da60d9445a86fa90ab215443d55498b3216faa44c6332911551e1568354aa8b04bcaa28b189cc3416c7309044aa8b19d418955438936125c09683dcaa830ea41d28496aa7f07e41d486750acd54f618f94cc85530aa496b4f6385ba3d8a38dd10309391b2633486948d8b1b2438d86c4aa77058423d55358e9a54d2a9cc0d3038d54de0e78a00a49707541b3924aaa6b13942915533a42a1352a98d0d521120f94854552fa5ca20dc98b552d89aa06dc24f52cba59605faa95cb350cfe2c0a810d02b20420f9480e55298b760fe295bc4fb256d549e3a9852aaa4b3f9c1f98fdeaa4704bc189551b83d24d1aa87ceeb2a1e546c7b555218b623d6c74982cd1e1d547e73e86b91d01547602c8460aa370b3416f8f14a6e70de4353937327415466a8b8f56a9a713a41b594d28c7f1d4431f500da01a4242a8bd0131e7554560db8312a497139c925880eaa27)) (q (ReplayFast.packedGroup 6 0x312462a8a5518a630042db931aad0f19ac15c568580e6014c02c8464abd307e408f81232bd159fe0368a2eacdf0f64b16c3df00ba4482b15c05900e556261949588a9cf539c1c856158c1e1c52b03c1b9014e5312ae2c33128fd1f9e0cc81970fcd420640388030fd21fc484082faab471cdc3958656ab3b1d44b034f4f825e4ddc89b94eb1e9d54460f08396a6271d540ea917f09524c4a08ac6db14d1043e0918312800b0454002810ea6cb16742e1533d8eae4cf28b6cec907ca3b4260ec3a52b892f2e55e8bcb06ca307257bc35f15ed3e9eaf895a284f709ecb2a49958eae1d3461b474198c630141b58ad68c7316e432141e58e6e1d04397873d132a3e9c0f281df00de58acb4083bf0c724d4c8be828105164e9cace9615293a4dd48b690212cfe5a04b37516dacee59c481346398516265439e8fa700de077ca88962d230203941408133094258ac397873722da1c3c1df868b0cee1c4cb4081e50e865674b0a949d0c72599484d93652aaa13f4b2c9685234e2ed48105685acee541c6228bfd18862b342db967cac2b58548b6d62b1f4e01c4307881d132a5a0403781df03ca1cbc39e916d274e0a04b2a91812d0a4dd4b4396772cfe54c2b43c73d26ea5a0481390212ce15a162d083df2d0704940a1567586ba4192a5dc5732975488e1289222ac6b15f4b1a55ad8ea656b2accc7512b31550636b9540aa8b1ac4aa2534f8dca4d3aa5ac03729690aa635582a8a9931b84a6452b78db64adaa81c6b12a0553ae2d494eaa7c703cc9f1532d86f64cb299ac06f26693a1e2818e86a2db3e9c037807103be2654397873d2cea0bcc174868b03f25a0c5fd96552302039412c916cad070ea41d29554ad031cdc39785992aee59e438754f180b253c2b3fd57b2cf70c741948bbe976b2ed4b3d8c12976b0c741948bb4acfb0734af2567b86422e72b3cc68d0b89584eb099512acef59dc1908329173559de5d8831d181159d6b39928aaaef192cabb56738e1a0bcab37d66f046208ac77c566f9ec2088c7e555c58b42159aaa8d02b1f32089c78f5507a05a3954216901ca2db1cdca8395c524460ae2892cfc304463d5a7cdc22b04623bea790c42b1ca92e9e7cd9033044e3c824cac28b1f4e1cdc3978995174e1c3c098966f0e5e01bc03881df0e861d0439e80e701ca0a0412e81c72aa218e48b69124ace3314462a84a5189959be31b959d2c2b3e9cb0a80e72cdb07dc12e566b8476596e3de8806acb31774208511f844e39f24cac995014e064c386911f018e18dc7d3807100de076491a959d2b8a0bc24cad11f2cd60cb44ca8fa70c6e5954305860f280655dc073963907de59624cad11f2cb63e9c09886370e863e9c39793a7018e182c30787372b3a265438882f103f2426c28349958d162654a44511f9f4e447c05382812aa218e4b32d3b72989447eb358fa72cca182c30794032aee447cb2fd65f20f60fa4846511facb60cb42f483151f4e1cf4b329375050e184c88f8ad0acd70cb4b2d95770e6e3e9c397874122fa598ab34d089085639e2b33c3e32095599602c949cacc73d4c7df822721a9598609881c6acbf0f8c1f790acacbb39e485d84212111596e09e8fa6acb341947e18e7d1dbe592e0b9964aacaf3e94796822720c9595602b9630aca70ed4276965190be2052b27c41d1ce1593627084e71931592e5538203150d592671881731c99591e5848b1306ba2a1a765d0791f5e089c79b4e9f9f423ca411390429d13427c1138fb69c9b3a4474f82271d9538ee7268e3b044e3a22b21c04100863a4ab1ccf3b1c8b3ec4113908c9c63391471882271cd53f468768f67044e3f42a88c0e71f4d4bb686690a707da381a7d3c28b1f4d447e629911f2af62e6c60486a10c7f16dc31f511f839a385a6cbcd8f1b2e05e4119963a9d4b079c8e54d979b66365cb2081731d2e08947524fa7a23e3e9cb075249ac860c741948bc29f4f447c9768fa7223e097439b872f0e1e0b9c0ef828124913e9e7d3911f2c1d4bb60ef95f302813e9e1968fa70c164bb2a29c75728a654427d3c2810b4536fe6df9639046608947e645a38b46086a6fad6472c052e667d38df5044a3cba554caa906ba2e62941c7572506191270bce172c05492609a92491a56485a70ac32d0571373e70a8dcf044e36f28d0c42d229d386e7e291a11c1d37566ea8fd31ed2089470d4dd5ac92370c1138dd4ac9308ccb1255959a565312ac8d5952b21591e44b95f8ac8b385c94d564398620c845d154358b7616e46534e17912e57fa6e8c07b286936fe6e88dbf044e385ab20ce37044a392a0f2c1e5072d58fe11782251f3d58f61148efe9b1b36341138d98ac7738dc1168e2aac733d941168efaa48b440492253378cb215f40219336ac6f15e47b54f4d9e9a08b477a56259dfa08b47b452edaa924d2a6e9c65925da4f0a6e4c2f305fe0bc26d8c70f28221c4a6d6d6251b9237046d6822b1b6137266e482310446374a6e4cdc91bd158d62ba856f1ed158ce2b885770afa4272b18c5a3235558be7ac841f1e9158b62d18275235537261138dc8ac57182c5d356298cbe1a1ab13cf3f1de608b46da4dc79bba089c6e3560d8cba1a1a6d9d60d1bf236cc1138dcaac1b5834799822d1de1583611282331f5556262db95e4a23f02ac88f5555a66212ca88fc28b223d48f639b872f0e1e) (q (ReplayFast.packedGroup 6 0x379400a881d0b06377c7878233201137967628f0f200a15dc6f24ec5a0063b142138ffaa00710bc8034ffb9bc6400a762c41b0a9e2074009855d084e10bc7878577200e400ca5990051bcb03cc6788ff49bbf106c213842f1bbd378e25f847a9bbf0ee49ac83bb0a9a37946ef8013012652cc6f14ea985960b6c16f8ea89d633ac416482d91ff53ac676282c31d614a5694a80daa6331a7c253968a955b0d7494e4a9382a20d940c042a1831e50440c5421195262ae4aee8aac832302c40c841ef8fae07bc32f80f10f5e1dac10882a08a37146c98c53438cde0ae241cc54f0c2111561fe86d502b24b949a18857033620e422a53f58cba03cc9fa4d2584e646aa070c5411a49036e06d819b01c15b0e3a888071012229c44896c30d8d5d460d981c102815d3e3a7815309c6083aba6c4d907fa4d0e294934309794e261ae929d02a24e22aa3c6e12a8d58de36e91e8a4c3152c9305281a50247f2a7ec36300a153368d89316a92b058427d919704b60642a41c32922fd513610180b90c362314974d2e901bd4f0630d92af8eae4abcb6244c1898211d299ac6332835420e8418e80a4f3570c58c51b78b6e08ea3f0c41b07461f848d350efa4f23d22841d091085a4392840d08d085a4382811c73d2caa0c424c5c5d9082d246e72a90232039241e2ba856f0af243ba45cc56f2c6d213e2168f588f0700ec8a18783012d1fd62bf86110aaa15342e047ef8ab6154c2e0453581ce14d23f3c5610aa618423f0c55f0aa2184229ad3c10a6a13fc94387e10fce18442af856126691f9e2a8855326691f8614081dd04ba07dcb32818b246a157c0af82548f374ddca7595028f33160c331c59d0b8918f6995818a8b1f00e40b9809a8687048c1c0874523020c4c196834d29290b8e25487530b760c8410194cd289a22940cc94fc85c3572438741a38ba217da0cfcadf18ee13a463841578f3a04420aac435009202ca028c31b05261a8436987490cfe420484187e70fc2229445a88b905c60b84a7186c10df61be401f81ed094215ac26b974d0fea4d441a283430342067c0d1814b02aa055c2e894a9236e1fac3f7863d0b1e16ec1198227021a1e5c3cd87991106213c2f984e50956241c3d7876b0cc612040284907920e246c4c381db031d241ea4189071316077429d574d8cfe1b4c3a482930636420c35088a50d821f8417087e9044e0be23f3c31b05261f9a841c7e50fe2420aba5d4eb01a25b828c2d6c5230a580aba4c16103ba13d40c7574783b2029c0c857458c0a195aba1c59d07b105a63af929e82cb05a40b256f1808a5bc2ba0c66524095cfe092973d83ae0502b9dd73b0cad5946b2884ee878f1db41e3573b8eba1a3ab9cc4f3253d5cde19591ecae5f5cbc347573582d61b941aa5733917e5cc6406838eae5f16142c08656ae5b22bc360572ba33a0a3ab94c5530aca1a3ab93c58907715c962c49111002e159ab91c5810d1d5c8631983d108c95c7e21c918cae3b19a49024ce398ae338c61e416582ca00b2b8dc62b2a915c662e28656a5eb078c29d438da5ea0e32b60d6c10acd5c5e3af926eae2b117c230873d037e127a970c6db09a91b8e0b592e08dbf1b7c3718566ae2718ac8905711818e1192b87c73d08b6127ab86c59b0d52159ab85c487097e52cc2ae8474ae1309b4a75570790c213bab82c03b11255c0e3af93a6ae031d7c29956ed88025bb427656ff808e58aab7ec45d09095bee288850f09f213fc62e56f9910244a2b7bc1732981100e28a851108055bd62e88246ade70b7c002446b8a22144c32e846aa0af1444289865d09da415c23544ed8a22143c27656f1810600b293dc5110a26197493d88b289db1bbc276527ba4f611aa200c5150a22173c20045918a2a144c2c8440380f2100ab77c17509dd11b6288851301e611b2b76d11910b95bae2819614add3130c23d84770d524dd2a60d1f50f0e5302b73c6f10ae617c2b72d43d22410ede04683b6adc3018cb7056e38ec618ac29c81b108c943de87b8220adc316a41ee56df8d5a1272b6ec5550a9a1712b6dc66f05655b6662b8b6b0cfe3152b6bc9d713a619fc49e466d8ce219b43a256d58d521d14338849eada731dc5bb867f18e95b4661e8c6b078a31b2b67c42926d55b362cf821ea98b199c3328744a18b07443aa90c507214ace0e892b2a4ff02fc93f5335814e077c91a94c5266a34aaafec1d52bf957262ff95c88c8b186432253b383a24ecab65d4c72c095b260e880bb0eb2186493e56c789ae43f2897c993225e10129d9d3b301bd0a5614a82faad8b1d5c9d147cd8b6e1d4405c91910f9a463a35fc751274621a443588a711221afcb61c7250c8d5b0601284168927124c03083dea4b30dac10748638af2218c32f9258ad7f186c05c9324ad7b0124b5dc58322215ae61ec95872d6f16943a256b5a95e16fab4fd3cf2d3d5ace22484452d63161c88856af894e5a42b56c5b72a1d5aae15b82bead5316d4ab29604ad4f01741ed56a586c60da45e656a383a20e3ab50c78327e15a7e605835b17bd5a760e8875925aa0e3ab4dc61b04d61f34b02569981625a5e27f8192ac0b1d44b0256918c321d442da8647111e22544249690ad2b4ecc06e5693824604fa8b6d16d1dbd5a4641d8456ad1f19a423a568d8aae16fab45c5b50d8d556e2ad955aa9ab1a7c25394d4ad13) (ReplayFast.packedGroup 6 0x23bc9d1892790e22034a4148df9392115446f8b59124e5f0c927886510a6269497297971369249e26c89a491bf11544e988df0c0a106c0ac833507460e9c221844709ae26ac281809116b21d544b6820e91bf18144e997c307460e9c46f8911291e137443387a5088e02449838b5891bf18141d183a70a06110a22ac9d108aa27144e489ef11be23a4bcf89270c3226d2493c9ef13a60e941d4892712671a7c3509784924f0ddcbe194cf1222140c8fc48df8daa14441bb89d32f865b1443289270d3e237a493d7c32d8a219428889d3074a0ea44e08b19129a1a8446fc8750c32186cbde89b488ab5f9c4d289d108aa26d44e289c90daa1444bc589ef06ee274cbe183a5074e1364291918311be5f2c43c48df8d3e1a84493877b11bd11564f789e5122a24cc30c845493cb27bcba68454926727b44f297a312655f9ebcf89b5134a0a04bf386190c4a24cabf3c9ef08ab11544e257c9863e45fa22ac9c909b21152ba6c7230c3227b44f281d502b25d32af4c51d2f92031c0f295e8afcb0e9c1d484d503e61332bf1c1d3260156f62f495bcafc30e8c1d395eeab7b024422354d584b61112424c5bb064256f2229c865106a21a442494d5078a069422957c9874a0e9cbe4548f8ea6523a47dc91511f55f7e0e99270afbb0a9417457db8652534a4aac3a507521a7c350895493b3144c28889d8a49b0a2430847e18836009c00c83a705120a1c05987e092630d9492648df874a0ea446f4927874a0ea44938b19126124061d283a90d3e1a8448057c185125f02becc0b10325571eae38866aabf0c64aaf57d78dba1c42beac6192c8906160e6875903095f4e1b5974e92db25b448e57d1850e02ca07cc66101f15f3e0eb818b2f9b06dc0a157cb8c26117abe4c0c708cd204e25783af90260ebabe3d78b13695f162509716af875f0c4cb84a713a55f0e25097b3138126ae48e850313555f061af897caf7f0cc48f657bdaf1624babddc24d051d5ee604a9486af6f0ff48eb5251865e0e1448a9251247505fe0e6815302fd5ed6368874f0df55ece1d283a9199d4e1e9c39350af6306f43a253f7922a24ba3ecc03927ed03e607c82a3866e0a8c3ec8216af5f057c1a8504da09a0f9483757ad859e196206cc183039603627e5c0731f953ba616d82d91dd12d66144897c95732d6455c57ab87460e9cbd4c60f08855e9e2e7841f0be53f2e1d183a52152265a77ccef91f9608947b04ef9846608b477c48b18aea22c29e6c1b927995e9639a870eabd307640138019264e57a49c757a389b254babd0c4f71a015e7e1d283a72b354b861d383a925c15e760e980dca70b02e40e993850a515e6e27f80b1088958ee092963aaf33469c14580b2af2f0e941d393aaaf2b13cc680527d8ea249f2b20c79110d614a293ec0bb0c3216dc93e49bd860e087a1cbc1e1065e0e5a4dbc3a50752143c2898515137a26dc2588cceac770e941d484b10931276eb1d82332c8125564aa8b1913b55e4e1fe89b491d70e9c3f048df91be2c6447549f3835a46724f7d79313de1d5c4f957938ea21d4c4f6579183b60e5abc7c41f2179245613f897c9203240458c8914af1318e403687949a030e9c1d48d00a513186494452b5922213a44e44837a56a20dc4514a93812a2a4a8d8c4f52f11191605d8421085a4ad48d88644ab3b12a4ace578d86ca4f2a958c5b725615e2e31b83a5074e0344233578982c24dc2bc0c91123f347e40c953cd874a0e9c309861908ce26d28fccf1902c227140af89670372052c9e689c923f225f4bc09787814e23a2bc0c75b03aa1b54bc389b52e9a5e02bc3c3a5074e119c31b862b125e27443bd9780a3f30a248fc53ab8c56117a8fccf190372029c4749783279a27240e9809102c227141d183a5074e27443ab8461136a4eac30c89a5088617a48fc53cd814e3c64048815f12ce06e447488c112fa5e0c943935d13ae27441af93ccaf070e941d380b901765e0a38bc0d10e2d5e164a68b1913815e0e4da8717125d5e0605889a49e33075c0c74e3983ae4e3a719ce331c712d661b582109573084455c8b589d3312a46134e8d9d1a0b6c7584e8d9e323a641638e8c9e330b1416e8f18aeff1c2c3828744aefb10dc890577b89522e22bbcc123065e5dde18897758b4a1ac4a0d5773865e48ea171c6a105c55dc61979502aedf12c48e7576d86be4f2a414c4a90b7620a2bb5c4d909ce2b926b1c42d0842358a2ebc08b083117562ea85d70e8954e6ab695389d5b3ba474a82cb1d59561630686010acd2fe65748c251942534c6544af7a0c640f42158e5c8efb1d34274877c956b561457b8ab506d62fe257bc35d15ed5da69bc8103226d58ce334847a9e8358ccb1a8f410ad63cfa064c3830192022c0e357678252126a67ac76119e95d968408e7caec70cdc7c7576180f2026278ace97058a3c52a40d48105d15d7e02083b0aebb031c060841499830cdc660824aaeb710dca025759a0ca438c37890e0aeaf43ec13e43e18c560f82049c3bb01260ee2baac24d04f95d4e0e784dd0a515a2e796822f1be5549e273928296870c845a15395aa2621a44139394aa47074ca93488d911a19029cec12329e9498e9318004a6f31ac4a915007897e570a801c1e12d253fee1b1829326f24e749b64ddf885a377c7fe4ec58bc2131420b4de58cda11ea6efceab0836))))) (q (q (q (ReplayFast.packedGroup 6 0x69e1d390c2830b1b7491940ef8ebe14e2028c7350e21009e4e9802713a21d4402889d70056259c0778185270624ba0c2c16f2f0214044e497c309ae148c432883507520e9c37189c5262e5f8c4da95e911d103be01389d100a2275c1d483a70056259c37189c508360e8c48884e1030a272428381cf034e1c54466867701dd069e4e885e904b24a0c9e6920a830b01444eb875f0056259c36e81850e260964adc920a830b01444eb875f122200ac4b386dd07520e9c37189c5074a0614387825904b6482c0dc8461136a0ff48298e7102e63b520c2c02713a201444eb841b07460e9c33b870d234e03be48889d32f8623bc4be81cd2b11009e015896700a2275c36e83a70836158c2a88027074600643ae8b590c0e48cc38986770d2a5e6426b89d30eaa00ac4b386dd12665f0c280954f13922534927831f1aa901461d483a70056259c37189c51266274c3a485630aa21ba43478051030a069cbcb89b507fa430412d802b12ce03bc0c2891103ba497a0d3c9110da21ba428888eb13a202440d3978706ea074498485c9125e1864be341a793a21b442888915125e0dec146418581de00ac4b385630aa21ba4347805107520e9c37189c509be106c013801902de142c47c88fb01664f144e881850fc225f2077c02b12ce274c3a485630aa21ba4347805107520e9c37189c509be1b44288893308365f0c4e485052f02523c432886710a62264bdb937d136a0dacbc5897d125e0dec22a887480a30ea41d386e3138a17bc4e89797136a0ff486186f120a500ae4e9837700a203bc3a481a7122224cc01591b1138a137c16885ef13a25e5c4da88550c4a07ba168c1a701de0144015893313a61d2448891b1138a137c28886d306ee0b449638853100222d443c976d122a25f449784558c360a244e842d1922246c44e285110da60ddc1fe89b52f165e5c49789d1051b186c2e4402b9266014448881a70836274c07787490ac6154422a868f2f862724272828d2dae19f433c802b05a213344be97810a0a5f9439595c485a3139428788d50da60ddcbe18399074a0e9c1d485eb0de2107ca9a886520aa41244298875258e164c75c93810a9100ae22a85630aa21a3c02880ef13a61d240d3828d2dae2724272891108360e8c01585e90bde1bc44e882d11cb2029c14488e912fa4b4c0f7c283125d00ae4e48911066a5f0c2b1802b004e157c1d184cd122a25f412a97810a0a5f9439581ef28fe41147f1832b066e0ae480044cdaeda49d4927428d9392139420d86d32f860e8c14686c32142133437b46c3874617bc4e897c1208d0a36272841b0da65f0c1d3828d0d8617bc4e897c120b91b0ebe183a70dee431c266c8bd03de460c927897c851b139420f95c72a6907be2a8855f2499069e4d281a703de0a320d3c1a7051b014448841a7834e0144bc041a7934a135c4e980ef0e921b4c1bb97c309f21b0c49989c9129a143c14689b5099a202c43c8625125e24541af81a68d87274c07787490da60ddcbe183a507522c644ec893313920a344da84cd10f21894497891506be48ba266d1830a450a36be1978b2f3e5e5c49788e913a25b1430d921a83df0e8c1d3979a834f0c7c40740ef88aa275a028c45513ae05bc1d383a900a2135c95a84e3138a4dc426681ad0e5614e2028c36513a61d243698455066a5f0c2b1802b126603bcb6b82b7127a1bec02888bb129a229c361832524a225f2077c9d32f860aec07789b5034e073c0e681cb139225f4474963b051a27044cb969113a1069e07789b7136a24cc1b289d30e921c640d3892f122a07bc30c861d0c425cc446a836513a61d24369871908360e6445f86fb23165e3433c916283df0d943a486d302a20ddc43e954b0f5620343fb867d030224c4a7d87d926a1069e1b286d302a20ddc1d183a70c4a21f443d87ab11320604ade978c81df24cc1b289d30e921b4c38c815106ee0e64bc5979f2f2e24bc47489d1039602e430d87ad034e21f4aa587ab0faa1fdc33e81811262479c135935100ee00e4077824303de4efa3d6d7c3074a0e9c1d487ad13924da4b8a845f13b2184c8fd48fb874e23ac73997972f2523e6048809511d64f14474471988aa23e43698719136523e622a891d12011c6622a891d13a6240447d871911d62d6447c952c923b269427589d6920326944e988fb08aa23ac5ac87552a5a240447cc095051623e2480c16f08aa0e8c1d383650fc225f40e692f90bd2469a47dc15102de009c00c809101660a1c4be875506ba083a22ac9d32f861154bca8d0109ae26ac47d828b050e25f40e6835d065248bc4aa89ed0b6e53a247dc9ab08aa340426b83a921fe5e544e9891d0ea65f0c291886910d6229c44888fb0516248247dc9012f8616dc3639191065223ea4d5c455075243fc48884551a02135c97081b9036e052cbd0979513a627244d288e92f061d4c0e78e63012a54041ae836100ce25f49c8893c88ab11543af929f1356135c22a88df138a27444d29797136a0a0ca97892e9357135c22a88df250e27144e983a5074e1d4449989ab0c26186422f89b49267274c1d283a9126526ae4d286d50a220ddc01383a300320e941d3887910ea2154400888b136a4b1cbc5959b125e02cc8c993d492db16dc83248ef804e0064be848df87460e9c27e97a888ab115446f828b13c2274c5ac87532f86) (ReplayFast.packedGroup 6 0x96c1fd88bf040607d410b85d300f61f243c389c90132270471f40998aa6158401d80990c2226c4145809511ed27260fa8e2b02e63a2a1fec1f903ee0d440af83fd121d27160fa81f71dda085c77a45db802e21fa1fec5db07f927063e38e20813322fc12f81f503ee106c304828f01aa510c04c80791ee925e61ac81f903ea07dc77e8f911efe3f3c4e08fbd0ba601ec3e38ea68bb70dac1b6897880530d6419a856503f200a40fa81f71dda3db47bd8f810aee50447b980430bb611ec7bc49c1803215942a985610ab610e4b604979932221f643e89388cc319849fc85da87fb264445f897904060ff24bcc1f903ee0d440af83530d9626dc1ac894912a225e447f43fd83ea3bc40fc8f8507fa0b2474e4979839a138cba789a525f10ff60fc81f706a2057c1fe890e8f4719dc17843fd803207d477881f71ee207e41a881b906a61cdc3658359066a26442b285530ac2156c3d18fad13823ea44e18981138a25dcb608fa307fa44844bc49c5886e10f47d18fa1042e476432c49c3839a4be24e0c35913811e8e1ac87a31383138c4e147a393220d640fc81f706a217a412e809102961e8c4c0874f24b11e8e0fa8fa913220d640fc81f706a2057c2f4825d0f4602440a58181075202ac28547a381225d3c0fb81f906a206e41a98737117e1e8c8dd885324fe475c4bc83fb224126461438990936f07e40fa81f706a60d4439a9514936706bc8ce488d911a4df24d5c8bf017207dc12e85e9265a26ac4d989b5933623fa4d9c1db265126ae4cd8950934b17a4a2c499185121f844cd87ef0aa6159434881f9134a26444fb96ad13e926964d288da932322fc0fc81f51d1a3b2c33f8ea9132225624d2c8bf128626765c687cd1269266e0fc81f52ee5265e0fa81f71ee20894781499184063bc24bec5530ac207dc30895b104b9259e3f0894092bf0c7491d895292ab16dc323494d83ea36ca3f0c1f906621f8249ec32d126707e40fa923a925f0c7449a492b9c8e447c71a49218d360c4a48ac75d2e89244648881f5122a554248ec2e9127124560fa9124922307d42d69551045608c477b490983f207d47c58f0f044e4022480c91906ba25aa47dc8e311c20d7446c48f983ea3cb47d282270fde4192477c6191c2d23ae26b819291d33e7481a82271e492396afc88972519237e4e3890f09ba270a45fc92b050222fa168c1d10eb20b4246ac1d12c05233619485b706ed22fe49582830aa6156c2e181f5269622ee00f801700e522d64ed8d8d1b1521f60fc972905e121ee0e897d490f301b4706483787fa20da42ad2a32b61211605886092cd920d683a8f3105963fda3ecc2cd0fb1203e0fc831505d11fde273926a8a93183c2a447e185d6483cb9447d983f23ac479b47ad9f5e3cdc1128dfa86b305ac1ac47ab83f207dc921477986621a4a38cc75527651b0e2db86c28def1cd439689f306a9009e01393a48dc718dcab746c383aa19f630c83768c43318c56b84e318b918766c29775230118163b192872e5d17ae31690228abf01042af459385be335401f91328ac70104079855fa3e20eca2accb6f21fa2d6a2a8c04700e5114e3a7921f07151146854845308a20f8c7014549816259b2266c651234d12e63ad93b288df02cc02293bc88af2384036895e88ab2364036890888a737fc228c3eb07e241ea227c36516c90ffe72e906302ea3aea1e2c1cf039a072c526435983f207dc3728358875307340e588e2874f089c72f43a589d21bf21d1c4d5099e1b6c286439987320da41b38aec87332e3c1b58a9c86ef1d6497b437586ea37b41f6904286eb0f9c1f28df885a34b54b01428d8b724f02142c579076507be10f934a834f1d6cafe40f783ae062a06cc61b299a57fa015d1191ba1009e882885880431d34293401981b20064015860f2fc1006601389a501ee5f0c0108019034e12cc7e541a7af66069c26b81ef294603dc4e98021074600641d280731bfa0a344cd88e5256226720f7c3a50752049424f873d0e5a00ac2a885590c0a5c620d3d7ab005503de01588df01b3009c4d2402b8056274c1d383a91266259c4eb86e30e92271428886d105a203644da978b2f2e24bc4e8861b223a16d44cb40d9932e0ddc1d385510ab20e9406c90a307ca171485f40d986ee274c4eb874907520e9c01589670dc6271436880f705a214444998027134a23542b185510d1e0e641d283ff078a19f433c81ef214e12dc85584ff1222069c30c86210c4a11444e887af06ea24bc1428811122a23a41da943906d600dc06c41a785a20ea41d3802b12ce1b8c4e286d10a22274c3a489332f8621e4425883b08ae069a1e2d7c3074a42c422783e528a10dde07b83a3074a41ec4cb81ef878a069eb1d89c081ef0e9c1d1837720fa0ddcbe189d313ae0ea41d3802b12ce1b8c4e289c909b607bc432885325521b4425c80f70a221d2449982d110ea188430e88d5004e0e640d3867d0cf21ebc3bc8811108a0eb4229846e834f158c2a8868f034d0dde4e497c313a6275c1d483a70056259c37189c509b607bc288874910ca1b4449982d110ea189449786210c3a158c2a8868f074a113c1bb90b1122a07544e98749004e23541cc867d0cf21ebc40883ad076a00dc414437787460e9483d43758cfa19e491842d186ea0dec9fb428d874a0e9c1d484b32e2a26420f7c7530a45)) (q (ReplayFast.packedGroup 6 0x26495c974f10161e4c0bd88e10172035c4cb85d300f65064887824a82f74ae440187f110161e4c3d4974f13220ea41cf88bf03d6083c0a8835926a24bfc274817b00f6506447880f1105a02e406b806b00d21dc20a7c14f0aa607d42ad88bb0b8a4d2a0a7c0290516053a103c1f51f4a3cb4113822520ca37cc32894ab20ce107c81e414f932222fc12f828f03ee154c2b0861104ba029ca5c8978821307d47d283a71c5d02660148991117e097c084814f0132241422a828f1176211410b825b294a00644bb85650aa615842ad96c10d01026604c8019132252e422a88bf04be15942a985610ab60a3c45d8845042e081c12d83fd11761a062a981f5002e20747dd8f49044a467a10bc1f503ee0974328934a8133085c492845511ee074404c44558aa615840fb80a70516115210bc2170907154c2b081f70516243c053845584ba5a6430843a585161fba10bc74f132222fc12f828f11760e9446c80b903a25a8c40582170f26024422a80d6874b006445d85650aa615840fa855b108a5294b608fa31e5608946f84207a94a5b020a7c029029e081c1d289f106be25aa1d2c207132252e445f825f074a135c241828f2e8e05842ed835f13a9176e4b984db12d1120e26b8991297221141fe84d909ca27a422cc1611e310ff64d8835f12c10e9610381f7074a0a2c1fe825d0ca243f418a891087fb1d6c0ea88bf01220ff41af934511c10ff645f934511ed0e961038991117e097c14789912972154c2b081f7014e09742f4861105ca0d041af835b13d225141af86d5258e216c406886f127a256a1a0c1d5117e25bc30d9282840f2644a5c88bf0aa615840fb898f12ba2614369874d029a060c12e85e9040e0a2c30889890c360b944c092c72392215a172c16109f25d1a103c8bf04be07d4471828f0172074c32885292c3249c20a7c109005226440a7898f120a25744c28207029b22fc12f84d709b613944c0897702c221140a642079322263c3a686d3117e097c0fa81f7030609742f493cb117a2004963898102c2081c7d48f312e8e089c147865120e5081e2f48991131e13e43f3828b24ee238a0c1c8bf0122029c9c288e2829f0424014814f12e624944f8926b2526200c26b81830122064a0c1c75b0a1e22fc1bd81f903ea07dc0c18fef1c86393c728820304c60d044ad892110e9060e3ad88bf014e4b4c47b414f821200a43a78205100a22640a782070122243c05880a7030613944d04183917e060c4b5426b83ea4d52103c109121e1d3c1028805113223ac0a7420583f207d41c59293062a257a0a7c74f021200a445f81f7029e1bf42f4825d012249ac4b58919014e060e65f88f0829f1b4c935896a829b4eec14741098052264445f81eb02de52e44ea83fd074a06840a8814f029a2574467896b257213a4403880b100620143f187a9237622640c187230d9e1b3413582690406081c102824b128e1f243e28933127a1dd44398315126e07ec340810905c9060e3a781f903ee270c37d85e90cee0974048848303050e964c8802902de52e44ea83fd08b2202c45e92b9130a0e943d2886726050e960fb895d130a1b4c3a6939f134a0e9222cd183132200a40b794b913aa0ff422c9303130911663d481f903ee4ae4402889908b225ac274939f28fa024412e85e90dfe19dc241c2f1126e3aa43ec8f0c88b3083c27489c687fb27544c8802902de52e41fe85db12f225f42f4848309c611644b4895d12de4da40e697d512c5120e2a981f50ab63ea479882270b8241ca22cc97b09c6054436985e9117e1d3c0e692b91016200c40288090fe22264448935125fe1be4241826308b257fc9b489e28907106c0fa8ef11f460b2c219936b1f41116641d874f117e07e40fa820304c60984aff8957137e4de428a943108b2277424193d08bb70ff44c8816f2972176c36984d702de264445f855303ea07dc4bc84f112fa17a4bad89c31f463cac7ec89891302098c113874b111925f645f825f03ee50cc12e49798aa607d42ad81f712fa1f9c3d1c25d01ce17046d945db89ae26440b794b9117e07d44ae896f039a186c94e880b1002475c4b484f112c21f9c2f78fad1e6a089cafb43fd932205bca5c8965132225ec1acc763041e135c94f421783ea07dc12e86511b65083e95c880511321d3c0a881f72eda26941074099917e26444c781f503ee3f6c7d28f2d04c6089411382231be60ddc4fa828b117500a64c881f903ee0d641a98351136e1b2c395814b035a057c1fe898f12b627a4492831d039a00a404c89c10979026642d880d07221d544fb4029917e0ff44db895b040626444c7831d03f207dc1a8815f124a0d644f481ad02960d4c395833503ea0fec04c825d0122176c1b38945138225e40148efb138a1f0c440877f1de65044178402992f207e419a82170f4600a210bc577117e097c0fa82170ba61f0c3d888810be2450c31d8035051e039c6e649c189ae137429c89f08bb707340fa81f707123dc47788fad1016085c2bb87a90f865be40c04099866a0ff44db895b03f207dc1a8815f124a0fec45f8203132207d412d85db1ee23bc47218217240e02622edc3fd136e256c0fc81f706a2057c492825b07f622fc1018991131e07d41b389c11dda38f40bc80991ef61e1c2ed87b70cb23dca4e0c3fd132207e40fb835102be249419a89b712b6) (q (ReplayFast.packedGroup 6 0x7e40fa82031f15053608b80bd003e07e40fb8029248622fc14486070516097447d8091029a24040bd8903066e080c18e886f100e200c3f491bb05f21c94462417b83a222fc05c835d10de202c3c9845701ad053614581f70052181c12e95b108360a2431d8117017a007c0fc92430dd222fc01281f5130a24144ae833706c2080c7c88eef0a7e220444391190f7219647c38155087e3e247c684dd2831045e05e81f903ee00a4921811702f605341448949120a25741b08939065a24cc4a4417b822e02f40fc81f70052490c4b58919130a0d844b3414d822e02f40fc81f70052490c0a6817b12de26241b087e1128505ee08b814d017a007c0fc81f70052490c45f861b02f6257419b820f04ce4cf42d6890882f702f40fc81f70052490c4cd8947241e08a20a6c9b51209045e0fb8029017a07e49218117120623fc1ad893d11f9045e0fb8029017a07e4921835d06ce251c49e8936817b07e40fb80292486045c05e814d128e23fc13189490eb605ec3ae860704ba0244a9684d709ba1c4c36d895082f7252401487f702f6252a131c1f903ee00a4921894711fe05440cb88bf050e0a2446e89570eae4c0429497531cc6135c4a8894b0db65732130d20f128506864bb828711cd05360fa814d1f49065e0ea81d3039e241414388d8817b045c4a9801f117e07e40fb8029248625ac1208919032e068412188d70dd207ac0fa825b04063e147788fad053a0a6c1498577128202f46e580e72b6223c4907841b130a457c18e8623237902f62bb88bf040607ac119803522861ec43d9876b0f5e220c05e804d0c461a942f8918f0faa165a0d0c8bf03ea080c7214197805222fc0fb809104ba17a43078607135227ac04a861b11e20a1c9678984822f271c4cd81f903ee00a49218117029609840cb860f04ba0244055929310161e4c0d0890311b2056499d8917236624320d0c14b03f207dc014924302a2054c4708969267646cc4b1419783f207dc0149243032e25840a8890a832f07e40fb8029248609843ad81a1032e0354ad892d124d6097404a842f0c0e0b92130c95d02a224120cbc197003e22fc0fc81f504c2054419f890511b23c347c2828b04c6247c111822706ed09860fc81f70052490c48187f712b9045e0fa88bf003e045c1308fa48673220c3b842e583aa0ce445f4267920a139c4bb4117933600a445f825f03ee045c147875d0c0e0974048826705ca073c0c087a5100a4a4c4bd42e583f207d49bc8905122648bc252892284cf00a426b8713029f1b6c46f41178a1e266c0fc81f526f200a445f837b0516053c2f4860f04ce075494988071016229c0d5811706160c4c18a872d0e6a49ac26b87110cee0b942738339923e186cb2242e5934e51ec4d74267917e24144c48977039e08120a7c28b0aa607d42ad81f70f45007e00f8289029d09961b0920f128108a647f83611269053e2a981f50ab607dc7828f77044e17047f3401f917e097c0fa81f7029e08a44828985039e007c147820f131225dc30d84e7267a4a0c2d685e91e1209740738dda803f263414581f70052181c12e95b1083622fc47180b90c76143c46886e906f607e40f581f50ea6007c4a482030d423dc47b68f7f1dda099419c829d0a7e15dc3e887291102187c31187ae803f24140fc81f524760cb449c8361003d08a60a781f903ee00a4921822906ba24640ea875b04ce0a2c30388fb04ba024445f80b903ea07dc06e8f051eee1e4411188090721099e0a7822906ba0d6c47e88bf04be07d40fb828f123e099c2f4825d01ce3ddc6ed82251e09099e45f861b1232075470b831d127a23fa114c1f71e0607d47b885530ab6007c11385c11fb9083e0bd8028803f0a2c0fb801f002e265c0398dd8840b186ca93414f83f207dc014924312d607e40fb80292486240c0a7895d117e097c14781f903ee00a492188bf11c202e448181cf0c0e0974048820f04ca080c4a3820510161e4c06b8997044a08a41b38f01065a24da107d1bb10060816a418970829f07e40fb80292486257445f828b12de053c4b0817b8c1e25f20a7c61b039e139c8f0933d21fa21941158266829b080c45f4099901222444058793117e07dcaff89a5260900a60bd814f013200a44c8814d02de52e4102828b117e25f42f4820f12ba262430d874b05ca138c8f2937c85cb035420d83fb13020b944c284e9039e1df496592cd283200e4a2d883285cb02ac2a981f5074a13c46d983bf0889083e4be85e90836273495c88051132200c3f881cd0e9e22fc0f5861b2bee16cc2d785b712e2083c271839f0da64d4497f86f90cbe174c3bb9418840b2644014814d02de52e40bd814f117e263c0e6828b12fa27d42f4861b2bee16e44cf414d93aa053c0bd802913220534a5c82e508aa0a2c4be85e9040a25741b1887c840b0d7c4b4896b09b60d020a6c14f02f602ac04c83fb00522644145897d0bd20d641728455029a25744b4896b0da207542ed92f8829b1b4c172828b12fa17a400b814d040a4be426b96b2829b22fc4c48985130225d430d874b029a16e44464205917e1d3c0ea820513d62664404861b0b722244afc435993220a2c4be85e9117e241448f84830c3624640ea964482f7053c4c888bf04be0a3c422890f13aa26444bd8991075200a445f825f051e053c42281f70c12097404894b90836) (ReplayFast.packedGroup 6 0x2fc3ae801f0c0e465c035928713be1b540ac828b11e20a244c281d1117e02e405e811b03ee0974048802501ba1e2c42982070979005e00c806b017e00a400f80bd023615942ad85530ac21d7430391972d820094103801680d700a405f875d003e181c8cb81f704ba0244144828b004a03bc03584d9017e0a24012926b12f501ae04c8025017a00a405f875d003e181c8cb828b051207dc12e809101de1b540ac850f0c761ba445f837b03d6239c4bb88d30172074c949880b10061e4c0d587f101ae45ec1a3806b00d209ac07a8241067214fa077c8bf130223b43ad92d2802f009482d8553002e207481d40bf804a23e205ec01f0a9200a2012c0bf004a007c05e80a7005207dc12e860f0bd20a2c06a81f9248622fc4b081a1135a0d6c30d8e17101e24ea05fc01f00524a1c05e80ef256e009405381f704ba17a4145828703f2490c2a980bf029a566c08493650c2607944888315022e25bc4c4835b1285045e70b8985022e26020a6c8bf137e26ec4dc861b022f136494140bf83f207dc0149243117e189405f8117029a261406c89de829b007c45f81f903ea1d5c941932d09ae13647f7898112a2385c18a830a822f22fc4b789eb2f46278a084c0c7224103be00c802903ee007c053825d0c1e15942a985610ab63fb4b6084fb2e8d009645f80bd050e0a2c07789890c3605340cd801f014e07dc12e85e903f207d40128757265a25249bc8123062625fc4c6869b094a18fa012c0bd050e00944c240ef917e0754077861b021103be00f80bd014e0a2c01480ef13d504261c3819b003e02f4053802903ee09742f481f9248622fc9969287033622fcaff888b237609a41c381d5033a0dec0fc81f512d6254c19e812306261a6c2e440ef8a02064a05ec10901de026401480bd0eba007c45f81f7022e065c4a482030c0e211412e919712ee2604288815903d225fc0c1820f1309060e04888bf0172074c26c80dd03061e2c38e91bb1189083e258910c83d322fc101814d0172007c014837b023a4e843f681ab03a64a1c4c24197832e02f4014856503f2154c0fa832d02460c4c39a86952465065e0778117029a22fc04c81f903ea065c101923b1291065e0fc81f503ee3dbc19b8f82829b07e40fa83152476252418c891c822f02640fc81f506b6045c18a923b062a07e4174892e822f042445f80b9022e45fc4058793260a12e40488067042e02f208bc109117e00a405e81f7022e0534101860704ba0244982814f83a21e2c3c891bb1012231438e8390829b007c014928712a5045e04c835b022d046e01289a8822f009449e8940821303bc04c88bf11c60d6c46d8109040624f446e410983f207d408483371f1504260fa81f71eed03be14480bd832e02f445f81f903ee00a492188e112de266c4a387cd12e102f6014801f032e1d84ae28197017a03bc084899b12ad042645f81f903ea0a4c1018eef05b23a6a077c197017a22fc0fc81f50ab603bc4cd88dd0526080c77782db1f26466c0a78f8e81df22fc30d801f04be00a40cb81db0ec2525405e8e8706f603bc0848751133625444a585b70a221b543bd911d12a61a7c88684b1129d042600f80290ec2076ca4a80ef13362562077c019117e02e42b2855b0aa61584b608029003e5e4418a829301de0a4c45f837b03f207ac0fa81f70406463c68a8f6d1dde3e243e787d30486090419d81fd03f60e7c3f481ab05f2046c08c86a50d464832077c8bf017200a400f9791062a0664101918f2bb20bda05ec8bf11b6250c0cb899b1339009600f92870051007e487801f03f207dc0149243117e07d405e802511c203bc47987ef021222ec4a6836111b65cdc46e88f5040616dcbb18f7c821322fc012817b01df0094144814c804b007c014875f0a2e07dc2a9802503ea03bc04883a504b6038c073820525164e9c6d6961d0782020434240ef803e00a497780ef09e604244d040ef83ce03bc01441098032007c0fb83a504ba0a1c01492ef0ebe07e492185650aa615842ad96c10212045c945802903f21c34178410980521d7c0fa8017251604247d2887f20ca089c87740bd841e02f406a855b051207a445d9203129907a600f802903d207dc12e93472b61083e06a814c840b1d7c98640bd81aa02f40a64197917e05ee12f828e829b007c01488bf04be07dc147860710aa097208bc11712ba0d9c49b411786ba0d8449c40bd917e02e400f91ed062a1f84144809906c2250c4cd82290406463c3e787e927425dbc49f4099805207e40fb924312c9007e0fc81f70052490c05e801f013225ac13289188133026400f814d017a07e40fb8029248625bc48f836104c1026600f828703ee22fc30d809904ba024408b948711b24cf40a7c5b711e9045e00f828703ee0974ad8802909ae053cae640998eae22fc30d8197003e0e1405e80290bd2183c94180990342242c0bc93088133065c00f8287117e186c2f4928309ae096c3ab84e709b226ac46c401f92f6053408b80bd003e07e40fb8029248622fc1bd89010a1e065c3ad809904ba17a4307817b1206247c19e861b0b921a84491417b917e0d744b7820512c102660fc81f70052490c05e8901029a045c45f817b06ba25bc30d820f11f60264be48970841f07e40fb8029248602ac4b084e7063a43f20bdc1f903ee00a492180bd022e007c4818337117e)))) (q (q (ReplayFast.packedGroup 6 0x254e01c94c092a3155412a494f85a60b5c7ad494d8dea1bcc872494b80765d824a4c7391719251e35089029227244c7a94945869209724a1c2df1d75250616f9070927f19bc15a493da302166c2e240998cba026249dc64f2a9124e62f08418926f23f42e2859b068524d67ac8f550dea3cb2499c2030e9e0c74497d66b072123e618e820311f124960a781969247053c42c479d80f205d401c809b0f3a00121a7c34f04a924862e7839f0ae619748b0915a923f1b6c0b647978b8a5b7441d837f04a9101e07981750072101c3cb8112923b01e43f649198ca2171a0abc03902ae264a48bc0e50385244e75682df0592403a488cf5502ea38d2487c4e909b62b52486c1671217058c0164495892a4d5a484c08b082d2416b2f95309207080c190912c829f0c74101814e92030ce407548ff83624b9a47ec3810246070a47dcda92b8520a63a981d300da20a2062c1df018a070a47cc23b2cb645fa47bd7112d0923d619692188dab0a9436a48f38ebe13cc29b48f1a6b20502476c1e311d70494aea48e78afa5422472c2e511c7045c13e405f80be016c0e148e1837247047f6862f08c9237e081867519c923762be923691b748eca81847891b315e493342cd859a52f23f3c38307021f9c65c48d78ea20c842db936d22561b02469c0890385234605d86192649233e16f9336825f1ac40978f4f2ed200b419c81670385231e39e85a502120f7231fd68d0d1d06460c8863e8983064426046cf83221b3a45dc1912db503260c880c891730644a9c45d583221752446c1911bc9222e0c88e3890ff0644bbf468583221a1243ec19126850d0e0c8834290eb0644b04487383225b52437c1912925219e0c896b490c70644ab6466d832219b242dc1912989215e0c896b890ab064487b484983224a12422c191292d20ee0c894ae904706448f9480f83223542337c1910cdd1fde0c8938e81fb064407e47d58322484a3e9c191118d1d160c8921c8a3b06448be41c783221d120e1c191038d06d60c8863f07b906469208d6d032206d46bc8d1b044e34420dac1c30a3a532c6ac419183220f8c0c887d5266e34420c8c1c3032235c46a4804710fe35243e981911ae2512c0da47ef82e61e0a015c02b0f611fb6934803b27f91f9e5d68203163d1f8e2518c948fa735249f381c3a482070a39ccb89094a2e12398c26d04b917062a785c08a3310fca0045178af21f4a0dec65d287506d60da81bd031606446b887390e62145c28c946e8fc30a0c91c47d98aae1a523eacd111a760b6467e47d187d21f423e9c2cd24b5101e88c883d080d1f4624083cd10464fa2330c3370cc11f160209262879b12041e647a78af60b2cb1447a38952129462d4795859a218a36fc6df15b91e16573872995c6129457541918e52064426b87390e624eba0c8c1912856064428b85190f0a36ac57347858a2e1464a30477b894e324225ec1d5094a1a7c25e476b894a32aa0c8c72909ae06d40de81908e53135c39c87310a3214743b587130e2245ac39491f70ef606d40de93fb03191df660784db18291dae3b585170a321dde3bb8c708ef7357c6b38cf71a911dde63b84db18dd1ca63b585190e521dc6b088ade8ed71dac6af841d1a921dc43b58d5f084a4fec66e476ba3aa1daa3b8c76b1afe108c6af476b8a3214748e193e50ed6354c2178cd68ed710a42158ce68e53145c57385170a32593463846ff86220c4c19682b68df70eec1dc80110a960f7237cc3290b6e2392121cd0904851bde65c8d3f044e341a36fd5a115751b5619586f72ace0c3c39589b28d9f022409b96608d9b53ac9bb41299b520ae2005c00b02521262361c7570c8d044605c81108d4b072c2758a928d47139cbdc468184d6050231fc0612931118e0638ea508c64cd4230463d812a4662318c74b0cfe0c9437c92f3251918960b586e52a990096aa782a5024e009221dc43b082e1784389462383ae48b40c5461f819e00b22edc32d26a5174e0b084fb1e31094e2418253196e099a134c0ad014209a22e4c6690b67541490b4597a9d64454b70411183a649ca005c49726ee1aa415a40018002002c0884567850650f22b2c55b0b3e1674032802c8ac31b6c38745498f2a5812260c5a12d6d12f619295e327a5006600c958489070064ae4445780322fea22ac0192e49111600c96f085c3006417043fd80321b7a1e0c0192e19059600c81648753006431e43a780324caa0a3c019028d0e9600c9664870f0064922437b803248f2047c019011d0d6600c87a686830064a44433f8032426a19ec01927690cee00c93b6867300649dc42f780324e6a172c0190c610a6e00c92de852b00648df4293803246ba093c019024d09ae00c910084d30064881402d803200b2133c0190acd027604e86ef0f0a1e2444488870d0e151c89c4265827a4d2a131c22721c109867848dc71b5d090e65c8d1304563412120ce41044e395a114c1bb2f61085e19486c2841f1d3cbb642078d4221220f5c385157107a6063977c83571d4498c41a183aa461208cc1190529065e05d92b2830719c426041598afa22e20aac32f20050536041815482371d6c4ca41178032097c45f925281eb588cb8840ef864a56d205fc51326e502f63348d42813307c4679406b86b65772014c7552a79009639a8312803f3ddc1128dda802f005c26b80990052) (ReplayFast.packedGroup 6 0x3bb67fc82c91d853b5e454910f283106be0d7818a91af1a9c46b47ef85b21fba37fc1230dfd0ea600b83a8874b005c1d24457802e115a156c6e10559357e2ec8d5e9dab0124a7949d38ea2274a766c1cf23a13b2e3359476818b0e0c06248f5824623d275cc7612fad34463398d109d6312fc218854d082e008c2a7847a9d5b005c133474584021d12754c5a7038d3a9e273933c9c7b0404b74430d8d623d3a17bc30d05ed0dee00b837a973b4454a754b119622080c5ce4e1f9c3e38f45734e99a28a0854a9f4e8b81a6070a4bec41b12f939ce8e290d69ce359ec5d08321184d1b3e04286ce9cb70cb48c0494f929e4f22579caf31cb60da41b58a9e858f0b6c1638f129c5338a41b3836d180630e24efc9df03ea0c2a733d0bd1cf610848454c139cce35fc1938c129ccf35fc5ae4e63ab262b2254acd7f152a0c9c5644e5b96c20db45624af395e630cc1b38b949cb30e64728cc2906da2afa18dc6752a0a465218bc31b062e56022f8d14b0be1393e67b81c29c8f03fc0e142ad855a0d4a3bdc77b1945390e564832115492ace5598e4316c20d845e74e43a9160d9c5aa4ab3958a522c5594e4196ce31145ea8c4729fa2ea271fc2251525240e3508749120538f62758ca4871b07343a7838c9c7359a48694e2d8e9219fc3604b4d9d323002227c44f169938a671484a92ae62b22714cad3094a2b6a4f4c55d0bc627a40e34e25a87a551c7514bdf86ba2f7a48ec42712392e6e587820317353886590820317612e960448254962f2c5c1018ba49c3f147c9c9819e9c07147cb3887e389521f8a6fcca9716b60dac5b94df181fa22326f7ce0b21160fcc86d49b19362071a6f6d39d03be017c06291aa9bcb3e9479682251be5376631685a29b9f022c2094dcb80be46aa6e3c66905e136de797936b207d36c6ab183909b570e046ca8dab030e34aa6d5c1df01ce01bc03883a89b3f07341c84d958246257c07b4d8d90b64d226c5c8fd133a0d0a6bfc32306522e326bcc6dd13c935d68a39359204135c639b871283b33be46e740a983b202a40754d159a2a3c6c778822b1e65345668a823104463eaa6b6cd9f1d3a08947474d678eaa0e2a6afc4332eb904be1c0812e9a0f03f423d433d997232f41128d0682c7058c19e4d59844634326aac8fd01160cf2486c37f12191f7e3ef88869aa753acbbb4b43ad622d0a6a8d3ff22853526100821b0e8b32e43a24d3fa94234fa4b1c6d108a50cee0ef80e50676258a6a1c4c1138534fea7593ad07b11b3636693789a77410c76190790a2e3fe268ec3ed1b71346e0f380ea9a2b3e541139018921b24344b044cf82ca133a689cf311bee08cc8394d11869a03fc15c4d098b0a1a3a682c6e52a6534061c08127005a070c07f831299fb161461f4cf782ca2422679c2b905d1339e178925f05711dbe9cc94d3193d16f62b7876f0b7926de15289b699bb31c43b8d76b0ee130fe42d868e946b28d458d4c0f987e303c6224cd787de35d2439c8732dbe099a65fc0411c3d26ae4d58c26996f3e5c78e8227203d32c611582311de532468778e3498b73c848144241848238b2625c5872805303e2528c4097f731dc6068adf18ea5f6c6384b5986fe070a4f6d0f913d9243e3ae86570e6e36c2310c621121e563456e4b438e661d0c32b4b1f8e5a3472561cf4d1b6d2ae62a585570d1d2a667a28f5307d636e2452c8a50d812a4e7d8841f1f7529361948c4a946b080c5d449f784d6050a4facb7b28ae2d724f9ce0f045e3d624f8ce5b084e3c2a4f7c21b0432152ca1b49ed971a0ca45a149eb9882311c56684e9188249ac5fe49e98b361aca4f2c75d0e1d278e42d866f05e112f661f8c4716ce2ff462284bd188127865c6977b16d525d663890fd1819253e4ba82d5929e0b5477149df933a0c3a4eec99d25ad276e22584f1283d27664ce831293af20ec8cd49d58ea21b1a4e9c7530e9232c24e8d1c30bcd070639f81c10939273686b8e0f07e2423a4e4c4e91585271e2d58266938b216c9bf440d881a4482030c06108ba070a4e1c19107bd270602f8218937f510415a49bd933a071a4ddc4b107b526e60c883da936f0cb496b49b58e8a087a005d175001526ce082802c9363146c3568266935f13a454c49ad94e228a45378a3529fa29024d5caeb1946534c65549998aaa26624d4c4bf283d269e07e9214934b3b3476b49a19c4638a420f8e24933f328c65584e915d50f7626083dc933b1abc3558266933709ac0e145e18bc2071a4ccc55d0d65265e7378e6507ca39f224acdbd1ec20fcc79e431b97360c6c604406180c212524bfc97f132e41e435d906e932f1ae435e907092e325c472e4995acce410c1f49038932340f483283e52095263e24383da931337cc4c49064931b3144ac68ad092e3418c8298ebb080e417a1bac37512e240e24c4c3ed20952616a8f8e5493033a146ca8e6692ff406c80c86b7202d25f62fa91a692f7169c4de45d5840232e433783090baa099a1d1c3a30a0d25ae0dc896a92f306240c381c292ef03b40864975929e3a4a4b9c2ab005925c682783f31bdd250e4a1906892df412c6f983e7207925ae0d8818e92d31c1c42d4967826e04c44314965826e258e09881c292c304cc09c81c292bf03a407181c292bb014ca8e495b837206fc082495984d645424a9c9530f6d255e0bb86f51545)) (q (ReplayFast.packedGroup 6 0x3bc675c8331027a04dc09882bb002e096412d828f070646148c785851a161c3422b87010bfe1c1c4d8851d2ce203247338ef0a31f0a3c1c1813d0836183c3068769187e2ae439e863729ba59c47785185862a0bc4b44938b238e41728b9cc51187a30049258ad09d730ccc143827f0b8e4f5c7178b71168a2e3457f87cd144523ee47d94069c93593472446738e223ae433982b2964b2c9452f8bb318ea1f34639504596062e2c5a487cd14512a9e5758ae9154e2a1c3e68a06819317648b980c90dc538be4a18585295a411264bcf311d1e05d4717476b992e1dac6524dc7ab86371c23d517dac723f2cb2b93371dee592c71a50038836262c2838e669287250c63f8f5b05ba3a4a4f5d00313d52916522835d141d0a9615289b70e6a0d4a886c201197206240c3805f123f06240c388b88be744342f944d584361d1436e82011972086c10c89c10e8a006c00e891e87fb0ff426a5175837207146a15163936212ca721d1392ced34166d4934f0bea05acb9a82ab1a092aae7218329063a2aaa341cfa1003600743414c7d98fa129c63c4d999b32188a89dc2930e1d3ffe2ec8ffea27326748c051338b3a4a3a735d4e10a7d366605680a111a709ac90c4317862e3662042c08511a536665c68b45063e2d6a066c0cd07b536461ef89c3003605b24c0c9811cd636641f78d909cd70fc41fa8e6aa25b2afc61084e3185144967c88446825b04b4892512ba07a414c20f90668043074c0104ceb8ba233aa892c0cf2b6d447eadd95e1140137e656e8df8998f1744663510f810e105a886d14b07613f8600b875d1fc1441604381c292e7488c4b98352a207488c1a982ab06ae00b40db81b900c9440614194eaa1f30ae4a039766a1ef2b7c606835d17c133ae2bb8ceb228538a64a48e2915e517c62ba85f1076543be00883de962b30141948c60961758b4ba14a8995122c2c1ae8b14a18f0c9c61350ab8de244ea5e9cab717a542a69fd80eaa03f007480f50a78e8a372a838d6e120e1428e3b192be983b04944d886490e7a5c7460e509b83c21d948ce5097824a4ddcb6f821ea12716744e1507f9afe30241938b5a9d9b4b64766507b8b3a114276bc4b71dad41de41d8266a0e726741885071aa060f64a5085a50621417631b80d104f9416e0e384c10d65407e00d816d00bd0ebe1d784ac8a2f3ad480f90370a2e3fc2344c0fb05711a0e0b681908a831a242a08682973b2e7492b4de7a056379c1198f1e9d4f186c7534f27ac7e3c9a82cc05f2579415689b90fb092e12642d394f4a09f1e6c10c94eb043604b4b6f504b81f60ada62dcc5b203941267b78c90a08b595c7e582d9058a3c3a81dd6491d3d40e61a0845e9feb2ad47fa85b717a540a65738c2306ba2fa2811d60307223056acc8cae97932f2460a4b5596aa0d7c5ca4be586b60da45f24bd39f522f4c1b28c389ca30e647288b5e95bb2b74605836d15753e3e7c78c509af73514040842d1af5405e2258447098a24e2807c2750625400e6238bfd06d62b3265dcc090b6e301a608d09726d63d82558cc11156232ec6145001989231546298c010c321be256ec36906ce2b727d0cfa107bd3e3ea2b8c0098670fbc7ab4bcf93163e3ca024363979e0d8c6194fff886e4f7a5b6d3cf2d3e2dca06ccb6d16ce2d6c57f8b7101b22da27fcc1292b853fde6008c5706d62b427dec9911f79276e4ed84469feb2ad42db8ab69cbf41dc82c8e5f123a3cca7f1cff505923aea131c2631f8931fe16d95d29287250c796406b80d607ac5e64c11a82a2ac25f1cc1117c60d7c63f4f958cae478cab74f6fa66e58e2733ce671f2a3dba4e3c2e504fa093c4ce89c69fc3181c1ac86569fbb436c7e082271ea93f6e4d585b717f13f66b268ae69f9f3f1c11390e29f7b3ef47964fcb9d423b7c1138e92950b186c30c8a8487c30f8432b4fb5844e3ed27decdd31d3d3eee7ff909320fe03e47f04fad9d5e3cca7d5c5b717d93ea655b8ac89f47388c8a14fa1a3de13027cec7070e0226f27cbc3b722293e56215964e913b3d5476e90bd1fca227486f4f93992e136c64741af836e06ba7c8c56704b918be23097110c5e4f7a7c7c54f02513e3605888e09f130b6432c4e478082499207dc0fb1c8d3b1e22184650bad26963af8692934326844d28427085a3b1a2f0c5e108213e1e5b781a716b5378ea59855d1bc53dfe2658b1896b303fc07d8b5905653df65c685bb0b6e2dc2776d61b1dd902fe3a58619017d3dee2f084169ef33cec4278e349eeb554c42d45e18bba17827b9cb8928ae2d7a7b8c4bf08ed3dbe732842520f93c968468f25217d3db68a3941b0c6604227a7cd89189d04be09781f926f13d36230845f271606c40df95e690e7152ca2746498c9221ca711c0431c453cf62738adc9e5716ec2dc8c34871b1b4c1c649bd870226f273dd0631cf605cc76e4f25884239f2790c5ff133a3c760f2887e9e273b140e34f0d8692348e69182b89e171abc9604cbf807a32fa711c03b007e388a784c15f17493bee77d943c9e070edcb9a943c9e033b6c73c817320c13beeb9a941e9353111c4d4844a8b83155c2e04bc786d62f1a77cd03f1ba63cba558cab115da0d7c55f4ef59496515c53541b38366062a779c5b90b762bd2778d0891ba63d4a777c34108c93bb662285b7188520e62ae88389d5f3bb416c82c31d5d) (q (ReplayFast.packedGroup 6 0x3372436cc77181a0d7c5f042c7819207f40f4825904b60c5443689ab058e2724798907505be3b024e4c1931cb10b1e18a89ab058e25cc5f3946b03264d6c4e4946b16aa1ca41b38bba97cf44dc19949c99846340c1ad932317d126ae5af90fd171121b606481fd03d2096412d831505760cb40c989ab05e223ecba8920110da2ac44f1835713921cd4902876b0e520dac5dd486d84b6064c00b82590c1617fc905912717da40a4acc89c9094a2fe46478ae3183e2f9c436975297f3049424d872d0ce52eee6018c2696ab384c7af82251f91278e6118ae706d632924e4ce8328ae3b940b98abe935741b46fb8f3120820fc499b48f396aa2d823fac20121f632e424e872d0c9119c66d495c306a60d443389504867316dc32140c9894207f40f4825904b60c5461983390c1e04ec196819305e223ec06482810fea511c69589c08feb1fd447987711b7e515c2d68b13184a2afc7538c0c91e731c45dd8ae71662080c72447f59a56449a320cda92c99032612c8c33062a07f425083390c1e0cb417888fb04b604d409d828f0706190406490fb04e61a1468887110e5a5552064c0c91ccd19064e48c70867330cc15d84a103fa07a412d8315065a064c1788bf913560ce43fa819f1ada36fc87d90b48673096c0f4804b0ed2171c196813b04b21904147833911cb511c4794339865a005c6d98ab106fe0ab4155801906721a1468884c122051906306832d002e09641c188e504ea09cc4f186850c820062472c0171b662ac415682ab11c935b67ed819f21324cdc7b2419f9c3e067a3b7c76f1e2d30ce25081fd062a250c6194d0398460d9c5734631984618c46524c3396be069c5c449c998e630340d08a5e907301ac57983991b52272461441fd866207f241acf431c0208947db46738e6a1cf44d841fd84fe0a1c2f481fd065e2a9a0fec1fd04fe0e54143839303d2096c1978673106a0cbc41c9521179f0ad408f8140906b0cbc1be88350ce719cca90497392e6570a553cb4917122c0c5c58a2904061d5c68141fd84fe0a1c19781fd208a2e320fec5c704b609640f4837d07260a1c1ca827f0c1e0cbc41a8bcf03fa53ac10d85a70c434dd41d641fd8c1e106c6d9819303f90eb6310967083fb36fc553899f02f226040fe83ac979f244c47981d8906b12840c9952111e62a9c6c7883506da35b464b82df044a3eba4b9cda9232920d66528a71166e32ac65485b727810b1e163883491e7086c4e086419a221d1229bcda926f50cee6e28f6b045a3bfa0f4c1e9067604dc09e86410e1a1c1c29b464183d20cec09b813d0c820cb42c283151a162ae4a07919b12e519064d2926e8a6b559432043a5812a036a0f4c13d026e04c419d801704b2096c18a81e9065a171c17888fb12e614d407285f9255a5c0c399833f074a142a29ac5c72f7e0cb409e8137062a45041479173070614d40688ef101f6262c4798bce92e75efc15d801704b2106cb4c860f18660a04038806f27ae17e4956872d0e5610dc90289731eda2ac47de4c33af7e0a3c8b9938b0a6907a619d8c3303d20a0418a8e890bd23df45af8a291716235444bc8970c853a2609e833b186607a4a908e890502096418a85c7066651ac89b905d228e14d6482968883d304f409b8131002e17a414780e500e201bc29a85f9255a5c0c199872d0e5e1ccc26b88fd067e142c21b81e91d1e2d7c54e8b8f170e07341cc8d889d1f0ccc2e380172a42570c17f91371a023db40b389052d3e4002744d5c3294e4652727c095252938ee74b82dd1ed530ce09e91cf067503e67ae8f071e9603e478843ad9c761adc71b41fd85b63f440fd81fd1d120eb440d87891c76518c7c082271fd530466198f3a918f3f7c7fe907d01f2421a3f1c7e3118d2df65808b47144a1f345be48c79d5e304446347e39d5e0b643f14b45968a2dc45b78a2315fe3df488d4c118592089c7c248c79d3a089c74747e38586089c74d42c7858e3d9c16190108677005c19d87e3065a04dc09e85c7118e01c414080e500de23f448294eb2eea04bc680808b1ed9231e19d87e3065e171c09e8131065a005c14789052eea1dec4a185850d2652b42ff8f9c8ef7171c3bd47e38676005c12d83150fc604dc09e918500e201bc1d48eb90b8e241460888c705ce342caef87010e0e120c66b84c0918f0c5419d87e3027a04dc8c2807104b601bc1d48eb90b8e241460880e50262005c12c82f111f6231c0f2860b0bfe393c902872d0e6a463a727c6211eda35a472748c780de04f409b813110e6506c902873f118e070c07d808b179d304612c841b0c1e18343008c1115721a3ca079741283530463b482bb002e0bc447d8c110c42464e90291918e6a1cf48c7c73f136130467ed8c1099af351466b8d68921317644844b5996b20ad28c2c7e3027a0cec12c828f1d72171c48291738706005c87d962b20ba00548a394c30d5a152c2aa92051b8e23ec1788ab90e0e1b6c60e4eb98fc60cca717d38b21f641723f1c27f0662171c9eb813d1c5e1dee7be89e121a918863f1877a86773ae41978131065a0e0400b8315201e039419d833f0c42183c8b98b6a8c435b643498df90c42142483a500f802e0a3c8c2860b0bfe26745b58943295a3e768078f9ca30b1a4c4a18b6aa2fb36a415b4ef1a0ba43ec38b4eb99d72171c12d8ef105020e949eb82bb22f9) (ReplayFast.packedGroup 6 0x9fc05481230502403a06cc32f01b203340f4828f03ce048c0a040d9819a07a406c830d0afe41ec2e1430d81b207a4122cdfd29d64d2a06cc5c704b202a4066830d03d20c54b388f87122651ac9a540cd870203240f482590b8e0364122852d096211cc6fe8d8520ba0f64066885688e7036413f8245019214bc14085c709ae07a42f4847309fe13d494388730df111ce05480d904fe171c0f4878301b209fc12280c90a5a0a041c08017062a182c2ff8705133a071c31b9688848b032406c827f0152091206cc47309664cfc0648473096614bc2e380a903d2005c12d804b051e24047528dab003a0f6c6fe80d90f075b646fc90791e6e08cc6fd40d98bd2183c279894301b111ce258832f015203240f4825904b60a3c69586b10b8e12841c084d7062a11cc34291cd01861e0ca4e887f1f1e3944b0b47839bfa2c644b98711aa423e1a122c4d7062a091234bd37912e644da186c30d0ce244da239c3811b2a0a3a19ec2d905b63b3a122c943135502a619880a8843b166c43f417b9e763ec41128dfe82b31d444a340a9819207a412c825b0bd20c5410e84730c1a10dc05481590b5a170c147859d222a11446248c0118a64c6c52a415988360aec18a828f04be44540ac8c0118a6312452a81d111dd0566ac889812a165494548815926d6450c03b87b10f6e1ed43e18787111222a4124824527e242142a386968153171c12d80c908e607a405484370c021834307821d057609642f4817b04b607a469595f304b217a419e93a71d4a1cac1ab8ab12b22400219ec7690a120eb41968da915620cf2239c5c7019208743fb81e904b2096c2f4847310e60aec26b871102de07cc0ee84f50df22604ac5950b2a4a056403b878300da37fca108e0c83e707cc07b47118a1636a4558959112d911ce064821d0fee135c0f48017062a182c2ff87050e1649bc38884732e7e0eb2239c28f0706135c2838711075a2fe423989b08fef087406481e9002e096412d83152b2a46e44dd860b0e0a1c2c43387f6937717a4439850d0a16346c7528da9090a2ac422890008fef135c30585ff0e0a1c2c0f2970313620eb4ac58f8e8edf2ba455f81d11c2d14065258a0706ba290210ec0c903d2096412d85e90942171c10e860f086e0aec26b831502f613fc7c78dfd0b2e4d2a0bdc41b062a14046fe950b2c2e5494548815922864dac55887b10f6e0cd43e187870ede165c718817b1cd91dbe06a828129d6510c718450189ae2b446008f8f18ae3fdc0e684f11e9d0e363b7850a843b171c15d80c909ae07a412c825b0bd20c5410e838d10e65654147825f0a0214bc27a86f91bfa542ca928a9102b2450c3d882f1246a1f0c8e3898b115219ccb1c46f9851e30046278c5714aa07446c4835f26962f5c13994df0fed140625084d71f1e37f49a58dc921f50e3610e85c70942032426b81e9002e0c5430585ff0e0a1c2c2808710843b171c06484d703d209642f48315043a142c6d48ab12c2e2b446008c57071a2f5a10ec1e90192096412d860b0bfe1c1438586f9062a005c26b84a10b8e1c441478383096225b46fe821d20ba215a4b6cad118a630f462a8a55012a16dc73e47119f1e20e46fe46f981921c2c38285ff0c16171c15d81e9002e096c37c91b91a561c448c884b30276473442284f31a8645ac6fe9049187920e610e934a8ee3292c538836b140d1dbe6d48ab08e230e043058f208153581c05446f9a3723c72229c35f08a51bce5f98c3106ba2bc2339d0bf07e6381210ed0fb043a26f21a6c1c3069a412a29bcaeb15da2b8c37990c482b305642bd8571213d032612d819301910aae42b91ef07b1032606492ad0b8e032446082aa8733365c6df42ab873203240f482ab0a6e3944a358db28a6f005c12c825b0c161d7c38887350e6e1cec36b82930dba21bca3385ab003a26ec752905d051d0aae1cc80c903d2096412d804b0a6e4a7c395872f0c822ac47fb82ab06ae37f469591c711c60a3a320d61718aa25b4629453782d203221ccc0c9118212840f4825b0bd20c5429b82f12a422d7c5c58a9d0732363c64b81cd046637d439294e9171918c61198df28a6f03240f4825904b6182c307875f0e22490c36d82f12a422d7c54e8b7716a62e1c6c7835d09c23cc4689822524723f02163cbdf181507f6778828e8193096c0c982590df21dbc4b98291058e03240fe81e90bd20c543b58641107218c45f386730a6e44b47c9917f100e1fa49b68bb909b62f02339c2ff0ce62e62318c8390c61190612c86f90ede25cc16380c903fa07a42f483150c1e19043b88da926f6449c1c082ff226e06b40dc904b0b82380c0ec464195ce2d543208c708edf096c0c9876e91e72e1c26c8b768feb5a94614835b17dd1dbe37c82c72a421daa318cca1194a2b9c2718c991b522fa4369863119451dae5c48a9d09ce13a45bb860f171d1ca613e828e86c723cc1b1836906b62fd237cc2c7019207f40f4801704b2096c2f4831505760cb40c982f111f65d449008729033e267c30686010df22fe4339876e8e5309642f4860f2416449c3b88b548ce71dac2748728867b0cf400b8673093a1fd49048db28df3067c6118ca113c62b9c37c93990c32186c64c8c83166210247784897912e580a5aacc231942328c8148d670b6e225a3b7c19f083636dc5588da90ede44b24e4c7711fb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44e433580c893670e9c4d9490b8efa136461646bb8d762d821fecab9281e0ff23edc3510fb6242a5ebc21b0b4647bc7544a2b827a0bca513c4e509d62a7a50fc5d513b9284e5098a2b143e54bc5134bcb9d863ccc45b906a978f27246df4bc1836206fc0a1476f8ede41825a8d48105e52b8e1158f56846b379c11a8e0d046236e211ac235045e3d5a4adc91b192208c479248e384fa256c4714ae1810e3bba565c4d909ca327a553d423154d1b863708354948f0224786427980b609e20cac51f032928c63ab930093d3072c96445df8bbe27a23d5c1df1aa917560fc85d48877020c21d42538f56094a330c2c30cc10b8600b82e08e7f3a64a8140618e7e01823d7c6150c2e1eba4d5c2f30b1925fe6c982331cf90ffe1ff8e7a92e33e5c82e4909921244144c548f391e62e224a0ccaf034e30d2376cb7f16ba0d7c5a846bd8e5a464235dc1d3144116364a78b8d2b9e574435d86bd21c514de0e99536884b0afc3ed806b12fe2e32203c117051d0ab61948321146102fe07d82b0813325047748f631d29006637680192d32267a00cc99f0c1e00ac21e843304b6006472889431d763974829842520c500660158587133e1bb48888011087a4ab425884a1253e1cbc39685c70866096412d831505e20cb423c81fd07b625c417884790576183c00b8407066a0ab400c858d0b56080404c89ab017e14dc3b847f3abd61fcc523835d1421267e95d802a889f113c5c6476f8ede3b6a44ec0152b951dbe86480f31ea639e457190d48ed707143a191208133436c86f90bd1fca3d5404c90ca8ddb00ac12c825b0b0e17a41dc83bf086610f430786012fb21bb4147825f0ed51bb61788017062a171c3b4828f04be445437684b323220cb409a934b11f643ec24f46ed8ede19c44cf40bf95961bb405f476f913a0ffc4b8877115d22b8430c876e933f2ac48318bc1133d2b1e4a18bc117192b069c6955692833afc4a08f2e8ed71dac44e4abd936a4d2a552cb7b094a2de2230d12108c218cc1ef40bf958e2af456080bf154925c64a189708aa3015c2a84bc1a0c2419435b9068977706e467b84608ccf4454a758666813315c404c4407858e2f4c55a85b5219a3b7c86d8e7d080e42fa3cec79d007200fc71a479d9d2600ec7134425884a1e721ffc9ab07fd09e613c8218948b291452746df8dbe0cca4cac995209a40fa5dcd5e708cd2e66196869296ab3adc16f9046969f0dfc158440d805a03e42064b4598a616dc62a4b259e5a05e471a476b92861daa573c5a128352b8e2b88cf0955f31046218c4517fa085c61d4aa7802e34f422249b9a92226e2548c75f25152a16823905107ce37ea520cd8b0665278e7648edf07e6368a4ebc52d1ee90f061e09374937750f47a649ab82ee05e4713499d8e021c1c43349819fc60b641618eaa92db13a4940491386a20b1a480c52d1e25231e01b80411b3520e605080ad00591fde05080ad03ae1a023c1cf750d291be65a78b5b06ba2a5a36fc99d021d19ce5b98b5b16de534c54b466788c2117c067963080bf017c1828e8a8c3f06e40d8818a8c17481439f8bf88b8716d432194c713a914c6ac5834d07de0fd46ff434da11a0fc4706430186020c0c1a6822903850b1e36f82c7178e0cd41b286de8907186430d8bcb150a0dac596444faae6398a186ce1d044a3f52122cc6906da2b6a108c233044e375a0f4c2c51d2501ae03581e883d741946f982331e5907a60f5844f0421079e9998ce6832b274c3a68757196903e6065861e81b3016c23240cd9c2202a61128fc6811f0d6c557405188ca032c4c5404b8e5a0142015c0a903d2096412d80cd03ce342c30087790b0a1a3c8ff8ab924061a4c15d8d0b0836503ca56804b011e564406c845129da549461f954308b6113401588c6811f005c0ca975b011e49bc241408f9df203e46e98fba80971da40258017032a5d6c298808f0281079e0f480cd0152161400b825b0c1e17fc38687010e0e079c1be828704fe275c12285330cee0c3471c8eed1886311462086bf14a50c3660e967083cf02a42c294ad03d20c340f34483a32659c2186c6650d16155c12d8d5b12d20c342e141e781521c1c38081e9002e120c3a281058b8e4d2a066c0a9019a1a4c1988104805719cc0158658820b02a412c80cd1a1618040f4825b0b0a52b4a078ab924061a3c8ff81e70cca199c6ad885b0c16012c00b81950a5e04141478275269519060b98e968c17005c41c955483cf1da4296819583262ac43204105abe634ac0828900819b02a4383870d0c1e1614a5681e904b6356c0f38695032a155c3348969061a170c13f80cd11820cbc25981352e1e399c59245c3851e09d4087430d850e34ac6f6810e83cf1c1c380870d0bfe161400b81e7253e12cc19889b108ae0a3a0f3d28b03ca458a087c10f066503361be827f1ee903263a28482815307a406480cd015211442e390fb269503666a28d6907e20fbc66440a9819a079c8e7827f050e032405480d8819b032405480cd09420324054830d0962250c5c68f7d02b32e145818b8b02b22d2227fc18322ea350c261887488e707cc286430d819202a42f481e7050e250c55341e7819202a419940d992862d12066c27f066503260f480cd03ce032406c845104fe02a42e3959102460c34b9e8e50861b005c30585ff0e0a1c2c41c41e781b2) (ReplayFast.packedGroup 6 0x4d409e80c301c6257c03d84b1013a0314b88862f0e5e4a2a062c28b0b8e031206ac1e51a2503166c2934a813b01ec2588135018603044af8017013a5c9c048808104ae029414382810516171c09e81df018a0cb417380d515720f6410d8dfd2b2e1f6c1638db281ab0a2c2e3875f09aa4d2a062c28b0b8e0ccc34989a515221e0c381957504520c1c9a5407b8186005c09a80c112be0274b9380910102029407182810516171c09e81df096601ecb9080c5065a1c4410d81650a0e2f1a062c01701c60a1c14083331a7603eca35812d053501ee14585c7013a0304b93802b01863d0409a895f04ae027c1438281027a0c542508be5018a0b9c4a08fe721c23d5c76f90090ba21f1c330807b219a132c85f40c58516171c4a08f571c1a3b7c11282d91f863e1ca75949a81870a1c145809d01825c9c01586770b8e04d409e83150942077c06184b11d4a09742fa91a71dda26e46fe8c4517fa59f456640c3850e0a2c04e80c12e4e00ac2e3813d03be097407591cb12fa2abcba5934a818304f40558281239a027433b828b0b8e0c542508287018217a40158587071a096430794ad0d1e06e40e2869315720d441548f7504361d1c6d98ff5156a2f4c2418534818304f40558281239a0274145825d01824bbc69589db1ab61a4c55c85891c4a1a3c4eb8448818302ac04e813d03be0a04143801704ba473414584b31a5603ac6ad80c1065a0b9c77d95ef0892162406183fd0a11030e061828b1a56171c90b86990aaa07ba060c3330fb2372c0da937916325514a5689a90a9a115204ec3750516171c09e82870b2612c404e802b071a096c12c92bb27da5ac46af860f25160054395835709a611dc0608ab11795030614587ef1fea363c1198c96813b169c2c98375026a257c062813d03be04d44af80eb01820a2c2588ea50b8e03540828b931eae39f476f90e31816247404e90bf19a6436a082d50f08f2302a062c28b0b4e3bb42c98287026a0dd4062813d03be3a940758d5b04ba25f41dc854b0a9a153c3f68699020a485c1a5875f05c11fb614585c703d5169e3f6828b027a02ac2c98d5b03be04d49a3841b050e0dd406285c701aa04144a18f57172639f476f85a721c504160ef828b15ba3df419689c102092b766168adc8fdb0a2c09e80ab0b2612c409a91cd06ea03142e3825d0fda11e45a28bca8fdf3bcc56d85b715b1164e143828b062a12842c9825b04b22f9414585c701aa250473e8edf21c63f9c7ab857b1949164e1ba81350fde164c4afc09125e202044af47ef8156164e14383150942346c14585c701aa250473e8edf21c23d5c87181730ae6164c3f74d1b85160c545f2c5c7128241923f6c28b0b8e0bc477d8be4871b077c14587ec86eb0a040dc81df03760dd407d828b0b8e0e341968a4711f61eae5a28c0a8e2304b4b90821a871b0dd4143946b0516171c132437585161eac4cf8d1b0516171c388858b06ea1eac0dd81b9026a04f40ef8281050e095c00b82f12a420ccc7be8d3b096634fc296862f1b0a13fc9d68bcb22760e3269fca911ca2585c5b54d3ba6f253ac3338f7f01e91c463d581b9027a077c97880ea86eb0a0414585c70f56346c38884b125e204f414585c7050e095c178952106663df469f83751bfa1be49218df88e234bc409e831509420a2c259828705e21c4268dc1b9027a45ba3f6d0a900551eae0dc813d03be02ac07545a782e61fb42c9c00d0b2507d607293d903ea01bc19f87ab043e43ec2ab85a71a0e127a3d5d3d903ea077c8a28d1b01f61eac2cb4b45a86a2d12683c1df067e341a68dd2792289344e34587030e12416a624c7010e0e416a0acc1591719211e4239134842f30046288c5518a6085c6244b939c1e3d6411990e08c6318c483247118e2237f42439521171a302c2da8b6326262e4a688c28b0b8d21561008cb92d2648b442a4d03aa0612ca3ecc54b0fb12f9614580d517c926364c68f8e9a031624a5646bd8d7a127a67bd5611a0133c68c0872d2339339e16c9336920f241c673909f0ae64272673c56b0ada428266ed5ab157533261f38ed096ff1ccc9af4a278ae617dc8a5913c935f52ec70344e7935e289c27349af96fe26bc5bd4cbba8363db42aa855b19ed329603b87ee9933171c7be902a9807300c6304c8f84463eca641ceaf1e2a3eb262fcdb507ea3cfa620cd8504fa4174ac349f193e2398261dc579287d0dd61ba8d3a937334ac8dc89b8955f171c6fe8aae83d3050c092812313da253c0f44c35928240aa619d0331d6a05d472b4aa5954a2e9a5cac01705352a8e445818f0376056c70a904a89cf2a8c2738b9498632d8c87e8b92928325040d38998985b3cac1b38ef2985716d4b614c0ba1c643347ab88b71dbd26667958cba9283300c4cc8940980716ec2db8c5e813b15cc04e4bcb979641e25fac1cd06ed2fbe0e180fb148d2f96a908f7d1cbd2b2685b90b31da622dc7a34aa59eca088c7e641e99efa2524818416793023c3c0f48f2c82c7059c0b149998b723182189cc2b159105760ae8fed13323dea093caa513e9017e00b812700be0c4a552caa517192f265f28bc88997132c2094be9a66e3d2420f8e1a80174ddc005490b81da044a3bec77d09ca242a5a7c2df1c4d24fe5a7893e89bf329426f8c9897cf2884a2b8a2c97bf01f406940c98e0e1c042ff858513ba)) (q (ReplayFast.packedGroup 6 0xcf430f825d076e448219ed40b0eba0244040833d246620ec947433d86b2502c04880810312061c05080ad09ae18ac3038289002e4a1c762833d0386119c1349092867b0a2c424940b01a24164b0f8315258a12847c78975233e01b477a41df867a077a1acc62b0c0e1d748cb80170e2a1c4c0c98581052610ec2ce896b08cd0d0ebec86070e2a5c9c0eb80170eba181c3899287232e4c845bf85e10e2a1604149859d247e017cb0f8343026a48d40c9818f015a06e40ad856486874dd422896211c3605ec2128c0e80bf181c3ae91970516005c94394cb27ba017caa083430e2a2dfc99085810fa60e1c8a081d708f6106474392272aaa19241d6957c86870a2c3ae8607232e017c00b835906864f7417987030b4e20ecb3c4343a7ba532c09e832d03ae04c491a834f0686169e0dd8081012203da1a1c88b03ae25e46f8825d199e177c12a405fa7ba4b0c14486070eba0a2c2d3833300be0e040eb8123246a0d3c0e183430e6a1aac9a4923280bf169c144828b0e7a1d0c316840d018618ac199812303ae17040c380ad0142247c02f801d2812095c90545c183ae048c316825d24be579a2d3c75d232e0a2400b85a70e7a1cdc3a189ff0c5a103431586292cb2170412e91a71826208caa8827b046917061458189030e02b40508dcb2c3e0d3c4cd45a78b4e16843ae919705120a2c94381d70b82153c2c08d7913ca1cd42e192d702460adc1c3813e8b87135c145894f13da582c2a7838708f6170c2508f728b87409c90283ac8b83168494385c50516005c2aa87d90b3e44e44a78b8d17122dac51482071691169e2d0875d0e2a2dfc6c645a18eba195a2c9c3b90776152c8774553a7e24c7c0d14535a386373c0c64517974e3e6c55245098c32186c595430186022d62269c54f0a9633fa265c70d19f9122e3ae85810e0217ec325896920ed06f61d081bc890730ac46a4463a70e4ae214fcd63053e336222ac74f0df91106847907d0846422a212c4292f1d103e2c0863e881b1cbc6b843fd81be02d423243a988be11940df8908871b071c18188ba8443140c0c940d9a85203641104387802a007403943758c0e00aa1a7c05301a50cfe1e8849c86370c1c10d417d839602540be43178b7232d2185c61b2d510ac61f583f52149094639294ee842f3b7c87182df1ead07a6220843f0e29077e5aa8f28836b161c015412f8b4246b208fce1121c60fb485840d587da39ba053c5ef0b85027624589a680e317049a4406f813a039c04e807100de01ec0ef83a8813b01ec053809c81871cbc0da409dab2a01ee14585c7013a01ec0ef87330bf20cfc145806701aa335c03896b127ce1cec1bf873306fa030a06ac38107060df41c340c386361bda04ec28b0b8e0a0404e833f018607a4097807b120a030c19f80e7013a0a1c038806f00f6077c14581430bb606dc08f812515ce451c4e18f6d0aae156c4fb840d081e0bcc55c970301aa31244e490f1176a3bb481941e9a7ce0bca097c09d025e030a0b1c30b1e164b5a097c28700f6077c14585db2cee03965a2902a81870a1c061809d067e01bc03d81df01ca050c092812f0fb24f9c1ef8904825f0cfc04e807b03be01c40a1812313da04940db828b025e0efc2a7855303d22d640b189f6825f0a2c48289c30aae2d64a908c9881870a1c04e807b03be0cfc03880c3042e005c09789f6842f01ec0ef81430246019c14586932e060e1a097c07b03be050c091811f036e019c145812f077e153c0f48b5902c75c0c212412f862e058c1588251241604ba0b1cb450a2d030e072833e813b0cfc061935901560a0403896b1077e15342a9834f02c60272061c33f01ce0a2c015833f026201ec0ef82810186241407281c3002e058c1ba94c30a96451ca61955b0aaa155c6838bf88187030c140828b00560cfc038806f069e005c0b28163042e0dd612e81b906e90e1e6008b1d168a314447c8baa842f01ec198828b0056085cb8192ad0a16276c12e42178516085a097cc01163a2b445a28c571756073449940c3850e077c140833f026201c4037807b0186241407294eb038604bc1994375ab4e5b92097d775025e33dc8a3808b08c1030e19f81df05020a2c00b813100f60ccc07281c302c6030c06283752e0659c45a2906e86eb2e64b6c8b4520f10d3e19f81df0262245a19fc07b03be050408f8121172a57ca18dc70f15610b8636e829b8ebe1c3a114d57904b907d69d88e3d199d079626083de81d70fc41f78dc081c72dac5af8b89170a128c0d340c58df2023e66e8367011d030e89b831b0d990306b178f3a813f369c4ea407b80f6079404f40a58a0e400c878409f8502030407380c100f6029404f8017070d030606084b101d6038c099807100de077c072801703860cfc0618cbb08c623dc2ee8bba818712c403d828701d6038c9ac828b1b9e030c2e38b451e4a0312061d3590b8e35d448d80c281830a1c03d80e3026603020f2ccb91ab234ba0dac7370e1d03ae143828b01d601bc03880e5036a4bbc00b890d0b8e2d145589064836b03ac0998287015601ec060c4a1051612cc0fa8d030b8e30d455580c11cfa041676f817320c903ae05580e380f6583a062cc7506523032061cc4516363bb45fe8c43159a186c1948bf4818359dc4cc85bb0b720c745e2409d974a0972044c0890452178c1a7407b8182) (ReplayFast.packedGroup 6 0xe1c69182eb16ea28945a389251601269658d8cc292fb35144d28d7b12f92c6e1128cb8961702440404ae1a84e41620d9c37d036643da3a2c7030e121d1256ec4871a8121de3ac8d9e86f30de435088768b1f109c2c749d7890e275a566c4bf076d2af606185a093af3dc4011970a806700cc4eb458f8b9e01e48ee931f0b1d211e0798846955f34d42a04aab83a21a843e34aa583b6062a548c06f2c5638f44244a57832a14a2513c1cd1a591a1e3438547144d294e0b9803901e2197c19b8d4d0225291e09e81370bf10a1661d8284946333246d146878ae61a1c92e839a8faf1f0c3eb865f19810c1618289c087ab0f5474980331b711f3ea8687ce93ff46ec3f2916693ef2ebc36a8bda92ab1d444aa49db8aae0aa410f481d911245222dfc2ff1d95147e0788dde879f3ac440e8013002a378a1e5c3cb094e0f3a211c5bf217e107c8468ed5084512be28f84ae884742fc21190da93af03c432f939693ab13ecae142a385ba03c432f82a2939303cc16e915d2975271e08182ff0cea3fe203dc12510c601ea49fc2d90c5d177666891348b7f16fc73e41f783ee1772491c5752f4d07d625881f490ff183c61e476b80b6349219fc6ad067d03fe07f8a46836b180c0da453783aa01bc29b4399873236ca376c1b91d8d19b60e98a308c9345fc81145f3802e271a237c5750be507060e0864880f701ec23746338b3a2c2a316c62b0ec6117c23296e303620714065853b0cda3dec24494448c232f2437645a989fa58522d2c1d301ba1d4cb2044bd882e2b8420843f59eae34747a243e1a7f600aa1eac035007e368a18fcddb07ea3f9a114cc8f1e7d05660ac8f570ade3cea0acc5710afa4232093c1590c6644840df81b108be0f440934143a7b65e72084c1590c6644840df81b108be0f4408481278966050a084c1590c66448406581b10372117c1e885a507aa16742d481090ed644542ab85550a96113442496ff008a049c3748375234e3d0422385a11dda438485f8afb1cf9049e42480452dfe04f4093802b0c9603dc14483ad2cba2fea093c3872dfe04f403391a7088e0c7c14483e12b46049c34882e70451049e22391a7024e0aec72d91a7088e248cb1c966326d63042093c3150c5a12f415b925f024e085cb1c83ef2cc5049e2738126863f0e1cb7f828f1dda0cc4bbc83951eae3b7c73e9065211a1a4449f8eeb02e618ba0acc63308be0f542a583bf02b20c7ca348446863f05642a583bf29aa152c3199121037e0efc0ac864b03620c7c2968142863f18cc0ac854b224206c408483bf0c96182488a972a82b318cc89081b108be1694084876b222a155c2aa854b02b2096c308831f10fe272434782f290ff1d7c43f85388c230a24460887f0c210c7e319912103621f642a5810908be0efc0df83d10b520f0c88a855b0aaa2724839894f063e27b448d49c9827a272218fcb8d16ce2d1c5128b7916ba129c96d81d10eaa0c7c6d841598a9618cc084845f07aa0efc1e8859d0b5244542ab89d313aa275c8d3828f239e1d9c25083871dda5de449f86952a1e05624ebc63308be0f54a3449d58c66117c2ce83d507a2274c08491152f7e0a3a4e9c76307c1272629d89b9a39e0a3a4d4c0390b1e05cc006810c934f182462549a58ca200aa491ca5316362ff44918ba881ab364c06a8e7c8b7f109c85f44e58b7e13ac2728ad68b7f3cf4631421d8afe55dc2df821d10e526760dc8fed08c103663a280d89337364c6ff84211c0925f667c94f71b0117568a285d52a0525d66c2905d2d4e31024b4c38306fa257e037828e926756b414489d2923f00f49b0448b8b0a122c4ce47f7802e1fda48ecc7718de2f845d98ffb18d9245e0af837f1092011492f490da19a3b7c9f990e091f332c465b48f78122036a337d01520ca1ae483443018cde0c020b2c16508f51fb62e8916122a91f6e7bc82312ec91f4e037847b08ea0e1c9de431b8e6a1cb43a2831a8f8f1d5419494e68f0702e43b2c753095201b49754729920a530c298405180a245aa388ca5b14ae129452c46fda5ea0eb237cc58928c91bde91f961e8b0f161c1df46ab80de58aa34cc05728d1198621983b880e701bc039464b8c1200aa31fc3f10f8918be7c491310009022e04589608c5b1cb43b2810e8bf716041a197228bc71ff41b845dfa52a23522e0c0790efe4c7c9884269802e09a40d745a780be16820bdc5650b4e17042c4817a8b83169c2c48221103a004400980470366064c384825d0b821c0c02f869511ea2af22eec2e52b1d1706335885b264e09c4ac745a781860d642e0825d0b4e1d840ed827f0112062a2d3c5c104ba030c02f85a12dd64d64037828f04da169a2e1c2f117191706b7592f08b4f017c9a545658c1e4aea21dc2570e510d6639697a4836706ec0d943438e121c0c42d907680bf017c2e3417b816202b440e405f82f6017a19ec7550d810b060e880d682f7181c3ae80170162140cb7589ff05824c843898581101e0a4c12e859d050650f4233834280bf502c21d833d05060d6402f817a86b310ec19e828300be0d6221dc28b067a0a0c303859f24224af4095801b251e1c546bc89e5221a4c721acc33d05061d741ac85810b8a0d0c38185a710750d6619e86070eba465cb0f96dd08220c5494382890e2a135c4ba919f1c362a4c20f91a2867b18ac303875d232e))) (q (q (ReplayFast.packedGroup 6 0x7ee12082288367183c4cf4119940206cc51040b79012224440387e90f7a01b42dc87590c864ecc323823d047615dc0d280b70e4a17340fd82fb02320a5c10442eb808a0512154c12522a1094e15482a504a626da0a8c06f142e01c459480bb163a2cd40a88b3100de285c14fc1d30ec905460a884b1165e2c740388b29166a0a7c0378a17166a2c740a884a109622cbc34f8b1305a30744175429fad5e0a245994151966a01c458e806f239e4bd4589832905a101c659a8b1d00e212842548b3125ea01bc1478b35163a01c425084a9239e2cc2038cb1d166a24a4496806f142e01c4598875303a64e8c434886b104e1e44448829f166616d40a8806d0c72584c35f825101b654a42b9832707362c0c408920f0f5e19e459b415180de054450b429f8c5601c45988b1d00de285c59a8753274621ac3c881d300da20a41e183fc82a31d4c9d18871101a520c5894071963a2cd45a18b330ec618ac0a8829f0512181434d8b37250e181c0c2832500e2195a34dc60516261d5418a876300de285c1b58a8724da01b49d98135016a222a302cb131612591c1af9287166d0a7e5a18b33053e054418a8b4316662c7459a806f142e07443aa95a5100e229c18a92f509622cbc34f85bb0d8d05460a88b3516862ccc1448b130c561b1459b869b06d60d7c5438b0929921814179469b8d362c4a362cb33250e0c945898b350d370ca480a4325ac8e203c0c28fe10b3659e20a8cb35163a2d0c5998289162618ac3b18b030b7605441b48367166e4a1c543415180de285c0e88b3516060c94ad288030fe2201c45394e92b7e1b1434d87210d3e2c1ca9581c7165e451459b86dd0db60a44943815116112d0e5a18b132f7e2c745a18b130c76171c59a85b516060c9c8158b1d00de285c0368e0d027a473a5a1c06f142e2c7459a83290905247648e8b769657071c36d85e096372e2ca728ca680e301c43ae837c9623005c2454b0b8c1e160c2e380170c9e2c06b6e85c5068611242cd880f1f212b966008a55218a31520a8d17b068a054457242d196262ccc59482d1142d2bf64378fff2e2523e68a3941b0aaa04249ef845d10dd08a665b88f904512b8e09e88e9aaa21f6e3ed822304623f0a3edcae31ded090612087db11d210b47b4822b1df923a671b822b1c550906474842d04811f6e11182311c9610b47e946418fb6541a040ce370c823cca03dc08100f52a460408a90860b0204182496581022592344c0810d11122e040848a843b020410e49678102259a045c08101150d0e04083428bf702042fd438d81020e320f2c08103c90c060408300813b020404e40bf810202fa51ec0811b950576040815c946b02045f74909810224224efc08117ad13fe04084fe92030204480468381021a0a4e2c0811b2125e604089789387020485349c181023e824dac081183926c6040905a934b0204825499b8102424a4bec081203d25a60408f7a81f7020407d45e1810217824b0c0811be122ee04089b09173020461f488d8102350a43ec081138521d604089c490df02044b043dd81020f72433c0811369218e04089c0832302040c844c181021302367c0810d9d216e04088ba90af020445c484981022232342c0810d092116040887c8a37020428d483b810221d241bc08110dd208e04088668ff7020443147f98102216a3f3c08110ad1f7604088488fab020488b47c7810221123cbc08110751d0e0408822817b020405e40fd810203f239dc0810fa90a560408294838f02040e341c38102070a2fcc2752ca9132e040875d0db620ea238c05928d10ea664d8ca9184a5f4c57442ab9a965c8a0f9c4712732517c64f40858102021412a41dda9d658c4b8841af8102194c326865104b60a2c30185fd0c120a240f992a526ba07742fc84b1099606bc8a08387148e04cc4c5861f24be250c179971310de2dac4ef89ed1ae906be040825b03e64a94329864d03ba17e425886030c120ee432886070bfa0ea40d789090c3e497cb8982aa875302046fe83a9082230f47928c910466266a0f9c73304b6181c30481f28e67096c0c946d18102259caeb46aba7da00aa128d59d0b6a0942343c68b0d1a099a325c12322a1157e0f191228977011c3554455aae22bf21e7c0ed079d1096a1e8bb88813102423342a1874e0a82207c0f10fb90f3e0b7855e86e30b7421686f10d0d000e19b82c30aee1bd42e883710ff21ff43e187b50496000c8a1438385b200fc3fd4381a256030416c958286ff1094860841d21b90df60408d8c830301bc2a8417f8102122c207415789c61b440a981cd101620143d48801113205fc0c092a90976115473a80f302ad0bae2dd87c6853f0a24589424389c220da040c29f12d2090c5a18080853f343404080471349090e6868cb9048608946614243a7ba02020e2c06f087506ee21883ce83670d8451e408181022c6c6864081998635140e281b3048634bc1ba864b04b632e41bf873303760e041c1837d027a291c66b80f7010228d45cd87e7058e10ac9354243838a0c5412141b39a6e3514040838306fe024412e943d053e111c0d941c59a1a2c2c39d837f0e660e0c1be8b1b038a1604037828f0ca209746bd943d088e06cc3cb9141197907165858d4519720dfc3a181c507020e0c1be897d129e269403789690ca20974a1e91a7088e44846e98b112282) (ReplayFast.packedGroup 6 0x20643d8883d05b615ec12c8d4708d650e46908cfb1aca357452983fda00e34a21ecc25904b6360c95d8cdb1a42343c69c8d6f1a8e01dc2bd83d887b7106c12c8cdb1a42343c69c803b2e0a1ec43db91190f0e100ca318d5d086e35ba1ecc42b02f2247a120c3e50b2107f601e81f58aea3332026c5150a2601341f383c883cf107c200408b810e022a0dfd6dd1a96005cb91858126925a041a1418b8f9e2312090c42321c101c6b6c8070813b1fd45af8b5306be2e3a038cae518990096ba481e70242075c038813d004a01bc8f686050a7225ac39783fc80e30484b4c935900e24a1c0df818b013a075cb4c81e7024204cc9ac81bf03ea00945a241f5aeca2424792418b837e07d40f38121027a5a649ac802500e24a1c0eb818b11c2469c68582f283eb075c92f81f502425a649ac8071250e21b44c88c3c837f00942e34121804a171cba4802500e2079c25892872d32075c0b78017032209041ec81fd08f220ec23b84752d1e06e40df80ed0046155c2ae854f120e105c3b589d905e21b84a9081211c82109406043d98056096c31141fdad320f640f383db096201c40c89699250e2d048c6869303ea157c012806f002e095c6cc831503fa5a221edd699250e079c2588071004a064467183d9015a01bc00b80a111a60c54b4c81e7096201c40c88257250e0094120816f07b6157c0fa828f1c5e5a221edc9072db20484873856321410f66b4c807107b2238407b43d9ad324a1c0f384b100e200941208191052f469c61e424183220eec04992bb002a11dc67190ce832337f40ae942f077505766fe809325d902763498c3d2da64032012c763035e009432b8629013a05743b5934a82bb02740eb81af0ec6009432b86272146049c314935d03ce075c0ae813512f209720aec8552c3d02760eb81af0ec6009432b82892d3252940f3807126ba027458f85e109624a1c037813d02664d642f5860524be469c5da8d7517aa40545fe835f188d0096b4c81e700e24d74a528763035e0274144928703ae01bca0582ab2dba1044012815d027a04cc302888b234e0bccb698c130c22406a0aec1e72dba075c141812702ba061c12e415d8d0a2b84b0f412784ae3c240c54025850606e4a52969903ce01c43b181af013a5b7420884b1250e502c2d682890942075c03780172ad62b843ee88ff062a049c92f923504ae5ebc1488191004a0904a6c815102ba0a5c6148a71124a32220aec15d17650a5e1018297184e29bc4928c86852f58043a49558848305445d58c5518ae240c6264191a50e0aac0d79699281652940388763013a5b7420881912db230f477188350f5a030416c8be8832301c4943969903225b4cae0419180e253640aed19f1c7e42ba093d4a52d32079c038935d0ec606bc04e96dd082212c43278d4b250e0aaca05828909ae01bc37381c70f2e1acc47a83030d8e54845b5919f00da284a04ec62b2756478c23296dd221d01c60f384b103ae02744cd819100e206bc4e9407183ce075c258809d10fa01c429692871572266c27f87aa82433b8c4f196d8813b079c03884b11b0a13d4b4c81d7250e14b404e897100de06dc0dc815f1382016409093df02ba242422d854d02aa24dc6b04121836e075c0f380710a5a12c494384f502be270402c813f062a5a6400883bb1b0a02744b8818703725c4c01591a712be0554ae2891c813b0a5c1ec87e702be47ba038c07103ce12c4b4c81d7013a04cc02c941b228e15544ce81c308ba049a038c19303ce04d418a81d70a721cbc3968747118212c46c292872d3201bc0488121003a064402e815f02c20f6c89089711fda15745a08aa30dfe0bc412089ad00e202e419243db83ce048402e84b103ae04d429c872d1182361494383d90aae2ae455182f1021d04860f384b12d320f6c1ef8555133a3c6204ec1d70a721cac0f384b12d3204fc47f922d0242123c7f794a10aaa155c230809d09a24632363c6932da630f43088a848d8b43c44848e668d374a44b9e46799c3208cc7b3460b91aa5574a42458b9dbe43847ab8577084b00fc677432583a25a520fac7672b89079e2e68325084a0bec0eb806f255a181412e81e7049e4bd44dc41e780de075c17d92ad0c0a09742e6925f0262021414185c700de075c17d92ad0c0a07d412e85cd0262497c042826d04e209fc14184f52d320edc30f8011062a135c192928702de1a6c15d81e70cee2d142c589a11c6627c4211862f2139162e6378c77181a21b44b141e785f617340fa92ad00de0e1c27a81d72d324a1c192860524be004430f825d076e04c4042828304fe09c4136869b1b8e0cb400b81e70b16155c305941b08c219e234dc0170d26162c52086df0e5a570c9028461228e19e20fac5cd064a07d4212c1af005507d695682fb00de075c3ee962b03ea01cc0298a910b9a181492f813109ea0c94943969904ba0edc212869b0d8a2ae415591a70e5230f2362c32d04ba0bc407f82830cf11a6e0eb82fb0b9a04c403792ad0c0a497cb15807300a61f7412e84f52d320edc21281f515220c94943869325ea19e62e38b451592469cb6844258e2e1092302c045030e1f722e6c2fb0b9a51a4be745cd802e004400d895887fb51a402b843a864b0becb4c935885f748040eb87f7031509061208b5e852f06441ed42419852307c6108bcd1ff62e82104c72d24dd)) (q (ReplayFast.packedGroup 6 0x6b4be642f79f06089c7f842ed83a64a22172c667098a131c4e142cb83c2048ca3a42b7aad21b0a159c6f1155e5b9a0a1c75302850a9e42282f081d703ac62f4241981e31f425184a918f507e62148f5483ef1ed42a38772806b00d46d041f586fe11020f3c3a710ad06a6a58813d051616049478d4b070e0aac314859b0fb224f44078cf2833b05b43ee418f8af20ed20add5c30b91034e328814501a6056c0df932082b70514328837b0eba0a2c72d81c7070e495417440d385160e1c176835913ca396c92a40c7891a26c2011c66b018e1a340ce82b3056e056c00e80230b02152c0eb88fd031e1dac3848703284a23a41c68277051e18ac069419d82be4c8c12b80f6818f19ac063869500be3f82063c66b03f2031c3848703295a1a5402f80f52f22075c91a819d030e02b439d802d054e1f1c474419d83ae48d40fc861f24be097434481f7051e093c4de40c7818e064a0bfc9e32a160b64b0b40c78cd61a5433582e7018d05d63868732820f097c45f82e481eb005c6cc40c783ae4c84913896b26de48a43fd8689008a0bdc02b8310801f003c1bc407f801e447203ec68b0d1a0d0201cc5810ff2099a007c00f007244cc063400f87b2331401c8471001d00e66ab80391ad601f428a85130a1e0f8c25583c701e901f60ba8d46809b01f403f886e807305d4083800f018e351c6b280390a9a16142c08d7d1aee343c1f2824110421db4416881103ce4f0c6ae84291a6635ba01cc0c7020e359433481751a8e06740268cc500720f946bb94b1027a06a4a0793491a62236c9078bb48073013466280390eda204400781071aca05d46a3817f035207b634c8ae28353031c007940f162235f402f84d0809b067406381071aca05d46a383c3001e1444287803707ce01343b6881109fe35dca078b111afa15d445883b11aba10a40418d6f0e061c2425f882318ba18b4209419d80721db44088821105a031c0838d6502ea351c0078017033a0f946bb940f091633ec3748d7d0792079c6b784391ab900e60ba8d47018e123c1208038833b106c0ba8d4702ff4f0c6874175818e1624a32800e820f041c6a38175108220b4063800f282235bc2c4851527f643cc6be94491ab9041e083817588da33ea083c83f103e041c120848f018e35dca588cec820f0b2c41f881f091e031c01ccd19296235da007ccfb19b6003c01e85110a1e041c6be842d007235bc23c8cde8073003c0838d7d0aea00e46b28cdb0a2205d46bb817f1ad60fbc2088d5d097e313a0bfc1071afa05d46bb817f1aae031c01c8d6519b6003c21686690756144c2878add090e0404a228183088e31e4296852f111905fe66d800f007a0f940fa4175818e00e46b28cdb001e041c6be842d0aea19a401e8581281e1ba438187090f2e005c69c826702e6154c2e08d210bca3572083c1071aee031c2c280391aca2c44a0741078072359400783ab19b61444287856f020e10046b781752ca24ea2083c0c70b0a1c34a07403999b6003c01e80c708da2104421882d10be205c1cd8d7d0b0a041c01c870d08d610846ae975b0ca235dc1d988c928f235ac6628d570116338422e8afc8073003c236884110be0eac66d85110a1e100401c41078a22143c20d84031aba10dc01cd6ef1add003e0638d47001e35dc9f38538801f031c6a3858919b6003c1dc80c70072106c2188cfb1ade35f40ba85c70c76144428784ef018e162442e8861107a2214236853f1aca1ba4a0740398b121982007c017001e031c6be865102fd003e0078cdb1aba343c213803880f31e5c2e240398a2a101488c888110661e24393819d03521c7c2bb894b264a456a007ccdb018e351c67d83db001e35bc0ba97270a2a14442878acf15ae4da456a400f99f600e406385150abe106c218843d1aba35f41cf8079080620cc3c487b927ce343c66281ed24d2505c897810700d2003a1edc1932df6157a1eccd0f046635da1e3c53d078e21321d9c3ef0ade0eca1e4c5110a1e01042ba84292ca50b2e1f283db28f103d628a85130a1e0f8c255884d10a21db440b83c8818f0ff41658cdb018e3b546a340c787fa360c1ec8d7d0ae60b2c66d85111a1e010c2c88d65018e0ed4408911903ce357421c84f4818f16446b28cfb19aa1edc40c80c709da107c6ae8d330aba106c67440c7883e35746998555083612fc8e180f5018e275c2498d6b12f252d42688cc48b2314442ee8cfa89db05bc67d8d390de21e54694867502062754a4f900718ee107c6ae44d18836107c6ae847781ce2a9a1fecd8307b235f46b783fd1a8e10a42768861102e11ae4738d0e87fb35bc1ec8d7d1b060b2c66d80490776106c21a96ed1ab90b2e1ec8d831afa0b2c6b78d0f085e33ec0ba8cd505be254a165cd8307b235f468784d11a8e00f42b9842d076a206c3dc809108ee35742358d6524d20b2c1fe44d188d635940dd8d5d1a1e145420288330f72335467d446b89a2351c2358d5d0b2235bc21880928b2310bc82b446b8a2a1014417884308d5157ea0593591aee14e666284ff8466343a268c03d09a113d625f8c6e89a310b493d448f8a2a144c2ca41f587b607d21e4d471079111de23b8cda88f3205c0ba970688ef351c2bc84118842100c41594388803336c6b7842b1a8d0f6e8b2859087b3096c66d8d391b06096c1ed8d8307b24aec68797050f6e) (q (ReplayFast.packedGroup 6 0xc09e81d705120cbc19880250d26031c1e3896b017e0192063c69300de075c302925f0c3e02fc0128065aa421dea001c1d70006187c197925f154a064c17d81350512171c2ca9235004a09fc1ca85c10a0612cc1ed825d2bce4c3c09380890a361554063806503dd14f60378f7d2eca14f22e0c06f03ae0a240018aa502c20cc430f832f24be02fc17d81350b8e16540b384f51efa048429e400383ae0a242e3832f066216540b785c1078e25ac05f825702ce3df487090651fce3d5c804800321b517060c381d70512171c197827f10c64d2a2cac2890e661aac00b8021019236622c9c761232d164608095548b0f19e4876457f96c60d7c5ab41d583aa074c52745798d723d6a129c253136d06ce30381b281cf039c3684305836e0c12209c759082515be0ba8022806b010c01a455f8b121b22288c1f10fd9029620d80a489330e14324449589421bf21a1c5810685058e091816281d703ac24a43759d663c8c16f9036819304f41ba82892a22171c064887304fe4b0457140c9827a0dd420d82890192253c2e3825b04b20bcc2888f7d0f3a26143378f5721c63b7c7f3970502e65a821bac587019204f417980c9027a12644a783750266157c30185fd0c1201bc8a08387002e41fc4f68b8d182641cc4ee85bb00ae1a6491f91ab1e4a155c4c5825922f9157e1418499819204f44a7849906ea04f406482f3078604f4037907f13da2e346bf861d144212c44148b608933171c064813d129e0dd4037914100ce128412d828f05e64e2c12284990ade157c20d8ce112b515be5b88b5b14462da45b7875928a9157ea8c900d22da08c4a7b908c8933009483f8a95171a45b40b9898486eb096c2c3813d1d66032424c841b06e912662c3813d1d6601bc8a080c906ea316c48d8f1f205e1764a59849886eb40bc80e94f71e3d03260a3813d11d2015c2c285530c1e1c0402b870710ce005c62583750191154e34989db0d1d153e1ff86c515bd14f65be8b8c84a71abc12945398a065f62299c1e12c150dce1b98ed0890f064c243452b8af615dc872452781ce4504aeb4515a66e144e16982cf1d7514464a782f31719143e5c68c0906ce2b6a27fd24704b913d648484ef876e0972276c38f25363052268d30f04b9130e87894051ccd0f468388d8507a21752255d33900d5126645b90248927193c01c448f9c4632fc79d448b80de29aa067c0cf08ba04241ef448787fe2b7a0bcc17915bd11e63a797332f6911aea7585a308c90bae17886de848b41947968231202906a603781a9008e44442a783bb2d624f9c0988137027a12ec03987dd00a60914178832d0d12541424c82eb087e2512175c16b02be1c5495683ad03e641b2122c1a9027a4f9c9ee8ac683533cb49ee9015046241920a3c1a90b8d00860f0909b002e00841758147048a51a40104245804211ac3fb824488d747b48da83ac8043078484d802108d605140f0806f06821f72235c14517820d042e380470faa24146c288e880435f3c01041478036051c2e3805711d109160a2806f03c2426c2e3802106821f740228f011de64352010d09b0042091481385c720de08c4797424583c247b423c402183c246743969683213609143a391ed2a220eb413f85c700de409c010848721d2096c74284930916123c2558a5d1406285427481cf0c3611aa255d281278205e4541449398d2296c6308adb12da3192010c7ef1806073c2558c6914b6124c2748020895716dc247449394b631949808b20890f01bc2438a5b18c231949e08b20890f01bc245848f090e2974501832106ca28cc4db8a3e891f319c56c8365064227da245cad718c60c841b28bad136e2f62243d3c10d7e1bc45914245aa2209140f0909b23da5444037848b00de5a0c243448b94462dcc54b8b6f16e24c0c336827f15fd121e243867f06da2b5c5018ad30fde2b6425286be890f318c19387a3204d09161228b8c88f35a0c1d64473a51e0aacb1984cb0b8d11b6a05928f0b3a166c55c92a32aa911ae3ab8f390a4d110629b83c515890396385870501ca15fc03c40e58c0e039221ec97104da38ba21bc583247d10be74685c2884f010c4634421808200fca6b441f9efa171c86a44138eaa1d3c65a44118aee2bea080c1012a750fb61f690dc880b250c7ad8e931eb23cb48558f508547419c8058fe91dc2439415190c087db418c8658f5521be1974208437387da3b7a049d2bb080a0dcc04990ce880b121c2c94373a6b20ee42a583bb00220f7c24380932e4e434404983b90a960eec00883df090e417c04983b90a960eec00883df090e3b64b9392f101260ee42a583bb00220f7c2438f5121ea455c3da87fd0de2101424680130a9a15a4a0586fb0bd239dc866858f02e642e41c183732dfa116c19a83850826432c9ef890108e61a142d082f31ef9104e2f484d7085e1c544364411a29222843dc91df19aa3692202c2df05b63af2201c1950a55100615d96aa87b31d7c3868532855b0ab41ec43fda71626ea1f3d0670dde418a1f2d71b08bd06460c88dfd02ba0eec1dc8eb1098600542a7953287b7218c0b089de849f093c14743d9949e0c7451c43c99c4e3b242168ee085ef567c17b43c783b64dba17ec203118a1c9417e43a78d5623021cdd0dd0de2437a1c6c2231ea5012e990817500950dee3818709038d0de60e982508683) (ReplayFast.packedGroup 6 0x326c9b48c53032e32120d9d20f184a0c7c5de832d03650c7e653806f14da1a8418f83a79942081c629431f98a601bc53697c505a10ac613f8150838306d45749303194106d603781d7004a32841588ca9000630940e095fb036a2fac991825724bd0ac618f8ca700de29b40128ca103a60ac426b874d124e14a2158c2b1063f000c61242b180de29b40128ca103a6075c3ad97d9004e116464d84d90a5221c4406806f14da4dbc5f596a3036b01bc1ae835f15d232a494381b5194207040d3428daa363284629951104fe0cbc0a88ca705c62ef2129c06f14da5c046298ca7094212c4649869f05a1079e23c8c9a838312841c28a6d051e070417d917f21fa019c40584d70f2623dc0c941b3a41e30941298beb0366329c2e38c53168a4c4c80c8ca106ba009457441b5800606d20e0c27f036b30940d9c329194d050614792bd2c62168205bc73708b62c341ee405b80321652015c1e72bda12dc6c440198366016c0da802b00321a4c88883bf0b8e342400889db2695006602d80b700de0e9c00c40d585fe239202dc0b725ea032402d40b7838202dc48c806f062a0f8401582590aa20504147825f27da064c1ff83d5051a07ac95d85e90836183c21985970cce03543a08ad915762b3c29b88ee81ab035415894170f021f0c454831e85630ac4702428d816e00ac037828d0382154448c820882830a3403781c1016e00ac2a8839304fe0c140a0428d80de02dc1f084a10d56064c1ff841f0032250c13f8331152e2a0455089fb051a2a7a20fc0b7005606d40e092fb036600442a941c1894612e403780b700320e540648017036a00ac19884bb189604c430089430382252420f44b98b0a128c05b83bf0055128e48c934a89273d2411990be8413382486a41e580b2079205bc1af04b6096414486090c0e016c0988137189604f405b83ff090e153c71c8af71b520b1c7d384a91f5102de30481af0c0e1432052c655092500a6126905c804f02946068c3d00de297c0e8802918e21d6c013828318e62344635938b078620a463a4027987a01b40a880270172216425084a30972053c63683150f362eca014c0a5181a01bc52f8c3d03c631d4014828f0a76128425882d10d3e31b2014c029176601bc52f80a5181a30f42a481d118ea34b44058793032e31ac2dd806d1012224440187f10eaa24bc10081e3004a0a0c31b80d120ba31cc21d88fd047e096412696050296189c94b8be0805301bc52f80a5181a30f42a481d118ea34b44058793032e31ac2dd806d100e1ef411e88a70eaa24bc10081e3004a268c01482030942129c0a892f518da417463985c7024a01ec12c80b711e2189c9b59042814b30f4143828904fe297c639815100da000c56f81cb2d7e51343a58bb3072e31da038c1e309624ef202dc6510c124aec3048653050601c41968607035e0a2402d92f50a6227ac9a581eb1bb20c6c10c825b041245dc00d80a480b7182402d8653050601c41968607035e0a2409d8135098a4d2c0f5864d04b60c6c10491770a9d1316141850b098a08246d98d490992218a262cda91a0a05ac37285f509624b72104c2c70bb244049a5405b80e20cb4141805a80e3194c9a58289035e18243038283098a190418a806f2dc20bfc273929f24de08249f684a10bb201c2273c06f02ce2e3427385590aba2f9c324c5bb10f119069a596e113de07ac2ec8df8898b0a0c262805b80b64d2a262d34b0c0e18ac43a85fd0c06005c4de8609035e0a2418a866722020bfc23280512e6a548496284c500d6128494f89890ce511ae0dc931480b7086402d846a8c5353ac87d8d850e7e44da2bec57d24d210943db800d0f0e18a231ec7a1000918b617388de8c5310b49884627a67243da311c0ed08491796037838686030e4c18041db8ec2076c2f246118ebe5ce22f5c24d0549179613f8e868bc3073426e879e8a930ca463a41579ce20c5403785490bc22954537815720e2298c2f596af14cd055e012806f140e07349b48a69254629c43b881572535178618a8e7100de18ec2f085e5051d17ae25893768bc30c54738854900ce18ec5a283292d92321a2a4c1e300de292c2a480b90176054460b938b11d618722a4c06f1496009455f81cb1802309c03385e1182e15242f2d38b11da18722a4c1510c3615222f0cc27180218642a4420989620824a6d45dd8baa265a2ecd16d0bb254644828dfd0b92408406485d50c8208c49b5908c8bb3172481082d32a31175648281ed1bf91726482813d1bf9170e34c88e88b830624302455d89421b3439c42af8aba0abc12a416382c64f5a2cac2352472587a229c6d308a5164e275863c8aff12c4b8b430d861a0cea29ec3290b6e23341c887252e59079e95c94f92555066600b81e681af02e45d19249040608ec3e087bb0f2646ec3f280d703320bf228dc02518450c5e18b8c6887cf2e34aed8b8d15f230e21edcbd10afd0f1e1f39068824f5b7491f8e42818f2ae410f40bf969628bc58287cd172d01969eb88e88007005c0018d99004204cc0eb919d0e5a09fc2ca806506221a64960825d0aaa049a032c003002e366413f93d70512171c47440038006075c14485c7065e0cc42ca806502f61d842c9827f1d0e031c1ed83c712d602fa1edc1d700de181492f861f017f02fc0b340c7804a01bc0eb8f7d11e614f430290da80cb))))) (q (q (q (ReplayFast.packedGroup 6 0xa82052c7090d25021e2108e90802b00540a3808709421604899928f2dba171c37b82ab0b320c5400c802f099606fc14486ed25463c644c640879a22021c947805f1571021e9478ab9014a171c94785990ab65b742ab85fb0b3619542658b2b253e4a3c2cc855b2dba155c2fd859b226655540438d3d2c650296947855b0aae5b7489985810b8e40e426584bc813346a40fa403986120ba200ad2fb08da0054239402f805e167c947828324223724017859f0ca24a3c327875d05064b04a75923f0b06114490892bd025600740c2805f106e00e41ac830e80730c1c0e3813b0db625f2017c0390516026409e8315005e193c00b96dd0ca21284048875d0b5a017c141828901ba19dc37c8581014a0d0c89980790996166c4b786dd026a04ec94f810f0dda070c05a81191cb6050c03680d682871b7428040d782862a2406b8aa9029e0b020a1c143034e2c5c6e64119956614dc08c806d0286069c1898e0a82330464af28a44821f04ec09a87fb284634f48c683e517be05b434240dd805e193c14586510512017c04c8d4b0eba06141ac80dd1a7a1bfc071c2a70665037601780390ca21c5426b82570512026409e83150942106c2d4828b0c76037415d8ef500da36e41ea8e1b19d6376a06ec9431ee5026601780390ca2587c02f875d051645041c38147008a04e40c28561033900e632780392c3e0374328871505121d7408781c70db6203c06e80391a965b74017851908a2167404c971f2cdd026690280991cb6038a087c0dd0ca20d62071d0f905e1037601c802f2dba005c052859d2d7a114201cc02f0ca21d74b6e828b002e45049ee80452d0a00e42c080a5068601e426589390886169c2934039a8d2014c1459141002e011413592f50ca21d7423883871a96158438a83591af225e437f849d051205b44b28e7101a61004071402f802e193c328802f2dba00e41a1972721e2121a01cc5810c9e194400b8b00805f19443ae870f1af200bc89296bb00260a0c268402fadba19441ac875d0e1e1584017828b00721284a05961f22820e1c20b909b2302133492a82bf05e22d1c5128b8d16ba1a841684039adba19446bc83590eba1584017828b1a96502cb0f9141070e100420b918125ea034c2668b47144a2dec1038b8c805f00bca0580390ca235e41ac875d0e1e0374017828b1a96043c0be83870512481437f809924aa0bc20bec651002e352c017803901ba1d742b08359021e35e4b6e863b0dd211444e6859d04ce15a4247920529da13bc266853f110e0a243dc94130131043e24a8e73004d0376017940b027a00e401796dd1a9619443ae810f0ac20d646bc80dd12de0a240b584cd21ee00942c880f681bb00e43288d790eba1584087802f027a193c328813b01ba169c28340dd8b3a4a1c03880dd27d505ae9ef910f0d09043e01c86510e2900e6017864f002e5b746a5875d0686160401c84cb0b3a12f4043d727099a121a017c64f0ca200bc0434099a32a043a017c75d0b0601e436d87350f324f74951841b0c761ba4b5d8015005e2124aaa8b0b1532125c24a90d70aee026429f91692285021e328844b088e0a2c27b8087037e05ac2ce81850ace13fa0b5c651030a0ff412e4087adba10642eb801b010e4504693868508a101ee0f184b100f5054eb5f82b081bb00744e2402b994e06cc015815319522c6c349827f00562e2c0d981e1064e0374197902e81bb05440da8ae900562e2c1b680dd177a53f41018beb02d6218c7d74153994e03740d981b515d201bc53686db051a5444013827f003202540a8820523d202e465084d70b4903760d9802b171601bc53681b515d2072c64d81530382329c193828d004e544404a84e104fe0cbc0a88bbd0172080c35080dd13d21e3c3c687e90f4a0be4162817c838300ac58d86930b8e2d1487141b380562e2c0378a6d036a2ba40e58c2506ce0c8c1c4880b0f26079c6298197190a083c654831f0382082c01393690365083e612802b17160c8c629820f1936094c6509313194d094e2798252841f01bc53681b515d2072c612802b17160d9c191838910161ea48c181530bc2328412984fd09ae4f1c01341c180de29b40da8ae9039630940158b8b06ce0c8c1c4880b23060702105c1cb1c9e0e220f3c06f14da01b462941b39636079a015c2cd077e324c08e8ca7064206cc65483a7036a2ba461292b9100e1fa40378a6d100646ec17e81512742082c9b6880511321fc440587a9063e0dac3a489cf0056529c5f586d30d4a4bfc107829d23161442015c2cd194e0c841df8c93036632a41d381b515d2309495c88070fd24e84105880b100201bc18f836b14da072c4e58c9b07524aacaf6802b08f2025449043a7af7e329c166806f074e29b21dfc2cd194e01bc53683a7059a0bd40d98ca9036a2ba40f184b12f7e30941b591870b8e595a166cbbd059a1b545f581e1065a06cc6548ca7057606d4574806f14da272c4e797bf04fe4674650872d1d9a460425084a5209e324a166cbbd194e06cc6548749036a2ba4612831f059a54b41d4862517d50b360d98ca9063e06d45748c25194e0ca45de874900de29b40e58095059a2facbdd82a4859b4ae4402889910061fc440587a906d61b4c231845325fe24c4bc6918b059a1f7c8aa431f836a2ba461292b910161e4c0378a6d09d213ac2718ca1004e) (ReplayFast.packedGroup 6 0xf547ad80e9029a1bc447d803280ab0f54008814f034602cc9a5826d04be0a0402a40b39b4608cc76f405580aa006408985d10aee4d2c05981ad1c2207748a187b10f8607ac1238337066a378417f8cca83bb0b646f941ad8032044c11990e3035a0b6483241ad8b1215dc8a191db0f6225fc3e188a921e6124a089d2a721c102ce66a87b311061edc8fa87b10f860b7c2e891db049225fc0068075009207ac8ee841b016605bc08941a380220a0c2e3417d8b061f820a6c2f505fe45e478741419fce089c7bb40ab846a034c05f405ba4d207fc87040559fce08cc6ed40139b463a4c1128ea08023053c02a805b01560064009934b03d600442a5854d0b1246ac10d8dc900360bfc0aa825500de0a3cad18abd06aa057c217911f0c9237e2008c0ab00264d2c0f5913f04ae444400891ab28ba08642aa816704aa5cd40a6815528ba0bc4b188019085e01bc14781410cae1d8c7f98af3223e11546fc85370f050536008945d2c6200640be83b7086205341ca9637117105f600891ab0aae0064b9384490e8a1a3a0a6c0112356155cb188efb03ba5cec1474013829a004cb5d414d802e02ac21b858301a61714b6e85c704aa0a24175859b06961d0a055d61f086e08d202dc055029e02ac02d80d581a608d202dc23500b604a406a8131ad164052094c9f32059016e2c1865100b5035605f82f312860f542b980d51b46376c6dc85d1112605f43da8de1111225cc4d740d5817e1bc42b982f3128608d41ea80d501d225cc01940e99d2627247a840d58de215cc8a1822f0f663f5c44181a30836502a05fcf5b1c2208bc81740ab80aa053c00c80ab2d7a0972019ce9300663c3a055c019269602fc17f945d043600742a585570b7e0ae409480ff04ba0354395938d06ae06b41de80ab087e07a414792fd11f607cc1f640d581fe0bfc2d1801901aa195c074828e81ff0bfc1c9839511c902fe037934b03d6006412e80bf051e568c487835301ae01ac178832d1572086a06bc0b125e102fe00c825d00de059c9a581eb07260a240aa83950662000c10c84d5171a0534a118693017e10fc15186f10dea161a02ac14f27ba03fc09881e7027a06047e5966301ae015400c81670352011c9ee82070512568c1a9825d121e027497d82f0840f01bc00c81a927ba12ec147825d0006473c19880e712923df421f8ccf093a438486d855f06b2255a06bd3dd0262079c0c08fcb0032059c0d4806f01ae0a3c12e80030662039c21f8fdd02ee2a7206bc137003206a49ee82892b460d4c12e890f013a0bc406b8ab083cf058c4744131a7ba04c40e0813d02da598a098d3dd002e07040b68fcb0032128402393dd097601bc098813703ce0a3c12e8b1f0ff61c6c24a41e7894206a425d91cf0662002c10382d9129107069ee818111d103fe0a793dd01fe06043ed40ff829e4f7425d80ff1e3e3d147ab813d1ea6060477b81c103ce081e9ee8f571a0208167ad894327dd079e09e8f5307d20b9c1968f5b0d6e38820e0c0ff1e3e060477b813d1ea600649ee8f5709763d1478781670fa23d440e082f10b1219a4a07806f0b660ee4367958f287a0ff448a8257069e0a3c2248393072a13dc4b041c1a7ba3d5c25d8f45027a3d4c0dfcf0f0fa23d440dacb8d0abe1adc7ad40ff83524f7407f82d902ce3acc0d9cfcb02db0bfc9eb40ff8352011c9ee816d0516154400b88e91f9600643678b1f04ae04dc4958173030a03b4078802d0e7603fc0ced009044e3e2a07fc94501fe0abc37f4185884a15c42c5416d8352011c9ee81811f9600fc0b688e9003243842bb91430f6e47d40378073026e0a3c39d8257065e03fc73e840f201105b61138f9900de0a3c1988f7c829f3cec0a78fdf030a42340b68233046258e46ff901d04da4f5c19682ff13023df20b6cf3b030a42340b682331bfd05b60b68185211a053c7ef8f3b046258e480e826d25821b3c4a8416d82da0614846814f1fbe3cec12b8283051240f41189639203a09ecb8493d700ae04f409b832d0b42425c84492f524be38a20c2c16d211e3cec06990910af6053c7ef8257207a399416d86f12e0a1ed43d988891106171c31d9153083613348788acd2c1a421a0b6c14f04b23f7a0a7c16d029e423c00c901d1e76088c1188fb123d642320b6cf3b029e423c00c901d0ca205b20bec65f27f21f5c985414f9e763b2401f814f0ba215dc81e82d922861ec43db87c323ea092c006940c829f0cd40a7817d030a067484382f32329067679d9091116e3b220c2cec902fa42440a78335030a421c8ca832d280d061679d8cd50f6a2224a5d903c82fb053c19a80d30cd605f480e82e728ce58e20becf3b01a605b6118908c829f3ff419b903c828f00d48a14143ac7a3c9a097c6e3025d04eea07868f0cca126a095cbb7063a306a069c06f021e00542c0812b028a2f041a080450d321f7449d81e10876195415580d306f904ae2c086630b0248fc00a810f028a4f740958fb11f7e3ee47cc8ef707c61452095c10f002a051400a810f0b0224ec09d806f22824f7400b96dd0b8e0f0497a812a82772f04232412b8b0217142cd8743002a1944b6e810f202e10542668241071a409a087c5c70556017c0874119867a22bc696410f805e0a2400b8315002a1604b6e85c5037e1674265970107820eb44c640dd8aee354206bc0170092)) (q (ReplayFast.packedGroup 6 0x14401f841b109e10b48d290f1210652cc20b90cf096a0f2416f884680b74cdc0a74057806600f6028803f007a04f402b805b1eb23a4c0d68001085a07f440d87a10f1206be4d48f2c835b3d4c03b83e9035d016e0288057007a04f4141805b1dc2435c000826307de4f5c17f88dd2015016e02d803f085a00020b6c32d24c1016e02b803d027a0a0c02d8edb02da06d4000416d8366059a02dc05100ae002c01e879d027a0a0c02d816705b205b4b2b405b807e016c3db8787035a3c040b981a9029e06d61f78dd2835b52fc212405780a200fc7ab90e11dbe419416c81730afa0002005c571001500f6000803d05060eac02b85d8807b014401f803d00020eac42790810462541a01ec283007e06b40288b1f2b4618ec000803d2c6a0ec440d88150f72220c0da81bb1eb23c7c23789230a7e150c7a486e90b7a159c47486b927ae4b047ad956724c106ee0288dd311d20aec4a785f92582168493041b59eae40acbd68244835f12ec7a241ad80a218ec01f81ad007a00020d6c0012c6a0ec440a8883035a45548708f59046240b20d6cf051fce08c47eb41a38856000201fce5d035e3a0471a8001034600fc73c8e7d07de06b201fc03f035f38d45a780f300a239fc31d80010756123c71a8e5d033b455c04b87b50a8e207208bc745258102de05b811681e706ec07981b51b2503ce0008e351c4e067473c80f31cde0f8c46e8e53037619ac0d78e55021e0b9c49585e519c906ee0008e35033a39e40798e6f07c6389c4678e80836b38d4033822f12fe043c72a41af9c6a171c1188e7c81e7067473c8e270b8e000471a8e7d07de23740798e52833b38d42e38e7d033a171c4bf8e34835b339c71341a3802a39f44bf819d846204f472a40f39cfa24ac11891c71ca9038607980e11c8d06165c694d104a230ac2768b6081130c1404481c281f703ec18a81270217171c11a40fbacee0c5403381ad0d32068c07d864b01921cc207dc06f024e042c6048a49180e2ffc07d927c821701bc0939677062a042cabf81d1030a5f740ce835d071e202c3c991d31499068eb3b831501a218dc0d188ed035d068e0379677035a049c58a81a3133230245248c07169a1afc33b8dc8835f187423241ad824e171c3ed41a3865231520cec32917b906161948ada824f59dc83f805105160c541418127163e06148c089b7046a45044a892c0824f0c5483f8017024e16041794185acee014418a8b1f230208d40c0c69904b9042e1948a5a81f7072c0e88aba80a319440c280fb021618ac23281b127164eac303860905120604028865304b206bc1728da92dc60b1c4f584e520c5061600c88e8830303ec95d85d882fb1474474416586e6368a085c0190216194411a414d802e44e2085c9a70c12181c07d828b003219440d7825b05121764064914125ea33844ad89ea81f703ec064810a822f071c24681e48217440425140fba5ea19440d785fd0c06006431486090c0e067c286851681e3006415e40e98756000204ec215143d025e37880dc8013442c004407f8446375a03bcc111ea501a67968f591e0a3d6c37885d10be1015ea7588e880ab027492f8e50809f57d4321404980320bca023d0650de2438a01fc0d31d0100464a6839a801715ac7ac4001829e00040c0814f0022000402393dd007e23a4005804927ce0bc2024d3dd11d23d5c25d8f45027a3d4c0df8ef6801700fc09e8f530976011c9ee8f45009212ec7a2813d1ea600640058f57040a06d45c685890cd63d442db81070d2212042d08b9080934f747ab83e905ce3d6c35b8c54808f4f7401f818111d204f47a981811d26011c9ee84bb1286059c2c4866b1eae3d141f480191dee0aec09b8049022e17ccacf40499e5a3d6412f80ed020603ec7a8826f079a3c1441285d10f421f2c003824706c2043201fd3dd00de00fc2a880491f9500fe9ee81c1009e06047e58fdd007e4f7400c82630aee450c3db91f5000a05bc02a892b087e039a02ac1730351013e03793dd009e15447e5404f80de4f7402a804f05be15447e7404f80de15440e0801900aa14ac25d813d27ba098c7e796630dde00fc8a187b10f6a1db444491590a82151c2a2869d0cb61adc35a80dd1ae642b47e1807f009e18641e54055807e0704037801927ba01240d4817700aa0b9c2a882630aee1bd48a183830f6e0cd48fa890b2811015600c8185008e097c45f80ed01e203cc08b819d200a259402b866902c9012616c81a8800300440a78001046a05f4b0f40018022053c02a80491ea200040698f5b00323d6474996bd1c6a3cb40b9858f0de23d240dd871503262bb2024c00101a600647ac84691eb636e40748f2c8067034c4a140019b720f5412f934b04da3c14000804900663d4415d816709a60ef420d843f086a3d5476b8f4880933c140f880191eb23a4c71a94b700ee1f243c380331ea20e84079877500d2025c0b98f2c80670aec46f816680034d2c1368f0503e236e400c8f591d260f5412f80331c6a52dc03b87c923ea00047a8810b009203c44e38f0e80931e1c8fa80490ee9042e9a5839d073e3d147a491c703763c3c4889170809338d4034810b132624440dd8f48800347d41d080f300021dd2019cf0500323d647ab856b006610fc21a8f551e9222a43e18881126a44a2019c0491eae4d2c4188f2d1b723a4c00c8f590ad6) (q (ReplayFast.packedGroup 6 0x6d60378a58836701bc53141af80de281a0d6c06f14dd068e0378a4a833b01bc533419180de29da0c7c06f146d060e0378a6082e701bc52d416d80de286a0aec06f1475050e0378a7e828301bc506413180de27f2095c06f141d04a60378a0a824f01bc501411380de28e206ec06f14f903360378a08817f01bc50240b380de29ea055c06f14e502a60378a50814b01bc53a409b8322060c0ae407f9b5a034c04d8deb00fe371204dd63f0285025e56584de811306a44ca404780de011a03ac26d06360a3c1958393072a09e42d1808880d30254568405f816a069468b40578cd60a1c197959f070e2f3a023c05100320a3c064802080834f9c223403d80de284201dc13712ca0d244d2403784de09344d2403182560c841948b9e8027007c0a7841b05de00142e3894f1efa004a00fc06f070e053c20d8005003e19acb2180310032043c76585bf1e820c0c19786ff076a0a3c19a881104be09343e180371eb25bd4782403784c65bd40a04031829e007cb21841b01a605641da881b0f7200c47598f1f1f124052018c01f0836053c01880d31d26590c0ac83b5103623a43c487a108361a640d7803e80634dac11882d301a63b7a017c3ad2cc5007e00285c70836053c0028b4500273b7c87194f71ead00462e380058026004401e80051d26095c0204013802200f401880050002149c4a1841b26d500460098257050600c400083ab00a2007c0088ee121ca06b44674011800200c44a18257003e19643d988832c860eac31d89230022015c75d8de5119e44044b74011850600c4008804721be02fc86180cd0636020c21c8ec50e85007e01889430002590c00f804700a20a2c31d8f5b1eb23cb46dc80690de200bcb3f401f851200040288031000a011c145863b007637940098257003e36e401b8069005e01b43b8401f8026095c01d8de500a2386c15d8031000218ec021801f019a174404b403b850600c4023859f1b92086a002c04701a605bc0008943007619643db91f500be0014771405f8002250c01d86590f6e47d40b7807500be5bcc75d4075800201444a1803b0cb21edc8fa816f2de63b8202fc001128600ecb2180578c76067201dc0510076250c023805f1eb63d6479686f1171d004e000804700a200fc06980131eb63d6479683711d2500ee02380d305e20aec179803b027a05bc14180012c860eac0288149002218ec02b8f551eb210146c390071e91015e00096430756014431d8659266e1edc0d691f5000a3aec0ce8ee280770004b2183ab00a205240b7863b0076015c8308f5321ae067486c403b82de00041d58051029200ec008828b00ea36e47aa81370c0901d60b780010cb21edc8fa800500220a2c76e85c11b45015e000863f07e24cdc749403b8002004c0548e930c7e3d4a008c011000100c60698046802300ec01880430022014431d8ebb1dc21bd4735403b80620044023936b05b2250c289810f202900c600884d700a218ec7ac89352c8639aa008c051000210a47ac8051000210a483384d706fe0eac20d8011008e0a0c06990e505b64cdc0d684710a4e3e3478c4011807e068c01f803d0062011c0698011014a3d6a018c03b006236e2008c05109ae011c069801100ea015c3c4881b031e000203ac0a51649015e02b805104ba0a0c01f9417013601d40598335014a3cb42f180aa8167014431d856704aa3d2486085cb01b902ae01f80510c761ed4442970522a63d6202bc033008d0106023803d00a24f741458f050082106c55380c0808301447ac814f008218ec663404780ae3d5c832804705b23b7a023c0b300a2097402b90e11fce17447ab80170c760004021865919d603743db841b084610a437491f50106436c7ca87631dbe14340b781870312011c39d890b0889011e02b805121c200040598fe70c763d5c0218ceb0852436c12e841b0ba2037437480470846020c7ca87630a1a06240c3828301564d2c51e816d10c502ce02b8f5704ae0292055c13101561bc409440a9807a004c6dc401180220f1a02bc28300ae029405485ad01661a647e540b38152015c2d680b281c30114b1585d48153015c11380e102260b6423880a882271a647d240a98002015c1d580910b5a02a2070c0010756015c2d68091269607aca7582d90153177499b40a58026000202bc0a5007e16b401e8db900ae01440058f2d1d2605cc000884f06e20fccbaf822d1eb6206c77b82350ac618f47a8862d02cd029605280010b5a0eac80984712a150296749800101523d4c0528db900ae095c78285d1002e18ecb21846f0836149c0fc83b302de06240c3881b0e761e844bb8838815302946dc8289027a049c78f40a5800216b4749806707aa015c12b8f050ba2014431d83ab00d211bc20d80c103f2020c7ca87630eba0294282850d057612d425f816f01c23d4202bc0511eb200042d6805104c6004c34c8051254d004e01f803d050601441d58013046a4d2c08980b329d610b42e48dd305b207aa009c0130152034c028803f00ae233c7704057885a015a009c0a9075600f41418051007e06b421694f7146253ac00941ada15e53ac70d40a981a60eac01e828300a2384484180572b8253ac05440579286374a01ec1ad007a4f740a780d3007e015c0d9936b1d2506ce028936b1eb23d6c1b88f2c835b0a2c01e96dd22824f74247814f01a6) (ReplayFast.packedGroup 6 0x22600285c701e204f40028089014a02a478c97d902c2038a078c0170d26135c2508005062a00944a180f08153005c0028315004a075c05480a481e32e340788b8d062a004c2e38c310b6a5d62071c3150942069c3be92f10b8e37ba054c11b24be064c5b683e709ae4c4c25480a90a460f6c43485b504a20adc453827b0e4a538a052c017004a075c1b1815f24be02440eb851b000a104c00b8315004a0ccc47e80b50d260c944a181e881130014012808901c632bc2dc90648113005c002831501c60224052831720c9029607981d5171a075c8bf81a721fa202c40184a109ae136c3c987f10d3606349a080670296057c65680a513ce21649b38bf10b720ddc44b85df068a0d1c30b85ed05324622044c017000a0c5407981a709421a6c238808881e7266483240e38b764192054cc3706f202a200bc005002e0cc419685c7004a004c0eb816f2fb202c429c84f92666497c12e87691b8e257c13880e31172162400980f3029e2d14486401786620014012895f065a171c15d83150026075c00b8f19032625ac0b0843d0a6a053425092f11282053c0fa936b1ead05360129201015a11c434c81c50e7a188200bc005004a171c00981d702de005c0db8161030e13d406b8eed234a000206bd0651eae3b7c49f8000815b250486a40178662001401285c705760c5400981d702de03dc14580ad01ae0bec7a084a10d0a250414a8f570c463b7a009c01700aa004c00c8235003204ee06982f2810f088c29b8087051d015602a8107832a004c00c853281e32dcc5cb81f309062d9202ac055008e04ec08380f1271612c46c2413b80a200640ba876904b2257c09d860d0c6e4e2c1e88e2e827701444af80f184b2417206ac019004a075c009960a80ab096c02380c9007e01442f48055005603544a181f116d204ec0ca8b5b0eb221ec07893ed029e19145b3887f2d2e37e2078c19307fe2a5a06ac01901a901560788047003201544a780150cd605fc95d860f26fd015602a83ff03262a7202ac0f1041a250c9f6814f007e01440158b810c3207e426b8047094217a4a298b89032a14bc5af81890eb20154322860f004d03c60a68047003203c407484b1123208d48a385d916d5065600c91ec83132dac01581f917025a745af414d8032004c06a814d0026128a0a6c05100325b8415f80e9027647ac2ec413b808e128402885e9005607c45b782ed16d1011e48c8046820f01444af404783121a4c018c60f07b2041a00bc60f02e9004e0648019004205d4307860d0c0201443b48013029a17e400b80468027032400c802102ea183c12c80670026409c028895f2492094c717819528aa00c2009c3ad019205d430780130c1a049409d401380320bcc0ba801903324f7400941998192062600c858c82f35f7cb624175820e042e06480510032042a083c0510b8e041c00c89aa820f096c95d810702ea1c340bc87070e0216142ff818882f300fc71c906102f2434a0c4c24b0759041e0288d0a8203130c24340f99eae15e478f40e7864e16dc4aa87251c59034630c9604818b4d348c640a184ea257a011c023003a0174259408783a204a202ed287041e0174043897b06f605a204ec32b04fe0862043c10f250e039c9a5405d800a115cbdf895e80475c5c173868b0d1a0074087802300970eb41044023a41e001402280e70ba6095c4af8475020e1a64471401d810e008c173868b0d1a006413480ad0142095c04e90ff05420074025805d07a60f5c4bc91c303fe3ab420685e6809743fc141849f0db21cf402585e712f203e48e1409d810e008c34581011e32021c056802304d21a2c0c484fb12f211ec00e809d09120dec13b807d0331027604382fb010e008c173868b0d1a001400c896704d2095c04e81011e32174c9078965027a1c0c384895f04ee03444e8824a813b011415094f100a625e4025408780f6027201ac427006a021a04ec023065a039c107810f013a25ec9a5409d818a008c346868b000a095c4af810701ce0b9c087837b013a4b14bab9374818b483c011c0230dba001400c80c5051a19ac10382b504ae482c0dc82ff040a10348f481c4840b008c062828d0dba095c03d8ac083d708cc8cf40c58dba095c1a94023800a03144af802301ce083c087832f0fb207ba062c27f06660cbc0118207281201ec9bc80e70d62043c002827506f6027489b855f0a6203140f5409d80320c5425092f1029e059c4a08f5721b65b3c87040238032008c05680a100ea09fc19981d726f2084c139820480eb0014001895e80df01bc03a4017802e0272070c06f01c10a8600b89b283ab01bc0ea429d80de245a14ac06f080d0a4e00b8686833301bc0cc428f80de1102127c06f049d0a36037856e804701bc011407d802e01f2145c06f0c090a1e03787108507005c35e428180de0d3a13dc06f0d7509e600b84ce84d701bc522426780de575a07cc01701f1098e037877084a701bc156424b802e26d2122c06f0fe509060379140845f005c45d422d802e1a02111c06f0789086e00b8444822b01bc08a421580de5a22107c06f2845082e037948c840f01bc69e4205802e0a520ffc017052507e60378a2883e701bc51741f180de288a0f4c06f145900b600b802c83cf01bc52141dd80de27e20e3c06f1439070e0378a18838301bc53241bf80de29e20ddc06f14a9)))) (q (q (ReplayFast.packedGroup 6 0x2427e9727001600bc060919f044a199c5498fc4805f13f4013400b8016002427e9727250e006c386895d0afe11840658267052d002e00484fd2e4e1c2438180410bb21c347a0801b0dd2053c005802f234a09a2017c00909fa5c9c0a786e90e1a006c384870300823d042ec800b07de1304943820f007612c41ef400b889a42fc8708afb007e199c238934a80131c2438180410036113438686e90016002485f812121c2173c2bb85f715f6220401f911904ae37447f3400980361c2438180410012002c11882270cce09947cc400b80361c34374800b075603047a48f590b9e590c0f4400b805e113400d870d0dd2053c7a48f590016504457d803e805f1c2438180411ead00263848703008200e47ab801b0e1a00bca0880390182012c22686e9029e0fbc7a48f590b9e1dfc004914e8073012c01794110e121c0c020801b0e1a00e4a08809109ae053c1f7802b046616dc147910702e500e6374814f217e048487080430b9e00e48a7404b805e504400d870d0dd200ea020c58100f100ee0a790bb1ea6435cad980430b9e453c008803981c214c2017c44d00361c34374803f005e42ec7a9841121ad00be386801b005e00e4b9391a7004d00e6334801b0e1a13dc223847b0b1251ca017c3ad00361c34902873d224206e430f92c500820e8a00dc7030e1200e400e801b0d1a034c01d840b00fa0a4c1178745005d00ee386801d087213dca0f825c8037034c00e934d0fb210e421884f700721c24386804b2dfa01841bd87f900360f7c24686b10922018c12e80830ede27840a7807702ce0fbc289803b2055020e07b816716d5018e1ef86b103dd006e3848703003a13dc9a6804b003600e402c8063025a12cc1d681d88037106400d83dc80c3116c9f0949c8097012c00e84310bb2140c21c84f700721c3426b825d283e4e2c0308067037600ac088815080c3176456b85d900c2072c0da406184ba507c9c5823f00ce00ac0a8848b01724ba48f3404b803a10e427b80390e061c24386825d283e0ff40ad938b00964cc458c873d01b24d2a00ec0390e1201740568083269a034c0309411040e46a400e938b0bb200ac12b8da92812059c54b81f116ce2dbc3518afe803b034c384805d015a0184041934d235211dc10787d9098e117404683df003a0512046c68504690186386803900ba12fc04180d304ba1f642638061265e485c33580b7011a012c08b9330809712cc025408d816e017404184c700c2485c335932f0e1a034c046825d0fb204bc1bd8117840a4d2a05bc03900ba020c2638061242e4cbc3848703097e034c9a68117029602dc0f2913701ed052e07b8b19005f12cc01740f78bca567a030c70d0e121c0c02e808301a6023412e934d082a131c1fe8255025e09b41bd8061269604dcbba817c811b023412e408381a61c2402e80ad0106008c23b823481071a2c346805d0e061c24386825d0bea3a8c03e84c108ca4e2c1fe81b11e060b9c8ce818880bb063401c805d0a0e0a3401182e880bb4d349ef918d007203dc2834039854e01748f684fd09e60edc94387092386020c107918d12d215549a680390295017627e84f3054e017406242a789fa13cc0c6c70d09dd0016002818c831300140c4416f800a05ba050c005014101be002806e825f0014097402b800a00aa151c005062d0a86002841285330014201424f800a093a14ac00514ad071600281c4851f0014601428b800a2502144c0050fdd0a0e0028b4484fb00144cc427b800a126213bc0051fe909a60028eec84b700147be4259800a3bca10ac0050429094e0028ab484970014acc4243800a2fda110c005191906460028190828300140a0421f800a30ba10ec005167d037600280dc843300145454217800a32b2109c005195d08460028bc4841b001457a4209800a32020a5c005029500e601c821e840b3c0c18489be83ff0cd4a0341f7a1060f2416b950683eb33d43b0832f10b507ce4ed82b883d315d48a688b2836f375437881a186760844186419f86f614320ccc43908ed025e26b819f08b2025a0cac51b1589058e13f8162831b171c5a290648313529c4af4187adc2121413e41858482009413340d78192035a0bdc8ed002504fe15d959e820347b400280e92a2207840918003027e4674120826704fe1cb48c092c10a9614340804175875617620b2c57302c905be014895e82cb19ec8af416184be041a04fd2af2a261c9404f40bb8176090a0afc323218d017e02f80de829b1c941bb414ba0ba257a08fd2a30771025e04b877682370064b394107800a257a079c6dd118501ee012807a80a3014410e40f18512171a072c10723d102b6056919681c7006407240d7a39e004a056d287002502a60099224814b15dc93481f7254102260dd8c510342300200bc0050b8e022400b80e901c20bea00bc005002e0094052831502de064c26b8c310b72035a052c089002e001401281d701d20c54298814f0bca0384056925f07de085ca048c82811302a404480050b8e04f429c817f2e4e024c05240a9811200142e3813d0942005c18a8025002605bc05480e301e203cc76a86f90e2903ce0b7814f13c6542c31e881b11cd03c620d92f1029e278c317950a81c700945c680130442064c26b8c3113ea05ec2da976481532e34a6881852b3230ac1c5827a814b059408f82df07e9) (ReplayFast.packedGroup 6 0x37405c806d03a6037c3c8886b053214943b084d70e261b6c10b84d909ba08240ed820c80c7018c109827f003e069c6bf831d2bf601ac108820d0bd60d74121406380f2097c008806300e60c5413f88e9003e0c746bf832300d616e40098201011a49240df8af1054a01b45f986f3155a013c915880710161c8c3de8793271208e48ed807a811b080400f85b90022544cafd886910d61ef43c8889100ba18e40468113054a09aa046c06d00f608e48ed8ddc80c701e4008826d0fb6018a03cc27f003e07540e881be80c7004413f826d04e209bc2dc801f00c61d641c881a706ee225c5f99065100e202c0df861506be0d6c41387bd0f2601b41fc823d00f610b495040738b7201cc13f801e80e71d641c881a70cfa201c0df8c8b0f7a01b49b1905c80d70c542e6801f0646011418a802501aa01cc0358078810701b49ca407b80da036a023c74b0bde13ac0234073862a03d200fc27d0022007c0d18073008a309c125832700f6087c4c18987032a301428d822300da234460c808d040246dc3e087bf0f7a1e4c455888f074a020c321408d803e05bc559906480f7309c0d181d300e60114193827d00f5022e128802a80f701ec0154083864e191c07387250c2a185c0b286c080e7309c00f8073010e068c13e8083180a2d34015809f278203ec58740838106007c6114083834601b4008882909520f0ca918869104e05d4a94407d81720a7a039c1a30a36074c13e807300f20c5400b802b181201ee5a6809e80f3075c07a85cd0bca0a745158077ad0e012a039c1d7003e004c19688f50bb601ae681805d8d320172034c0172055007e00f8c0100da068a00fcc0100d200041d5827d0022007c064806b004e0614bb2406b80d2007c09e80010756009413e8011005601cc070806a80e712c40f18025001214b427885d90d06451c5738d85019e018a035cabf02ae30ca00fc069000201ac476801900c20eac13e8011003e5d94013401f80d200041d5827d0022106c00f807719064daa035c27d00220024abd8f611dce01ac20d94f721d61a4c15d936a80d7009413e8011004e06147428abf012a068a034c27d00223832031d755020d018603d84710962078c092849d2762333c35484f10fa50176398810680b30e54180404185aa0102028d05d030d0136004869280970ba415e8044802b012400a85d88093253c1798044808f164c44a88bd253101160228025008e2d7c5c681f900562a743a881cb16d6054c01540479afe07e40e88385008a00245c6801104b634b4012880710161ef43c9804700da065c11d8201020e01245c18a9b06d64192024c009005201ac8324047808a00241508b8d03f2074401596d90a7901160fc8045020e00ac0248b8d008e544419787cd1691011e0238b8e809301140a84047808a0544001802b0c36011c44a89551719011e5c4918326062a72022c27f16be01145c481d3171a011c0158b8909ae1d5c00987150cee14f2023cb8d00562d7c0228b8903a61d5c2db8d7f0a7a225c98986ef18ad01160158b8923fa21c4406827f16be35fc46a403f885a374a00ed6cb0355002e141906480134a8cb8b80270942007400580090ebe4a1c0158045008e00fc2bf929f09e6012404a8a9d15d616d4025940b002a5b748d3816b03ed012ebb28093013501262bf802b00124a1c0fc81ad035e06742da869f01de068c0788104808f01140139287007e01a40dd4045804e007400580090ebe4a1c074857f253e13cc0228b6b128603141c04045805601144a1870f01862e345c381f9153a1b2c36c85b5017646340908b810c66117a022c0e9002a0314a8581eb024100763af92870022078c2bf929f2e2e4d6447c81330bb2011400e8c3c808b1fec133401d8ebe4d64b8b929f0016469c00e808b1d8a0a6a005c0192a22159400480470ebe078c2bf929f0e0a002c02885d9111a23e491640098ebe002408d929e80134a8c013800900920114951875f0e1e1b5c17082f3065a22741dd40498ebe1c3c36c92a30c220edc8c6825c808b1d7c004870f25464a1c8d3820705e20bcc1969254801305a49518611057601740229717234e0304943820f0e061d7c00a800907ba053c2ec9336808b1a3408f40419d2e0b5c7b5403983965132018c10b008e006401c803105e500e601c85850216011c00c8b5080770d5c344403982160124023402d805600447498f570b6e16b401681ed1ea500b6074814f2c8616b401c804518220ecc40b8851007600b47a285c300e604dc0298e69095a3d4423f80bc807712bc009402d9eb2016401d8f5501d2053cb2183b3102a220c40b885110361e8440887c30b5a30440ac8045095a11fc0208f4901822e7477b822b1e3e259c796802d01da04346a79112808306641e7821a807703a40a796430766206c3d0803b043603b408681771e5900ee074814f2c860ecc40891190b5a30440ac80451e92107401d82571e0a50641d78813096a137423f87c508fa059a01dcf4909ae3d4413c84b7189d00e60008f5b00223d5c2b6802b1d2601141d596430072545c2da8077009a0164016813d0272253c9fa8f51283a263c07e845d021100e601c8f5b00223d5c35b80f9027a3d4a01cce931eb6236440b888900723d644a185410de23cb201cc0110032170a017cc570b760a8a005c05520fe038a004c01b0e1a)) (q (ReplayFast.packedGroup 6 0x4cdc14187b71c9a4f8c84a405f808a250c01c805f0bca041c029801928122514997869280bf01144a180d30072041c00c80530e621f8a01cc06703c201b415d805f027a0cbc078800f005601cc02b8039190501ce0368c7f0009017e2f2806d057601cc2d6822704623acc16f82c900be01d417b8f9e80eb01b415d805f0bca058ca16922080e701b40398eb305b201e2039c51300db01b40004055866207848ce872d0e56559c09180d700a901b60228331001e01b49078dd308360404910854b16a101b6022833101ae03a4029800f00e601b41144073866204ea036c1fb1ba501ae0d48e9e80cb374c0004063acae0b647e540619f6a4272029c06700a6003c0158061065e018c01cc5b702e62ec4001827f051200e40a8406380220192030c05300220182029d46900a61a640318107038a1cf439786350c6e004400785c30d320244a6e813d0056004400f8067148e177c143966280c708c40089065059e01140318069820e003c07d406380220c54030c1ed0041017e13f805080ab4b042aa808503010146a88815500a24b04930804880a30784678404faf7e0112020c331008900beb618c60805306dc6d9401d8026002402a400f8052003c038802f000a00a400e800f004a0024bb7844e805f003c0148061003a009400497bf020e007c0028ab7049a097400c817a805300a4017800f0012009400e80050032041c00f8ab7049a09740488315035a01b42ef802a805f00a400f801d001e0094004802f15d60dac655402f8052007c083801d001e00940089065005e361468a402f801216e4017825901ba4ae44058793032e4e2c11040298506003c004801100520cbcbdf803d808a1a4c02083748053003cbdf801d192a003c004801d00221a4c022802b177e32ac13f90e32a56186c18c811d2abe080c35387eb031622448848142803b00ac0078029007a09fcbb780252f7e011419385bb0012004400e867f009d00765478aef0c36007201ec751005216ec0078009002200f403681cb24fa5afcbdf827f008a01441938b2d2ede2ce4253869f03560074456861310961e4c02f403d805216ec007800904fe00f40e380632ede02aa031c7510012129c4a3933f02b900f6014800f2f7e01142dd80110079014601e8044809f1a4c871403d86da4192014c0290022003c2dd9065003e00ac2dd8025001200f413183290eaa074429e86f1112d00f6012800915d900a60078107007a00ac00f87550b76009400481cd00d20dac1b38329125e21dc1008807101620243de8793112208f40688029074a013a014c24500520702027c755067214f4052807a807b00ac033801f020e16ec007801100a20c54036803d009e0fac03181b301a2186433e8895033653fa027c04f096216ec86a404f803e0c54012800918564a345138245019a0934b578975271602fa01ec0670b7600940048071009e30ac513803d019a2b7c34f80a6809f129c05580cd03060dac0e685ef009d018e2509115255a10c41a6405180ce003c036801f004a0ca40288a27035d01464658807114e06ac0ce400f80a2003c00f8329262601440078063010e041c035801100e6122c126801f010e0ca4696880b0f26004ca2c807a80e7007c2dd8073025259d40f340738cee007c04383291a5a202c3c988070fd21ef412585bb002601b403d8719047a24bc83281a504022accb8295f10f6a1ba41ac88891cb62aa43d394a880d7007c19485bb02321c94466802a80d316ec03c4015829a0462007c01500a216ec008800f2056019683281e1027a0cc40228c8300ae31fc71d400f802a018c028800f00d209fc032821900fa0502032c2510336074c0ee861b05c65a6c00e813104025dc4066400f80a216ec0318015001e0114008906510f2004c0c8812904fe1d441b68361038602cc0f38cf5072e19dc0c786a113fe2292007c01500c601442dd80130022483c1988933206a37a40368065094209fc832806b00d206440e180b30c361bac1b2800f03ce1b540c7406b807a07740a086f1061501a60e7808a80cb0cc40104015802a0c540088234802b179418a805100220c9c0228065002a0b2c03440158022014418a8327008a01942f2813300d201249f3827f1aa60052034c31500ee0122032c6d504fe0192031c00300a216ec008806b00d10146031807500a2128400b82a90759014602885b90055014603a807300c612841d6812500f22fb412686710936333c82a873d0d5a014203cc01120c901d613f807380c6041c001807300ea084c10e80dd041a01b40e580b901be1e2c3c891bb10d614a414a871d2a2223141978203042101d603985b900ea082c59e81bf15e2186c03681cb289a4c945e1874b072e32ca03ac75700ea04ac54681d32d7d01d6046933c80e700ac65187570a4201cc09596bf151901ce3ab84d709ba13a403996bf02a101ce0a1811501c9018e0088063020e01cc2dc807500f2024c03985b9012a4cf40e785250e46184c30d850910ca21ac0b688530f2201b404183a502f20f0c59380b508ce10241fd88a31675025603985b90022082c0df806d0396037c3c7882707f20fdc1d583c30bb1024e832807300f2004c26b81710126082c59e81bf2f125afc37a874719661c4c36d8c9c8127584c046c61b02a101e60958a8d27822bc203ac06300e901ce0098213043a) (q (ReplayFast.packedGroup 6 0xb40178048800f003c0088001000a00842e68017003e002c00383670511000e0088003000a0514250922d0002004c15881e1005a0032009c15f0516002a001c005000200a40244001800a012c0248019001e0094158802100060784a88919d18ae1cb4397800104ae14cc12093e702660074188801b0046004c054819e8027004c00a40018092012c335801304ba00040f0919d0e5648b447f81550075009600780050092034c00c801f00c2002c7598007051e0a2c25090fd0b9a05dc1444019800a0024027802502c2007c02480d3001e009c62b800b000e0dac144400580320044002400d801a36b2017c13f057900b615d825f00a1007612f801d008900ae15d803c80530aec0264001800200b2013c15101f60112011c25f0501006e12f8a34802f0aec83f400d84be218a005c0011e45001e0008f1a800b003c006800300160034012813d000e0aec18a801f000a0da44a1805d18ae0a34199801b26f20eb2006c00b026e04f400382bb001a005c01180570506320a00bc00d18ae1de4003975905120db4002400d801a00240058107026e04f400382bb062a0ccc00d894300ba005c33580370d2e0eb200bc2bb066600240799379011e005a006c001000e0aec6fc8f2c8017001c15d800b02ce00349a540238576030c0fa9520802f00041d68f2e802b000449a400b8016005c00383150056009415d869b09420222005c00701d205fc0118007062a002c2508001010e00ac15d801f05163a5c83282dd2b12143a005c023000e480415d8107002a4cbc047800a8047001c15d80091bf2001200dc00105163d8200ac01f1bf2315c832828f25c60a22006c0ff04e609d402c4007808a001c09e833126960004022800f000e0cb4250831504020034012828b1ead0036015801f001a021c0d3828b005e09ea006c02b001201c462b800d000a0dac40388d5024d0036000802b0fd21ef411b85b718b22ec2003c0450662001c0078315003e041c0748f41001a095c1268015003600147d5802a8037064c01296c7051d00560008f3f01021f1474b400d800200b412e4007808a0cc40068045000e095c0378107049e093413880e90002011407588b51baa589c0fe88151106206c00f831500461ba4149877f05f62b0c00d8014804736cc17d800104ee020431e8e96802b00240ec839926421e142d58125067e0f0c0158acf0c16049a006c001008a001c12b806f116a375487a8029034203a40759627050a151c8d04007808a0cc40228007000a09740068001015e02c40518107003e0b9c33b8315258a480411683510392078c13d88070f7a005422b81c504020a0c11b4015803e09dc5e9801504a50036022800705ce03a412e8023000203ac17d920106a2000401582c718ae3cd483285ef04d1001e00680071be50036000804501d200d407582f10082041c006841b004e471c9c583150429009e00096272c4a00a4ad78260801b0114074810705e2097419682fb258a48041078207001a030c99781f303890036000802701d600ac62b8ad11fee011c0dd4007800201141788dc31b8236f46cd8dc51b5e1adc37885d1056615042d7889b113e22843e181bd23ea1ffc6dd800704be041c1c2832b03fe0dba003c5d102a20924123800704fe0034a36801e800300c402a8039007e0114019806300024d2a01fc039008a00cc031803f00720114037825d00a600cc02f80432f5e0bc4022802301d20c54001832d026a009400f8107014243ec139868512f2016c5a0846b0131016e2508be3012e515a021c039008a01bc12e8053041e010c011832d018d00fe0748039008a00cc007803f00c63dba01fc00105f600fc01c804500a6083c04e805b065a5b3202dc039008a00fc02f804300a6008c0078257006600049008912807f03a401c804504ba01bc00780650002375445a803f1c89010e02d8044807300cc2d88039021e010a032c10f00b5018e08782f080b700cc178405380a6106c15d800f00c90156019804a80a7011400880331d5e08cc01c404384663aba01cc033000237cc16c82c31b3900ce0748043007200cc02240438576003c02d403980aa010c01c827f28d6014a02fc0010c61014e02980558002010c00c8f410576051c3da888900720a440318055001e4cdc02f802b1c8a41546268c5517560a0c46b9065212a347c84e4063807209fc00f84a100aa003c62a8bab03760a0c555405f8206371ca53940680ab000402182ff2695010e0008234807300e408380ff00860114000805501a631fc0ef800f1d76233c3d640558072041c07f804300a7018c022404380720cc408340398072000402481070cee48b40f0886300fd00e60008155020d007602a93d68003004401c810700be014c0368009004a000400e84ab00d5000615d805f00ce000432c87b7103201a48138043076640aa036c05f00ce01a48138001008603a4029801300da0aec32c87b710324dac1d995a880db0114009805f00ce00e408380531d660b64035c7311a2901a60648039020e014c3988ae280cf00e400f832300c301a4022405f8032014c12e805f001e0aec01c810700a603a4247801904da019c17880d31e824cdc7d1903b1c9a01ac71880610f6e109428f96f680cf00e4083824d04de09b402f800f065a0aec02980e9091e04dc00c82e7280e1a240a48d4b1f46) (ReplayFast.packedGroup 1 0x20014008800300120a0c0154003800600440008005000e12842f280130562)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33626 : (runProg 6 (evenMask 217) (s33626,get4 s33626 0) p33626).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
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
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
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
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h42 h74 h76 h82 h84 h86 h88 h94 h100 h104 h106 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33626 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z7595,(R u1 Z3 1)⟩,⟨Z917,Z4757,Z917,Z917⟩,⟨Z1892,(R (R (R Z5710 u42 42) u100 100) u106 106),Z1892,Z1892⟩,⟨(R u86 Z2789 86),Z6847,(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u65 Z226 65),Z3810,Z7744,(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z5088,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2191,(R Z5814 u124 124),Z2191,Z2191⟩,⟨Z2983,(R (R Z7021 u40 40) u104 104),Z2983,Z2983⟩⟩,⟨⟨(R u65 Z450 65),Z4140,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1370,Z5422,Z1370,Z1370⟩,⟨Z2390,(R Z6166 u74 74),Z2390,Z2390⟩,⟨Z3208,(R Z7190 u82 82),Z3208,Z3208⟩⟩,⟨⟨Z695,Z4534,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5559 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,Z7306,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R (R Z7653 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z969,Z4815,Z969,Z969⟩,⟨Z1931,(R (R Z5733 u42 42) u106 106),Z1931,Z1931⟩,⟨(R u63 Z2823 63),(R Z6885 u74 74),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3849,Z7768,(R u86 Z281 86)⟩,⟨Z1259,Z5112,Z1259,Z1259⟩,⟨Z2242,(R (R Z5847 u42 42) u106 106),Z2242,Z2242⟩,⟨(R u63 Z3025 63),(R (R (R Z7061 u40 40) u74 74) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4180,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u20 Z1403 20),(R (R Z5471 u100 100) u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2467,(R (R Z6323 u40 40) u104 104),Z2467,Z2467⟩,⟨(R u63 Z3237 63),(R Z7234 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4594 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5601 u42 42) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6738 u74 74),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3420,(R Z7343 u94 94),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,(R Z7693 u94 94),(R u1 Z44 1)⟩,⟨Z1037,(R (R Z4842 u42 42) u106 106),Z1037,Z1037⟩,⟨Z1969,(R Z5757 u100 100),Z1969,Z1969⟩,⟨(R Z2881 u24 24),Z6920,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R (R Z7801 u40 40) u104 104),(R u79 Z328 79)⟩,⟨Z1292,Z5142,Z1292,Z1292⟩,⟨Z2327,Z5994,Z2327,Z2327⟩,⟨Z3093,(R (R Z7124 u74 74) u94 94),Z3093,Z3093⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),Z4406,(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1465,Z5509,Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z6534,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3260 127),(R Z7255 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4652 u42 42) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1763 u106 106),(R (R Z5637 u42 42) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6761 u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3514,(R (R Z7379 u40 40) u104 104),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u65 Z129 65)⟩,⟨Z1141,Z4870,Z1141,Z1141⟩,⟨(R Z2025 u104 104),(R (R Z5784 u100 100) u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6990 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4002,(R (R Z7830 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨Z1310,(R (R Z5165 u42 42) u106 106),Z1310,Z1310⟩,⟨Z2357,Z6086,Z2357,Z2357⟩,⟨(R u127 Z3163 127),(R (R (R Z7156 u40 40) u74 74) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4478,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1506,Z5538,Z1506,Z1506⟩,⟨(R u113 Z2536 113),Z6618,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),(R Z7284 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4696,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,(R (R Z5673 u42 42) u106 106),Z1817,Z1817⟩,⟨(R u113 Z2743 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,Z7448,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3617,(R (R Z7615 u40 40) u104 104),(R u1 Z7 1)⟩,⟨(R u20 Z925 20),Z4762,(R u20 Z925 20),(R u20 Z925 20)⟩,⟨Z1899,(R (R Z5715 u100 100) u124 124),Z1899,Z1899⟩,⟨(R u86 Z2795 86),(R (R Z6864 u40 40) u104 104),(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,(R (R Z7749 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z5098,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2218,(R (R Z5822 u42 42) u106 106),Z2218,Z2218⟩,⟨(R Z2991 u42 42),Z7035,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z476,(R Z4150 u100 100),Z476,Z476⟩,⟨Z1382,(R (R Z5447 u42 42) u106 106),Z1382,Z1382⟩,⟨(R Z2397 u106 106),(R Z6194 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3215,(R Z7199 u82 82),Z3215,Z3215⟩⟩,⟨⟨Z712,Z4542,Z712,Z712⟩,⟨(R Z1627 u24 24),(R (R Z5568 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6713 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,Z7324,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R (R Z7669 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u20 Z978 20),(R (R Z4819 u42 42) u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1941,(R (R Z5737 u42 42) u106 106),Z1941,Z1941⟩,⟨(R u127 Z2837 127),(R Z6899 u74 74),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z288,Z3861,(R (R Z7777 u40 40) u104 104),Z288⟩,⟨Z1265,Z5123,Z1265,Z1265⟩,⟨Z2259,(R (R Z5851 u42 42) u106 106),Z2259,Z2259⟩,⟨(R u127 Z3056 127),(R (R Z7096 u74 74) u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4341 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u20 Z1412 20),(R (R Z5481 u42 42) u106 106),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2478 u40 40),(R (R Z6423 u40 40) u104 104),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3247 63),(R (R Z7238 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4606,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5608 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6746 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7349 u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7697 u94 94),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R Z4849 u100 100),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1974 u104 104),(R (R (R Z5761 u42 42) u100 100) u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6928,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z340 79),Z3884,(R (R Z7818 u40 40) u104 104),(R u79 Z340 79)⟩,⟨Z1296,(R Z5146 u124 124),Z1296,Z1296⟩,⟨Z2331,Z6018,Z2331,Z2331⟩,⟨Z3097,(R (R (R Z7130 u40 40) u74 74) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4426,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1490,(R (R Z5514 u42 42) u106 106),Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z758,(R (R Z4660 u42 42) u106 106),Z758,Z758⟩,⟨Z1787,Z5654,Z1787,Z1787⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6767,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3524,Z7388,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3760,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u20 Z147 20)⟩,⟨(R Z1153 u24 24),(R (R Z4884 u42 42) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5788 u100 100) u124 124),Z2083,Z2083⟩,⟨(R u113 Z2946 113),Z6997,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4024 u42 42) u106 106),Z7846,(R u88 Z393 88)⟩,⟨(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R Z5175 u42 42) u106 106),(R (R (R Z1335 u74 74) u82 82) u94 94),(R (R (R Z1335 u74 74) u82 82) u94 94)⟩,⟨Z2364,Z6098,Z2364,Z2364⟩,⟨Z3177,(R Z7166 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z659 79),Z4494,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1513,(R Z5543 u100 100),Z1513,Z1513⟩,⟨Z2541,(R (R Z6634 u40 40) u104 104),Z2541,Z2541⟩,⟨(R Z3316 u124 124),(R Z7290 u82 82),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z794 79),Z4706,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1826,(R (R Z5689 u42 42) u106 106),Z1826,Z1826⟩,⟨Z2753,Z6826,Z2753,Z2753⟩,⟨Z3575,(R (R Z7472 u40 40) u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,Z7629,(R u65 Z19 65)⟩,⟨Z937,Z4767,Z937,Z937⟩,⟨Z1918,Z5721,Z1918,Z1918⟩,⟨Z2800,(R (R Z6868 u40 40) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z247,Z3829,(R (R Z7753 u40 40) u104 104),Z247⟩,⟨Z1235,Z5102,Z1235,Z1235⟩,⟨Z2229,(R (R Z5839 u42 42) u106 106),Z2229,Z2229⟩,⟨(R Z3013 u124 124),(R (R Z7043 u74 74) u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R (R Z4164 u42 42) u106 106),(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1392,Z5455,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3226 u94 94),(R Z7222 u82 82),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4560 u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1631 u24 24),Z5574,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2597 49),Z6721,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,Z7330,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,Z7679,(R u1 Z36 1)⟩,⟨(R u20 Z985 20),Z4827,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1955,(R Z5748 u124 124),Z1955,Z1955⟩,⟨(R u127 Z2847 127),(R Z6907 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z293 86),Z3866,(R (R Z7781 u40 40) u104 104),(R u86 Z293 86)⟩,⟨Z1282,(R (R Z5131 u42 42) u106 106),Z1282,Z1282⟩,⟨(R u76 Z2275 76),Z5870,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3063 127),(R Z7106 u74 74),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4348,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u76 Z1432 76),(R (R Z5490 u42 42) u106 106),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2496,(R (R Z6467 u40 40) u104 104),Z2496,Z2496⟩,⟨(R u127 Z3251 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4618,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1735,(R (R Z5615 u100 100) u124 124),Z1735,Z1735⟩,⟨(R u20 Z2656 20),(R Z6752 u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3488,(R (R Z7355 u40 40) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z113,Z3729,(R Z7704 u94 94),Z113⟩,⟨(R u86 Z1057 86),Z4858,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z1993,(R (R (R Z5770 u42 42) u100 100) u106 106),Z1993,Z1993⟩,⟨(R u88 Z2898 88),(R Z6960 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3931,(R (R Z7822 u40 40) u104 104),(R u79 Z346 79)⟩,⟨Z1301,(R (R (R Z5150 u42 42) u100 100) u106 106),Z1301,Z1301⟩,⟨Z2344,Z6050,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R (R Z7138 u40 40) u74 74) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4450,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1494 u94 94),Z5523,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2528 113),Z6562,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4664 u42 42) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z5660,Z1808,Z1808⟩,⟨(R u49 Z2707 49),Z6775,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3540,Z7394,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3764,(R Z7726 u94 94),(R u76 Z178 76)⟩,⟨(R u88 Z1159 88),(R (R Z4888 u42 42) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),(R (R Z5798 u42 42) u106 106),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2955 113),(R (R Z7009 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4034,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1339 u74 74) u82 82) u94 94),(R Z5188 u124 124),(R (R (R Z1339 u74 74) u82 82) u94 94),(R (R (R Z1339 u74 74) u82 82) u94 94)⟩,⟨Z2376,(R Z6118 u74 74),Z2376,Z2376⟩,⟨Z3195,(R (R Z7177 u82 82) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z687,(R Z4506 u124 124),Z687,Z687⟩,⟨(R Z1525 u22 22),(R Z5548 u100 100),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2545 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3321,(R Z7296 u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4718,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1833,(R Z5700 u124 124),Z1833,Z1833⟩,⟨(R Z2775 u22 22),(R Z6831 u94 94),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3589,Z7575,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R Z7640 u94 94),(R u65 Z23 65)⟩,⟨(R Z964 u84 84),Z4809,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1923,Z5728,Z1923,Z1923⟩,⟨(R u63 Z2814 63),Z6880,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3841,Z7763,(R Z270 u22 22)⟩,⟨Z1242,Z5106,Z1242,Z1242⟩,⟨Z2237,(R (R Z5843 u42 42) u106 106),Z2237,Z2237⟩,⟨(R (R Z3017 u106 106) u124 124),(R (R Z7052 u74 74) u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4174,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u20 Z1396 20),Z5463,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6267 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3232 63),(R Z7226 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4574 u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1659,Z5594,Z1659,Z1659⟩,⟨(R u113 Z2621 113),Z6728,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3413,(R (R Z7336 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7688 u94 94),(R u1 Z40 1)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z4836 u124 124),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z1959,(R Z5752 u124 124),Z1959,Z1959⟩,⟨Z2855,(R Z6915 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R (R Z7797 u40 40) u104 104),(R u15 Z308 15)⟩,⟨Z1287,Z5137,Z1287,Z1287⟩,⟨Z2316,Z5978,Z2316,Z2316⟩,⟨Z3086,(R (R Z7120 u74 74) u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z609 76),Z4378,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1454,Z5498,Z1454,Z1454⟩,⟨(R Z2504 u104 104),(R (R (R Z6507 u40 40) u94 94) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3255 127),(R Z7249 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4630,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5633 u42 42) u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u20 Z2666 20),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3496,(R (R Z7363 u40 40) u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7709 u94 94),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4864 u100 100),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2003,(R (R Z5777 u100 100) u124 124),Z2003,Z2003⟩,⟨Z2912,(R Z6982 u94 94),Z2912,Z2912⟩⟩,⟨⟨(R Z375 u40 40),Z3978,(R (R Z7826 u40 40) u104 104),(R Z375 u40 40)⟩,⟨Z1305,(R Z5154 u100 100),Z1305,Z1305⟩,⟨Z2350,Z6070,Z2350,Z2350⟩,⟨(R u127 Z3152 127),(R (R (R Z7152 u40 40) u74 74) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4462 u124 124),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1499,Z5531,Z1499,Z1499⟩,⟨(R u113 Z2532 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3273 63),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4676,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),(R Z5668 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2732 113),(R Z6782 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3557,(R Z7436 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3773,(R Z7731 u94 94),(R u1 Z201 1)⟩,⟨Z1167,(R Z4899 u124 124),Z1167,Z1167⟩,⟨(R Z2133 u106 106),Z5803,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2966,(R (R Z7017 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z426 1),Z4048,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1363,(R Z5192 u124 124),Z1363,Z1363⟩,⟨Z2383,(R (R (R Z6142 u40 40) u74 74) u104 104),Z2383,Z2383⟩,⟨Z3199,(R Z7183 u82 82),Z3199,Z3199⟩⟩,⟨⟨Z691,Z4522,Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5553,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6644 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3327,Z7301,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4753,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1844 u40 40),Z5706,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R Z2779 u22 22),(R Z6836 u94 94),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3598,(R Z7585 u94 94),Z3598,Z3598⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,(R (R Z7605 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R Z4758 u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1893,(R Z5711 u100 100),Z1893,Z1893⟩,⟨(R u86 Z2792 86),(R (R Z6849 u40 40) u104 104),(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z227 65),Z3813,Z7746,(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5092 u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2209,(R (R Z5819 u42 42) u106 106),Z2209,Z2209⟩,⟨(R Z2988 u42 42),Z7027,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4142,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1371,(R (R Z5424 u42 42) u106 106),Z1371,Z1371⟩,⟨Z2394,(R Z6182 u82 82),Z2394,Z2394⟩,⟨Z3209,(R (R Z7191 u82 82) u94 94),Z3209,Z3209⟩⟩,⟨⟨Z696,Z4537,Z696,Z696⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5565,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,Z7320,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R (R Z7660 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z972 20),(R Z4816 u100 100),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1932,(R (R Z5734 u42 42) u106 106),Z1932,Z1932⟩,⟨(R u63 Z2824 63),(R Z6891 u74 74),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z283 86),Z3854,(R (R Z7769 u40 40) u104 104),(R u86 Z283 86)⟩,⟨Z1260,Z5114,Z1260,Z1260⟩,⟨Z2247,(R (R (R Z5848 u42 42) u106 106) u124 124),Z2247,Z2247⟩,⟨(R u63 Z3031 63),(R Z7064 u74 74),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4182 u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u20 Z1405 20),(R Z5472 u100 100),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R Z2475 u40 40),Z6338,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3238 63),(R Z7235 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4595 u42 42) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2633 113),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R Z7345 u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,(R Z7694 u94 94),(R u1 Z45 1)⟩,⟨Z1038,Z4845,Z1038,Z1038⟩,⟨(R Z1971 u104 104),(R Z5758 u100 100),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6921 u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R (R Z7802 u40 40) u104 104),(R u79 Z331 79)⟩,⟨Z1293,Z5143,Z1293,Z1293⟩,⟨Z2328,(R (R Z6002 u40 40) u104 104),Z2328,Z2328⟩,⟨Z3094,(R (R Z7125 u74 74) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),Z4410,(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1469,Z5510,Z1469,Z1469⟩,⟨(R u49 Z2514 49),Z6538,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),(R Z7256 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4654 u42 42) u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z5648 u124 124),Z1765,Z1765⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6762 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3517,(R (R Z7380 u40 40) u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u65 Z130 65)⟩,⟨Z1142,(R (R Z4876 u42 42) u106 106),Z1142,Z1142⟩,⟨(R Z2027 u104 104),(R Z5785 u100 100),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2935,Z6993,Z2935,Z2935⟩⟩,⟨⟨(R u88 Z382 88),Z4006,(R (R Z7831 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1311,(R (R Z5172 u42 42) u106 106),Z1311,Z1311⟩,⟨Z2358,Z6090,Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R (R (R Z7157 u40 40) u74 74) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4482,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1507,Z5539,Z1507,Z1507⟩,⟨(R u113 Z2537 113),Z6622,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R Z7286 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4698,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1820,Z5676,Z1820,Z1820⟩,⟨(R u113 Z2744 113),Z6812,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3566,Z7451,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R (R Z7616 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u20 Z926 20),Z4764,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1900,(R Z5716 u100 100),Z1900,Z1900⟩,⟨(R u86 Z2797 86),(R (R Z6865 u40 40) u104 104),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R (R Z7750 u40 40) u104 104),(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z5099,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2219,(R Z5833 u124 124),Z2219,Z2219⟩,⟨Z2998,(R (R Z7037 u74 74) u82 82),Z2998,Z2998⟩⟩,⟨⟨(R Z480 u12 12),Z4154,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1388,Z5450,Z1388,Z1388⟩,⟨(R Z2399 u106 106),(R Z6198 u82 82),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3217,(R Z7215 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4543,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨(R Z1628 u24 24),(R (R Z5569 u42 42) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2593 u82 82),(R Z6714 u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,(R (R Z7325 u40 40) u104 104),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R (R Z7670 u40 40) u104 104),(R u65 Z32 65)⟩,⟨(R u20 Z979 20),Z4821,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1942,(R Z5745 u124 124),Z1942,Z1942⟩,⟨(R u127 Z2840 127),(R Z6901 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z289 86),Z3862,(R (R Z7778 u40 40) u104 104),(R u86 Z289 86)⟩,⟨Z1267,(R Z5125 u124 124),Z1267,Z1267⟩,⟨(R (R Z2264 u12 12) u42 42),(R (R (R Z5852 u42 42) u106 106) u124 124),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3057 127),(R (R (R Z7100 u40 40) u74 74) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4342 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1421,(R Z5486 u124 124),Z1421,Z1421⟩,⟨(R Z2479 u40 40),Z6438,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3248 127),(R (R Z7240 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4608,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1712,(R (R (R Z5610 u42 42) u100 100) u106 106),Z1712,Z1712⟩,⟨Z2645,(R Z6747 u74 74),Z2645,Z2645⟩,⟨Z3458,(R Z7350 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3722,(R (R (R Z7698 u40 40) u94 94) u104 104),(R (R Z87 u74 74) u82 82)⟩,⟨(R Z1048 u22 22),(R (R Z4852 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1976 u104 104),(R (R Z5766 u100 100) u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2886,Z6929,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R (R Z7819 u40 40) u104 104),(R u79 Z341 79)⟩,⟨Z1297,Z5147,Z1297,Z1297⟩,⟨Z2339,Z6026,Z2339,Z2339⟩,⟨Z3124,(R Z7134 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z618,Z4434,Z618,Z618⟩,⟨Z1491,Z5520,Z1491,Z1491⟩,⟨(R u113 Z2525 113),Z6546,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),(R Z7267 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4661 u42 42) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1788,Z5655,Z1788,Z1788⟩,⟨Z2700,(R Z6768 u94 94),Z2700,Z2700⟩,⟨Z3525,Z7389,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3761,(R Z7720 u94 94),(R u20 Z153 20)⟩,⟨(R Z1154 u24 24),(R (R Z4885 u42 42) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2104 u42 42),(R (R Z5789 u42 42) u106 106),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2947 113),Z6998,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z401 u104 104),Z4028,Z7847,(R Z401 u104 104)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5176 u42 42) u106 106) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2368,(R (R Z6102 u74 74) u82 82),Z2368,Z2368⟩,⟨Z3186,(R Z7171 u74 74),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z660 79),Z4498,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1516,(R (R (R Z5544 u42 42) u100 100) u106 106),Z1516,Z1516⟩,⟨(R u49 Z2542 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z7291 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z811,Z4710,Z811,Z811⟩,⟨Z1827,(R (R Z5690 u42 42) u106 106),Z1827,Z1827⟩,⟨Z2761,Z6828,Z2761,Z2761⟩,⟨Z3577,Z7487,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7631,(R u65 Z20 65)⟩,⟨Z960,Z4799,Z960,Z960⟩,⟨Z1919,(R Z5723 u124 124),Z1919,Z1919⟩,⟨Z2806,Z6874,Z2806,Z2806⟩⟩,⟨⟨Z256,Z3830,Z7754,Z256⟩,⟨Z1236,Z5103,Z1236,Z1236⟩,⟨Z2230,(R (R Z5840 u42 42) u106 106),Z2230,Z2230⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R (R (R Z7046 u40 40) u74 74) u82 82) u104 104),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R Z484 u42 42),Z4166,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1393,(R (R Z5457 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6222 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3227 u94 94),(R Z7223 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R (R (R Z4561 u42 42) u100 100) u106 106),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R u88 Z1649 88),Z5581,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2606 49),(R (R Z6724 u40 40) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3397,Z7331,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7682,(R u1 Z37 1)⟩,⟨(R u20 Z986 20),(R Z4828 u100 100),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1956,Z5749,Z1956,Z1956⟩,⟨(R u127 Z2849 127),(R Z6909 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z295,Z3868,Z7784,Z295⟩,⟨Z1283,Z5134,Z1283,Z1283⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),(R Z5871 u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,⟨(R Z3068 u124 124),(R (R (R Z7111 u40 40) u74 74) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u76 Z600 76),Z4360,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R (R Z1442 u84 84) u124 124),(R (R Z5491 u42 42) u106 106),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R Z2501 u104 104),Z6482,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3252 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4620,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1736 u42 42),(R (R Z5618 u42 42) u106 106),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u20 Z2660 20),(R (R Z6753 u82 82) u94 94),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3491,Z7359,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u65 Z115 65)⟩,⟨(R u86 Z1058 86),(R Z4859 u100 100),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1999 u40 40),(R (R (R Z5771 u42 42) u100 100) u106 106),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u88 Z2900 88),(R (R Z6964 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z349,Z3939,(R (R Z7823 u40 40) u104 104),Z349⟩,⟨Z1302,(R Z5151 u100 100),Z1302,Z1302⟩,⟨Z2345,Z6054,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R Z7142 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4454,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1495 u94 94),(R (R Z5525 u42 42) u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2529 113),Z6564,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3270 63),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4668 u42 42) u106 106) u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1809,(R Z5661 u124 124),Z1809,Z1809⟩,⟨(R u49 Z2719 49),Z6776,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,Z7395,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3765,(R Z7727 u94 94),(R (R Z190 u84 84) u100 100)⟩,⟨(R u88 Z1161 88),Z4893,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2121,(R (R Z5799 u42 42) u106 106),Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z7012,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R (R Z1340 u74 74) u82 82) u94 94),Z5189,(R (R (R Z1340 u74 74) u82 82) u94 94),(R (R (R Z1340 u74 74) u82 82) u94 94)⟩,⟨Z2377,(R (R Z6126 u74 74) u94 94),Z2377,Z2377⟩,⟨Z3196,(R Z7178 u82 82),Z3196,Z3196⟩⟩,⟨⟨Z688,Z4510,Z688,Z688⟩,⟨(R Z1526 u22 22),(R Z5550 u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u49 Z2546 49),(R (R Z6641 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3324,Z7297,Z3324,Z3324⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4724 u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,(R Z5703 u124 124),Z1834,Z1834⟩,⟨(R Z2776 u22 22),(R (R (R Z6832 u40 40) u94 94) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3591,Z7577,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3641,(R Z7642 u94 94),(R u65 Z24 65)⟩,⟨(R Z965 u84 84),(R Z4811 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1924,(R Z5730 u124 124),Z1924,Z1924⟩,⟨(R u63 Z2815 63),Z6881,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z272 u22 22),Z3842,Z7764,(R Z272 u22 22)⟩,⟨Z1247,Z5107,Z1247,Z1247⟩,⟨Z2238,(R (R Z5844 u42 42) u106 106),Z2238,Z2238⟩,⟨Z3018,(R Z7055 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z529 15),Z4175,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1398,(R Z5464 u100 100),Z1398,Z1398⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6268 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3233 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4576 u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5598 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2622 113),(R (R Z6731 u74 74) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3415,Z7339,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R Z7689 u94 94),(R u1 Z41 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z4837,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1960,(R Z5753 u100 100),Z1960,Z1960⟩,⟨Z2859,(R Z6916 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),Z3876,(R (R Z7798 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1288,(R Z5138 u100 100),Z1288,Z1288⟩,⟨Z2318,Z5982,Z2318,Z2318⟩,⟨Z3087,(R (R (R (R Z7121 u40 40) u74 74) u94 94) u104 104),Z3087,Z3087⟩⟩,⟨⟨(R u76 Z610 76),Z4386,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1455,(R Z5501 u124 124),Z1455,Z1455⟩,⟨(R Z2505 u104 104),(R (R (R Z6508 u40 40) u94 94) u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3256 127),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4634,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5634 u42 42) u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u20 Z2667 20),(R Z6758 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3508,(R (R Z7370 u40 40) u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z7710 u94 94),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z4866 u100 100) u124 124),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2015,(R Z5778 u100 100),Z2015,Z2015⟩,⟨(R u49 Z2917 49),(R Z6984 u94 94),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3994,(R (R Z7827 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨Z1306,(R (R Z5155 u100 100) u124 124),Z1306,Z1306⟩,⟨Z2351,(R (R Z6075 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R (R (R Z7153 u40 40) u74 74) u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4466,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1501,(R Z5532 u100 100),Z1501,Z1501⟩,⟨(R u113 Z2533 113),Z6590,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4680,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),(R Z5669 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3559,(R (R (R Z7437 u40 40) u94 94) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3774,(R (R Z7734 u40 40) u104 104),(R u1 Z213 1)⟩,⟨Z1168,Z4900,Z1168,Z1168⟩,⟨(R Z2134 u106 106),(R Z5805 u124 124),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2969,(R (R Z7018 u40 40) u104 104),Z2969,Z2969⟩⟩,⟨⟨(R u65 Z446 65),Z4132,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1364,Z5419,Z1364,Z1364⟩,⟨Z2384,(R (R (R Z6143 u40 40) u74 74) u104 104),Z2384,Z2384⟩,⟨Z3200,(R Z7184 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z692,(R (R Z4526 u42 42) u106 106),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5555,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6646 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3335,Z7303,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z878 20),Z4754,(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1871,(R Z5707 u124 124),Z1871,Z1871⟩,⟨Z2781,(R Z6838 u94 94),Z2781,Z2781⟩,⟨Z3601,(R Z7587 u94 94),Z3601,Z3601⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R (R Z7612 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R u20 Z923 20),Z4760,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1894,(R Z5713 u100 100),Z1894,Z1894⟩,⟨Z2793,(R (R Z6856 u40 40) u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z232 65),Z3814,Z7747,(R u65 Z232 65)⟩,⟨(R u88 Z1218 88),Z5094,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2214,(R (R Z5820 u42 42) u106 106),Z2214,Z2214⟩,⟨(R Z2989 u42 42),Z7028,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z455 u74 74),Z4146,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1375,Z5430,Z1375,Z1375⟩,⟨(R Z2395 u106 106),(R Z6186 u82 82),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3211,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z697,Z4538,Z697,Z697⟩,⟨Z1606,(R (R Z5566 u42 42) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2572 113),Z6666,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3376,(R Z7321 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3651,(R (R Z7667 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u20 Z973 20),Z4817,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1933,(R (R Z5735 u42 42) u106 106),Z1933,Z1933⟩,⟨(R u63 Z2826 63),(R Z6893 u74 74),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3858,Z7773,(R u86 Z285 86)⟩,⟨Z1262,Z5116,Z1262,Z1262⟩,⟨Z2248,(R (R Z5849 u42 42) u106 106),Z2248,Z2248⟩,⟨(R u63 Z3036 63),(R Z7065 u74 74),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4186,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1407,(R (R Z5474 u42 42) u106 106),Z1407,Z1407⟩,⟨(R Z2476 u40 40),Z6410,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3241 63),(R Z7236 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4596 u42 42) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5606 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6744 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3704,(R Z7695 u94 94),(R u65 Z62 65)⟩,⟨(R Z1044 u22 22),(R Z4847 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1972 u104 104),(R (R Z5759 u100 100) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6922,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3882,Z7813,(R u79 Z334 79)⟩,⟨Z1294,Z5144,Z1294,Z1294⟩,⟨Z2329,(R (R Z6003 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3095,(R (R Z7127 u74 74) u94 94),Z3095,Z3095⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),Z4418,(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1470,(R Z5511 u100 100),Z1470,Z1470⟩,⟨(R u49 Z2515 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4656 u42 42) u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1770,(R Z5650 u124 124),Z1770,Z1770⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),(R Z6763 u82 82),(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3521,(R (R Z7381 u40 40) u104 104),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z139,Z3758,(R (R (R Z7715 u40 40) u94 94) u104 104),Z139⟩,⟨(R Z1150 u24 24),Z4882,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5786 u100 100) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z6994 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4012 u100 100),(R (R Z7832 u40 40) u104 104),(R u88 Z385 88)⟩,⟨Z1314,(R (R Z5173 u42 42) u106 106),Z1314,Z1314⟩,⟨Z2362,Z6094,Z2362,Z2362⟩,⟨(R u127 Z3166 127),(R Z7163 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4486 u42 42) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1510,Z5541,Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R Z7287 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4700,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1821,Z5679,Z1821,Z1821⟩,⟨(R u113 Z2745 113),Z6814,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3572,(R (R Z7470 u40 40) u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R (R Z7617 u40 40) u104 104),(R u1 Z12 1)⟩,⟨Z934,Z4765,Z934,Z934⟩,⟨Z1901,(R (R Z5718 u42 42) u106 106),Z1901,Z1901⟩,⟨(R u86 Z2798 86),(R (R Z6866 u40 40) u104 104),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R (R Z7751 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R u88 Z1228 88),(R Z5100 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2223,(R Z5835 u124 124),Z2223,Z2223⟩,⟨Z3009,(R (R Z7040 u74 74) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4158,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1389,(R Z5452 u124 124),Z1389,Z1389⟩,⟨(R Z2400 u106 106),(R (R (R Z6206 u40 40) u82 82) u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3220,(R (R Z7216 u82 82) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R Z719 u74 74),(R Z4546 u124 124),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1629,(R (R (R Z5570 u42 42) u106 106) u124 124),Z1629,Z1629⟩,⟨Z2594,Z6715,Z2594,Z2594⟩,⟨Z3393,Z7328,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,(R (R Z7671 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u20 Z980 20),Z4822,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1943,Z5746,Z1943,Z1943⟩,⟨(R u127 Z2841 127),(R Z6905 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3863,(R (R Z7779 u40 40) u104 104),(R u86 Z290 86)⟩,⟨Z1268,Z5127,Z1268,Z1268⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5866 u124 124),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3061 127),(R Z7102 u74 74),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4343 u42 42) u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u76 Z1423 76),Z5487,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2492,Z6454,Z2492,Z2492⟩,⟨(R u127 Z3249 127),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4610,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1733 u42 42),(R Z5613 u100 100),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2647,(R Z6748 u82 82),Z2647,Z2647⟩,⟨Z3460,(R Z7351 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3725,(R Z7700 u94 94),(R u1 Z92 1)⟩,⟨(R u86 Z1051 86),Z4855,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1977,(R (R (R Z5768 u42 42) u100 100) u106 106),Z1977,Z1977⟩,⟨(R u88 Z2889 88),Z6931,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R (R Z7820 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1298,(R Z5148 u100 100),Z1298,Z1298⟩,⟨Z2342,(R Z6030 u74 74),Z2342,Z2342⟩,⟨(R u63 Z3125 63),(R Z7135 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4444 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1492,Z5521,Z1492,Z1492⟩,⟨(R u113 Z2526 113),Z6554,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3267 63),(R Z7269 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4662 u42 42) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1789,(R (R Z5656 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u49 Z2701 49),(R (R Z6772 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,Z7392,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3762,(R Z7723 u94 94),(R u20 Z160 20)⟩,⟨(R u88 Z1156 88),(R (R Z4886 u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2105 u42 42),(R (R Z5796 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2952 113),Z6999,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z406,Z4030,Z7850,Z406⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5177 u42 42) u106 106),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2369 u42 42),(R Z6107 u74 74),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3187,(R Z7173 u82 82),Z3187,Z3187⟩⟩,⟨⟨Z669,Z4500,Z669,Z669⟩,⟨Z1519,(R Z5546 u100 100),Z1519,Z1519⟩,⟨(R u49 Z2543 49),(R (R Z6636 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7294,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4712,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R (R (R Z5691 u42 42) u106 106) u124 124),Z1828,Z1828⟩,⟨Z2764,(R Z6829 u94 94),Z2764,Z2764⟩,⟨Z3578,(R Z7567 u94 94),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u65 Z21 65)⟩,⟨Z961,(R Z4803 u100 100),Z961,Z961⟩,⟨Z1920,Z5724,Z1920,Z1920⟩,⟨(R u63 Z2808 63),Z6875,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z262,Z3831,Z7756,Z262⟩,⟨Z1238,Z5104,Z1238,Z1238⟩,⟨Z2235,(R (R (R Z5841 u42 42) u106 106) u124 124),Z2235,Z2235⟩,⟨(R (R Z3015 u106 106) u124 124),(R (R Z7048 u74 74) u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),Z4168,(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨Z1394,Z5460,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6243,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3228 u94 94),(R Z7224 u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R (R (R Z4562 u42 42) u100 100) u106 106),(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨(R u88 Z1650 88),Z5583,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2610 49),Z6726,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3399,(R Z7332 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,Z7685,(R u1 Z38 1)⟩,⟨(R u20 Z990 20),(R (R Z4831 u42 42) u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1957,(R Z5750 u124 124),Z1957,Z1957⟩,⟨(R u127 Z2850 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3873,Z7791,Z300⟩,⟨Z1285,Z5135,Z1285,Z1285⟩,⟨Z2295,(R Z5872 u124 124),Z2295,Z2295⟩,⟨Z3083,(R Z7115 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u76 Z601 76),Z4370,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1447,(R (R (R Z5492 u42 42) u106 106) u124 124),Z1447,Z1447⟩,⟨(R Z2502 u104 104),(R Z6494 u94 94),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3253 127),(R (R Z7246 u82 82) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4624 u42 42) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1737 u42 42),(R Z5623 u124 124),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2664,(R Z6754 u82 82),Z2664,Z2664⟩,⟨Z3493,Z7360,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R Z7706 u94 94),(R u65 Z116 65)⟩,⟨Z1075,(R (R (R Z4861 u42 42) u100 100) u106 106),Z1075,Z1075⟩,⟨(R Z2001 u40 40),(R (R (R (R Z5772 u42 42) u100 100) u106 106) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u88 Z2903 88),(R (R Z6975 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z353,(R (R Z3946 u42 42) u106 106),(R (R Z7824 u40 40) u104 104),Z353⟩,⟨Z1303,(R Z5152 u100 100),Z1303,Z1303⟩,⟨Z2347,Z6062,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R (R (R Z7145 u40 40) u74 74) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4456,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1496 u94 94),Z5528,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2530 113),Z6566,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4670 u42 42) u106 106),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1810,(R Z5663 u100 100),Z1810,Z1810⟩,⟨(R u113 Z2727 113),Z6777,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3543,Z7396,Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z194,Z3769,(R Z7729 u94 94),Z194⟩,⟨(R u88 Z1162 88),(R Z4896 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2130 u106 106),(R (R (R Z5800 u42 42) u106 106) u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z7014,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4042 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1341,(R Z5190 u124 124),Z1341,Z1341⟩,⟨Z2378,(R Z6130 u74 74),Z2378,Z2378⟩,⟨Z3197,(R Z7180 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z689,(R Z4514 u100 100),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5551,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2547 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3325,Z7299,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4726,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1838,Z5704,Z1838,Z1838⟩,⟨(R Z2777 u22 22),(R Z6834 u94 94),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3593,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3642,(R (R Z7645 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R Z966 u84 84),Z4812,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,Z5731,Z1929,Z1929⟩,⟨(R u63 Z2820 63),Z6882,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3847,Z7766,(R Z273 u22 22)⟩,⟨Z1248,(R (R Z5108 u42 42) u106 106),Z1248,Z1248⟩,⟨Z2240,(R (R (R Z5845 u42 42) u106 106) u124 124),Z2240,Z2240⟩,⟨(R u63 Z3019 63),(R (R Z7057 u74 74) u94 94),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z531 15),Z4176,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u20 Z1399 20),(R (R (R Z5466 u42 42) u100 100) u106 106),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6310,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3234 63),(R Z7228 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4580 u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5599,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2623 113),(R Z6735 u74 74),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3417,Z7341,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u1 Z42 1)⟩,⟨(R (R u20 Z996 20) u24 24),Z4838,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1967,(R (R (R Z5754 u42 42) u100 100) u106 106),Z1967,Z1967⟩,⟨Z2860,Z6917,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z317 15),Z3878,(R (R Z7799 u40 40) u104 104),(R u15 Z317 15)⟩,⟨Z1289,Z5140,Z1289,Z1289⟩,⟨Z2319,(R Z5986 u94 94),Z2319,Z2319⟩,⟨Z3091,(R (R Z7122 u74 74) u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u76 Z611 76),(R (R Z4396 u42 42) u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1456,(R Z5504 u124 124),Z1456,Z1456⟩,⟨(R u49 Z2509 49),(R Z6510 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),(R Z7252 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4636,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1761 u100 100),(R (R Z5635 u42 42) u106 106),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2668,(R Z6759 u82 82),Z2668,Z2668⟩,⟨Z3510,Z7375,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,(R Z7711 u94 94),(R u65 Z127 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4867 u100 100),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2016,(R Z5779 u100 100),Z2016,Z2016⟩,⟨(R u49 Z2920 49),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3998,(R (R Z7828 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1307,(R Z5156 u100 100),Z1307,Z1307⟩,⟨Z2352,(R (R Z6076 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R (R (R Z7154 u40 40) u74 74) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4470,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z5533,Z1503,Z1503⟩,⟨(R u113 Z2534 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7278 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4682,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R (R Z5670 u100 100) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2738 113),Z6790,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R Z7441 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3792,(R (R Z7741 u40 40) u104 104),(R u65 Z221 65)⟩,⟨Z1181,(R Z4901 u124 124),Z1181,Z1181⟩,⟨Z2135,(R Z5812 u124 124),Z2135,Z2135⟩,⟨Z2976,(R (R Z7019 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),Z4134,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1366,Z5420,Z1366,Z1366⟩,⟨Z2388,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2388,Z2388⟩,⟨Z3201,(R Z7186 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z693,(R (R Z4528 u42 42) u106 106),Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5556,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6647 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3341,Z7304,Z3341,Z3341⟩⟩,⟨⟨(R u20 Z879 20),Z4755,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1873,(R Z5708 u100 100),Z1873,Z1873⟩,⟨(R u86 Z2783 86),Z6839,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3602,(R (R Z7590 u40 40) u104 104),Z3602,Z3602⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,(R (R Z7614 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u20 Z924 20),(R (R Z4761 u42 42) u106 106),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1896,(R Z5714 u100 100),Z1896,Z1896⟩,⟨(R u86 Z2794 86),(R (R Z6863 u40 40) u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R (R Z7748 u40 40) u104 104),(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5095 u42 42) u106 106),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2217,(R (R (R Z5821 u42 42) u106 106) u124 124),Z2217,Z2217⟩,⟨(R Z2990 u42 42),Z7032,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z465,Z4147,Z465,Z465⟩,⟨Z1376,(R (R Z5436 u42 42) u106 106),Z1376,Z1376⟩,⟨(R Z2396 u106 106),(R (R Z6190 u82 82) u94 94),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3214,(R Z7197 u82 82),Z3214,Z3214⟩⟩,⟨⟨Z706,Z4539,Z706,Z706⟩,⟨Z1622,(R (R Z5567 u42 42) u106 106),Z1622,Z1622⟩,⟨(R u113 Z2573 113),Z6670,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,Z7322,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3654,(R (R Z7668 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u20 Z974 20),Z4818,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1934,(R (R (R Z5736 u42 42) u106 106) u124 124),Z1934,Z1934⟩,⟨(R u127 Z2834 127),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u86 Z287 86),Z3860,(R (R Z7776 u40 40) u104 104),(R u86 Z287 86)⟩,⟨Z1264,(R (R Z5120 u42 42) u106 106),Z1264,Z1264⟩,⟨Z2250,(R (R (R Z5850 u42 42) u106 106) u124 124),Z2250,Z2250⟩,⟨(R u63 Z3037 63),(R Z7066 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4320,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u20 Z1409 20),(R Z5479 u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2477,(R (R Z6422 u40 40) u104 104),Z2477,Z2477⟩,⟨(R u63 Z3244 63),(R Z7237 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4598,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6745 u74 74),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,(R Z7348 u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R Z7696 u94 94),(R u65 Z65 65)⟩,⟨(R Z1045 u22 22),Z4848,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z1973 u104 104),(R Z5760 u100 100),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6925 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3883,Z7817,(R u79 Z335 79)⟩,⟨Z1295,Z5145,Z1295,Z1295⟩,⟨Z2330,Z6006,Z2330,Z2330⟩,⟨Z3096,(R Z7129 u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u76 Z616 76),Z4422,(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1471,Z5512,Z1471,Z1471⟩,⟨(R u49 Z2518 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,(R Z7262 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4658 u42 42) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1786,(R Z5653 u100 100),Z1786,Z1786⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6764,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3522,(R (R Z7382 u40 40) u104 104),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3759,(R (R (R Z7716 u40 40) u94 94) u104 104),Z141⟩,⟨(R Z1151 u24 24),(R (R Z4883 u42 42) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2029,(R Z5787 u100 100),Z2029,Z2029⟩,⟨(R u113 Z2943 113),Z6996,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4014,Z7842,(R u88 Z391 88)⟩,⟨Z1318,(R (R Z5174 u42 42) u106 106),Z1318,Z1318⟩,⟨Z2363,Z6096,Z2363,Z2363⟩,⟨Z3175,(R Z7164 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4488 u42 42) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1512,(R Z5542 u100 100),Z1512,Z1512⟩,⟨(R u113 Z2540 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3300 127),(R Z7289 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4703 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1822,(R (R Z5687 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2750,(R (R Z6822 u40 40) u104 104),Z2750,Z2750⟩,⟨Z3574,(R (R Z7471 u40 40) u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7626,(R u1 Z18 1)⟩,⟨Z935,(R Z4766 u124 124),Z935,Z935⟩,⟨Z1912,Z5720,Z1912,Z1912⟩,⟨(R u86 Z2799 86),(R (R Z6867 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨Z244,Z3828,(R (R Z7752 u40 40) u104 104),Z244⟩,⟨(R u88 (R Z1233 u84 84) 88),Z5101,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2224,(R (R Z5838 u42 42) u106 106),Z2224,Z2224⟩,⟨(R (R Z3012 u106 106) u124 124),(R (R (R Z7042 u74 74) u82 82) u94 94),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R Z4162 u42 42) u106 106),(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1390,(R Z5454 u100 100),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3225 u94 94),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4550,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1630 u24 24),(R (R Z5571 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6720 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3394,Z7329,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z35,Z3666,(R (R Z7672 u40 40) u104 104),Z35⟩,⟨(R u20 Z984 20),Z4825,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1944,Z5747,Z1944,Z1944⟩,⟨(R u127 Z2846 127),(R (R Z6906 u82 82) u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z292 86),Z3864,(R (R Z7780 u40 40) u104 104),(R u86 Z292 86)⟩,⟨Z1274,(R Z5128 u100 100),Z1274,Z1274⟩,⟨(R (R Z2268 u12 12) u42 42),(R Z5869 u124 124),(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u127 Z3062 127),(R Z7104 u74 74),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4344 u42 42) u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u76 Z1426 76),(R (R Z5488 u42 42) u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2493,(R (R Z6466 u40 40) u104 104),Z2493,Z2493⟩,⟨(R u127 Z3250 127),(R (R Z7243 u82 82) u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4614 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1734 u42 42),(R Z5614 u100 100),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u20 Z2654 20),(R Z6749 u82 82),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3465,(R Z7352 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3726,(R Z7702 u94 94),(R u1 Z104 1)⟩,⟨(R u86 Z1053 86),(R Z4857 u124 124),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1989,(R (R (R Z5769 u42 42) u100 100) u106 106),Z1989,Z1989⟩,⟨(R u88 Z2892 88),(R Z6935 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z344 79),Z3927,(R (R Z7821 u40 40) u104 104),(R u79 Z344 79)⟩,⟨Z1299,(R Z5149 u100 100),Z1299,Z1299⟩,⟨Z2343,Z6042,Z2343,Z2343⟩,⟨(R u63 Z3126 63),(R Z7136 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4446,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1493,(R Z5522 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2527 113),Z6558,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R Z7270 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R Z4663 u42 42) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1791,Z5659,Z1791,Z1791⟩,⟨(R u49 Z2706 49),Z6774,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3539,Z7393,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3763,(R Z7724 u94 94),(R u76 Z172 76)⟩,⟨(R u88 Z1158 88),(R (R (R Z4887 u42 42) u106 106) u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R (R Z5797 u42 42) u106 106),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2953 113),(R (R Z7002 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4032,Z7852,(R u1 Z408 1)⟩,⟨(R (R Z1338 u74 74) u82 82),Z5182,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨(R Z2370 u42 42),(R Z6110 u74 74),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3194,(R Z7175 u82 82),Z3194,Z3194⟩⟩,⟨⟨Z671,Z4502,Z671,Z671⟩,⟨(R Z1522 u22 22),(R Z5547 u100 100),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2544 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,Z7295,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4716 u124 124),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1832,(R (R Z5692 u42 42) u106 106),Z1832,Z1832⟩,⟨Z2767,(R Z6830 u94 94),Z2767,Z2767⟩,⟨Z3579,(R (R Z7571 u40 40) u104 104),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3637,(R Z7638 u94 94),(R u65 Z22 65)⟩,⟨Z962,(R (R Z4806 u42 42) u106 106),Z962,Z962⟩,⟨Z1922,(R (R Z5725 u42 42) u106 106),Z1922,Z1922⟩,⟨(R u63 Z2811 63),Z6878,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3832,Z7760,(R Z268 u22 22)⟩,⟨Z1239,(R Z5105 u100 100),Z1239,Z1239⟩,⟨Z2236,(R (R Z5842 u42 42) u106 106),Z2236,Z2236⟩,⟨(R Z3016 u106 106),(R (R Z7050 u74 74) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z512,Z4170,Z512,Z512⟩,⟨Z1395,(R Z5462 u124 124),Z1395,Z1395⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6266 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3229 u94 94),(R Z7225 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4564 u42 42) u100 100) u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1655 u94 94),Z5585,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2619,Z6727,Z2619,Z2619⟩,⟨Z3412,Z7333,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,Z7686,(R u1 Z39 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z4834,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1958,Z5751,Z1958,Z1958⟩,⟨(R u127 Z2852 127),(R Z6914 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3874,Z7795,(R u15 Z302 15)⟩,⟨Z1286,(R Z5136 u124 124),Z1286,Z1286⟩,⟨Z2300,(R Z5958 u74 74),Z2300,Z2300⟩,⟨Z3085,(R (R Z7118 u74 74) u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z608 76),Z4374,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1452,(R (R Z5493 u42 42) u106 106),Z1452,Z1452⟩,⟨Z2503,(R (R (R Z6506 u40 40) u94 94) u104 104),Z2503,Z2503⟩,⟨(R u127 Z3254 127),(R (R Z7247 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4628,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1757,(R Z5630 u124 124),Z1757,Z1757⟩,⟨(R u20 Z2665 20),(R Z6756 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3495,Z7361,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3738,(R Z7708 u94 94),(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4862 u100 100),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2002 u40 40),(R (R (R Z5773 u42 42) u100 100) u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2906 u104 104),Z6979,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3959,(R (R Z7825 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1304,(R Z5153 u100 100),Z1304,Z1304⟩,⟨Z2348,Z6064,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z7150 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4458,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1497 u94 94),Z5529,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2531 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4672 u42 42) u106 106),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1811,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1811,Z1811⟩,⟨(R u113 Z2731 113),Z6778,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R (R Z7427 u40 40) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3771,(R Z7730 u94 94),(R u1 Z200 1)⟩,⟨(R u88 Z1165 88),Z4898,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2131 u106 106),(R (R Z5801 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,(R (R Z7016 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z424 1),Z4046,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1362,Z5191,Z1362,Z1362⟩,⟨Z2382,(R Z6138 u74 74),Z2382,Z2382⟩,⟨Z3198,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z690,Z4518,Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5552 u42 42) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z6643 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3326,(R (R Z7300 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4730 u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1843 u40 40),(R Z5705 u124 124),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2778 u22 22),(R Z6835 u94 94),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3596,(R Z7584 u94 94),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3644,Z7649,(R u65 Z26 65)⟩,⟨(R Z967 u84 84),Z4814,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1930,(R (R Z5732 u42 42) u106 106),Z1930,Z1930⟩,⟨(R u63 Z2821 63),(R (R Z6884 u74 74) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u86 Z276 86),Z3848,Z7767,(R u86 Z276 86)⟩,⟨Z1256,Z5111,Z1256,Z1256⟩,⟨Z2241,(R (R Z5846 u42 42) u106 106),Z2241,Z2241⟩,⟨(R u63 Z3024 63),(R Z7058 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4178,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1401,(R Z5469 u100 100),Z1401,Z1401⟩,⟨Z2454,(R (R Z6322 u40 40) u104 104),Z2454,Z2454⟩,⟨(R u63 Z3235 63),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4586 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5600,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2624 113),(R (R Z6737 u74 74) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3418,Z7342,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,(R Z7692 u94 94),(R u1 Z43 1)⟩,⟨Z1023,(R Z4839 u100 100),Z1023,Z1023⟩,⟨Z1968,(R Z5755 u100 100),Z1968,Z1968⟩,⟨(R Z2880 u40 40),Z6919,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R (R Z7800 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1290,(R (R Z5141 u42 42) u106 106),Z1290,Z1290⟩,⟨Z2326,Z5990,Z2326,Z2326⟩,⟨Z3092,(R (R Z7123 u74 74) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4398,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1464,(R Z5506 u124 124),Z1464,Z1464⟩,⟨(R u49 Z2510 49),(R Z6522 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),(R Z7254 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4638,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5636 u42 42) u106 106) u124 124),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2694 u100 100) u124 124),(R Z6760 u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3512,(R (R Z7378 u40 40) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z4869 u42 42) u106 106),Z1129,Z1129⟩,⟨(R Z2024 u104 104),(R Z5783 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2921 49),(R Z6989 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,(R (R Z7829 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1308,(R (R Z5158 u42 42) u106 106),Z1308,Z1308⟩,⟨Z2356,Z6078,Z2356,Z2356⟩,⟨(R u127 Z3162 127),(R (R (R Z7155 u40 40) u74 74) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4474 u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,(R (R Z5535 u42 42) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2535 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z7283 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4694,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1815 u100 100),(R Z5671 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2739 113),Z6810,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R (R Z7446 u40 40) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3794,Z7743,(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4903 u124 124),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2189,Z5813,Z2189,Z2189⟩,⟨Z2978,(R (R Z7020 u40 40) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z449 65),Z4138,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1369,(R Z5421 u100 100),Z1369,Z1369⟩,⟨Z2389,(R Z6162 u74 74),Z2389,Z2389⟩,⟨Z3203,(R Z7187 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z694,Z4530,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5558,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z6648 u40 40) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3345,Z7305,Z3345,Z3345⟩⟩,⟨⟨(R Z889 u22 22),Z4756,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1885,(R Z5709 u100 100),Z1885,Z1885⟩,⟨(R u86 Z2788 86),(R (R Z6841 u40 40) u104 104),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3604,Z7592,Z3604,Z3604⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33626 ok33626)
