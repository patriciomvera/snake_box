import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s20963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116988376039227438) (lf 57349) (lf 57349)) (node (lf 11142328850567594819598) (lf 1008906378532257846) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 103366625961301253300994070) (lf 9002758780282980319240) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 136905775456473)) (node (node (lf 5033271307) (lf 1008916280780783688) (lf 5033271307) (lf 5033271307)) (node (lf 1107989974220161190) (lf 9150593984532266614870) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305037) (lf 97866467393556) (lf 15101305037) (lf 15101305037)) (lf 2105537)) (node (node (lf 83418980840614172431630340) (lf 963869282075574296) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1630279) (lf 122606686879780) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 11408998442) (lf 16040911015) (lf 16040911015)) (lf 3293509)) (node (node (lf 1564823) (lf 8043708253324154880046) (lf 1564823) (lf 1564823)) (node (lf 59929625468997) (lf 134155384815676) (lf 59929625468997) (lf 59929625468997)) (node (lf 1974385) (lf 9002956971651933814852) (lf 1974385) (lf 1974385)) (lf 3506559))) (node (node (node (lf 1597587) (lf 864791194952532022) (lf 1597587) (lf 1597587)) (node (lf 16174817425) (lf 8855337980866691924032) (lf 16174817425) (lf 16174817425)) (node (lf 48934106603545) (lf 8560262102494514708488) (lf 48934106603545) (lf 48934106603545)) (lf 2056411)) (node (node (lf 9731940491) (lf 981897981551394894) (lf 9731940491) (lf 9731940491)) (node (lf 33539064487979) (lf 945860934235734024) (lf 33539064487979) (lf 33539064487979)) (node (lf 12987084341976450662432) (lf 972868784883023908) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3178761)) (node (node (lf 1677910025) (lf 1008908577555300376) (lf 1677910025) (lf 1677910025)) (node (lf 48933166964805) (lf 122609640030244) (lf 48933166964805) (lf 48933166964805)) (node (lf 136905372803301) (lf 8707854088174666743850) (lf 136905372803301) (lf 136905372803301)) (lf 3359063)) (node (node (lf 303139) (lf 8264979113515059462196) (lf 303139) (lf 303139)) (node (lf 990904631520952460) (lf 945864786217418822) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679219) (lf 120960372670546) (lf 7852679219) (lf 7852679219)) (lf 918841536031588368))) (node (node (node (lf 10000375941) (lf 927843788759089210) (lf 10000375941) (lf 10000375941)) (node (lf 8929061901273685835922) (lf 8855419045659984740416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426767385) (lf 7969759128750899150860) (lf 66526426767385) (lf 66526426767385)) (lf 137455329968348)) (node (node (lf 13892706439) (lf 1117010368419266646) (lf 13892706439) (lf 13892706439)) (node (lf 516151) (lf 1004410478438940684) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 891820483057057828) (lf 1892547) (lf 1892547)) (lf 3490079)) (node (node (lf 14698111123) (lf 1117002666804314136) (lf 14698111123) (lf 14698111123)) (node (lf 128106595147913) (lf 1004423674323501094) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 1044942872669356092) (lf 16040943819) (lf 16040943819)) (lf 3514795)) (node (node (lf 15503515783) (lf 9150512901047276126260) (lf 15503515783) (lf 15503515783)) (node (lf 63227757764691) (lf 14094426194) (lf 63227757764691) (lf 63227757764691)) (lf 16712114419) (lf 102265520603160))) (node (node (node (lf 7305658333200028598407) (lf 963875884313002048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299813) (lf 1117004865827668044) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 8707773006888699510796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056383)) (node (node (lf 5570453523) (lf 7084369458605781860368) (lf 5570453523) (lf 5570453523)) (node (lf 1663171) (lf 1099000914021089292) (lf 1663171) (lf 1663171)) (node (lf 6778560549) (lf 990910671452045348) (lf 6778560549) (lf 6778560549)) (lf 3506479)) (node (node (lf 120957017686156) (lf 1117012562409111576) (lf 120957017686156) (lf 120957017686156)) (node (lf 58829174300683) (lf 891817741525762098) (lf 58829174300683) (lf 58829174300683)) (node (lf 1080994218402152652) (lf 1098997064119550012) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3506545)) (node (node (lf 1053944578863022218) (lf 7600923349557583544374) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327672045651) (lf 1099000918718709842) (lf 64327672045651) (lf 64327672045651)) (lf 16577880279) (lf 878300895061114926)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900827139937992756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419407) (lf 8855446061760190873654) (lf 11745419407) (lf 11745419407)) (node (lf 135804250415255) (lf 107761266884616) (lf 135804250415255) (lf 135804250415255)) (lf 9445854497302812360920)) (node (node (lf 10403029131) (lf 927853686511222860) (lf 10403029131) (lf 10403029131)) (node (lf 4362526773) (lf 860268901815189512) (lf 4362526773) (lf 4362526773)) (node (lf 778331) (lf 7969876226739257507860) (lf 778331) (lf 778331)) (lf 17248952545)) (node (node (lf 12147925125) (lf 1116991671687872536) (lf 12147925125) (lf 12147925125)) (node (lf 98531217785703672605851654) (lf 122607492284452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266164902) (lf 107763548586026) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342663)) (node (node (lf 2214797329) (lf 7379517383576880857140) (lf 2214797329) (lf 2214797329)) (node (lf 12249124504285601153036) (lf 14966882372) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200723052) (lf 8707854102468317904964) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 89619861536784))) (node (node (node (lf 1409359877) (lf 927848737836482614) (lf 1409359877) (lf 1409359877)) (node (lf 92487031301390908245950482) (lf 8043699256020504772672) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 66526426882121) (lf 909804095509135372) (lf 66526426882121) (lf 66526426882121)) (lf 16846119099)) (node (node (lf 13758472325) (lf 1080977173353726030) (lf 13758472325) (lf 13758472325)) (node (lf 94905178124558541550665754) (lf 1098983321566609416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1153045214564941984) (lf 945849385739436068) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3522827)) (node (node (lf 2214797321) (lf 918839882200645656) (lf 2214797321) (lf 2214797321)) (node (lf 48933166964745) (lf 127556167467044) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175145161) (lf 7969876243231931924530) (lf 16175145161) (lf 16175145161)) (lf 3359067)) (node (node (lf 1368227) (lf 7600923348458071916596) (lf 1368227) (lf 1368227)) (node (lf 1062970472097415308) (lf 990900782491205702) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443662547) (lf 134154915053656) (lf 16443662547) (lf 16443662547)) (lf 107212048072720))) (node (node (node (lf 2617319431) (lf 1008908582051905594) (lf 2617319431) (lf 2617319431)) (node (lf 3557187605) (lf 9150666030031676768320) (lf 3557187605) (lf 3557187605)) (node (lf 136904298930377) (lf 909804095509331980) (lf 136904298930377) (lf 136904298930377)) (lf 1007735)) (node (node (lf 1224996691971784716) (lf 1080987066810892384) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1564855) (lf 1004413776973873164) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 972885277557686308) (lf 1925283) (lf 1925283)) (lf 3260709)) (node (node (lf 10403094669) (lf 1008918473160097816) (lf 10403094669) (lf 10403094669)) (node (lf 128107668906121) (lf 105014769451050) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 13556596796) (lf 15772246187) (lf 15772246187)) (lf 3309923)) (node (node (lf 15637733513) (lf 1116991671688134708) (lf 15637733513) (lf 15637733513)) (node (lf 102158438020455122562727954) (lf 14967079004) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16712114357) (lf 109964249595928))) (node (node (node (lf 40133852209157) (lf 1008911880586788928) (lf 40133852209157) (lf 40133852209157)) (node (lf 16376045746) (lf 9150593979034708475980) (lf 16376045746) (lf 16376045746)) (node (lf 1810525) (lf 7969939272735994298380) (lf 1810525) (lf 1810525)) (lf 1958111)) (node (node (lf 14161191059) (lf 981863889644453904) (lf 14161191059) (lf 14161191059)) (node (lf 55531042054213) (lf 105013293056020) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443613413) (lf 1062970465587003428) (lf 16443613413) (lf 16443613413)) (lf 3277113)) (node (node (lf 221199) (lf 7084360467899201519662) (lf 221199) (lf 221199)) (node (lf 8634058124478226456770) (lf 1062954527366152242) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584210991) (lf 7969885260326791331908) (lf 7584210991) (lf 7584210991)) (lf 3309941)) (node (node (lf 7315218469) (lf 8855301946572114755638) (lf 7315218469) (lf 7315218469)) (node (lf 64327135158293) (lf 1062977068226936936) (lf 64327135158293) (lf 64327135158293)) (lf 16577650871) (lf 878304193596047406)))) (node (node (node (node (lf 1335429) (lf 963877534721294388) (lf 1335429) (lf 1335429)) (node (lf 1581231) (lf 8043645209526441345082) (lf 1581231) (lf 1581231)) (node (lf 8191327264458147414166) (lf 108860778528776) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153058410315186392)) (node (node (lf 13624270987) (lf 1008918479804039244) (lf 13624270987) (lf 13624270987)) (node (lf 8120705079) (lf 860285394489851912) (lf 8120705079) (lf 8120705079)) (node (lf 1827035) (lf 129752305074196) (lf 1827035) (lf 1827035)) (lf 3195139)) (node (node (lf 5838675991) (lf 100061195714584) (lf 5838675991) (lf 5838675991)) (node (lf 127008023060679) (lf 122608700391460) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044900) (lf 7748524317148222898218) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3408207)) (node (node (lf 6509830161) (lf 8264961099116549947444) (lf 6509830161) (lf 6509830161)) (node (lf 112713566560397) (lf 1062957277017636932) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 7969939304621831503942) (lf 16175194349) (lf 16175194349)) (lf 878300893047848976))) (node (node (node (lf 2483134469) (lf 1008913531129298998) (lf 2483134469) (lf 2483134469)) (node (lf 133602945179827) (lf 963875879145603136) (lf 133602945179827) (lf 133602945179827)) (node (lf 66526963769429) (lf 990868890009763852) (lf 66526963769429) (lf 66526963769429)) (lf 17248985325)) (node (node (lf 5301739535) (lf 123158389325908) (lf 5301739535) (lf 5301739535)) (node (lf 1126004372998078618) (lf 122604942032908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106994141370981130044981282) (lf 97860561813540) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3522833)) (node (node (lf 3959644179) (lf 981890277923356696) (lf 3959644179) (lf 3959644179)) (node (lf 57729259970569) (lf 134155384815652) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742795) (lf 8560262125584258891826) (lf 7315742795) (lf 7315742795)) (lf 3244381)) (node (node (lf 1368103) (lf 8265006135112823734324) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 1098987173548294214) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 8707836095766389784658) (lf 16846315731) (lf 16846315731)) (lf 1008895936393117712))) (node (node (node (lf 10134560903) (lf 1116999922454822970) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 1008916274136907848) (lf 64324987412517) (lf 64324987412517)) (node (lf 136354476007624) (lf 1098955282677465100) (lf 136354476007624) (lf 136354476007624)) (lf 2105595)) (node (node (lf 9731956873) (lf 1117024662070427760) (lf 9731956873) (lf 9731956873)) (node (lf 140750441922720) (lf 1004418175020449804) (lf 140750441922720) (lf 140750441922720)) (node (lf 1876069) (lf 1044943972181000228) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 14832378005) (lf 117653516222488) (lf 14832378005) (lf 14832378005)) (node (lf 8560262138234951729288) (lf 12819185706) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584194637) (lf 14093533244) (lf 7584194637) (lf 7584194637)) (lf 3309929)) (node (node (lf 3959808043) (lf 8265123228703135580212) (lf 3959808043) (lf 3959808043)) (node (lf 1089988771729391762) (lf 15839518828) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 2023543) (lf 117658683621400))) (node (node (node (lf 9740205143286557491204) (lf 1116998271643877440) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3691405351) (lf 981902372551442516) (lf 3691405351) (lf 3691405351)) (node (lf 53332555767885) (lf 8707854071681992327180) (lf 53332555767885) (lf 53332555767885)) (lf 8658034785)) (node (node (lf 14161240211) (lf 95663149137944) (lf 14161240211) (lf 14161240211)) (node (lf 97926681115941660810297348) (lf 1004411578487455764) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047274567) (lf 107763280150566) (lf 7047274567) (lf 7047274567)) (lf 3408193)) (node (node (lf 1319055) (lf 7600878309163263246382) (lf 1319055) (lf 1319055)) (node (lf 8634058124478159274122) (lf 122609103093820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194343) (lf 8117477227315245695044) (lf 16175194343) (lf 16175194343)) (lf 3449251)) (node (node (lf 4093943821) (lf 918834385179476022) (lf 4093943821) (lf 4093943821)) (node (lf 64327403610133) (lf 666607514057605128) (lf 64327403610133) (lf 64327403610133)) (lf 66528306077785) (lf 918829992434565166)))) (node (node (node (node (lf 1597575) (lf 1080971125033140276) (lf 1597575) (lf 1597575)) (node (lf 16174669969) (lf 9150566947541339553850) (lf 16174669969) (lf 16174669969)) (node (lf 1777753) (lf 115457848393736) (lf 1777753) (lf 1777753)) (lf 8255266875)) (node (node (lf 7453250302387237781643) (lf 113260637093966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120606745) (lf 1004411577682149384) (lf 8120606745) (lf 8120606745)) (node (lf 12987084341976450695256) (lf 9002956945263654748180) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3326211)) (node (node (lf 12282159239) (lf 1080963973643681816) (lf 12282159239) (lf 12282159239)) (node (lf 8486430125394151096454) (lf 122609103093796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175145191) (lf 129753781469226) (lf 16175145191) (lf 16175145191)) (lf 3539279)) (node (node (lf 1843361) (lf 7527109350565335220276) (lf 1843361) (lf 1843361)) (node (lf 130306960629957) (lf 909835989198389318) (lf 130306960629957) (lf 130306960629957)) (node (lf 17248952553) (lf 129755928952906) (lf 17248952553) (lf 17248952553)) (lf 878304191582781456))) (node (node (node (lf 4630814725) (lf 864793393975787578) (lf 4630814725) (lf 4630814725)) (node (lf 6863008549520194945170) (lf 1116998268757901376) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 66526426865689) (lf 7231889365801174908940) (lf 66526426865689) (lf 66526426865689)) (lf 1153058959936815324)) (node (node (lf 13892722831) (lf 1008923975214694486) (lf 13892722831) (lf 13892722831)) (node (lf 4094124085) (lf 860285394758287372) (lf 4094124085) (lf 4094124085)) (node (lf 1876163) (lf 491556) (lf 1876163) (lf 1876163)) (lf 3375385)) (node (node (lf 1269899) (lf 918844280247222296) (lf 1269899) (lf 1269899)) (node (lf 128106595147973) (lf 12819152934) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040960235) (lf 13153894460) (lf 16040960235) (lf 16040960235)) (lf 3408225)) (node (node (lf 11745419399) (lf 918833285667848244) (lf 11745419399) (lf 11745419399)) (node (lf 1071978770998018190) (lf 1004421477716131914) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 66528306159701) (lf 1116999919636250640))) (node (node (node (lf 13355835527) (lf 927847087293972544) (lf 13355835527) (lf 13355835527)) (node (lf 7852236853) (lf 9150593976835685220424) (lf 7852236853) (lf 7852236853)) (node (lf 104576584825608357357895706) (lf 8117450174931155845132) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2105535)) (node (node (lf 720655664502898824) (lf 1008885487810838544) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 614467) (lf 1044957718492545036) (lf 614467) (lf 614467)) (node (lf 7315693637) (lf 15838576676) (lf 7315693637) (lf 7315693637)) (lf 3391789)) (node (node (lf 990879889287708812) (lf 981902372551442456) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 50033081294923) (lf 1098983323848310826) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177957) (lf 972892974139195452) (lf 16175177957) (lf 16175177957)) (lf 3375473)) (node (node (lf 129204361715851) (lf 8264979114614571089974) (lf 129204361715851) (lf 129204361715851)) (node (lf 48933972369477) (lf 1004423677276291154) (lf 48933972369477) (lf 48933972369477)) (lf 16712130803) (lf 123158389325848))) (node (node (node (lf 13490004101) (lf 927851487487967304) (lf 13490004101) (lf 13490004101)) (node (lf 135801968418983) (lf 1080983764853276756) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853197) (lf 972858889278357524) (lf 14832853197) (lf 14832853197)) (lf 8657838145)) (node (node (lf 46730922074131) (lf 864790088797028376) (lf 46730922074131) (lf 46730922074131)) (node (lf 918844288368394372) (lf 972882532805312532) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16577798375) (lf 7969939287029645459494) (lf 16577798375) (lf 16577798375)) (lf 3547567)) (node (node (lf 1269903) (lf 7600896323561772761134) (lf 1269903) (lf 1269903)) (node (lf 42336231399437) (lf 122610311200828) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911055) (lf 127556503011396) (lf 16040911055) (lf 16040911055)) (lf 3359103)) (node (node (lf 1351139264657915916) (lf 8265069186607118663734) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 64327135043605) (lf 945830694041714696) (lf 64327135043605) (lf 64327135043605)) (lf 8121032793) (lf 963877534318641198))))) (node (node (node (node (node (lf 548869) (lf 1116999921649516590) (lf 548869) (lf 548869)) (node (lf 11745452199) (lf 1080963973643927606) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151126) (lf 7231889363602151653384) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956283625)) (node (node (lf 5033517067) (lf 1080973874818842696) (lf 5033517067) (lf 5033517067)) (node (lf 1107989974220161174) (lf 9150666047623862812768) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843421) (lf 7748434233061047418900) (lf 1843421) (lf 1843421)) (lf 17249018097)) (node (node (lf 10182981059645083369476) (lf 981883680853491736) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 47834058006599) (lf 105014769303588) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 972870983906459690) (lf 16577781959) (lf 16577781959)) (lf 3342661)) (node (node (lf 1826967) (lf 1116988373153251374) (lf 1826967) (lf 1826967)) (node (lf 51132458639373) (lf 891820491177246788) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129856946281) (lf 8560262135479863541828) (lf 62129856946281) (lf 62129856946281)) (lf 107214597963811))) (node (node (node (lf 7158066364012550996100) (lf 878307492667850806) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131954281660560) (lf 9150485886046581620800) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332287348809) (lf 666609713080860684) (lf 53332287348809) (lf 53332287348809)) (lf 2056379)) (node (node (lf 13758472331) (lf 1008919577168183374) (lf 13758472331) (lf 13758472331)) (node (lf 33539064487963) (lf 972882532000006152) (lf 33539064487963) (lf 33539064487963)) (node (lf 1153045214564942040) (lf 882798990016725028) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211529)) (node (node (lf 1677893641) (lf 1080966172666970136) (lf 1677893641) (lf 1677893641)) (node (lf 57729259987013) (lf 118760074313764) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175145189) (lf 11945869362) (lf 16175145189) (lf 16175145189)) (lf 3408215)) (node (node (lf 319523) (lf 9150422829054728552500) (lf 319523) (lf 319523)) (node (lf 1062962225558880396) (lf 1004418178912763974) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7718199347) (lf 120960775323736) (lf 7718199347) (lf 7718199347)) (lf 927831143100301328))) (node (node (node (lf 13221601413) (lf 927848738104918074) (lf 13221601413) (lf 13221601413)) (node (lf 1482805) (lf 9150566950839874437184) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 8117333081340843999244) (lf 123709622509769) (lf 123709622509769)) (lf 140753864851676)) (node (node (lf 13892968591) (lf 1008926176385433690) (lf 13892968591) (lf 13892968591)) (node (lf 516143) (lf 891817738975625228) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 909834881834975268) (lf 1892515) (lf 1892515)) (lf 3522847)) (node (node (lf 12550627467) (lf 112155823800344) (lf 12550627467) (lf 12550627467)) (node (lf 128107668906181) (lf 1062972118746890278) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943787) (lf 1098986069003108412) (lf 16040943787) (lf 16040943787)) (lf 3539297)) (node (node (lf 8486322024707295297670) (lf 963869282075836468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834460741651) (lf 14966997074) (lf 47834460741651) (lf 47834460741651)) (lf 136905641320629) (lf 107214866432024))) (node (node (node (lf 1122313) (lf 963877535526600768) (lf 1122313) (lf 1122313)) (node (lf 64324987297813) (lf 8265105227498765598796) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675162) (lf 118756651761676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023663)) (node (node (lf 10134659219) (lf 9150404794865009737744) (lf 10134659219) (lf 10134659219)) (node (lf 1728707) (lf 105013292859412) (lf 1728707) (lf 1728707)) (node (lf 15906709733) (lf 1044953867785797668) (lf 15906709733) (lf 15906709733)) (lf 3522863)) (node (node (lf 270363) (lf 1080987063388209176) (lf 270363) (lf 270363)) (node (lf 120410416455883) (lf 12819251250) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1062970465587003452) (lf 1957999) (lf 1957999)) (lf 3539313)) (node (node (lf 8633913991695749628042) (lf 864791189650931766) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995624981) (lf 1044953873624399960) (lf 51132995624981) (lf 51132995624981)) (lf 16577880247) (lf 819750800632234030)))) (node (node (node (node (lf 1106053) (lf 918841538447507508) (lf 1106053) (lf 1106053)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 135804116164759) (lf 7748515291257270468616) (lf 135804116164759) (lf 135804116164759)) (lf 1153058410315284712)) (node (node (lf 11476770955) (lf 112163272949836) (lf 11476770955) (lf 11476770955)) (node (lf 3691421721) (lf 105012487553032) (lf 3691421721) (lf 3691421721)) (node (lf 778327) (lf 8707745989688981749780) (lf 778327) (lf 778327)) (lf 17248821441)) (node (node (lf 98966046916740) (lf 864791188308672536) (lf 98966046916740) (lf 98966046916740)) (node (lf 98531217821732469624815622) (lf 12818284580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 7969876238833885413418) (lf 1908841) (lf 1908841)) (lf 3424585)) (node (node (lf 4362346521) (lf 819754093865517108) (lf 4362346521) (lf 4362346521)) (node (lf 12249124504285601103884) (lf 1004418178778546244) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657395039200723048) (lf 111063962566726) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 107212047581200))) (node (node (node (lf 2483101701) (lf 107214598209590) (lf 2483101701) (lf 2483101701)) (node (lf 92487031319405306755432466) (lf 8265060184905422045248) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106505241) (lf 9395535884) (lf 48934106505241) (lf 48934106505241)) (lf 16846332141)) (node (node (lf 918813498284261508) (lf 1117005970372755534) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 94905178124558541550600218) (lf 860268902083624972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1153045214564909216) (lf 972870983906312228) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375377)) (node (node (lf 5972893705) (lf 927847081589604376) (lf 5972893705) (lf 5972893705)) (node (lf 57729259986953) (lf 129755190755364) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016073) (lf 7969885250431186681906) (lf 16712016073) (lf 16712016073)) (lf 3391835)) (node (node (lf 1400995) (lf 864790090139303988) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 1004423676470984774) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 129757136912476) (lf 16443662515) (lf 16443662515)) (lf 963859940119330832))) (node (node (node (lf 4764803079) (lf 1080966176089964602) (lf 4764803079) (lf 4764803079)) (node (lf 7852171315) (lf 918844280784126024) (lf 7852171315) (lf 7852171315)) (node (lf 1117015867454570696) (lf 9395732492) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 1007727)) (node (node (lf 1224996691971784712) (lf 1080987068958376032) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1564847) (lf 12818939916) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 990899676335603748) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 14832328853) (lf 1117004865827602456) (lf 14832328853) (lf 14832328853)) (node (lf 1044953874296258756) (lf 882810541734133802) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 9224444023324234301610) (lf 972888576092618812) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342691)) (node (node (lf 1908873) (lf 8043744285419708792884) (lf 1908873) (lf 1908873)) (node (lf 133605361377491) (lf 15570821224) (lf 133605361377491) (lf 133605361377491)) (lf 136905641205941) (lf 112163272884248))) (node (node (node (lf 40133852274697) (lf 1008913531800387648) (lf 40133852274697) (lf 40133852274697)) (node (lf 134152566751380) (lf 963883575726997582) (lf 134152566751380) (lf 134152566751380)) (node (lf 53332555817045) (lf 9002956940865608237068) (lf 53332555817045) (lf 53332555817045)) (lf 1958079)) (node (node (lf 12013723795) (lf 810743593928343576) (lf 12013723795) (lf 12013723795)) (node (lf 46734143692805) (lf 122605479100436) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906676933) (lf 7231889380094826070054) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 86441664369572614215221262) (lf 810743596075876398) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8043708269824413548682) (lf 1099000916571226162) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449960527) (lf 111063828348996) (lf 7449960527) (lf 7449960527)) (lf 3342709)) (node (node (lf 4093992973) (lf 9150449851752004452406) (lf 4093992973) (lf 4093992973)) (node (lf 51133264076869) (lf 1099008064269221996) (lf 51133264076869) (lf 51133264076869)) (lf 9150697582724241866934) (lf 864786796906020910)))) (node (node (node (node (lf 1597573) (lf 981883680853491747) (lf 1597573) (lf 1597573)) (node (lf 1433745) (lf 8265006138411358617658) (lf 1433745) (lf 1433745)) (node (lf 9076798002144061571222) (lf 7748524298456525225992) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153058410180968664)) (node (node (lf 11476885643) (lf 1080976073842098252) (lf 11476885643) (lf 11476885643)) (node (lf 8120623129) (lf 105012487749640) (lf 8120623129) (lf 8120623129)) (node (lf 1827031) (lf 134150351650836) (lf 1827031) (lf 1827031)) (lf 3219847)) (node (node (lf 5838921751) (lf 963870381587218456) (lf 5838921751) (lf 5838921751)) (node (lf 118210990497927) (lf 108864469516324) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 8560181056392919564330) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3440975)) (node (node (lf 6510092321) (lf 8855256909476329340980) (lf 6510092321) (lf 6510092321)) (node (lf 130306960629963) (lf 1062972120760156228) (lf 130306960629963) (lf 130306960629963)) (node (lf 16175194345) (lf 8560262136579375169606) (lf 16175194345) (lf 16175194345)) (lf 819744752043212816))) (node (node (node (lf 4630618117) (lf 1080971125167358006) (lf 4630618117) (lf 4630618117)) (node (lf 102816485367955) (lf 981890277923520576) (lf 102816485367955) (lf 102816485367955)) (node (lf 53332287332377) (lf 1098955282677268492) (lf 53332287332377) (lf 53332287332377)) (lf 17248985309)) (node (node (lf 5301985295) (lf 131954482479188) (lf 5301985295) (lf 5301985295)) (node (lf 1126004372998013082) (lf 1004393985764278284) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892581) (lf 11945787428) (lf 1892581) (lf 1892581)) (lf 3277077)) (node (node (lf 3959644171) (lf 1008911876090232856) (lf 3959644171) (lf 3959644171)) (node (lf 57730333745161) (lf 1004400584578973734) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742763) (lf 8707836078174203740210) (lf 7315742763) (lf 7315742763)) (lf 3277149)) (node (node (lf 10847144907794593103878) (lf 8855301945472603127860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071978770998051014) (lf 1099000917913403462) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315699) (lf 9002984000946279481426) (lf 16846315699) (lf 16846315699)) (lf 1008913528579162128))) (node (node (node (lf 11208302727) (lf 900827140743299136) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412501) (lf 1117002666804412488) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 7453367388276404027404) (lf 51133398278219) (lf 51133398278219)) (lf 2105591)) (node (node (lf 9731940489) (lf 810727101253746704) (lf 9731940489) (lf 9731940489)) (node (lf 1597507) (lf 1004421473555382284) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 990902974870536228) (lf 7315726437) (lf 7315726437)) (lf 3260711)) (node (node (lf 14832377997) (lf 123151745450008) (lf 14832377997) (lf 14832377997)) (node (lf 1044953874296258696) (lf 1044940128319766570) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16175177963) (lf 14496235580) (lf 16175177963) (lf 16175177963)) (lf 3342697)) (node (node (lf 58827831861259) (lf 9150566944242804670516) (lf 58827831861259) (lf 58827831861259)) (node (lf 1089990970752647314) (lf 16376127604) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 8121147479) (lf 117660831105048))) (node (node (node (lf 9731907719) (lf 1116999922857476160) (lf 9731907719) (lf 9731907719)) (node (lf 30239992635415) (lf 1008923970718318676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1567303803656110156) (lf 882786895388770324) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 8658034753)) (node (node (lf 14161436819) (lf 1116988373152940056) (lf 14161436819) (lf 14161436819)) (node (lf 97926681115943859833552900) (lf 12819005460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 7969876236634862157862) (lf 7047274535) (lf 7047274535)) (lf 3473729)) (node (node (lf 1564833) (lf 819750795330633774) (lf 1564833) (lf 1564833)) (node (lf 1679437) (lf 1564732) (lf 1679437) (lf 1679437)) (node (lf 16175194319) (lf 8707773037675025088580) (lf 16175194319) (lf 16175194319)) (lf 3187075)) (node (node (lf 7315365925) (lf 7896125297933001785398) (lf 7315365925) (lf 7315365925)) (node (lf 64327672045637) (lf 747672307484622856) (lf 64327672045637) (lf 64327672045637)) (lf 8121131113) (lf 918841538044854318)))) (node (node (node (node (lf 1204363) (lf 1116991674574110772) (lf 1204363) (lf 1204363)) (node (lf 1581201) (lf 7527172407557188288576) (lf 1581201) (lf 1581201)) (node (lf 53332287348821) (lf 118756383326216) (lf 53332287348821) (lf 53332287348821)) (lf 8255135803)) (node (node (lf 1155085) (lf 113262784577614) (lf 1155085) (lf 1155085)) (node (lf 8120705049) (lf 909832137216704520) (lf 8120705049) (lf 8120705049)) (node (lf 12986944728738600517664) (lf 8707836061681529323540) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3350935)) (node (node (lf 14429642887) (lf 1116992771199516696) (lf 14429642887) (lf 14429642887)) (node (lf 8486466154191170060422) (lf 1564708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835915977) (lf 8117513241818613563434) (lf 136904835915977) (lf 136904835915977)) (lf 3162451)) (node (node (lf 12953329809) (lf 7600896326860307644468) (lf 12953329809) (lf 12953329809)) (node (lf 121509793800333) (lf 1004413780866187334) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731837160) (lf 8707836091368343273546) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 864780748316999696))) (node (node (node (lf 9463472261) (lf 878307492936286266) (lf 9463472261) (lf 9463472261)) (node (lf 8929061901273753084066) (lf 8265105220901695832128) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526963769417) (lf 7453250294686092181516) (lf 66526963769417) (lf 66526963769417)) (lf 140754267570412)) (node (node (lf 11745222795) (lf 1008923977362178134) (lf 11745222795) (lf 11745222795)) (node (lf 4362575925) (lf 1004400582834143244) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 118753161871396) (lf 1876131) (lf 1876131)) (lf 3424537)) (node (node (lf 1532059) (lf 109956800512024) (lf 1532059) (lf 1532059)) (node (lf 110514274869385) (lf 14966636582) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846266603) (lf 945863679390810172) (lf 16846266603) (lf 16846266603)) (lf 3440993)) (node (node (lf 15503581351) (lf 8043699249423435006004) (lf 15503581351) (lf 15503581351)) (node (lf 8781650092016033906830) (lf 1044946177043005514) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 66528305913909) (lf 95668450738200))) (node (node (node (lf 11208417415) (lf 927848738507571264) (lf 11208417415) (lf 11208417415)) (node (lf 3557072917) (lf 963882476215369804) (lf 3557072917) (lf 3557072917)) (node (lf 121510733439179) (lf 8707745985290935238668) (lf 121510733439179) (lf 121510733439179)) (lf 2056439)) (node (node (lf 1204243) (lf 1116971880478343184) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 1062954524816015372) (lf 680003) (lf 680003)) (node (lf 7315693605) (lf 16375513124) (lf 7315693605) (lf 7315693605)) (lf 3359023)) (node (node (lf 120957017735316) (lf 1008923970718318616) (lf 120957017735316) (lf 120957017735316)) (node (lf 58829174317131) (lf 105015306321970) (lf 58829174317131) (lf 58829174317131)) (node (lf 132507057823949) (lf 990910671452045372) (lf 132507057823949) (lf 132507057823949)) (lf 3441009)) (node (node (lf 837765199679471754) (lf 8855274924974350483510) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327403610195) (lf 1062964973599031378) (lf 64327403610195) (lf 64327403610195)) (lf 16712130791) (lf 131954482479128))) (node (node (node (lf 13490069641) (lf 109964249694280) (lf 13490069641) (lf 13490069641)) (node (lf 135801968418967) (lf 1117012562409111636) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832853197) (lf 7305676346494193844244) (lf 14832853197) (lf 14832853197)) (lf 2105593)) (node (node (lf 46732801155093) (lf 900818886352863256) (lf 46732801155093) (lf 46732801155093)) (node (lf 8412634141899923931268) (lf 1044940126843371540) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 8560262118987189125158) (lf 15638257863) (lf 15638257863)) (lf 3178821)) (node (node (lf 1564827) (lf 864786791604420654) (lf 1564827) (lf 1564827)) (node (lf 59929625469003) (lf 127556167467068) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040911023) (lf 129755526299716) (lf 16040911023) (lf 16040911023)) (lf 3383707)) (node (node (lf 1433647) (lf 9150512902146787754038) (lf 1433647) (lf 1433647)) (node (lf 102762089264516544363790356) (lf 1098953083654012936) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 113643749955258445950943320) (lf 981891932828155950))))) (node (node (node (node (node (lf 155655) (lf 837768497676632116) (lf 155655) (lf 155655)) (node (lf 11745452175) (lf 1116992771199762486) (lf 11745452175) (lf 11745452175)) (node (lf 103367511432038939215052822) (lf 7305793433487435923464) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141303956283609)) (node (node (lf 80396297311661228071944203) (lf 1117002671837872200) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 1107989974220062870) (lf 860264503768612872) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810637) (lf 7969795161945964691476) (lf 1810637) (lf 1810637)) (lf 17249018081)) (node (node (lf 10182981059645284720644) (lf 1008905279020367896) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 56630687948871) (lf 122606955348004) (lf 56630687948871) (lf 56630687948871)) (node (lf 16577781927) (lf 990885382684377130) (lf 16577781927) (lf 16577781927)) (lf 3162439)) (node (node (lf 1564815) (lf 6863008549512073887796) (lf 1564815) (lf 1564815)) (node (lf 59928551661581) (lf 1004411581708681284) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323242088) (lf 8707836088069808390212) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 107215269134371))) (node (node (node (lf 1089541) (lf 900827140072210486) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 918839882737614912) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 747674506507878412) (lf 66526963769431) (lf 66526963769431)) (lf 16846315739)) (node (node (lf 9731940485) (lf 1008919579315667022) (lf 9731940485) (lf 9731940485)) (node (lf 32439015923739) (lf 1044940126038065160) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764448) (lf 891806189405683748) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3293449)) (node (node (lf 48929945329673) (lf 1116994970222805016) (lf 48929945329673) (lf 48929945329673)) (node (lf 40136939708425) (lf 120959097602084) (lf 40136939708425) (lf 40136939708425)) (node (lf 16712016101) (lf 972875381952970802) (lf 16712016101) (lf 16712016101)) (lf 3424599)) (node (node (lf 352291) (lf 7379562419573154644020) (lf 352291) (lf 352291)) (node (lf 1062970472097464460) (lf 972886383981690950) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577896691) (lf 127557845188696) (lf 16577896691) (lf 16577896691)) (lf 927848735286345744))) (node (node (node (lf 13221666949) (lf 107214866645050) (lf 13221666949) (lf 13221666949)) (node (lf 4094074931) (lf 8855446067257749012544) (lf 4094074931) (lf 4094074931)) (node (lf 136904298930391) (lf 9002776796880513089548) (lf 136904298930391) (lf 136904298930391)) (lf 1056887)) (node (node (lf 1187857) (lf 1080983770423492698) (lf 1187857) (lf 1187857)) (node (lf 1581247) (lf 1004411577950584844) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 13153894436) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 14698111115) (lf 963882476215304216) (lf 14698111115) (lf 14698111115)) (node (lf 119310502109321) (lf 1099000915765919782) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250187) (lf 972886377069330492) (lf 16846250187) (lf 16846250187)) (lf 3162467)) (node (node (lf 1368201) (lf 981883680853753908) (lf 1368201) (lf 1368201)) (node (lf 63228026200147) (lf 14497079384) (lf 63228026200147) (lf 63228026200147)) (lf 16443662517) (lf 105564055535640))) (node (node (node (lf 13745036271623) (lf 981890282822516800) (lf 13745036271623) (lf 13745036271623)) (node (lf 134702322573461) (lf 9150548943038434689100) (lf 134702322573461) (lf 134702322573461)) (node (lf 9224371956933029609626) (lf 120955675049996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2023647)) (node (node (lf 10403094675) (lf 8265006115321614434320) (lf 10403094675) (lf 10403094675)) (node (lf 1613893) (lf 122605478903828) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 1062968266563715108) (lf 16443580645) (lf 16443580645)) (lf 3162419)) (node (node (lf 270359) (lf 1117015860944044056) (lf 270359) (lf 270359)) (node (lf 129207314784459) (lf 14966734898) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211047) (lf 7453376426261984362564) (lf 7584211047) (lf 7584211047)) (lf 3178869)) (node (node (lf 4093992997) (lf 8043645207327418089526) (lf 4093992997) (lf 4093992997)) (node (lf 64327135158341) (lf 1099000919121363032) (lf 64327135158341) (lf 64327135158341)) (lf 16577781975) (lf 878301994572759086)))) (node (node (node (node (lf 1138821) (lf 927848737702264884) (lf 1138821) (lf 1138821)) (node (lf 96218744414351) (lf 9150666024534118629430) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804116066455) (lf 7969876220142187741192) (lf 135804116066455) (lf 135804116066455)) (lf 1153058410315284696)) (node (node (lf 13624254603) (lf 963882483530252364) (lf 13624254603) (lf 13624254603)) (node (lf 8120623157) (lf 1004393985495842824) (lf 8120623157) (lf 8120623157)) (node (lf 778319) (lf 9002893894868871446548) (lf 778319) (lf 778319)) (lf 3162371)) (node (node (lf 1237015) (lf 900819985864507416) (lf 1237015) (lf 1237015)) (node (lf 118211393167559) (lf 14965768228) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129454227529) (lf 8117450191423830261802) (lf 62129454227529) (lf 62129454227529)) (lf 3391821)) (node (node (lf 6509830169) (lf 7896026217641687826484) (lf 6509830169) (lf 6509830169)) (node (lf 121509793849541) (lf 1004421477313478724) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200706664) (lf 118760544075846) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 783715955024183312))) (node (node (node (lf 4630585349) (lf 963877534855512118) (lf 4630585349) (lf 4630585349)) (node (lf 102816619602099) (lf 9150503900445091135552) (lf 102816619602099) (lf 102816619602099)) (node (lf 66526426882073) (lf 945832893064970252) (lf 66526426882073) (lf 66526426882073)) (lf 16846332125)) (node (node (lf 1171471) (lf 117660831105108) (lf 1171471) (lf 1171471)) (node (lf 855786745484361882) (lf 1004384090159480844) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 843877) (lf 990885382684229668) (lf 843877) (lf 843877)) (lf 3457297)) (node (node (lf 84628054144109948558278664) (lf 105558753935384) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 57730333745221) (lf 129757338239012) (lf 57730333745221) (lf 57730333745221)) (node (lf 9150666052579048063176) (lf 118759201898546) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3473755)) (node (node (lf 1466531) (lf 7896071253637961613364) (lf 1466531) (lf 1466531)) (node (lf 12322920488879339945998) (lf 1044943978019749958) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880275) (lf 134155183489116) (lf 16577880275) (lf 16577880275)) (lf 963877532305375248))) (node (node (node (lf 4765048839) (lf 1080971125435793466) (lf 4765048839) (lf 4765048839)) (node (lf 33538661834789) (lf 9150503904843137646664) (lf 33538661834789) (lf 33538661834789)) (node (lf 123159866687688) (lf 972854491232043020) (lf 123159866687688) (lf 123159866687688)) (lf 974959)) (node (node (lf 1224996691971768328) (lf 1117015863829921888) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1581121) (lf 14966423564) (lf 1581121) (lf 1581121)) (node (lf 1990819) (lf 1044942872669356068) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 14832328845) (lf 963883575726948376) (lf 14832328845) (lf 14832328845)) (node (lf 972888033719779464) (lf 891817740988891178) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1941613) (lf 990902974870536252) (lf 1941613) (lf 1941613)) (lf 3178857)) (node (node (lf 15570616456) (lf 8265105214304626065460) (lf 15570616456) (lf 15570616456)) (node (lf 1089990970954113218) (lf 15571083368) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16443547829) (lf 113262784528408))) (node (node (node (lf 9739988966106397196292) (lf 1080969474624847936) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16376045716) (lf 981897974504915022) (lf 16376045716) (lf 16376045716)) (node (lf 53332555817037) (lf 8707836057283482812428) (lf 53332555817037) (lf 53332555817037)) (lf 9445859000902036996286)) (node (node (lf 14161207443) (lf 819750793317302296) (lf 14161207443) (lf 14161207443)) (node (lf 97926681115943860034904130) (lf 1004410478975811604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16443547845) (lf 7305676356389798494246) (lf 16443547845) (lf 16443547845)) (lf 3350935)) (node (node (lf 1319067) (lf 9150395804158429397038) (lf 1319067) (lf 1319067)) (node (lf 8634004080183119200394) (lf 107764957872188) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449731119) (lf 7748542345840383574084) (lf 7449731119) (lf 7449731119)) (lf 3252619)) (node (node (lf 7315365931) (lf 8265042165009354391606) (lf 7315365931) (lf 7315365931)) (node (lf 64327403610181) (lf 5460866824533992112136) (lf 64327403610181) (lf 64327403610181)) (lf 2039929) (lf 878307492130979886)))) (node (node (node (node (lf 1138823) (lf 981891933230809140) (lf 1138823) (lf 1138823)) (node (lf 1974447) (lf 9150485882748046737466) (lf 1974447) (lf 1974447)) (node (lf 9076798002144061472918) (lf 7969885227341442498568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056315)) (node (node (lf 13624369291) (lf 1117004868713644108) (lf 13624369291) (lf 13624369291)) (node (lf 4362510361) (lf 882810539452432392) (lf 4362510361) (lf 4362510361)) (node (lf 1827023) (lf 7969939277134040809492) (lf 1827023) (lf 1827023)) (lf 3285391)) (node (node (lf 12282159251) (lf 981884780365135896) (lf 12282159251) (lf 12282159251)) (node (lf 8486466157489772093634) (lf 122608834625572) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13282196222757368004680) (lf 9002902914162754109482) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3457359)) (node (node (lf 1319057) (lf 9150404814656219037748) (lf 1319057) (lf 1319057)) (node (lf 121509793849485) (lf 1098986074036666436) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177961) (lf 118760812511306) (lf 16175177961) (lf 16175177961)) (lf 878301992559493136))) (node (node (node (lf 2483200005) (lf 1116992774085738550) (lf 2483200005) (lf 2483200005)) (node (lf 102816619585683) (lf 1008911876090396736) (lf 102816619585683) (lf 102816619585683)) (node (lf 66526426865737) (lf 6272640659568023879692) (lf 66526426865737) (lf 66526426865737)) (lf 17248919773)) (node (node (lf 9731956875) (lf 136352529055828) (lf 9731956875) (lf 9731956875)) (node (lf 9224227823600260169882) (lf 860280996711710732) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925349) (lf 972875381952888868) (lf 1925349) (lf 1925349)) (lf 3293461)) (node (node (lf 6107389979) (lf 1080969471201902616) (lf 6107389979) (lf 6107389979)) (node (lf 12101460469257547055112) (lf 1004410480183771174) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7181262891) (lf 891820483057057852) (lf 7181262891) (lf 7181262891)) (lf 3318163)) (node (node (lf 10847144912192639614982) (lf 9150449850652492824628) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 999912930287337614) (lf 14966931530) (lf 999912930287337614) (lf 999912930287337614)) (lf 16309182643) (lf 1080953530431176720))) (node (node (node (lf 13355786375) (lf 918839888039215168) (lf 13355786375) (lf 13355786375)) (node (lf 4094074917) (lf 8265105225299742343240) (lf 4094074917) (lf 4094074917)) (node (lf 67626072629275) (lf 107761535320076) (lf 67626072629275) (lf 67626072629275)) (lf 2105583)) (node (node (lf 10805715085) (lf 819734300642705424) (lf 10805715085) (lf 10805715085)) (node (lf 565315) (lf 1004423672578670604) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 14496235556) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 14832279693) (lf 131948912214040) (lf 14832279693) (lf 14832279693)) (node (lf 1044953874296242312) (lf 1062954526829281322) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 132507057873101) (lf 14764703804) (lf 132507057873101) (lf 132507057873101)) (lf 3539307)) (node (node (lf 102816082649227) (lf 9150593965840568942644) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 16376389748) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 8121147447) (lf 119859854393368))) (node (node (node (lf 13490004103) (lf 918844286085726280) (lf 13490004103) (lf 13490004103)) (node (lf 65424633258023) (lf 1117010363385823316) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709890977997) (lf 9932406804) (lf 123709890977997) (lf 123709890977997)) (lf 8657969249)) (node (node (lf 7748434236364146507923) (lf 819754091852234776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 112713432342661) (lf 14966489108) (lf 112713432342661) (lf 112713432342661)) (node (lf 6912794663) (lf 108862791794726) (lf 6912794663) (lf 6912794663)) (lf 3506497)) (node (node (lf 1826977) (lf 8264961095818015064110) (lf 1826977) (lf 1826977)) (node (lf 51132458688581) (lf 1826876) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040943823) (lf 118760409858116) (lf 16040943823) (lf 16040943823)) (lf 3219847)) (node (node (lf 7315169293) (lf 8265060179407863906358) (lf 7315169293) (lf 7315169293)) (node (lf 51132995510293) (lf 882780298319003656) (lf 51132995510293) (lf 51132995510293)) (lf 8121131097) (lf 927848737299611694)))) (node (node (node (node (lf 1335435) (lf 1116999922052169780) (lf 1335435) (lf 1335435)) (node (lf 1974465) (lf 7896107289032050409536) (lf 1974465) (lf 1974465)) (node (lf 48934106603593) (lf 120955406614536) (lf 48934106603593) (lf 48934106603593)) (lf 2056435)) (node (node (lf 42332338626571) (lf 963883583041880142) (lf 42332338626571) (lf 42332338626571)) (node (lf 1405189058732671028) (lf 12818907144) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 106390194929471084095537184) (lf 9002983966861419020308) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3482023)) (node (node (lf 14429905047) (lf 900822184887795736) (lf 14429905047) (lf 14429905047)) (node (lf 8486466157489704943750) (lf 1826852) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 8117540263416377835562) (lf 16712016103) (lf 16712016103)) (lf 3227987)) (node (node (lf 15100813457) (lf 837768492375031860) (lf 15100813457) (lf 15100813457)) (node (lf 130305886822541) (lf 13289119814) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 8707854105766852788298) (lf 1990771) (lf 1990771)) (lf 878307490117713936))) (node (node (node (lf 10000343173) (lf 900827140340645946) (lf 10000343173) (lf 10000343173)) (node (lf 8929043885775664726162) (lf 8855401031261475225664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332287234073) (lf 93467883945996) (lf 53332287234073) (lf 53332287234073)) (lf 140754267570396)) (node (node (lf 13892706443) (lf 1080981571400237142) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 105012756185100) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 120952453562404) (lf 1925351) (lf 1925351)) (lf 3359007)) (node (node (lf 1794203) (lf 963880277192015896) (lf 1794203) (lf 1794203)) (node (lf 128107668906183) (lf 1004418176765280294) (lf 128107668906183) (lf 128107668906183)) (node (lf 15906726091) (lf 972885277557686332) (lf 15906726091) (lf 15906726091)) (lf 3473761)) (node (node (lf 12282290311) (lf 8265060178308352278580) (lf 12282290311) (lf 12282290311)) (node (lf 1728595) (lf 1062960575552520266) (lf 1728595) (lf 1728595)) (lf 112434528969722038816768052) (lf 100066497314840))) (node (node (node (lf 13355901063) (lf 105564055699520) (lf 13355901063) (lf 13355901063)) (node (lf 7852171301) (lf 981896874993287244) (lf 7852171301) (lf 7852171301)) (node (lf 121510733439131) (lf 111060070252556) (lf 121510733439131) (lf 121510733439131)) (lf 2056431)) (node (node (lf 3422724115) (lf 7084360451406527102992) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 1062972117002059788) (lf 1614019) (lf 1614019)) (node (lf 7852564549) (lf 972892974139195428) (lf 7852564549) (lf 7852564549)) (lf 3408175)) (node (node (lf 120957017735308) (lf 1117010363385823256) (lf 120957017735308) (lf 120957017735308)) (node (lf 58829979639883) (lf 122607492366386) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177933) (lf 1044953867785797692) (lf 16175177933) (lf 16175177933)) (lf 3457393)) (node (node (lf 1053944579064422562) (lf 7379562420672666271798) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 48933972369429) (lf 1062972121699680338) (lf 48933972369429) (lf 48933972369429)) (lf 16712130775) (lf 136350381572120))) (node (node (node (lf 900799099506311300) (lf 963880284506996808) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 135801968320663) (lf 1117015860944044116) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810651) (lf 93468420816916) (lf 1810651) (lf 1810651)) (lf 2105585)) (node (node (lf 10182836929063844724740) (lf 918833285130780696) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1026930679425286276) (lf 1062954525352886292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 97867943788586) (lf 15638257831) (lf 15638257831)) (lf 3195205)) (node (node (lf 1826971) (lf 9150449847353957941294) (lf 1826971) (lf 1826971)) (node (lf 51132458688525) (lf 129755190755388) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 7969939303522319876164) (lf 16040714415) (lf 16040714415)) (lf 3408255)) (node (node (lf 11142112669538808283150) (lf 963870381587464246) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 7231871349203642138632) (lf 1761367) (lf 1761367)) (lf 136905775554793) (lf 1008913530592428078))))) (node (node (node (node (node (lf 286727) (lf 864790095440904244) (lf 286727) (lf 286727)) (node (lf 16040452267) (lf 8265123229802647207990) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 7453367386077380771848) (lf 119311441649815) (lf 119311441649815)) (lf 136905641238745)) (node (node (lf 9597722763) (lf 927853684363739212) (lf 9597722763) (lf 9597722763)) (node (lf 9076653868811560468630) (lf 1004379691844468744) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 7748515297854340235284) (lf 794719) (lf 794719)) (lf 17249018049)) (node (node (lf 12147925139) (lf 1080962874132037656) (lf 12147925139) (lf 12147925139)) (node (lf 98531217821735768226848834) (lf 105015306240036) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15503777959) (lf 7305793452179133595690) (lf 15503777959) (lf 15503777959)) (lf 3211591)) (node (node (lf 8191210140627507527822) (lf 7084369478396991160372) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625468941) (lf 13154902084) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657386792662171752) (lf 9002983993249698086980) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 109964249595939))) (node (node (node (lf 872488965) (lf 918841538581725238) (lf 872488965) (lf 872488965)) (node (lf 32439284441139) (lf 7896125303430559924288) (lf 32439284441139) (lf 32439284441139)) (node (lf 53332287348761) (lf 882782497342259212) (lf 53332287348761) (lf 53332287348761)) (lf 16846250203)) (node (node (lf 13758505101) (lf 1080977171206242382) (lf 13758505101) (lf 13758505101)) (node (lf 67623924949035) (lf 1062954524547579912) (lf 67623924949035) (lf 67623924949035)) (node (lf 9445746397716005191840) (lf 11408850980) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3326217)) (node (node (lf 5972893717) (lf 900825483422728216) (lf 5972893717) (lf 5972893717)) (node (lf 57730333745223) (lf 122610311200804) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712081641) (lf 1098976173398392882) (lf 16712081641) (lf 16712081641)) (lf 3473751)) (node (node (lf 417827) (lf 7527136372163099492404) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 1004421477447696454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16846332147) (lf 129756868477016) (lf 16846332147) (lf 16846332147)) (lf 89619862028304))) (node (node (node (lf 1105927) (lf 963877535123947578) (lf 1105927) (lf 1105927)) (node (lf 3557187621) (lf 9150593972437638709312) (lf 3557187621) (lf 3557187621)) (node (lf 136903762043081) (lf 882782497342455820) (lf 136903762043081) (lf 136903762043081)) (lf 1056879)) (node (node (lf 1224988445433233416) (lf 1117012567442522202) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1564859) (lf 909832137485139980) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 945863679390810148) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 14698373275) (lf 981896874993221656) (lf 14698373275) (lf 14698373275)) (node (lf 128106595131529) (lf 860285396771553322) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 1044943972181000252) (lf 16846250155) (lf 16846250155)) (lf 3195235)) (node (node (lf 1908903) (lf 1008905279020630068) (lf 1908903) (lf 1908903)) (node (lf 63228026183699) (lf 14967046232) (lf 63228026183699) (lf 63228026183699)) (lf 16712114405) (lf 107215269134360))) (node (node (node (lf 13745036271621) (lf 981891934036115520) (lf 13745036271621) (lf 13745036271621)) (node (lf 12148162708) (lf 8265123241897275113548) (lf 12148162708) (lf 12148162708)) (node (lf 9224371956382669815962) (lf 129751768203276) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2023615)) (node (node (lf 12013707411) (lf 9150449830861283524624) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 1004393986301149204) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 1098997064119549988) (lf 15638241477) (lf 15638241477)) (lf 3195187)) (node (node (lf 270351) (lf 1117024657037197336) (lf 270351) (lf 270351)) (node (lf 120410282221707) (lf 945860937054306354) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584211023) (lf 108864805060676) (lf 7584211023) (lf 7584211023)) (lf 3277173)) (node (node (lf 2885984269) (lf 8265006136212335362102) (lf 2885984269) (lf 2885984269)) (node (lf 46734814781461) (lf 1044956072647655516) (lf 46734814781461) (lf 46734814781461)) (lf 16577781943) (lf 837765199141748782)))) (node (node (node (node (lf 1204357) (lf 107214463991860) (lf 1204357) (lf 1204357)) (node (lf 8781505959233624260750) (lf 864793388674187322) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 9002893888271801679880) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1121531563521933528)) (node (node (lf 11476787339) (lf 981896882039767116) (lf 11476787339) (lf 11476787339)) (node (lf 4362526745) (lf 860280996443275272) (lf 4362526745) (lf 4362526745)) (node (lf 1843423) (lf 118757188632596) (lf 1843423) (lf 1843423)) (lf 3187075)) (node (node (lf 3691192343) (lf 918834384642424856) (lf 3691192343) (lf 3691192343)) (node (lf 113812943986823) (lf 107764957872164) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 8560172049193664806954) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)) (node (node (lf 4362346513) (lf 8043600170231632674868) (lf 4362346513) (lf 4362346513)) (node (lf 130305886871749) (lf 1044942878508122180) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507192107241) (lf 127556637229126) (lf 132507192107241) (lf 132507192107241)) (lf 878297594512916496))) (node (node (node (lf 1409392645) (lf 981891933365026870) (lf 1409392645) (lf 1409392645)) (node (lf 100617462112403) (lf 9150512907644345892928) (lf 100617462112403) (lf 100617462112403)) (node (lf 53332287332425) (lf 972854491231846412) (lf 53332287332425) (lf 53332287332425)) (lf 16846266589)) (node (node (lf 3154255887) (lf 119859854393428) (lf 3154255887) (lf 3154255887)) (node (lf 1126004372998078634) (lf 105012755988492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942183) (lf 1098971775351734308) (lf 942183) (lf 942183)) (lf 3490065)) (node (node (lf 1269787) (lf 963875879145439256) (lf 1269787) (lf 1269787)) (node (lf 48933166948361) (lf 134153237332004) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 134152364916786) (lf 1925227) (lf 1925227)) (lf 3539291)) (node (node (lf 10773348927598900822020) (lf 8043645206227906461748) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12322920488879339913230) (lf 1062972120894373958) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577880243) (lf 134155988795496) (lf 16577880243) (lf 16577880243)) (lf 981891930814890000))) (node (node (node (lf 9597689991) (lf 1116994973108994106) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 963880277192114248) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354476007638) (lf 990868890009960460) (lf 136354476007638) (lf 136354476007638)) (lf 115457138689183988937637950)) (node (node (lf 9731956877) (lf 1117015865977405536) (lf 9731956877) (lf 9731956877)) (node (lf 11806492703664705601568) (lf 945860934504169484) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8929278100447367282850) (lf 972886377069330468) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 10805747853) (lf 1117005965339246616) (lf 10805747853) (lf 10805747853)) (node (lf 1044945627757707400) (lf 909832139498405930) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 62129722712141) (lf 1098989367538040892) (lf 62129722712141) (lf 62129722712141)) (lf 3211625)) (node (node (lf 1400875) (lf 9150548929844295155764) (lf 1400875) (lf 1400875)) (node (lf 981902380672499858) (lf 15839256684) (lf 981902380672499858) (lf 981902380672499858)) (lf 1117027414004498612) (lf 13086916632))) (node (node (node (lf 9740205138888510980100) (lf 1080971125838446656) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1499191) (lf 8265105228598277226574) (lf 1499191) (lf 1499191)) (node (lf 51133398294605) (lf 9002983962463372509196) (lf 51133398294605) (lf 51133398294605)) (lf 8658034801)) (node (node (lf 12013756563) (lf 864786790262095896) (lf 12013756563) (lf 12013756563)) (node (lf 97926681079912863791333380) (lf 891817739512496148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 11140562982) (lf 1892455) (lf 1892455)) (lf 3375425)) (node (node (lf 1319063) (lf 7084369475098456277038) (lf 1319063) (lf 1319063)) (node (lf 8634058123378647646346) (lf 108864469516348) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194347) (lf 7969903274725300846660) (lf 16175194347) (lf 16175194347)) (lf 3424633)) (node (node (lf 7315218445) (lf 9150485880549023481910) (lf 7315218445) (lf 7315218445)) (node (lf 48933972254741) (lf 630578717038575624) (lf 48933972254741) (lf 48933972254741)) (lf 8121147497) (lf 900827139535339566)))) (node (node (node (node (lf 1204359) (lf 1008913530995081268) (lf 1204359) (lf 1204359)) (node (lf 16174817455) (lf 8265060181606887161914) (lf 16174817455) (lf 16174817455)) (node (lf 9076798001593970114710) (lf 9002902895471056437256) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8255332411)) (node (node (lf 13624500363) (lf 1117004870861127756) (lf 13624500363) (lf 13624500363)) (node (lf 8120705077) (lf 891817738707189768) (lf 8120705077) (lf 8120705077)) (node (lf 1843297) (lf 8707809040083765051412) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 14429642899) (lf 1008906378532012056) (lf 14429642899) (lf 14429642899)) (node (lf 7896134315035445444742) (lf 111063492804644) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803303) (lf 118758665027626) (lf 136905372803303) (lf 136905372803303)) (lf 3490127)) (node (node (lf 1581217) (lf 7084387492795500675124) (lf 1581217) (lf 1581217)) (node (lf 130305886871693) (lf 1099000917779185732) (lf 130305886871693) (lf 130305886871693)) (node (lf 17248952557) (lf 120959835799626) (lf 17248952557) (lf 17248952557)) (lf 837759150552727568))) (node (node (node (lf 4630683653) (lf 1116999922186387510) (lf 4630683653) (lf 4630683653)) (node (lf 133603213631667) (lf 1080969471202066496) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972287513) (lf 6567806579146423091212) (lf 48933972287513) (lf 48933972287513)) (lf 16443613405)) (node (node (lf 9731956871) (lf 981902379597906006) (lf 9731956871) (lf 9731956871)) (node (lf 4362575931) (lf 1004396184787566604) (lf 4362575931) (lf 4362575931)) (node (lf 1990885) (lf 1098976173398310948) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 1269907) (lf 1116998268757737496) (lf 1269907) (lf 1269907)) (node (lf 119310502125765) (lf 1004413778718703654) (lf 119310502125765) (lf 119310502125765)) (node (lf 109412288176133265261412394) (lf 909834881834975292) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3375457)) (node (node (lf 12282355879) (lf 9150485879449511854132) (lf 12282355879) (lf 12282355879)) (node (lf 1071978770998050958) (lf 1004418179181199434) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2007157) (lf 1080971122617221136))) (node (node (node (lf 11208351879) (lf 918841539252813888) (lf 11208351879) (lf 11208351879)) (node (lf 4094074901) (lf 9150548940839411433544) (lf 4094074901) (lf 4094074901)) (node (lf 104576584825608357357961242) (lf 7969876222341210996748) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2105567)) (node (node (lf 10805715081) (lf 864770297587499024) (lf 10805715081) (lf 10805715081)) (node (lf 581699) (lf 1044940126306500620) (lf 581699) (lf 581699)) (node (lf 7047258149) (lf 14764703780) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 87971266199692) (lf 136347495596056) (lf 87971266199692) (lf 87971266199692)) (node (lf 1663051) (lf 1062972119015325738) (lf 1663051) (lf 1663051)) (node (lf 15906726093) (lf 15838576700) (lf 15906726093) (lf 15906726093)) (lf 3285391)) (node (node (lf 129205167055019) (lf 9150666023434607001652) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076883) (lf 1004421478253002834) (lf 51133264076883) (lf 51133264076883)) (lf 7986667575) (lf 123156241842200))) (node (node (node (lf 9731907717) (lf 927851485340483656) (lf 9731907717) (lf 9731907717)) (node (lf 100617327796375) (lf 1008926169741606996) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 945837291111481364) (lf 15101305051) (lf 15101305051)) (lf 8657969217)) (node (node (lf 1220629) (lf 837768490630152216) (lf 1220629) (lf 1220629)) (node (lf 1026932878649893058) (lf 1004418175557320724) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16040927463) (lf 7969885243834116915238) (lf 16040927463) (lf 16040927463)) (lf 3522881)) (node (node (lf 1269911) (lf 9150404811357684154414) (lf 1269911) (lf 1269911)) (node (lf 59928551710789) (lf 122609640030268) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943791) (lf 120959433146436) (lf 16040943791) (lf 16040943791)) (lf 3416479)) (node (node (lf 7315365901) (lf 9150503894947532996662) (lf 7315365901) (lf 7315365901)) (node (lf 64327672045589) (lf 891787497707962376) (lf 64327672045589) (lf 64327672045589)) (lf 8658034793) (lf 107214061338670)))) (node (node (node (node (lf 1597579) (lf 878304194132918326) (lf 1597579) (lf 1597579)) (node (lf 1974417) (lf 8265042170506912530496) (lf 1974417) (lf 1974417)) (node (lf 66526426882133) (lf 127552476479496) (lf 66526426882133) (lf 66526426882133)) (lf 2056427)) (node (node (lf 5167521805) (lf 981897979403911246) (lf 5167521805) (lf 5167521805)) (node (lf 1531963) (lf 14966390792) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450695200) (lf 765703198936973348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3383707)) (node (node (lf 963870385950048390) (lf 927843783054671896) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1646665) (lf 115461539381284) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 8707836073776157229098) (lf 15638257865) (lf 15638257865)) (lf 3424597)) (node (node (lf 15101075617) (lf 8043618184630142189620) (lf 15101075617) (lf 15101075617)) (node (lf 1062970472097464516) (lf 14966898758) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852679251) (lf 118761349382226) (lf 7852679251) (lf 7852679251)) (lf 900827137522073616))) (node (node (node (lf 13221568645) (lf 918836589504331834) (lf 13221568645) (lf 13221568645)) (node (lf 8929061900174174208146) (lf 8265123235300205346880) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526963769369) (lf 7748398199865981878284) (lf 66526963769369) (lf 66526963769369)) (lf 140754267504860)) (node (node (lf 11745222791) (lf 1117010366271782998) (lf 11745222791) (lf 11745222791)) (node (lf 516155) (lf 882810539720867852) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 134148203708452) (lf 1990887) (lf 1990887)) (lf 3473695)) (node (node (lf 12550627475) (lf 1008916274136809496) (lf 12550627475) (lf 12550627475)) (node (lf 119310502125705) (lf 1004421475300212774) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 990899676335603772) (lf 15906726059) (lf 15906726059)) (lf 3490145)) (node (node (lf 15503646887) (lf 9150503893848021368884) (lf 15503646887) (lf 15503646887)) (node (lf 50033618231379) (lf 1062972121162809418) (lf 50033618231379) (lf 50033618231379)) (lf 13724904574675183108148) (lf 107214597963800))) (node (node (node (lf 13356032135) (lf 107215269298240) (lf 13356032135) (lf 13356032135)) (node (lf 7852171285) (lf 1008918473160163404) (lf 7852171285) (lf 7852171285)) (node (lf 9224371956933029675210) (lf 8117477196528920117260) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2056415)) (node (node (lf 5570207763) (lf 9150395787665754980368) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 1098983321835044876) (lf 1630403) (lf 1630403)) (node (lf 7852564517) (lf 990907372917112868) (lf 7852564517) (lf 7852564517)) (lf 3457327)) (node (node (lf 120956615032972) (lf 1008926169741606936) (lf 120956615032972) (lf 120956615032972)) (node (lf 50033081278475) (lf 882810542271004722) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906676941) (lf 1062968266563715132) (lf 15906676941) (lf 15906676941)) (lf 3482023)) (node (node (lf 1053937981793255562) (lf 7527136373262611120182) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 51132995625029) (lf 1098993770618060882) (lf 51132995625029) (lf 51132995625029)) (lf 16712130743) (lf 136352529055768))) (node (node (node (lf 2885787659) (lf 981894683016511560) (lf 2885787659) (lf 2885787659)) (node (lf 855784546461073558) (lf 8265123247394833252438) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101305037) (lf 7231925398996240449556) (lf 15101305037) (lf 15101305037)) (lf 2105569)) (node (node (lf 10182981044251920580612) (lf 98961684070424) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1026932878448541828) (lf 1099000914557960212) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 882798990016872490) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 1237135) (lf 7896134300734210031662) (lf 1237135) (lf 1237135)) (node (lf 59928551710733) (lf 129757338239036) (lf 59928551710733) (lf 59928551710733)) (node (lf 8855513644349823500462) (lf 8707809066472044118084) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3473791)) (node (node (lf 11142328850567594852366) (lf 981884780365381686) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 7748380183268449107976) (lf 48934106587207) (lf 48934106587207)) (lf 136905775554777) (lf 1080971124630487086))))))
set_option maxRecDepth 524288 in
private def p20963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x383a6fbc2e11bed377e16a8dde85530afc1544d9985c236626f6c2d71bd9375e16e8dd69ba3139c6e849eb88fa27aa107c2cb041d0eee24a83ba83b706ac0ed41df8356077a0eec1ab03b90bee16e82fa88bf124422f42f785ba0bda1b8c2e106e10dae170836a86d30b841b44cbf835a32fa1dac49507690ece24a83b2877312541dc428185920a02142c2c905090a1e1648286879b0b8c1e642b5858e0ad2157c2c7055d0ab616382ac838706a40e141e18356078211cc1ad047108f60d6823c87ab0b8c1ea43cf85c60f3a18dc2df0635105e2498416882b124c20a44138926104a13fc2c904fd0a0e1648282848306b4120423b835a08ea11fc1ad047d078e0d581e2863b0b7c18e431985be0c6218ac2df06290c5e16f831686db0b841b6436f85c20dba1e9c2e307a5103e249840e8823124c20842d1858a0b42253c48f094d119e248846688c71244231446189221182232c49108c932c61708cb0894b123c25244a3891e128a254c48f0951391e16f8e469c5f0b8c7174c71835631c26ecc4931bb137c60d68df09bc30b246f04e4f808a36f235dc7710d75015e02b81868ed316f417887010ed1393606e8e3e9c97081404781de8e9f13ac3a74e498aa615642674dd5828a3752723c05f0a0e0c7264ac1ad0c46187412040bf817e02ec01142f185aa0bc2644c4870cf21272643cc8907b60fc41f68c86991332541f483e51911325664a83f91af93916310847d0c790f4617183d082cb19c42458457077e1ca4395877b0eee1cdc391868b02ca100a71cc1931c71115e09a861b077e115a721c623055d128624384a085fb00fc17e444b8926123c2254e41887210c420f895a9b0f15c42b784ce8edf1dc43b74d8184060772646cc8d1b0e0f746c04e3f85aa00dc0808e1f05e10f462da83d09c7b124c2f28311082938ee57f8be107ce2e5a1e8c0f307a1249649b82b7124938e62438679093a37d41674e3785c2152426742ff80860bfa158c2c7056138d607483d29c67124c247844e9c63090401181d502860aca717c49109260f32282c5050a0219b2114c1a7045138b617180e907a138ae31182b09c531a041684e2785c60f426e2c4f10096145403887510d4b1cd43524c238cce199461146db9b8a1b6a712c0af0401388e0ca84851b050ace16382b29b270b1c31182b29b0704ec0ae4c718a92025c0f04c6189aa145262fc57b0aee133a255c6890955316e62d8d83065635a262dc331064a364a62cc44114a92656216842708562962485c90b132a31641bb8c70932b242c4ca837518b5314e19884d505e126561bd890b98c2317c1c08c5291f3242c47c8e23130e0a6c4ca4e23851e0a4c4da48f99216242447a829111f1388632d86510c2136261be83791b111c0639a87008d6b1cd435a45998b32164c3364e1f8e061ade37686b68d1710c424e419f858a1a2c0cf82d09c3b1a0431f4e1b8ad20b0c05781fe9c33121c33a849e9c2f37ec33d866c9c2b0b7c24a84930639384e3458e128dcb1dcc3724e13891e067c2554e1181720362707c0f307a9383620d84271285382e01682ee99fb06940d38cfc9c1335d41c28c629c0f02341b54e05827a04e41b54e03892636dc0118137030d38063bd86da9bff05cc0c280d89bfb37143874dfb8c3e18742674d99811a0db26b5cc5d1af631546b54c5d98ba0de41bb8c6698bb36641c28c5c9bf3188423e863e98ab0dfc1bb8c54876f125406183b69bef02341b74df58dea1cfe3a0873e9be701046e680228553186c09a82a89be316d4079823c82c3169426785db0b9d057e0af816d02c137be26b81ae9bdb13d4026830a9bd701bc3bac6c70d471dd435145bb83421b1437d874d035e0bc42dd85148c27188c336460f8c26194c3074de98cfa18e26f3c68f0df5379601d80d30155378e0a4814f030d098613085be8d2b1a543b385be9bc317a408e82829bbf137401b83f905e50bfe1cd82fe9bbb0fa46edc0df020537662f4811d08251ace36487570d65180e2fe86030cd9375e02182fa9bab18842314dd3891e12aa6e8c2dd06860bf26e7c08b0406077a6e6c0e501c6061a6e5c40d0bd50ede2be83b69b9312542be83ba8c8707b465642f985ba0be2320c6410ca2190a6e3c1ad04ca32fa36bc495076d1a6e34d86d69b8b1dec3ac4dc38be61452382c2dd05fd1a3e34787049b7b0b746de4003800600046e0c4f106111d3e1cc82fe8d271a4c3a747078d261c1a6dfc2dd05f91b463ba86d09b7b13b417f46cf8ee61b3a6ddc0cd1b731cf4356c75f0d5936de08b811b004536d608c8115004527ae310813d08c51a7e05780ca859f0af4167469d8ad219d424480af0322127c39b873d0d3e1a7439486ad0eba1164064837f0b11246e03980770045242e48d89eb05320a3448549eb923627ac145893692370a5c14482951235349e219843108362572508c2bb141e0ae4509846b1421283e15c8a0e997f039c2d5823c996f05bc0bb815c94cb252c534842714c932c609c813d06dd308e0a58151030d30560d480190982070a5f8c17102f205725f6c32306620cb460a424b97da092a5f7cbef048a09546594bef9a46091c65c424b849632fc1238d2697db09641228255196d092e125825d196100be02b805b030d00a6014802f004e00ac611402f80522fc40188bec805300a4017803517dd) (ReplayFast.packedGroup 6 0xef44e784270222128420087250e75394e46f8e6d13aa064476789b51392394c4df49c99d9e26d474682b71346188c75489d7027638c473689d51d9e26d433c8c530136237c0c88e9d1d823a7474989d31cda275432389c91b553a7674989d31d1a39b44ea864703e6272466b4e939d9e26d474682b71346188c3238c530136237c73689d503220d8c23289c106ae159c0588e919d3a0eb2746ce6d13aa3b3c4da86790c8e314c04d88df0322382c72a80b11d2538c673689d51d9e26d433c864718a6026c46f81911d56088a4b6cca703e63462323cc530136237c73689d508d225b43238e8d136932fe3118eca98a739b44ea8ecf136a25b47488c651c623b3c4da8e9118960adc4d1813b0c46206c40e896d02be2b3456582b1197e088c46f8e6d13aa064433c8c52997f19f431e863f0b5632fc2c88e490bce19b2748cecf136a25b473689d50cf2237c0c8809f137e3b441118eb11cda275476789b512da3a447664ed19d9e26d44b6867d1d52157432e861d0c820ea42cd84e70b9d25b673689d50cf2237c0c88469090a11f4705849f137e0adc39e809f13461ab4323813b0c460acc064896d03ae0754058836f076e2702767c1971c513b366328d5503e2335a765c1cf05653b2627285ce9d8f36e474d4e998e561ce2240c19909023a62762c0b101913b0e74482f09d830e5c1db89c11d7f159c05886b09d7b04dc09c891a9c0702947014df19b6a37c275dc1370272008a75cc5510b113ade2d48e2c9d6b159c1ac8eb48d7b1ab435e4eb58b1237f41d647118e561c42323c191015e032435586ad1c021cf424f864703fe073c0e889a31d6704ec6c94eb182da314e4848eb10dea1cfc62984a09d6326d440e881b1c4a0adc47c89a3036e364c0eb8eb09d23057409e8e909d63188c09d8e2b196e23e414282370ca6179c31f855f099d3a8e2b480af0e6e1cf470086ad0eaa386c75180c88d3b04d430d869c9d5f194c32d863e9d5b188c31f4e5f815a030c72f86b09d5719f44b68e77056e268c09d86231b2618fc045855303bd3aa633e84850aba18fa753c5e10cd93a7e1ac86d98ada0eb22d7c5af0cd915962b681fe83f3154433a8e190e721cf436c870d0eaa07e41c585890b0e13842b281af1d3e3182752c1971b053a8e0f785889d43145474fc6930d8d3a766c080c89d3702bc0644e998d1212a274bc53f03b93a560c7809f1ca939b633f8e6c9c6338c44df4e9393820d8c748c9d3139311ac4e443638c4204f41b14e8f8326382a6e2cdc50b113a36108896c9d170d5c1d64e618cfe11fc7304e898d9a1c0a743c06b087a0334742cdb909413a0e70086aa9d03186c1ac84589cff36d41424e7d81660eba73dc62908cd39e605883af0656162a73bc0af1cab0b3c72a80c89ceb07d461e4c41988207d468f4e73826a1162738c23504fd0ad60ef82b49cdf13ac17b4e6d8332120c2544e6b833239a624084a89ccf04f42324e658ace0eb2731c17901b10d8e1b184649cc306742544e5f8ace270272ec1910162159c2c487610e7e1abc37684a101960ebc20c806306020d322c6c30d0769161e2c686470b0d396e0c98e529cb319dc1674e5783a207fa72ac6af0de9394e7058e3188e22722712c679059d382e33c82cf1bea127a6f7c56706060eba6e7c6f70ec537166c484a09b830d641818d8a9b77127c6c4c73f0ec1360638786aa991b1c0435f4c53886627223c0c191013e36ec24f477f82d61d1a358c0c90b121ac43b1477d8ae60ee23b4c4dd0ed11dee2b9859a8ef302c4065477781e616d411f4773835a38c22ddc4dd0b751a76236869c82cb174c0b24771865637123b6cc8719191a2e338868a84c3137c13044578912115a3b3c37f1b111d7e0168c528ebb06a46c04757858638923a0c2d51c151cd616b8dc08e2f06846f746f98356373a0ffc2c303fd1a7e0c7869e893f121c24f430785ae0c1a185c2d7061506d60d181b48367068c0d94201858608020fec2c303f906be0d081ae8457069c11542ef85aa0bba176c2d505d90bce16a82f286130b5c1844459891211621d6c48d07591aa637c86a8810b1be404246f78df21bda371c6f90dc51ac637c86b082d71d040b546ed8e821c5a357c7410d5d002637680088d9b1bb436646a78dda1a9a34bc7350d2d1d563af875c8e2b1d7c38a46df8ebe1b7a38fc7710e3d1c963b887248e171dc4385472b8eee1caa386c7770e191bae3bb86ea8db31ddc36c47458ef61d1234cc77b0d311ca63bd87288e431dec390470f8ef61c3a3a5c7570ecd1cce3ab87328dd31d5c37447318eda1cc2361c7730d851a363b9868c8e371dcc38d464f8efe193a3a4c77d0c9d1d1e3c0864e8e8b1de432745378eaa14da258c74709611b0e3a284b08d831d2c25846bf8e9212c20b5c6c102d51af635f816a8d531b0c0b546998d7a05aa042c6a90109002634c80088d2f1a5c00446918d220022346c68d00113946022870485570afc15544038916100a200c48b080110162458404875f12341d743c985b60f2224ec4870939126624384988937121c24d4e4b8356392a3a7c2dd0e9d37562488dd49913064c6444e43858e390a17ec2dd05f912ae24784aa9c530b1471442ff85ba0bfa71bc1ab1c6d38ae1638e2a9c47029c7114e3585c638d270cc1911c3138161708e049c0f0b847034e0f8b6a)) (q (ReplayFast.packedGroup 6 0x9345be40f181e213445de83791dfe2b6a268c2c70596152404b81e281e30e141bb80f10116025c56340f1858e0b2c0ed40099672141c16382c90596002425984d1096a12dc27384ed09d6070c0238015002e014c0f180f10d4227cc5978beb03d22d624f9c2c70592090416581e313e62c1c5a381e916d127ce5ce8bcb05ae16840d3831f058e0b2c0f184f113e61a3c36184fd0e6a2d541d5853106da2d3a4f9c6c5163600ac128871689fb13c416b84fc8d432ce400482cb059212cc0e1800b05f113f634786c30e6a14d429983ab06da2ef2078caa71516020e0f48a8e80132ce435080090106199c28381810832105416482cb0e0a002c0078045007e070c5448a97097e389c55083ff07ba296a012c02514c603c44a242fb838e2ce2041c0091672020c17b83451539020e0e28aa280131a8459c89f30012020a16cc94b030b289c4fb40838cb205cc16486670596374c04182fb0016070c27e8611004a2f12041c0630a0e2d9a012c3fd14ca1094216894880132ce4283866b030a0b2416583b900121c14005800d038612f41b640099672141c17b834313e60ff403182c705920b2c382800b001a003c01280450086070c25e84bf09de078c1208e2701062ad404082d9173a012c5798cfd17962f0458d8b5116c6037c00484d70a6a168c36049f395f21a8459c82c705920b2c162870505ee002c0078045038612fc12089f3088e099c47c4a27851e0a4c51649f385920b1451389f3051e251257ccb3905920b2c57c84fd0386002c3824af98d42199c59c8507030210544a28f1917c62e9419584f100960c2c38486cd0e0a296c5918025008a1c5c07d8af89e331a843338b390a0e060420a812b12891a863508b389d43135c75087168d2b1a543644b67838e0d4a46ac8d50522235a561c1db168d2ae60ee8b468d43141c163866b030a0b24165870505ee002c006800f004a011401f8043038612f425f84ef0a3e078c35083b906d91a8616382c90482020c55a82d901022bcc54e8b9d063e2c6c02582c7059209040d086a10d1e1a3418580df01ba0ff47138b668d431a8404f806e956b2d3c0f38b1681072b5c5558ac315722b1c5428aaf156a0b5c0d3824f01ba012c04187170d2e1b2a283c2c90596017e283805f03853bde01a825b02463bda78bc4bd002a070a6fbc53d1bed3c5636681ae9e2704ac0384f1180aa0c6a787c4ed05fd3c3616482cb058a25be4b7829311dd3c2e1ce87049e13139c17b4f07858e0b2407985b504813c1601f82fa9e07010c3824dd1808a3742780ca49052627a277fc2c705963be277ec2c705963a5a77dc5ab04753be604581da9def040435987169deb0cac278804b06150bf627682fc9de70c8c2788c609de3166c777c2cb058a088a776c4fb06353bae074810a9dd313b4773c34505f93b9616482c51313262447d828f13493b8e01e84ed068a36fa770c34709ce0bf276fc5a91c693b762b485889da710b47694e558cee16ce0c78e548b5f16cc2d749b58a1626d41a846d981661b624e7c1910162273c2504edb814e06540ae477580e21dd40d74629828e18a423140b5816a02dc0114ed98d0a128a734c67f1cd1365e23683591b2d06760ce8dd29daf19e476a4ec583223b1276ac19109413b4e08885d308053b466da8023045e0a0a765c5670b1137ce04581ab1be53166216843914e526564ca8965127e10a44ad4995932a31645404eb59d6a255c21789409d833b2c21e8ec09d9b047420b4ecb9d96295c21f893c9d97109421389409d8310ec211895c9b3b04dc0ab4d7192161d9c6b883851b3903c621f8a6481db03c407681869b37366c63683791b093afe21e843314a53ad621d843112753ac6163813b030d3aae09d82b286cb04f41b284649d5306dc1074e9d851e2592749c57d01860ee2746c243137e092a72fc0450215396e15586f18de20b3a712c19303a20adc30d81351c4a0aac378c6eb0de1394e0458e318a7e077a70dc1931c490d8e23c83629be304ec7154d818b56173a629c4830332360a4ebcdb90191275633a81911d7d274e35e80c8939f0eb44e0c7150e7926fe073823888c30b8c1708460936f074470d414586ce051423249b580c6032a4d1cd810195242634986fc903b198431f481b886632221dec03f05f107e60fc89b71cda27540fc8909014e26fc06780a501420ef44da8195103a206c2a889c1139e0adc4d182c7027638ac6c989d708da274c24889eb1be2061a4ebcdab0a7e084c0ef49cf83f2242405389bf077a26d47368e5b13a927060fc8909014e26fc2a883bd136a39b44ea86790326033c04d846908fa127c4e987390e7a1c343aa83890b120d5c1ac85630dae2702484c1f9136e07e40ca881d103624244e78ebd02b9273e48483bd136a39b44ea81f9032a11a474782b7134604ec715815701ce272601e810a936f087c4eb49099cda275433a81f9032a036470880ad17e22704242847d137e274c2a88eb491bf07946154647896a13142e743bd843607e646f8e6d13aa064476789b5139226fc0fc813d0276274c4d1846d056e382a0fcce3103f208544eb41f9939226fc7188e6d13aa3b3c4da86790c8e314c04d88df0322154472f8e53056e268c31182b3039e022c10380ab004a010c020815b02ea242474389b703f2397423689c113a60ee44f58301061a) (q (ReplayFast.packedGroup 6 0x141c0048b8309e21b1c34982a3060f17cc28842a38d8e1a4c59c850700122e0c27882c9059616042f9851506562a540298085038508ae136806f04d1000e59c80090a0e2a9459c80090002020c2a780030ea61b340d780391dfa074e5a581e516d9000e59c80090a0e000c5c184f10a262ce4004800101062e54274858116da158429f80f183ca2d2a04ec02b154d000e59c80090002020c28380031dfa2d340f28b6e800713c40018512810b12cc25e856080072ce400480830a9e00042dd84f1007206bc36586a50d8a1a3c2a68003038a2a72037c2c70592011e0738240800719bc025807100de0c242b3800305363c32001cedd0db61d5a000c2a10106153c28382c9058a2c3c5948b1305aa0c8c042800100061c2434786a70df6074c5718047165e18dc59281c5151600b43af874107d611c41ef8ef300e22c8c58f8293053616a471689dd0886279a001c083161e153c594850716260c8c0018ae3006e074c38186b70d4e03c459283f515c60b1c16482cb0456070c25f809d020508ae57185071626014c5618a8a81e3020c115808305422c3c2a7808516520004023c507008e2c4a001c08305422c3c2a78085165200042838b1300062c9431b80f08007141c589800301e32cbc023c5f31de5000e151850716260c8c278854d05920b1402387030d4e0714545804b06123bcc289807100de17dc2b38293053604a405889df07061ac2000c50716262ca4191874d0ea21a3c38081d315c600045928047165e0fcc17882ed0066000c1ba8aaf07562c5c29e8d98808f141c58982c9059630540d484e905460bc417783df06ea0e0c58f8b17155e16a4074853d011a01042678023008e03c2151c02d14c900062838b1316520c8c3a8870103a62b8c3a68001045718dc59740018d1e141c589832309e20b54330817b05920b2c115875f05e20bb454580010066000c029830b155e070c1fe84bf01e217cc7168b1708ce0d6453d422b8d1e0b541f28b1f1e0e2c1c0d385a10d8608ac177803302aa2aba115c50716260b24165822b038612fc7168e3507fa116c183835b162d08ae2978047002a0c241d5835b06da2c5a0e9c03705e20fe41fa8b2f0c6e2c9204ec0db01ba090458340858bda141c5898b290a9a1964333860b0b86299419184f105aa00b402587711de6048c3a6875115c61a3c37286a50e020994184830b00de0bbc5838b0b01620ff40d38e2d163e168c07086c304561a342b581d306c21864151809d010a14da150c0830542153c28381c516262c3c5948323069e3b9247bc3f91c9916ee01c85bb035d01c602580708eeb17cc55447358be607e2268c03502461dd2150c0830a9e289c26888f70e6a0a8477e8b5285430a845bd473580720b2416281af0d8e1a4c39a8ef291ef13442a785071dfa2d342838b6f05430b1c16482c50542265c4c2828f11ed289e2838b83171e2a9c27882c9058a00ac19581af0d8e1a4c28a87358bda23e22a7c2430472153c58382451615153e121824709a113f600580170215134611c8efd168e07945ad40838106134412e8b1a89a3020c28384d117062e3c58784f1038a2a54195802b035e1b1c3498dc289a3020c27e8a2709a2153c5958039035e17cc2ddc6c70d263bca2a7c4d10a9e2c6a27ec0831796141c27e8b1316c200e47838ba10b3e0f9434a81ae89fb0c8c5488f0709fa2cac5ed803907ca16e676181ae89fb3c1c19184f105aa0b1c16482cb0a9e2c7c2cf83e509fa070c25e84bf0482006c07381e315c62c0c01b81a50a66323417844fd86460b5416382c90596011c00a801700a6090454584c50ebe078c37d8b03034a13f22a7c03903420c8c27882d5035e16ec36586c70e021a4c17882ef1de6144c2dc854f0d85020e28382c70592020c5e58ac71572090c5488ab5002e014c12085ab172a2ec45548b2f17d600b439a81ae956b2ae41218a91156a2d52561c04b024601c255ac2c705920b2c0e184bf0482039c78382430a0e2d6455a8b1317422b0c5774b5996562f6c57e8ac380721c5c1f38ec2956b0b1c16482cb038612fc12080e701b612f47838243156a2c7c57183e71c7e048c5324ab580721c5c39a8ab49523141c5af8b61160e2da401c8a910e2d2ae616382cb04722c1c5b48ac3097a07a455c4a918e6a07145484ac3858e0b2416581c3002a07a45614239858e0b24165823b047212fc00b81c296ab2c3c5c881f316d92b1e2838aa5954a2e0c1958aa6954b141c1918331158d020e0418b8f09a32ca45f481c5154a141c5d68325007213445dd83770e821c0c3668247035d2a2604581e289a313440f48b5281e312f42778d9907560c22041c0f101062a22553c1c51529020e0418a9b838a2a9a041cb550106071454d408389a207140414b5586ae2be25a7c50705920b2c27784f10386014c54b4af98cc20b1c33582c905962ad425e854b038600540ed4ac7838a2a5a55ac2c7059607a40ee8aa3838a2a3a544c0f114cb071454540f181e2289e2838b9c81e303c458d4735805a0cac36587010e820e141bb873481e32e1c4f9832b01e21d024f9c02b09e20cac02582cb058a1c0c37e86a70d2601bc28980c50b02088a078c02b01e22f3c1c283770e6a1c5c12681e916911cd6278832b00961b1436586c70d1e1a94349873500e201bc28981890162160c74846a18e2e) (ReplayFast.packedGroup 6 0x381a564c32706462e3255bcab715222b22571cbbf08a62f72484c90918c12b7e249849509e613c456f4ae183ea079c5ab474186621d0256fcbaf1c8e2d0a56cc5d50e892b5e29f81e095ab0c7c2264acf89e613c45808e4716291af635e80ca878f1a341e386c2958f124c24a84f309e22b9c7238af0958b123c249844c9587124c24a84f309e22cdc7238b9a862f124c24a8316957f3a140654ab98926125427984f1166a391c5c24ab5950a2e2a559c493092a2cfc7238ba6955f124c24a8b451c8e2eca074c493092203a2556c493092a13cc2788b411c8e2eaa555cd890b112aa658e81f116e9020e2298082954f16ac0738265047d0e4e1c989be95472a9c2478493154629d2553c48f09262a82535c43314d50e561ca8e06954b010c2758f0a9547109c53e4aa1887e316254dc0551c292a5e1ce8e4e87330e6454ac4eb1ca12a462488495012e15241b84a8b8b5608fa543c38d14bb124424a836b06d2003425a870493c7124c2488a6491db039c085477585060a1411881bf099d15960598564862f0cfc18b40ff9c3e03fa3afc6751c321d466c4858a8be32b6452e8ad30bf229745698a8713c617c456c88ed09aa1dd43a8870105da0dcc4df875f0c6e2b524f1c3d9150a2b422f8ca5d15a62b6457083ed0be2278a074c0e907a9278e47684d50eea1d4438089e305e12a1e56c8a5d155a00dc47684d515a60fbc17886fd0d261dd42fc8ad294bb2b6447684d5150e2ab401b8a8b14b92a1e543817502fa18dc0ae4a87950a2b4456c88ed09aa123c2498ae113c60f941788a870df92a1624984911509297652e82f095170fe41f38ae115a22a262d48e2e950f1a4c53d8774950b03a41e74a7b8bda113a532c2e31c1d297637e86930eea289e2f68e3293e72b147238ab293c700e455849bf892212544c2c53d06d123b62498495063e0cc41918a87158a0c5e02a83168eeb135424984951de62b147238ab309e6145418f8331062e0154543475f86ea0e0c56447578cfe120c25147538d061842309c67d0c25144e48485128e9705b4731472789f60c6238bc6630b351c262298a5c8db714fc2b046c9840638c21b6c53d06d91b064a1843f14bd1ad62a4836e8d4f11442ee844c84a3094464046a18c4618ea34dc69b0d811a4636886908d2b0c841c282ee8c33196c32985f78b9a18ea2e1c095012e0aca2dfc5e91d99116e18a831d00aa0d521e4c2651b0109860d781b5049b1b4436342398cf2127a0e9c4e1020b00e40d741018dca1b12041c0e10b460f22036cb73163601b41338b6300020b1c16482c5049a09c44c282b7130d01b60368b1a80df048c1988e3e80db01b427084db157e2e4404181d280db3c1c16382c9047201bc5c3803900da04145678aab01be0f9c1308adf0b56090412d800f002e06bc36586b50e0204041788123063e01f45424261970e01bc11c806d020a2aac7838acf00720982082c10508b50a86007801b01550416783810507ce2f02082c0391e0e0a8413181af0d961ad43808ddf05e20dcc18f8ddd020a048c550859d807601f42b5c01501550a8601c82a104b6153e0d786cb0d6a040a22dcafb15d203c40f98afc80db01bc5798001018a2e1c01c82391e0e096c0d786cb0d4a01b422d854f07ce034c550454f800200e4062825b035e1b2c352806d0d6a153a150c0db0541153e12d803901a63c1c6ed8aa08a6f0a4c14d89e288b7000401c80c504b606bc36586a500da2b5c0e58a8484c3098c0d7859f07d21a52036c049024601b2078c2cb058a1654111406f80de13141308abf16da116c078426185920b1c4df824300720984288cf150ed5141e148829b11d9116e16382cb15110bee00081b103990986164806f0b3a371c17d8bd304c22dca17dc2c91b8e3c1c5e083e517a508e678382c705922e1c01c82391b8e01bc4df859d04861c5c364874b17822f4c1f285f30b7908e65798b8704720bea1b0c59f0b7d0bee01c87171e0e2f0436586b501be0f9c0814239858e0b241218263047616ac5e9409d872e37da041c2c7059614fc544400196362ce4000803900560d8455340019672020c22d809d16360bec26b800106e62f3c5b18b510472079c1218acb0e2e0e740e286cb170e2a74380833105dd116e58d8b3903d2020c5a8409d96362ce4041809d1596079c5a8409d9636027459c808300020e745e781e916a10d8658d800116720d8422d839d07222be454d43619672020c58d81e71545027659c81c506c22e1c59c8b1b05f6135c00083730a0e02741778a9d0e061b3459c808306c22c6c17d84d70a0e27cc38b8b4d0a9e07a4350445b9672071454243619672071458d802b15390bee17d8bca86b719ac32c8ef0861313c428942d5835e3a2417740019672071c00042a393ba0a4c51142a181be0b1c1648f07048216ac5ef409d86460cc454b4083858e0b24165800983ba3c5c0ed400180120004029c05309ae13545874053971e1384594400180022f2a001c5c90c15000659c800900020a84041854f0006027416a8039035e1b2c36387010d26014c3af83e505450c1e38a8726854716dc28382a309e22e84783826885470cc42f98c6080a7020c2a78001007206bc363869305920b2c5a782a300a6070c25984bd060e16042b042a38b6e141c54b87750b75027659c8009054602740d742a39672)))) (q (q (ReplayFast.packedGroup 6 0x206a252c4f709f219b2239c4e71bad118e0cc84a48797189409e83cb08f6118a225c54106e10fde27f831887e319ac33184930236105402cc059030d0fa60de828482b3042c0ac43c5832a02dc0c3426384c60f141f4832b1af10f161e28c0884c7098c1e28c0484c70fa46b3425184a2093c1318d2e84a3094464943e986620c946c743c5983e0c8c60843c18b5e08fa1d7c4950172061a1bbc7d10fa6133a041c37508a6020c23987310e390cde45f842711990c2e0c9818b12c90bc669389651a4e108454042d78ace02c437a86f30d5e1bb43aa8e79019509ae2ba84ce834f02bc4eb8e18834302c42b383ae824f022c0f041258c4608b4158817704fd03fe0cb82d081f70f741f883ef01f62e5a037c41b08ae3a6424d402985223a72002c0df000a2a24092806f1e1e2b9c5e480291786114c5da40299786124c24883ff07ae29c2002c06f0602142c002802915ea2a1459d80ff038a0d4207fc6650a16195c3088ac9178e124c2fc8a5707fe2f0a014c029038a2cea014c029000a01bc5648301091e124c285835101fe0494527842714a104960028bc681ff001403783010a160d440148ac9127503ee5448b8a800f00d42a74005800e2e2403780fb065603fc0148005163903fe03780fb0656142c38d8bd1163a07cc5ba40fb9dd22a7a003c00701bf2aa456640718ace273a003c06f06461354544800700e200a401b82f10e061b3407f8b2080e31354247849315ea2a145908af301bd001e03783230a16001c07d871b165a01c412a8b7e81f7001c01b806f0646135401482f10dfe1ccc38186b70922049404e8ddb0c6e096c07d412580de0c8c26a803700520bc438186cd01fe2cb207dcb19164e114c1ba847280e30c8c26a848f0926142c38d80df1659001e0378007163a0c8c26a802d00720bc437e8693144e1452003c06f00520f7c57a8071000e04940aa825516f101c601c8124800f0f7c19184d505ae00b424880fb024e1a3c03886c3000e06840d3830b16120efc132881280e31354249849107820f142d189cb04ca01c458441278d8a06bc092c155164d03ee26a852f0a622bbc58c8071944e16ea014c07104b603ec544807109ae01bc247849300520fbc1f380df17ad00a60148b8881f701c401480f70926124407d8b9704c60fa45c582e31c1e2e5c32b86650a1609ac305873481f701c426b802901ee01bc247849309220fe41f78e3b17ca0b8c7078b6b049e037e53d85ba80e300a4285807101be2e5c1f88afb1719037e1fc83ef15f62f92038c07115122c82038c02907ce2c42014c029096e38bc2768bc307d22f52014c0291dce2f1c1f883dd17862a245ea402980de037c17f8a9f01ee00a45438b1d00960cac16b84d701f601c435186c701ff096c0d740fb89ae0684016812501f603e40d786c50d8e1a3434985150bda38cc5dc808115a5037e07f80df179103fe5448bc907ee2f5206fc3e3178501be24a84931676391c5cf400589ae096c77b800509a100b627784f309e200b42f88a9b153100b601681270832195c332850b0c2204ac2fc8956805b13c4279806f0306124c332849506ee2abc0168af51576091c54c8e47050a371c599402d824613c42798377155e2acc19b8ab9066200b42568a890e020f9c06f80ff05e10cde277833715310dde037825d15750cde2498495066e0c52093c4f109e60ddc5578a89024e1c041ec8ab886ef13c427983db07e20ddc380412789e213cc544870107ae2aa45568f0f13e501be27884f300de2acc55489f3024e1c0422583d707b20f6c5568ab91e1e2aba225c4f309e2142c0378ab30bf2199432b86111546255a093c12706ef2a1457a412780de13c42798ab3024e199428586570c2217e424789650926257420d895680df13cc27884ad091e124c54689e3089617c41bb8701089a2b0c06f83e700dd1c062498495167a391c5d1437786ee2bd2225ca8d13c613c418b8ba306ee2b1c5808adf095a123c249850b08962ae458186cb0e022b541784b0395be12b40d78aba88970d1432b86651dd2182c2254b0189e213cc1f383e915723ba45574adf806a2aea546c377158e2a3454cc4f1173d2a3627984ad09de124c24884951c8e0c5470a831716662a3418f8337002e03740918ab91c7e0f9c1e78b3c8be3124c24a8a991c8e2a321bbc4f309e2142c07b8abb155227cc24784931602113418f85f115be0ddc01c802b15720cdc7718a9886ef0c7c27884ad035e1b2c380837715872ae419b8b9e86ef12b4248849505de0dcc1bb8e0715852c062858afb8cae123c24986650c16113a4f9c493092a27ca567c0e70082042a2dcc0390b712aee2498495159d1c6e57a8aa9179a12445428abb16422ac404e8a970c6e2c645888b2709aa0dd41ef82ed0df61c6c0418afb16112bf604581de95f72bd46e38aa715522ac432f818302fa199414282b30df314fc37c4af3950a09545bb4abb957617c457a8aa915e60104121810b01ce2be6123825516b92aee2f88af51552011454b82430216091c0738aba95e30f7c1ba87088be32f3426b8af5150a2aa42488af1007217c40d7809d0d961c0417782f10c6e2be41ef8bc895e32bd45548afb15e22b0257dca9717112be65ec8375176d2bce2f88ac095e32bd45548a9715992bbe2488495011a0dc2574c0431b7d2b9e24884950722) (ReplayFast.packedGroup 6 0x28344b349958aa237124aec1d10ac913de27b8922926f2a3428787509247065406c491d92ba2d1c529842114ad239e32e8655162d1df633184ff15a62cfa27bc21f0426086c018866b0cba19a432a80d515f639b427b8b3516a62cdc6eb84510d6e02940508eb30c7e11a40a681871b6e36d459f877d11ce248c71c82b7123a0a6c50a492393da2c4c52c48e7943628842a88da689ef087c47385cd0b8a13dc185826a91cf00c4579402980522ca44734837926e20da3a0c9db051e248a35bc7410d6e24fc4a9843512c91ef63de8932921f0a4414d890e926f2d5414d8ac68e672a046c48586861706a40e6403186163984109821f169e00c410d854d0cba19542b18663032a029c2428edb0c7a2fc406c85c900f63af439987c505262c8a277c4ef148d1ef6218892c8e6724dc5248a47031a27cc2c2430b8a72087c2b084e309d6173439980310426086c736830b00f611443de85f3145a288c56f8a388f7b1adc3a089328b0b19d46e244ef92660a4c4f3431b814e12143a58eda8617065432e8655096612e425d85cd09c609b40e6863d04d2041c0a58ae704ee015a018c195043e084c10d85390cba19543318b4f0062029c242855f1db62fc465b80d90c7a1dd475e85c900a227ac3ee405185360a443de40318426087c5a781951cda14e42a682430cba19542b084bb166a1ccc2e684eb09c618f41368155020e2b9c7088051038a01ec32e86550c7a11a4259866308a20c2c4eb8995063617cc6318da519aa2acc27780311d410c2e22885630b0a0c2c50588e71c361d0463181f119a916162c2818b032600a448b4b5783262d0633c84a11bea386a53aca75084e255a504c5c90c19258e504828f12c52ca614d8916962717b40144aef9652254a3bacb010ee9161614d82910b092a0e7218b131c55282e37a86f30e7e1d5411c89a51505161648689170b0a24624d2c6770b110d4616f82dd06a1242e16f82dd0699050e0a1824091cf00a45054837906e1f7a3b3c90b1ae21d9c1c383831ae51df6214877c91c701340da48e1861a105a46ec46f15dd17ce6d485f31b49016e0c984a080af19ac334805b00ae070a46dc9a5124d03ce07983d291a7234c46d88e70532235a46dc295052e236a469c1f911ba0a6c46948d591c6235414d829311c1238e47388db051e238a35bc7410d6e110421c8a50934b0a644d247d39682306a3e5c7cd0f961f243e98dc10fa90c26191830896ab2b1c14887be906f21cc147883693d721c41478834828719ac33480eb13d504fe0a1813e96a7130c264857e969f0b7c5a7431d89fe0c725a8c5ab04792d3e1708b11169b02e41da4b2f92320a4449a4a0d941a3c0202dc05b165d2d2e1f48ed0968f10e42168a4e92bb24ec49e841f128110a6214842b088210dc53a44298852255c20e895c968b306c6ba83251b192d0e60d8d75066236925a0c123191d13de27284f6967f13fc18a4b3589662cd24cacec1132923ee14d829711f52cf614b89ee967336546ba8d9f15e2368a59bc66b0cba19a432a84a509ee2cd625a857e962313045884b2f8cd619743348655165d02260448087030d2cce2a181de8127024c0c34b2f8a0a070a594c42512a12c9e1168e2b02ee0a0a35bc6b714fa10dc52c4b25887e10e451a4b2396022082563c7c710470a4c411433580d60cd222dc45b06951c2e5638416866b0c0c08884371cfa1c4c35d870b0e4a04b419a83e708012c7e18184a1138239f258bc4830c7d2bbe246868b0c362bba58ac29503f12c3e09d8b0e9627050c0ef4b11898e15fa587c65d1d562bec0ab419d88920672207c30d081d0c1e1838dee960704ec11682b0960306a40d6828095f7150c57e4af38cba195431d4aef8e561d22573c66b0cd2052c08480b5030d13de27b852c8af314e42b0426b8af209aa56fc2e71ae92b5664b83d9191508c60db823105012b4e209840f02360c62564c2e305be103a563c1ad05c616d42674ac38a56184255dc2310505045e20a8117081d2ae604781de956736946ba83231b191c4634587110d452abe173838a955b11f47334aa98ce21282551c11d050d044e089840284a3094466d8c7504a632ca54dc6550cc6182a54cc3bf0805283614d828f14190ebe0ca83ae822f045c1e94159803604e40ac445f845a38aa0a0c46508be05047134a8d8cea1282543c46f147d2a0633a84988b0b143c2c2477d98b61df22c2c43b0b0929ee01c82f2944f373408f49f3887a10fc51145858cea161425049eb81de061a4ebc11d0509272e00b807c919b0c9468948bf887a3b5240dc16f1ba517de32e86550bed04fe09f891a885310a421a89509027014420b47d1926e291c2198a388efb30845f68c0c8e831adc75a47358ce2063421f84a08e03003438047338caa198c2e585250c151cc618184048e4f039c11e43d581da0f5238ec1b705090d061a080550e4d161639e87550b091c0e04580aa8e03005403e46ff832a055a289c05506310bbe28982ee8dfb024c0ef469583123a1a041c3df010501be235806e806700cc34a45bb89aa16ea361c18f1ced0596212816485e3390417841a78322069a309c2c70c251ade21f8ebe8d4702cc74f468b826a3a022f8c1911c15153e243868a87d304641f4436588f60d92298c0b90ef914be24889ea89df13c42798cf489a313543a044ad88d6)) (q (ReplayFast.packedGroup 6 0x394c7554aa982ee04ec5458b46954704dc083815a8b6316c41e649c189d2158249ac6350c5e19b23b3c18d032624d229dc5610ecd14e629c853b0cd926ce12e82551ac1241e33d861089e713cc483828f051626ca4c9ccc919ba0f9c63c45a98b520f4a496c6630caa184248cc5c10b8e133a483c907051224d2279c99312320a544f444d596a631a41f28c6e8563151c15842ef89aa13cc17749098cfe11fc25147079b2a0de463146bf9d9e24b22dcc4e10b7114ce3bb8de089a302c42118def138229d2258ca2119710cc60c88aa8861b17a455142db8662242426841a5861a2ca2024c0491e2501fe02584f105b6009c26981a500fe14cc25886bf0e0e1a5c1e18ef48a93025c2a481de96db16b41e9472d8dea1bb42b380b11d1602c437a86f30d5e1d540648ecb013615341d2471589263a9a2d7c5af048111661ac861b026a1a2c22c872d02ce1c541d64287823a17a40db828696d7373408540c7818e059c0664b6988da0d6422c49a3831e02c44d181a088b3127c74c845896cf188c70e4b639bfa1a8a5b0c13d117211f46fc815b02ba02361cb808c8127076c047809296bf15a433a875114e92c5633a8ea314e923f642b8855004508a61148b15129508a614b829b11f90386070822896b714f41b74b598a3a14942674a27944e061a1d4c3a106e20ea25aac0f31dbe09a25a9c3d907da31aa296c4bd096a14b2375c1ab0dd52d3e2938752968f177c1414ad5845e09fa348cebb02ad06ce34881b291b3236464d8d8507ce36c246ccad507de0f746bf45118316063c46c436189be14441b04acf9be204ec6c18acf02b51c8e3958722948b0b2c2bd866c93cb15742cd46258cfa166a232c62516461192498cde101e6376248ac93105360a4448a493192620a4c4f2470586961c141a9496392c6291259fc2d104452c8e17084e916452cde2d385a90b4a06042094b3587660ed4331817f082d051e0a38e7a8c4f05e41da46258c4a189c2674b2981720ee2592c0451b7d178627c85e1099d1c1601f8704964714f42674b178b2219b22cec0d30b390236046804101552c4e1cb85a3811a02aa114c5a304512c3e2e085c704d52bce16485df0cd91ad604b86b495df1774305401180220074055402f805e070a466c33111992b9e6838d0f0656300a56fc5e5082916b62d885ad0cd9169e2d385a50cd92b4e0838109017d2b1e0c78abb856e0b3a556c6f50e7e3b52555c5db0bb2133a353c6a70c152a8629f81268d0f1a1c07f4a7d8d0639242ec85c10c151ace11180c30afa1aca53ac6751da929661868e9294af19bc76a873b0e7a1dbc3aa85fb0c9a162a507c1090152057a1b8c53d06e12676281866c926f0e941d086ef89d636fa375c1a9041d1ace1db8c71041d06be0c7867705ae0b3a07ec035035e1acc07e46dd8b520f3236cc6d905760adc4ce46d9941e26aa290c567127d145e0588e5484c30a541478260855719bc49b41698a42145c6fd4163856e074433b856902c607fc0b381691cb5058e36e8e010dd61bbc15581631cb114662b286d90dda1b8226cc5190a4637ea002c005179900ce26c803282cb11ac0b249d78bc62aea118c5e304610676342819c9173188455648138bd2275a1b2c62706c90f1e16d83c68faf015440946698cd22a32212c63704d90bc61788a5714ea29f219bc425066e1f72212c4250fae10b445c4425887e10941bb4a5795422bba4f5c8e713d529365268d67064e35e2526c32d0642363a525c76d190e0fbc1ec8c98949311f471a45f78efa29242fb81eb185a0f946194a4983e2079461f83e5188928860f38d0085ab138401c82d4942b30940f58c9e8efb1df40f281f11871225644a8a14943719d45558a80927319d46dd858891cf239c0f48e7491cf24e4615489591ce225250acd1f18da079c672493f927e3962505c5c908a124fe6e789a48efb328c0f58c268ed307c40f28c348bef32bc65183e5195111766ea836c87ef066c71443f194aa108449f43158cba195431d85f70b8a361a0a1c31507ee1df43b4845d07e100c6018865d0caa050c31f49f383ea24e60f78ca6828712140a1491d809200aa473c1e91881225661781ef195500ae0158deb035d1f460f28d5e8ed30fdc3be801707a50fe601b83f90ed103ce2da80f28853292c49c843914990ec6214891c828700c41d881428cd319d43a843b18caa19742e4863a8287087c1098b4f043e084c0a1817902e205fc05c80cf16a62fc40ab810715cd0c7632e86550c7d0be614989e08287084c10d80310cd6197433486550cc60c740e2807300ee01ec06980d711ce2bcc6fc87d10c7e17dc22886b705f217145058143112a041c0a58187023e045c27f8513076209ac4f9885494172c041408ebd04ca055a44acaf30b8a17dc32a865d0c7e37e433586690cc6050c083814b030e047c08b84ff0a260ec413589f3121e22524f9ce091b35050e32e86550c76099c2e2814293bf0a4c4ef499593e629a227bc67513290c7647384f70062197432a863b0c7e17dc2e2819501b2065410f82130cd619a478780a5014205540a6818714162d4c6db844f069a017418e4a0b84d606b413347d1961e09946f847bd8fa22c943de49f3929210e452f49ed93d6312c0fa8cb893d7319c6ab81eb1a31276e6318d1703ce3352473c03111cd0f3e07683ce92cf) (q (ReplayFast.packedGroup 6 0x338a070c2df05c61b3c37287c701c23642138c02b04e2071442f81cb19f504061718ca119f213840708101020910ee01582dd0da209c421d46d185ba0b8c6be82df1ad200ac07086e70da21f1c21d48638bbe0a0242fc2dd05be328467985bb19ed216e6a283231ab9214e16888368e0f0b7416f834a88770714679402b85ba0b7c5a282df10a6090c21d8c1b19aa363427082d506e6007c00982e1009600ac06280ab0e0d10ee42982e305ba35f41708d6f1216007c263885b010214643f7821d0436077c441879f1a16074421d8453033e34f444081eb034d216e485885f051e0a6c412885b1109217e48587c890b7177c3ea48578bbe2d3a429c90b1012214c10e885a90a7242c404885710a6020242bc90b1012215c3cf821b10b7214c28c485792161fbc44180c504461f240c48b151c262202429c2950f9120ee2b4856710471fcc42288888fdb15a42b388ab108a200a3eac67b14111f1e27a88e287cf32741f38db28f5b196c31d479d890a0e7a3c2c21d0a311dbe10d85188eb7007c26381df1d6517ee23687108a3317ec0108019003e004c39a851911fa1d4610b801f05ba121423cc0a70751085e23c82168e6b0b7c1708b4c8a330b8c28c852f10cd1466736885b10d602043f6846d06b21c4441d8eb3039e14622fdc081044600640098021003e17ec47e84850032004c010801f0bf623f4346c55d0ae517ee2fd8e6d0d1a21aa34ac41914951a363ce819101021fb417082e3013e3a6c59486ab03a21c3c41d86a3151519be0c880c88bf7134442d457385ba0b841cf44d185be0b842b9447780f60d3a040c21301010e9e16e82e1014e12141d344438faa051c3e1443b85c20b8c41e814710fd101641885bf11750f0e3ca85bf0f590d4639a878a85cf1d4424c42ab8556233c33a88d0855719bc33888ca8103084404041b38ace161207cc5dd1591020610a808110ae03e442981b305ce217a07cc0f90102215c422885b10de159c3ce82ab06a21d8475c435181621bb4732835910ce0c1623b8216855719bc43984490ead06ce42b886f0972131c16e85610aa235ea07cc08110ae1e74422885b10de0b74435867501f2154472e40f98f3a06442b3885301f221cc21d82aa81f31e7442984d110c619d42b3801905ba004c2ee8ac900fa1f1c20c806b0d2a273c1bc8c08810321bc422885b0f3a2ab40d98b5310d619d40c8806306e6159c3c282d305ba0b8418f84050bda14ac1a88419088e12846e289cf10c61f1c42f873b0e6e1cf42a6806500ce1c7c38786ad0eaa0684762858b060a026c04084d30a2a0b6c1d3874d08d21a3407c83c307f51016439886b0cea06442b380b105ba0b7c17187c70e6a1cf435687550b1626d422785bf104506ce031884510b621bc2b380b10f0a07ec16982dd05be2dbc5a9890b069e106422484430a161f1c439885f10c60194033866f0222174c2c5875b0ec21c943b786af0dda101476985fb0192399418283c3106e0f9404081b3036e33c25a9c85300d61f1a556c86f0032004c55686750cde21ac4398b5300fa11244844aad8f3a21bc422885b0ace02c416e82e1155a21ac5b7847f01961abc3b08b730b112ab6554886701622ab25a9c47f16a511162ee844515912dbe0c487c696a70b741718c09183230741ef885e955b064406586ad0e7a3864235885e95530b8445c48458afa2112545c14710cd211616f82e101860eea321c17702de056a29dc4611ac634140f48cbc88c311843218ce888c307940f98d20842f04f4230410f9516085c087813d115e14ec3d482dd05c20e84445846d013e3192358c2dd05c20e8229dc217021e04f4457813b108a14ec10d885e8a770b741708e250fee08641d084b9098e0b74170853b1115085e087813d115e04ec42281791cda22c410b885f0d621ea4053888b08da0adc6aa46b18cf2026c55482b70b65085e73688b10136043c09d884505be0b8455687a90d62085c3fb81d11652226c2b9c57307652ca67628e830ac91ac60878179155a1ea45548e6d1162064404d813d115e0b7416f82e1116619d41da889b1b2e159c445839f0a9a1ac2556ce6d1162043c09e88af0972131c11080a71166222c2b0855108da36aa554c2df05c202bc0588aa8821f043c545ce6d1161043e3e7810f108a3b3c5b7885e821f043c767885e821f118445787cf165219e4087846d11163b6c3d48aad158d043e33c8461115e186c09a82bf1516203c3e78b29031a043c5a98489093a1cdc3a187290d321bdc7398b7900622b1c3d44b29887e109c5ba88b50bba22b2087c2df05c6043c0888b2896f30b7c17080ad0776226c05883590f52029c4454b758832109c56488ac96e715341cf4b6f96a62a2c40784c705360a3c45a882b0bbe08b414082ad036e2bf25a9ca8b101e05740cb885f16a62dbc4224b47845a2d1a5b7c7cf08be0a3c4154b5382ba0664458819710be19e40ca87a91516203c3e78cb705be0b8c5a98ac70dea1cfc5b788b50cf618f432d8417115a109c76a4b6f8dea1cfc33c843f1da92d4e2e4829b11692ca641585bf11592aa644d8dc90fed2a2e54588b505321f3a545ca8b10560a2c3e74a8b8486132c0108aa9047e188c12180210026042c5454aa98042004c085815b02de2d1a545c5df0cf6057c12180210c7a18fc554815b02de0a145a381b71516) (ReplayFast.packedGroup 6 0x146415b8e8e821b043c02d810d02ca1e120d3c7691429059e0c88331013e3b1a0b2c1a701f2322439b872902ca1a2c268816682cb012c16f82e31116059444685bf0522209a0d3c46b08da222a0b3c04b113605940d3410f821a016c448810f009619cc458846f09a22294345835d0e5e15b437b87fd158e1f7a087c891116211bc04087fd09a21c44452410d8d1a016a03fc2dd05c21e7202dc04b05be0b8417182ab00fe016c45988cb118a059445e85bf1066043414880810ffe15b459a88a8821b0b7c1718165117a16fc41985d50c36121c23582bf05c21d1439b854f03222cd43a887b680b701fc15580f9021a230c02d88a1108a1cd43fd88850f5d016e0878e010ace059c07c805b0e861bdc0c98aba82cf02043fd80b31cad043e2b380f90e6e1d6453a82170f5d043615582bf0096122430d810d080a1b943a2864f0eb21b7c08783731036229416e82e1073e15347654113877e044a087c8450e6a1ff44db87b2821b0aac025810d02ce1cd408785670ad2226c3fa81650102069e148886a821f069c242810e834f0aac08681670c36122415f804b01f20b7c171816508d6126439b87450baa069c285850f043221cc2df887c84330b7416f8476834f03e417341678c36122415f804b0f5205941e185d502ce1d1439b835082cf159c2b487a5108a1e3a086c1350c36122415f804b01f2064453a8737021a174c0378166821b03e453a87370912012c16f82e3021a22b42df882b0baa059e3a285670ad21fdc44d410d81f229d439b848908d604340b385d50e8a159c2b4889d108a1fe20b3c0f914ea1cdc10c87450bde1d7a086c0f914ea1d0c39b819105be0b8c0b382190e8a174420b810d0d5202bc05881a68433159c2b481a790d62114433416781f229d439b85d50e8a159c2b4816705be0b841718b350fe901fe15582bf00960b7c171835f00fe222c44888931076223c3d08165090e11ac30d8e19078e223203fc04b05be0b8417182db043201fc45988cb118a059459a88bc80ff0b6c10c884505560afc025807f0912186c0d3840511621ff437287b30c9e1d2423780af0d5a1d5439585891ce60dfc06481890fb1069e30d8489108a0aac15f804b01f20b7c170846d09321cfc0d383b30e8d069e2e985d510ce1a741e1407f857e012c07c82dd05be0b8417188af11861fec22c87af08e2121c24c80af16be15a40c881a70e6e1cf449c8e010e8a1ab41bf838503fe185c0658d6500fe35b216dc2ab01f20b7416d808107f6159c1ae88af11861fec3d784710322273c0d389390136315216dc2ab01f20cac1ae88af118623143d784710932064c4e7873d12721ab416d43fb919623142fd87fe86bf1cd410c83fb06be11e4269c5670ada1ffa23cc2ab01f20d7445788c3118a11c4540873d0eaa3ae222cc2df05c6174c2ea882287f7123415582bf009603e416f82e311162244449883b111e0594235861b111a0f1c540435f8e6a086424682ab057e012c16f82e301020d7c4458891112620ec4478165032611ac30d888d0a9e0f1e2df873715b2209a1afc0810e6a086415580f906560d7446188c5032613da1aec35d08da11621aec2bf0096101446e88b08657192c2b388cb118a064c09a8b6884330aac15f804b01f2226c45288a91142121c0b2846b0c3621ac24c85d50e7e1d1c2b487f502cf0a44040404b80960cac428404b85c60b840a388c701f239b4467804b112e086446888b508e22a0439b870f0fda0d7445583591cca059c27b435d908a1d6a195c0f91cda233c02588970432234445a847115021cdc394832b05c222e4463868b08f1086617182190a5e231a10cce6d119e012c44b82df065614c445588b508e203e4110851919121cdc38786a304310cae3dc8e6d119e012c44b88b508e203e40c8849b0e7a1ab404f8e9b1006211476288aa85b70dfc76242178b1215341d3404b890a085a013c19308d6269476280b10342273c3af80cb09e20d741af84d3004e0cac02585150ee20b6c3a68123078e0fea23cc7351155085e73688cf042e1a3446880f9003e0b742b98a750f721cd423c45738ae61cf43aa854d0d1a23443f68e6d05561622346c4850d19086610c880291832094035879491773b3c28c48b7857e0b0c3f44889907a01ac3cc488583222c52439c8250a1e20ca437c56d163d101616f82e30ba61754202441f816202bc20f444385c20b8c221486b85be0b8c41485bf11390f0e16f82e30785219e16f82e30fca16fc3fc4823916e16fc41743b38ac60eca3abc6770b151b962b38569083f229442287fc81f3107c07c44d5816202bc411441f883e13543e4841d0f9d1356210842b10f5107e20f875708321352362c2dd05be14a41a5441f883e10b43e740f990ce1b94435841901f21b12372c4190dca219a3efc2190f651b1636287d908621f7a435c7cf10d610fc458486b883203e445a4867915a106426584b9098e13041bb8439086e230426a887c90bf0de46a7481b890a22423fbc8450fed1d5e3ef842111691b9e05683b489ab0b7416f84d48dcb2b2432982df05c6206c20846d18ad222a2362c41901f210e42198757119d1356295834a887707d465d42718486173a080c4d518ad03860708245048e32ea070c43b005609c407081c502010386138843b00560b7c0e580e10d8a1d340e98ccf1de6))))) (q (q (q (ReplayFast.packedGroup 6 0x1f402581b7042a016c0bb816f00d20b7c3d28303182101a608880810316211407c81050e4201a435686f3056e0b3c72c86450e6222a2034c081031603e406580cd013601a409686bb0e763b5c20f848302b90416040818b01f21ae4355812d019a01a607b809b02ad0196040818b057a211407c8019002601f401582df05c620f4412879f10f216fc24680b110fa019c034404d81f20064009807d0056009c16f82e3116e04bc2df8065009a20f43cf87ef10fa019c0c480af091601a608886bc809b019416f82e3025e16fc137801f004e131c0f180f90032004c03e802b00960b4c16e82e100d2181c0e38863020a2ff46058c05180e300c5fa8c0f0346013427a81b50b3e14d426f869a820b132c0138021047e090c16f8105182e2fec60081330f8d04162658027004208fc121804b0bda0b7c17184dd020a048c2de84af0b3e2ffc6098bf9009a06d4099c24d03a5048e26e80f900560b7c17183e505d611345ff8c1317f2067c02684f504c21462082c7650ed61b3c366810517e61f1c5fb406985be0b7400c801300fa098a032c0650f1e01ac3f7406580ca0064009807d00d201ac00f8027098e078c3cc81d1024504a632e863c8247071c16e82df119a2b9a034c0650362048409482df05c604bc2df8027116e03e400c801300fa00ac41e879f10fa02bc245806702d61b840e881fc80cf04d443f8305089901960908129009604bc16f82e30b7e09bc00f8027098e078c45b80f90032004c03e802b09960084431823f048601a4035806500ce20f43f7887d09160734303812310f60744098c2dd05be0b8c6888d0707ca3452091c0af0f0e012c2f680f905a6142c29388830ad22d7c44081230f8e1b5436986e9053a1d5c3b0816b026204cc34b412384021b840b58305026a21fa034c027009604bc431812304de007c26381e30f321e7c3c780690996008411f824305ba0b7c17181d1028e066463d8d111a0e2a9c68a8ca507ca0d820ccc243009617b416e87c7064a1b4c374829d056e33fa0a3c2dd05be33ac1928cec825f22ec01388b7051e207c46087950fca05b434f810f8316012c07c86ab0d5a1cf476b8831088a20b424581110d3204d4182882e804f0b841718147042e0a3c15a810f105e06643ca80270fca073c4188679025e230441288bf1b721a7a097c2e305c2051c417848903160af402580f90a5620ac256873b0e6e1c947008707088e20b408883bf0d32100c097864d03fd073e0878217051e0ad417182e1028e20bc0cc8027059a012c0e784490d8a088a0e7c217051e043c0258445105a066415f82b505c60b840a3882f004e006426081c305ba004c16f882500fa20ac1df8bff1826302c02684f505d60ba41308bf8804f21144148027042a20ca013c7950f06012c2f680f90cee159c0e788311daa273c39d87370e7a0d6438f870f0d5a1d54013882a839f1e542b386770912062c15e804b088a20b408882bf1346032c18186ab104a1c3c34c81cf075a174422a8744857f012c07c8063118211240154199842e0a3c08782e305c2051c41782b504261f940cc821f1065066639a88290316012c07c8199106211140ce882d104a04441818def0e261c941738400833319dc2b68dc5151a1cdc3a18e010dee15940f68e58821f085c14a810f06561e4439a87910426203416f82e30b7e20443c8818b009603e43f08199102e19e44378809043314ac10c41998f22012c2ef81cf10120b7c17185bf1022203418182e1028e2054730880b06b2362a087c04b056a085c14a818b057e066416d83ab018a012c2ef82df05c616fc07c80190026204410a8819021e19dc19887610b16142c19a806300fa032c0e786ad102e1cf476a4335836e0732198c04b01f21cfc3768a751bde205c0e7880883330afc02585df042e0a545938198839f1a142248ac283330b7c17185bf0316012c3f088110ada066433c8677102e206442b844910120cd4407419981f2073c2b286e10e7e3b5440b819909062b3a0e7c1cf1d6507fe65f81fe857f0ad410b8295057e0b8416f832b0fc22034313804b066205fc02d81b101f20d44370873f09a2206453a8e6d102d0d4665f81fc86630b8416f83b48657012c2ef8b26857f012c422832a856b085c14a828f00960ad442282bf016220a4195c2db10190afe10b828f052a0ad415f82130f290b9e1df882a857f085c1478295056a012c15f82db845a06dc43142bf842e0a3c14a82b504261e4215ac2e100960b7c0b685df056a2c9c3f0879101662d3440642b5815a012c00f84c705be0b8405780b10fc21fd45a3822d02ee0eec32e82b482db0b7c17087e5015e02cc3ca8b4d1051016e2ef82848097016c025829b1175016e3e7816d057e016c1df844282db0b6c02584cb0972007c26384c105be0b8c0b642db80b61f0a15fc05b0f86012c26584b9003e131c26082df05c60afc0b6c3770b7e1efc148883701021a04429816d03be364a15fc3fd1cda113c07c82e31b3d0aae16f82e3108e16fc40f42218cb618f210bc0810eb5059626986d10fe9043e40c85671019043662383751891016e5548e6d0096016c08688af118619c4087888f0aba13444508165074e1eba0b2c0f91daa1cdc3a18e010dee2b1c040895d0ff5043e33880f908e2043c3d7819102ce12843fd874301021bdc563410f8442) (ReplayFast.packedGroup 6 0x1182037c0e1026a0194098812d03a239b44348191090e02bc16181ad035206ac42a806f061a2084008809f034e274c1398c3680df39b4434886100de2172098c12d01c20adc3cd40e1810208740d681ab1c8603844278839057601ac40240e1835a06ac72180e10f8104b610e808081c306b40d58e4305363b3c41c40819d9e0202065ce6d089d01ae0d685c904d10146028806b106902c670d821b1071020603281fb044501ae14782910fb901a60d681a9061a133425d84c90986218c19b406580d201ac058821304221e6c10a87b500ca03843cb406581021e8c2b386790326121c0d681a9056e0194747893f08d215340658793061a1eac21387888197032c056831d0dd5048e32e863e81970b040d681a90356348c680812d19dd02c6065806900d6020410a821110da21640588567032206ac099854d0aa2239c42a809b090a032409186ab0e1e04c2099c0b10ace19d40c8858912721d843768131875a0d5c45c8865022711ac42e40cb80d201ac098814702c606440408e8f08d2032c05686eb0ac6195432e893f0a9a18fa065c1910cf203147478e1b1682106409986f30eaa1bd43578469035639540658e950136018c44389eb11ce161c285833310ee0d541c788b9022611ac44f4163856e04c20a3c29f059a051c10a80f9016219e40d584b10b6504c6034806b0262038410a884a828f020410a88a6826319e40c88081035a04c47478e1b168210640998df1108104ce37987550dea1bb435784690ace145c0d785210e5a1de40d0858b070e018c180850b06a621d2098c08101c221040d5812f13aa07b40f98ca6825f06ac0f581f1194d01a6034806b0102228c10a88c90422084c43487b1025e0adc0708848825f063c2b381ab0a2e27cc49f412d854a0a9c13982750efd048e0d5853a824319f44f241138f4e1cb444c410f832624e207cc86d056e212a034c67f1cd601a2070c1ad03560ab415781790cba1baa034c06b042601ac0088215097613240d580688103030c2be86ea80ff1c8c22b406b80fe020425d84c900d6029c10f856080d701ac0d584b100d6312a03fc08100d601fc111878d0aba1fc400880cd813e312a059ca21189502060358cb900d602040f48d56810306ac680806b80fe1fac15b806b0fcd01fe03f87e30f761a1c149880080ff06b40d4828104fe194c040406b835a06ac7214067802605a42cc404b80261d2c0528eba805717fc302866c804f176c2844021990e1db434a83e6803f2d14010801f06423042010cc09003f0ca41978d668033175c08940138056031400f8027063e0084025801905ba004c16f87db00fa038200fc02b1cda009c45d818f01f20b7416f80671dae1cf43568755003e01fc2a685870a161214358809b019a018c131401f81f222ec76b873d0d5a063c5a080c50b0212e400f84c705ba004c17080ab0ac235ac41d84d50b0a07dc064406780421f62015c02b00421e2c182804b088a009c18f802105be0b8473087350f9501362b48b63134900ae01087d9117603e40c980650056084c00f84c703be3acc01087c2805700843c54027804e00ac10c804a805700843e4402780421f24025852b05ba0b7c1a78021004e1f6403180210f1600ac3ed819101f213443e680670cf21e12015c19101f20b7c170867514ea1cf403386ad0f9a1b9c0654027809614ac16e82df08920d2a010c02100d6013401380b3009603e40158735033a111400f84c705ba0b7c10981e3043e220c42688b3117a22a43ff830303a2098c303813081670084025821b0a320a3c0358735033a1a1424780270b0202cc41e882504262c443f78af30c2a058a059c02104261604010804b04361464147806b0e6a1114342848f01f22c4405986490c2a2bcc416882902da044418387308167008410d85190e6a009c087802100d6009c10d851903160a3c39a858102ca19dc09080b302c60aac6f787190e1e1b8c37b87590aca39640f6858882431cd42c081650fd20adc49f85511cc21fca087c84302c61fd2070c52704c501ae07c8021004e01ac070818d043614641478065103d01ae03580f9009a00ac16f82e30b7e1132070c02110620a3c3b7406b809614ac026806a80cb0adc5a0404d8042009c00f84c701a60134109821f0396078c0328e610972131c034c56113d5019602584b9098e0b7417089eb0ac20e8433d863715de1134307404d80f6008603481c503960134013804b099600847678519051e062c14a806510c6043c11f40658a32012c26580210482207c15b80e108920192070c04b0bda03e416e82df01c234a465a8d310b7634aa087c1cb009604162ef8002810305bc168406b85be0b741a74069809a0b7c16e804b0a560d3a001c67b0005019e0588abe80cb03e45a08830809b009c025801f098e0b7c17082e3009a02041478065024223042df81b7042a016c431817702fe08940f0820f0cba119c4448081031603e400c801300fa00ac03387b70cee0adc3d786f10551019e040818b057a211403588791106019c24680b10cee05ac37a8ac680cb02040c582bd108a0b7c171806500d20f0c08782ab10d616fc082410f81022114423889d042a22f433b82d7158d01a60328081108a01a43cc8843042a0c0c4d1884c80d30194040818b057a211403488290f2a0416058810f019501a642280190026)) (q (ReplayFast.packedGroup 6 0xb432b86650c22072401a83210256037c0128bc9176a2cec1c982bd1bda2f44566868f0df600ca095c48f092612545378a6b1299037e247849301be0bc207dc03505ca0ae41ec822481bf04ac01a8321083200b432b86650306037c2e48609039205d206fc419006a0b9432b866505720f6407d8a8915ee037c3084183800a123c2498275056a10cc4e64175806a2f5459d84dd1bda379c176412b892612441ac8959092612442478a7f086629c201ac02d004a2f245c4803f0e9e09bc01a8b8881bf037c09585c904e904ae2478493086e10cc2958a5481bf195c0ba82d1000a060c2498665138628c44a88265051e0a0c4fe4035804a2f2478780de805b2a7c01a802d0cae199414f8e32806b199432b802d0c1a123c2498226805b00b415f80de805b04ac1618bc7163a00140f78e33179a2bd42f6802d00690b0e2478493063e11345e3412b883204ac24784930cca0bc43ea8274858300142dc42bf804a05545e442bd804a2f24248849507290ae607d82b9172e2bfc1ec8a8517c10ae607d83ed07b62ad457642b5800a123c24989c71386109c13a42af87e20ab620d843312790aae50e8427124d0aa61cd8472854f294452784271275094e26e8252854b147c070429f8c16183424784930a56113213ac005091e124c47f890504e7106c480426f8cbe195c31d42578a560bc2002c00504e60a7c002c6650306095c1428275038e001212bc26f04ad09d612b8665030606c4142826f04ea0a7e12e8255170109d6137827396620964586426f9b8e2be458482451619094e12988f684af095c12d825515d5095e5728257161909ae14589e6849b074c2708e8914f5089e1788bc6844b2a245e14035806a3a820f7c6071c6505f6006801b021503a639e86ad0cdd0096234817502fa056c542802502ba026c76d865f0cae18fc2a683970aba0e740748491092a2ed45c48bc308a60f7c5368a7913aa23a2074c02502fa11a40ba815d0cbe195c31f839d072e056c542848f09222ed45c48bc308a60f7c53b402581d2123c112802504d626f207bc28f13e9009601284690cbe195c31c849109261b74012848f092208940748a67049a089c07b8a9115c22cb40f78b0481ef2b8c0fa80f6849b00942478491044a03a453384951c0e2b8c07b81f316e2114c5bb422795ba2ac456881e908a62ada012c22501d200946f8848f049a089c4fa424d830619941414227891e285c15c822716b9009613a824d154e009410a846902ea05f47598e5302b903de58c8453164103a611284911d9e09ac07b80e9044a124414a894708d6250a07bc225092203da114c229145a24a414c89a684d711a40ba817d04de056a07bca2908d62892074c9bb08d626e2012c469044a0934074826b0926009413a80f704e60a7670689450866296a07bc0f70cbe195c24784930c0e113418f871b0c7d09d6234865f0cae18f2012ca85044a11a432f8657091e124c2488495004a38cc5eb82730c722f944c283e10e122ee2139ca8517ae124424a8e4f171a2bc45dc89bf1522381c44a426f844a11a432f8657091e124c24884950c7e18f45428985152a17240128e33171a2f5c5788bb884d7197c32b848f1456252413589bd0c7a172414d8a6884d7123c14a894881d30934234865f0cae124424a8e1d130a098c31e80e91c9e2ed45e18af11711098e26284b70ac10936234817502fa056a112c225176a0dd45c4824d044a2ed41be8aa5159908964df822484c3002c2b5424d844a2f441bd8bb4844b124424a8e0714ba08945c98387158108961c0838315b908662cb8b16842f15542ad80e08423155c2af81988403177430641ff8a5207320fec47b01460d9c1d0405980ba01620f1c13b02b50306060802283a313fc4ce407f80fe0062009c0131231073e0098b58836b004c23241af802617820d3c0130d21068e0098e028343004c75d419f802613620cec01314f906660098aaa8327004c569418f802639fa0c5c013161d05b6009831482d7004c3ba413f802604fa0b4c0131d79059e0098b4a82cb004c13540b5802602d20b1c0131da105860098df2828f004c62f41438026361a09ac0130ee504ce0098e168263004c0b0412f802637ea096c0131b69044e0098db681f3004c48d40238026008a070c013099d03362498b36817f064c28840b9822a2b52040c01303f6019405f406b89fe050a02bc50100ad0046032801103a206ac0358d00802301940fd8081002202c67678222802308740588081035606b4721806b13da0044240884901361e5c03288390cf21b0a058c1ad0356390c040879700d6157400880cd107d02060d681ab1c86020473088490172212c33a80650ad2029c03588e70b121d8c37b80b081730204053806b035615744f64081835a06ac72180811cda2122040c065035a06ac721821f1096086c41c8569107e01ac0c98551127d01ae05c858100ca12ec26481ab01c20744035856112d901ae040806a81c301ac0708081814e0202070c0b90b0206b40d58e43097613242b0883f0aa206ac66c81e51a3102e603581ad0356390c05c821b01f102e610f806a810306ac09788df187901be05c86d680d7038415b8131025a0384040867d00ca39b443482b9100e01ac3e28871087e01bc0b3886510aa15746fc406f825a02047368869035601bc2ae84850226) (q (ReplayFast.packedGroup 6 0xa5c4b2421d8832087413a83cf0d6e183c3a988570bba0aac2e4843885570aac223843d084624ba21cc45308aa0acc21e84230512244a1e7c41904ea0d52157c3cf132a10cc218894a84eb149c29486b6835f0eac07081af04e9011e134804704d90a9e15782a6881707e4218843912090d862058360895f03ac11e41d983b2083a256c22501c111ee71889da88b71b6c2bc820e878307cc6a941ed83da0f040f981e91a0507b60f68ce48893010408380a3004510ee2a18547025510860758240883b10744a94403840e2cca0f6ccab03da32ea159c423087a2402077c0ef056509664d98cbb04b2339a1e1c0eb047d0b7e66a8c6303e2354a16ec2dd07860b7a1e2c9e7147e28ec03f8a12878707dc21d4381878a0f0c0fa81f719710c36271851b06190a761c0829d14c610844a443a388060e8a0bbc17708f50ede1db845a872b198c1ca40eb81d61122252cdd9067e16fa191c6670cb21842190c32106450f6e5a885ab01de03ac1ed823a89430d641b744958cf6182a1acc54106b1124e2e3813289230b242ef82d0866f19ec19b448f8cf618f21c2c2c907090ba60d082e8822f045c178448d80620b0a245c47d02bd05960b283b8891313a431882d10ac1121e243848919960df4613448986ea0de461844879852330c1c18cd288f705bc0ab40258abe00920d3c011034d11e62818dca88ef045473840598d02016210bc011042d11ce03c80750022008a217c5590aa600440704175836205d2087c567021d058e580816282db00440b642cf80220b3a126c24d1ae90ab621782ac88cf0a0c580812c831f2c040c7446592d2265c4d789b10bf626a2230c2991471116614b829512ad115e14a8940851b0a341448b3c84eb09d42094029805213ba135c26b08ab11544828289122d115614782951321114e4c48289052a243207bc0f71291112e1478a00889303bc01a4447926610ac51d42cf82860ed2076c0ed059d11162ee8906888711445e242d98cfa06c400081a905b110fe2138cb6864f0c9c06f442d8cfa18fa213c0a1014a008a08dc11b034502d600880b504d9107e1378ec8824719f4090855d0245106e0838109004510160ca80a701b105d600081748807166c3bd844a8803194432e859a816b042405a43ff986207ac65643fd83e2079462143ed9dfa0fb21fdc1a10581012e008804b02b50fe61e8802087e3267c4cc89a11b2e266a0f3cd05189e079c65e4027867e009a1f6cb0b157a079c5a4436d80360db21f3c32d17950c462f2831087c313ac78243db858e00d21eac6530e2d0f3e3608a60878f182c7748610878b319c66c81f11aad0b7e61782df18990f0e61581f318950f063e88d1e877f342466281e91af50b766af82dd19c90c5e27c85ea85b7378447c42d9837e0b62151c2a312822434148892685b3154c2ac812f07090a8e151828f053627ba0c2c2d9030a243c494418585b6061212fc3430741097618b825f04ba324a1ddc43f138d0ed62a580e08767138c2b043ad8bd2059a1d5c4fb15bd0e5632d8394874f2f9c1ba8bba87372ea41ba8b98834702840d143958a960d721c9c55f0aae0d721a8c01506a10e1e2998dd8805f05d4017438586ba037a1c0c29d14bd0dfe33d825286f728cc512846d146909ae4d8826b12650c9e38a85e501c10c861908cc1064e3332190c32d064233421bbc6a708a100b601686bf1462109c51a431186221422016c02d0866108451d418d831a235a1b3c01315350d860768e2685b70b6c4ef435f946e25541478a0286bb179c2f180e086b3151406f432399c633241918cce86a714fc07043518036047a155c2ab143d0a364ee828d14450d264bb828f11e50d061a08d41064e34d21a0c321065a351a19bc1990c1502d608380b4862b0c5469c43358b9219ec31d433182f20cae0b8815a8653196c328860a864b054c0a68034862f097c63a43159aaa0dd46a4430d833204ca183c63104dd0c1609d802e8607022405543018ea6183c2748198852728bc4f0829312550bb6073802281ab0354067803481eb05e40bf80f485d700c4099405180a221c43e2829310410ba604c802284bf096c12f8cda85cf2834597896685c728bc14789fa85c326b4480828f13190b7e0f982dd83e231b2127c24f1a59025604a836e85b70a3c14d89f685af293455942b7856e2d5a040c081041d0b4e0bc8e05196215d41dc40d781ae00d202cc6230c790016002805883a300140e84219800a0862033c00500cd00ae002802a85a3001429c42cf800a2db2161c00512690b060028a26857f00145b54093800a024a15ec0050b5d0ae60028a44856b00141e7429f800a0f02044c005011109d600285ac84df00142d3402f800a00ba129c00515e5089e00283c4844b001425241ef800a16620e4c0050c25061e0028eb082c300140b040ed800a03b20c1c0051bc505d6002850482670014099412b800a180a07dc0051b99037e002866c806b00140c34033800a16b41ea402d9266106c4974025800a06a431586310aae14140704005804a2f1c71985ed006600b41a48bcd062e2e7c01a80050b762c72019c025158a2f1a012c033004a0ffc5e18033004a00d4190800515122a144f18bd516ca2bd42d08253085a0fe2019c033179a00d419680fb163a0b0401a4033805a12541a08b9e804b123c24982f10832) (ReplayFast.packedGroup 6 0xc02048c09102c9001e26b80068307089c130416b83060b8a09bce8d04b902ee05d81d881f706b4176408f83560d4a03ac2c70609012e0ca804a80bf13a40da405988a60dea002c00505d2017c0478059071e0e740af8cb708c6088445c8b5508260bc416f405980be001417a839d05d2057c0be810b016604dc0738e2b15ad0016174805f01f609b413480e700b2023c07d826d00be004411182cb02d611240a7814900ea00141a6416b81f60ba402f83a10a7a09b413480e7011e004450781e716aa16d40fe819302d5079e174805f04da09a40738011045602ca0c9c4e3054903ee76780fa82d711cc1aa40fb811e0ba402f816b1212064c1dd80fb008209720c9c25903f20fcc258416b8446023c174805f12120dcc0b583bb05e203ec12e824b14b2102c00683a907961c9a0b5c3f304b2093202cc5570abe016207dc3bb04ba23b4125409784ba1c9c125408f80be157c04b867f08fe18f41108e6902de155c047816b0c3a03ea0c1c29b05f1044e1a4897c817b0c3c05e41079aee0b5466b40599c5205bc34082c500b204a4110816b0579040619583ff03cd025e767808f00be0ba422780970022283c0518113044609b416580110326060a04bc08f04d20ba40af8107196e2fc402f8a0f089e004411181010a7a157c0948221067a097c23981c5012e020219ec51f067a1c2a12fc223039a080c059410184be04040e6834507410ba6242805e82bb06840ae408f9cda023a161c1bb041d0a1e38e817f1d5108ae1d08c71012e1524314837100460c3c7494101840606e417440ef847a03bc11d408f9d9e113c264822280bf3b3c02f8351020204240838a95011e08ac1318269008e325475986db09c60d2c1aa8055026a088a115c221152a04247368b2704d20a1c1e882f10a5e2ce45898c7113b5023e02f808f06a2054423e814b0c5e18d40808a95020e04241318011045609a40238eb30db614fc35a84e306960d5402a8435026a05fc08f84790b1a12da047c35102aa11f41318101149218bc54a8e6d00be02145818dd905e2276c11186b515ae023c1cc83b681f7188c023405f9cda3b3c07d822100be0cfc1a8803d0202098c083844f08e60a1c1618e35082e32dc38183cf04d10b0e45c86210b86011a143c40b044503ee131835100be292422784a50c5e0cfc03a8101010a041c23e815502a211cc07d8b3501663bf429f808f0972102416182070afd03ee0428263130a170c07d86b281572b5c059405f86a20404767810900be138c36d80b30156021c1fc405f82020d44227810702123b3c54a826300220d3c14383130046011c02f81d51d650dd60f8877d03ca0dd461d43f98732088a1f3c53f15063a5a07dc03d0362070c0008269018603ec64a8134879f0a84759824086a309b40804095812a0d445ad439989c6071c22d43838a7e3a5c55c84af15050a1e0e681eb836e088a059c1eb098e02ca04ac095079e2d6a0adc3e70706271a080c10102b6094602082a10215056e7678e6d02022a9408083f904a2088c0fc8df115420a8413184b107320a1c1e9847d027a056a143c021089e0a1c47c439982e2054c094839887f304041508263047e3acc36d87030df2138c03c81cc82033b3c080432b87fa079a080c3f904460b2c08084830cfe314c195812904420b440be81e10733083c0db88f88203088c0808cb704421c7447c410187f2098c1cc847d1c6a0404264c8f9081706dc409410185e2113c12c81f9096208a4469809f02010eee20583bb11fd131e0f881e5187907ae6158ca703d632e21fcc3f91d9e23e21fcc15f090605dc1968ecf04ba07e411184b1036e09fc409845b089e13ac1fc446588ca07e2193c653064d130e2f985f50bf236ba260c4eb06a912ee1ae816a893306fc142446585320a6c475405f869e017c0e64099827202621e2c3c514690d061a0885b1a790ee600789ca817b02f41dc445d88ba34e41f28d50849b093466a432b89062fc2072c0e502bd01fe4b88979130201fc4bf42d387720b4c19543bb877607e21bccd3f06f23532074c0e909310fee08483fa88bb12ec6a140e5821603940ae433388ca269a196c17902e2055a060cb4301820cb41998c08818335e41978c1e817b02f406041298caa04a2110c65304410db622e898482830f34713836d028112ee42f8c5084e710cc13944b982a2052c01a44b78c5e0b0c0e8857e896323fc237c29b13550fce6d18da907e635d2229c45308e211ac51444578c4216c21c1c9c508da26e21bec37d070634da1f3c3e7137611ac4de44559c7a0d92229ca871455111e48b895f124201fc4ad443d9b4236b41f28d7687cf11c423789d0864f196c3318667064d0c0e5c383e71789025629e8094853325a44be829911dd09560a78302848b091412a8b0686cb0d941e580e0887304bc31d4435800a00d4047802288472e1c16a8b1a83d307a463e43c192ae1afc14b88fe86cf10dc21a894a85230a4429b8a05051e28e2148c9570d7e0a4448841ff9cda07fa145c98908a6249c14589dc83930d9c0e441ff83fe07321b3c0110ade15c41b340f781ee28aa0ffc52703fd087610e88fb08ae07e210ec8db144507fe0e6821d03fe16542288da7078233521e7c09100690aae183862b03a210ba13ac2ab079e09d449943cf85320a5452342ab83f226c414d890484eb)))) (q (q (ReplayFast.packedGroup 6 0x12820bdc00102f507de00082ea83eb00041ac41f1800212320f7c001061903b600080ec805f000401741838002060a06ac00101a900ce0008032804b000401241d1800207420f3c0010431019e000806683630004168419380020b020c0c001057d05e600082bc82e7000415a413380020a7a044c001011104ae00081ee821b000409940f1800204aa06fc00101bd00d6000803481bb0a9c06e8437085629ca06ec41d12b501b60008179040a0952024c00f046a119a01bc0dd049200da01fc001083d00e6243810106ea079c0864001800206c403681cd009200e401f83bd0cce01b432c83c708fe012435b8442807f01b40248039000206c43308659039a00fc17e86ef0c7101b603681731bfe01b45658b1b03ea03c45e741739dc200e2036c03909ce2ba4024c039009206041a18bc50cce0ce420a806c809305cc024800103620d6c06981cc82e701245528038809301240318dff1dde0124031852905f501260248a9c80db01b412b404980720d1c1a2806d0cb2199c1e3804880db196401c81731ba60d0c1a282fa807300e42a68193013607c458d40398072026c03681f1165501b60fb81f5161500e658d806d00722af40f98ada8327064c56541f183e20fb45be4193807201b2015c4e90326050c01541e9832e055a074c67501d1079e1be837881270cb404941d3992207a463a41c38142052409680d4825f038409782d10c7d06ae18081de834711f4079401d803a0cba0cdc03903cd03660b780d882c300e40b0418983960b5205fc189092e02fa0c8c07b080902ee2bb80ba802b087c00a41178832045a0bdc19503450576008815c827f19f415540d982fe0d82048c36f01220da200ac0150426388c74b401587ee00540d5817b027e03620bdc53f0426077206cc19102f6005404281cb0c1e01ec1f08213038a152406c82d706223c440378813006223e206cc21d08be0a8a00ac19102f614fc04283b30db6130427580c11c96074c06c874b0336183c0e682130d921d7400a81c308be08720e9c2131ca5064629f81ab032a3bf41098e530dfa077c74b8ab90dfe00d400a8df11b0605f4246822d08120fea0bdc17b00f613a429f86db01a618dc10981df0a92003449b418d840e0f9a0bdc4e90a7e06ac0bd8efd0c5618c411280e10b56084c1f3417b831a13a477e86db060e05ea0c6c4e90db63bf410383e70b5605ee01281cc8207104c20885030631033601d80d31625031601d85a2811b046413f405f803e0a2a029ceaf063a04ca01cc1550072198432c863c809306043338bc505e21adc19d84148073000477f8053007237443038b8716361384024824300be03140e5808d063e2474066408d8cb205cc22881550951017e02980391ba2072c16a8eee8093014c01c8607011900e601c8bc500a6060433380410396023477584fd0a56104c0aa8ed9049606341534039978a014c77f80010486017c295824b170e2c6c01c81d30d961a940e58049019b2a3c0f28a9280bf014c00881810cd619640bd86670206033420983ab1dbe055402f822682072f1432c81731ba60bc2029c28d063e0b2400081b102e60b140e6807b1dde014c5e283230956023412180290322040c69381fc832301ec7778011000206c40c0866b0cb205ec33380cd0322104c76f815500be0d6a046c2c9058a23e2029c00103620a340e6807b1dde160418f82c91b8e3ba419f8b8716360d6c01c808d00a6090c122825116f60dcc177405380a62c6c5c381d308461b1c3498155074e0c241cd428d800206c4335866700820a345e281cd01a600441dc8eef00fa042c02a82610a12120422684510fae172c1b28ede851b00040d881cd0832092c179824b051a0dcc2ce428d88460b24162832305190bce20c8302820719640b986671dd23c3c1e38bc5094e0bc201bc3f5006e040c70f82f2836b06d44c9425b836a096c1238c7f07b2320a180c203039903ae0758421060209dc044434988e2286a19ec61906b90cbe07081470175009e32e80271c410cae0aa826c86230b5c28980c080930cbc02440d78bbe1252068c0d101ad04c606f802b0c8e04c214cc41912620bc214bc46505320a5c14a88f283f30f040fc845908c107e623781f8861f04bc1da4305802219ec28e852508710326064866f03110c0601181bd0481073e2e081ce85a70b4c6cc42f58ca61eb2137c6330c5a09bc25640fd89b603f208fc2a1023d06e60dc82228413088c10481cc85db18e417682f485f3051c11142cb83c2076c25e8543059604ca17ac3290c710bb630f861d039d046e008811b196d0ba6331866b0252122418e408184460a8404041b585d20fbc0da42e9998e0f7463942e38cfa139431585530b1e0c1c25641a9836200040d4849285ab071c0ff42c78aa6156425d42b98a7a2702158c47b05b90a9610f896280bb101c02e425f890a057a12ec4850c81061e53084411285017602e811e812705dc0498177030d09662a4889484ab2ae41588092849b18b4095424b89da2c92115c011025e123a113c659103906360608eed003d02fe05f818c831302fc113818911c9089e05f818d126506462b88310828305041b6418d832206320fecb870b722c6a0f3c04104a907662f382b8817b002c00b80bc82eb05d40e141b587b231da003cc8f1b4a001c66a40f5841e03d404041938b2a) (q (ReplayFast.packedGroup 6 0x2142f54025802e2a5c0298edf013a00b400884e90c6e002473680330aae0e4c1938dc7089e0092019c017152e014c76f809d005a00342748637001239b436d819b1d662a9c0128409089d00966cf8da31b2a35d40418d2c802f014c0128017054e005c31b833100a6198c318819501d9005e019821b0066034c31b804b002e014c33180a1014a13a400680250db63acc0168631001239b401c824302662fba01cc213002e027403780110c6218dc552803904ce05e41d6844f167100e619983f1056e09d2019c00d004a13a436d86370c860cc42d28631001203fc111845b036e00e42e740258c6e0cc4029800d0b4a198c00884e90c62155c1c98025014e02a419380e10066016c0f18255024e03d459f405b8aae13a400883270b4a00241c983170c5607441ce8e6d032e113c16b834b054500ce53280331be2065c093827e80a7169433180110c6e22e42978b230a7a140c2f28eb702be0e5c169402d8012004401684e90aae0c9c73682f0805b00342d2801109d218dc36d8eb3005a140c591805317e2026405540538b4a0044274800d0db60024736805305e21adc2f4840d062600e4067817a8073066c1e78266805b18dc03284e9001a1b6c20c8663001239b415c86b7055e00e4016834c80a7169427480090b9d00b606981c500763b3c040400d8b4a198c00884e90aa604fc19380110496154c2ae821f09d218ac3188637001201940658705005a0ec4006402d802222e45b0814102e20592006c0910dba2ce2004c5c7001218ac008800d0aa606640f3400d8012004431586370b82171c2e4867b1cda003407880df0262094c76784450bb608440478b231d6603bc45c86dd00ca00b4029805f00b501965528a9502bd017e14e82e5062a1b641ec8d1b03ca337a02dcd3f19960794686405382b60164508828900a60fac1eb8d3a80a727c4500846d13fd00b6016815b1422356469e8d4b01063492016cd5b19c2079468e400d8012004431b85c10b8e1724009818b016206542bc80a704be3b6c072800d027a01141d440278022050a009c1fb00ca051a006c00d02b100262e085c70b9219ec00880090c463acc00985ff0c0e04c40e4814708062bec058817d032a024a009c67b00123ab42428eb31be2188c2e480130116054c6f2840301e2037c12981cd0bb60f6c1068074802700246f885c91d66188c0098dc702fa100c1bf4013801204ec37f81e90cf617047568eb30c4600442e3805b120e24b40cc81d70b3602c2004c0110b82171c7678013004e057c316805300be00b4004805b8bfa04ac17c82488013241c0e685df13d60c04004402d80a617247678013004e05dc73681cb038a111402d82dd005a019c06e82ad04ad019e0298e6d0b9219ec6fc8ecf0026009c0bb825f039611140e2805b1df60b7401686dd00f236f41358257036a09ca02fc013004e015e1968011032a1bfc6ce813901f2248a029c67b0b92171c2e08ecf0026009c0af862d002204c40a3814304461bfc017c1690e95009e01380130022171c2e4817d059627aa013caa7002617242ee8eaf0bbe052c0a884fd032605fc03689ea802700442e3867b0026055431f80530c3e05242e4802f039e0714013807c805f053c02085c9039e096c0e681bb0302033c058401380260714009802f1d9e00442e381c704b6082411181eb041606e40dd80530352121411385dd023d00be2e085c9032a033c112821300ae071c01740578426028405281950bfe017c233831d029a015a017c67b120e388475785df029a00ba02fc0110b8e172433d85ff0262043431681c10095004e10c8ecf0cf637e400885c10b8e17240098067032a028405380cf1e06089443181cd002217042e385c90cf6181c2fe81fd039e1474295861f0a96014c0c5806b00bd019e2e085c70cf607342fe80670446073c0a3861f03ea152a009c21901a600442e085c7018a004c242831d0662083c05881cf04b5004e008801301a63b3c6f28087039e096c13f40c581a6004425e861f00a612146f280c501760b3c05842198022171c77c81270406022c25e821900a607342428de4854f0a842d440f181e200fa14fc5291e1103ee07d846683df19ec17640e38b2a038a0a2c6210289038e29683b281a300142284003823a39b432081290442113c226867b092207bc001407d89fa00f44e4807d01c6034214dce6d08a10a567368ecf05b6113a146c4731e21096e12d8683002217042e381430b35096e008825b0b82154c015c62b0055096e2ca832903ce17642ed842e83a313a4318855703a20382127c2630b92011a055c0ab0701091e2008de8836b06d412d8247049e321212bc25712220a2447f4257852a095a0fbc44b12a5041614d81f711e20a3414a828f12d604144b9429b851a23c414d898283ef23c4146829512d623c4146806505360a3c4c189730a3a14942ef81f6851b086c109897a8417082c111427f844609be2bd82c284af0a3c4c541c3850e088a000c001038504be000812e80570004015425580021082128c001075d03ae00080ea80a700040294131800204c2126c00104dd034600080d084970004171411b8002046a049c00101250926000824c812b000404a424580020e0a11ac001097106be00081ae827f000409f422780020c9206cc00101b1089600083c28433000421d41fd8002) (ReplayFast.packedGroup 6 0x44018822f005e00cc0128277006a18b431980de806b09b405a8234804b005c008802b045e00bc736847d0532204c0124033802e0654019822d05ea2a9c0ab81a700ee1d2a019c0b7023200d4039874a805f053405280a1084e04b40c1402b8022065455186411d5e17145938029050a0a0c553815f0662029407540298022046421f4027837a023200bcecf005601441488033090a005c1118edb014e00ba00bcecf052200cc736802900560b9c33a80270426235401c846b006e001412e80071be200ec1b188b9002e0d5c038403b922a00f201bcecf052239b4014803908d600ac10982e7004e02fc46a8033090a23e450782a3007609742db80071be200dc020866914ae159c01e8363002d01067368ecf005200ac1738675004e160c287803d06c622e400b8357139d00f652182b7143100de76782910066121447c8a0f004e00ac1738e6d0052084c05f8a8d0e7a1d5401c82a3007609742e68dbf000e37c42e2845106e606cc2c38d331b0a005c286803707be0d8c64d8e351b6100ee7368451090a004c37783f2807339b4767802b04260a440198485004e00e400980d11b4500e67678291006612146d58d5503e6335a019ce6d1d9e00a401582e70cea009c0c2855108e20d243998a810ad2142c39c80330e1a084c46a809f0f0203a41c58aaf0712018c05682e505460d5c0028dab06aa31741a7822705420172015c0271d9e39b4014821f042a02fc46a8033052200ac0c28471013e3b1c24d402b801600aa013cecf1cda009c173800b042a00cc01c82af0057121409140279d9e39b43de858108323b3c47c8e6d0052014417882910d6e10cc218803b11aa001401e81850056009a01ec581000a088c2428a5904ba253c00385cd1be224942f8851708d6026c4b08cb708a900ee21884331cda1adc178803100f606944a7803b06360aba01dc55108e2043a01ccecf1cda00a410f80bf11aa027c05780c90d5a1cf414887bd08e208e2019c1130a0e25ba015cecf08fa39b42348419005a0a6435b87bd00520a44219843112c200cc0158e8f05ea24940038df0806723e410f821300620b9c08981a50aa201344a7402d8cf60024100402b9cda3b3c05f841908fa11a414c86b70f7a00a446a82910cf23a3c04f84330862127c492873d1be21ab40d18ec5081e253a013c2cd0c82001c6f88027124a3a3a013c47112ad00160098004804719f43108e451bf2000406f401f8016073200ec19d0aa6156425f802b066d003e05480a3001d006e12981750399003e02480228017007429185290036149c008801f0d6e0ec401386891ba6128c0b7817108ea06242c98dbf071a06bc005800f0dae13141e98102804f10a41b38186803f007c0c485290552006c2ca82dc803f062410a85230a52006c2ca82f715d209641d2401d86e600ca00dc5270a520a6a006c1d90039001e2d58007096a13942e684ed001a2a9c3bb823f0476006c76781e1003e121415089ea803f12d4297801b022a007c0af839f0541007e1b784851d5e0c74142812103d50036759800709da173427284b5001239b42d58ecf001a007c0e2802703aa23e42598477102611cc713844f051a08740fc8341064207cc46c40279d9e188c7598e6d04462bf40ef842d0916006c38081a3047a1294013401f896a0034767830115fa152412f8d6b04510036073810b02fa00f40d540078b5606b4003867d0286003400f84850c5a00b4019c29f031100b61ea80de803f3ab4553815e801b16ac0d6800702860034216819f0c4900362d581ad000e050c33e80090c5a054c17f85cf01be003413d822f04f2089c04481ff009e00ec011400d890a19f410a818904c20f3c0ba81cd00761c0a003c0070c660032003c0091d9e001c1e4815e800f007c05480a31d5e002473685ab035a088c0168391117200cc10282030792173c6df80f30c86090c01c8117082e113c02081cb08e6036c6478da31b3e0f8c003404180c2008c06d8c8f1b4e33543e980fc80730cec19c83008067088c18e85ab035a3acc553833104de0c3a016c01f044602a40518373063a3abc0048e6d0b5606b41cf802d006609940b38643066200e4638820f038a071c020831f14160302020c10705220efc1fa81d2807306b47598233040638dc011803900aa13ec18040398a12072c030403380123602016c0090b5609c200fc0090b5606b40168eb316ce022c3818de50086088c10181d701c2173c5b380091cda08b40e6851f09f6282c00f82a2805b3abc2d58aa70c8600b4045870303b6003c1018285048100b618e8eaf0b563b3c0e183ce801b004c6fc800d0c5a037c7678223005a004c1c0402d8b5600242e7862d090a00340d680130542098401683cf048204d40eb803b049a0c02016c485035a0cf413c827b0176089c10280c306d60e52013c299004b113c16e400d8b561954013800c802718dc318862b09d2000406f81e70af200940af802d0b562a9c0098ea51c46088a016c62b0c62000406f818d0166009631586310002037c0f384e90af2002405380a30152009476784670446004c2e288f8804b16ac006c01301fe088a000c4e9001a009436d8001016500967368009000213a40088557064e113c01682de802f05ac14982b7123d000600685a5002218dc0048017029e05240208025019e035405380010236))) (q (ReplayFast.packedGroup 5 0x242af8011066e121428e822a800712140008009002207ba000cecf002e000c24280010152028c05380051d5e3b3c05480a3014e0014242818f08ce071c0f58007048d0016008855d072607ac0c74001802e000c002800d090a3b3c7368001196e2fc40af8283050a1c7407381c7001e0ac42288e5f032207ac33e855d1bf20e8a007c17d001b12147678011141e00041f481a102c63b6c0518cb702be275c1418285093209940f5821704b900160018485002e39b40028a0f00020fa40b181450531001600b8e6d0832000c0068e230009003600b8e6d00d2000c2428ecf001a188c6f8823700020fa40078cb7050a12640f58217085900367368017083200161c382f08007009400880171d9e39b4010800308fa0a6400f822303d6102c118844f000a004c2e6862d0c66001c00680270836099a009c32b05b9001600180211d9e009400f8017044608c423e840b079a39b422781eb024a0a640098085000a038c73786b31aea36a42618d9f06220f94529401f8006008400880170cfa00ac00f862f0aa615641c2401f804200ac33e800b0b35000e76780170002008401280111cda00a4111867d0056008c06f82990c3a00bc009806505b20b1c00f8cb70c86000c5aa80cd167100be00080110c82001c2e68281037e04ba015c59102d900a600083e9042a0ba401440019d5e0004110402180423b3c7368025045209d400b81f908e200bc320831d1d5e001c32383e9050600a40b7802a805f3b3c0098065044204a41f4802904460b640f3881308ae10f2014c71d050e05bc0bf8cb702c2190a010cecf04520094469809f1cda09d405f801708d211f414c81f909361ce439e870d0d5a03240638e9b015a018c14b8215004215340028aaf04390086736840b089e06dc23e8299005205540a9817303da081c3818043039a0084319803e805339b423e829905b9009600b8ecf1cda0654012827503f208a423882130052004c3238011005600bc4f581df02fa024a015c013159e077429d40299d9e00940fc8e6d04ea08a42388195043e005c014864104422b3c13183e900560cc43218225050500ae00a817d01f60294080402980223b3c0128213045207e400b8e6d08fa00bc14c802907d2015c0be80fb008a0ac42288295089e068c08e88e106d611746b580150bed00a62f482f5089e00544ed4025802e00940098029005607c413e8034805700440ca8aa304420fa4213815f02120572014c0250026005c05c802b044200a4142402b804a005c00981f104d209ec05a8c230849009600880171cda00ac23e8299004a378422782dd005f053405280a1025a0352012c0170056) (q (ReplayFast.packedGroup 4 0x2c00080090006004424a801d07a9000e0008009000a001c06b84950bb2000c058800d008e3acc6f8823303aa11cc180400d801a00040018e6d1d9e02fc0048007092a17642e8860f08320ca433d8aef01ae09ac2798675091e11a424e873b0e4a003c71c825705760b8400988f5131e044454c4013851e0064481400f812e0b844c389ab003226ba006c001001219ec72240038002002400384950bb20014194867b15de000c03d830b001a11f429788b9027a07bc06c825102810036000867b0012001c06b84950bb20654109800f0026001403d830b0c1e106454d832915de000c7678e6d001a02f400d40139d660914350400d84d600340ad805914222d5a006c4f3001a153417a400f842606540008009000e183c20c8a9b065219ec57780d700063b3c73683351c8a123c2a68015012a11a4759806f001a0a941af876709361cec392800f13d228f400c8a40801f0adc3a0400d801a286c07b83c503ee111c14789f912ea281c38889d8801b15a42b3807f0209001e002852b000100160008009000e001430740078a16000c00080090cf63b3c73680070a3a1494182802d0c1a08ac2a68263011e177c2348eb3026e093c13584f305160acc3994007801219ec00285250c020c140d88560800b002433d8e6d06ed000e00080030aae) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20963 : (runProg 6 (evenMask 217) (s20963,get4 s20963 0) p20963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h78 h82 h84 h86 h88 h92 h94 h104 h106 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4362,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1154 u24 24),(R Z5634 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2211,Z6778,Z2211,Z2211⟩,Z3105⟩,⟨⟨(R u1 Z201 1),Z4576,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1389 u92 92),Z5858,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u78 Z2389 78),(R (R Z7100 u40 40) u104 104),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨Z483,(R Z4973 u76 76),Z483,Z483⟩,⟨Z1765,(R Z6172 u82 82),Z1765,Z1765⟩,⟨(R u113 Z2633 113),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3639⟩,⟨⟨(R u79 Z752 79),Z5483,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1941,(R Z6532 u94 94),Z1941,Z1941⟩,⟨Z2859,Z7758,Z2859,Z2859⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4426,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1228 88),Z5714,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2246,Z6875,Z2246,Z2246⟩,(R u127 (R u126 Z3153 126) 127)⟩,⟨⟨(R u78 Z275 78),Z4632,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1452,Z6006,Z1452,Z1452⟩,⟨(R Z2479 u40 40),(R Z7183 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3351⟩,⟨⟨(R u28 Z573 28),(R Z4998 u76 76),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1820,(R Z6212 u82 82),Z1820,Z1820⟩,⟨Z2684,Z7484,Z2684,Z2684⟩,Z3716⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5528,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1972 u104 104),Z6578,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u49 Z2921 49),(R (R Z7819 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4016⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4482,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1287,Z5744,Z1287,Z1287⟩,⟨Z2262,Z6941,Z2262,Z2262⟩,(R u126 (R Z3228 u94 94) 126)⟩,⟨⟨(R u79 Z344 79),Z4688,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6064,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z7248 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3465⟩,⟨⟨(R u79 Z657 79),(R Z5019 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1854,Z6280,Z1854,Z1854⟩,⟨(R u113 Z2738 113),(R Z7694 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩,⟨⟨(R u84 Z953 84),Z5564,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2086,(R (R Z6630 u40 40) u104 104),Z2086,Z2086⟩,(R u126 Z2992 126),(R Z4074 u76 76)⟩⟩,⟨⟨⟨Z139,Z4530,Z139,Z139⟩,⟨Z1306,(R Z5800 u106 106),Z1306,Z1306⟩,⟨Z2343,Z7014,Z2343,Z2343⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z426 1),Z4827,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6100,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2551 49),(R Z7283 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3542⟩,⟨⟨(R (R u78 Z723 78) u94 94),(R Z5049 u76 76),(R (R u78 Z723 78) u94 94),(R (R u78 Z723 78) u94 94)⟩,⟨Z1887,Z6414,Z1887,Z1887⟩,⟨(R Z2802 u86 86),(R Z7726 u94 94),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3831⟩,⟨⟨(R Z1074 u86 86),Z5600,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2142,Z6672,Z2142,Z2142⟩,(R u127 Z3056 127),Z4316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4384,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 Z1161 88),Z5647,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2225,(R (R Z6841 u40 40) u104 104),Z2225,Z2225⟩,Z3118⟩,⟨⟨(R u65 Z225 65),Z4592,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u28 Z1395 28),Z5958,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7132,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u78 Z502 78),(R Z4977 u76 76),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1788,(R Z6184 u82 82),Z1788,Z1788⟩,⟨Z2645,(R (R Z7446 u40 40) u104 104),Z2645,Z2645⟩,Z3651⟩,⟨⟨(R u15 Z763 15),Z5511,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1948 u40 40),(R (R Z6544 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z7764,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4440,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1259,Z5720,Z1259,Z1259⟩,⟨Z2250,(R Z6909 u82 82),Z2250,Z2250⟩,(R u127 Z3166 127)⟩,⟨⟨(R u78 Z291 78),Z4640,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1470,Z6026,Z1470,Z1470⟩,⟨(R Z2504 u104 104),(R Z7196 u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3370⟩,⟨⟨(R u28 Z582 28),(R Z5003 u76 76),(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1827,(R Z6222 u82 82),Z1827,Z1827⟩,⟨(R u84 Z2692 84),Z7592,(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3733⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5534,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1976 u104 104),Z6586,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z7826 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4498,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1291 28),Z5750,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2285,(R Z6984 u94 94),Z2285,Z2285⟩,(R u63 Z3237 63)⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4710,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6072,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z7252 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3493⟩,⟨⟨(R u78 Z702 78),(R Z5025 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1864,(R Z6306 u94 94),Z1864,Z1864⟩,⟨(R u113 Z2745 113),(R (R (R Z7705 u40 40) u94 94) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩,⟨⟨(R u84 Z1006 84),(R Z5570 u106 106),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2108,(R (R Z6640 u40 40) u104 104),Z2108,Z2108⟩,(R u126 Z3004 126),(R Z4084 u76 76)⟩⟩,⟨⟨⟨Z156,Z4538,Z156,Z156⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5812,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2348,Z7022,Z2348,Z2348⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z441 65),(R Z4884 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1726,(R Z6126 u94 94),Z1726,Z1726⟩,⟨(R u113 Z2572 113),(R Z7288 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3585⟩,⟨⟨(R u15 Z732 15),Z5420,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1918,Z6442,Z1918,Z1918⟩,⟨(R u63 Z2815 63),Z7736,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3848⟩,⟨⟨(R u22 Z1083 22),Z5605,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2146,Z6702,Z2146,Z2146⟩,(R u127 Z3063 127),Z4324⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4400,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5658,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2237,(R (R Z6849 u40 40) u104 104),Z2237,Z2237⟩,(R Z3122 u92 92)⟩,⟨⟨(R u65 Z233 65),Z4608,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u28 Z1401 28),Z5978,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7156 u40 40) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3319⟩,⟨⟨(R u15 Z519 15),(R (R Z4984 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1799,(R Z6196 u82 82),Z1799,Z1799⟩,⟨(R Z2669 u20 20),Z7455,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3682⟩,⟨⟨(R u15 Z767 15),Z5517,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1957,Z6562,Z1957,Z1957⟩,⟨(R u88 Z2889 88),Z7782,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3996⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4456,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1265,(R Z5732 u106 106),Z1265,Z1265⟩,⟨Z2254,(R Z6913 u82 82),Z2254,Z2254⟩,(R u126 Z3214 126)⟩,⟨⟨(R u15 Z309 15),(R Z4660 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1496 u94 94),(R Z6036 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2524 49),(R (R Z7216 u82 82) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨(R u15 Z630 15),(R Z5007 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1834,(R Z6232 u82 82),Z1834,Z1834⟩,⟨(R u49 Z2706 49),Z7624,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3745⟩,⟨⟨Z917,Z5538,Z917,Z917⟩,⟨Z2015,Z6598,Z2015,Z2015⟩,⟨(R u113 Z2955 113),Z7835,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4034⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4508,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1297,(R Z5770 u106 106),Z1297,Z1297⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z6991 u94 94),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u88 Z385 88),Z4724,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6080,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2541,(R Z7262 u82 82),Z2541,Z2541⟩,Z3500⟩,⟨⟨(R u78 Z710 78),(R (R Z5036 u76 76) u106 106),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1868,(R (R Z6322 u40 40) u104 104),Z1868,Z1868⟩,⟨(R u22 Z2769 22),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩,Z3799⟩,⟨⟨(R u22 Z1025 22),Z5577,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2133 u106 106),(R (R Z6648 u40 40) u104 104),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3018,(R Z4098 u76 76)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4546,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u28 Z1343 28),(R Z5838 u106 106),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2359,Z7032,Z2359,Z2359⟩,(R u63 Z3270 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z4959 u76 76) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1736,Z6136,Z1736,Z1736⟩,⟨(R u49 Z2597 49),(R (R Z7355 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3615⟩,⟨⟨(R u79 Z744 79),Z5435,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1923,(R Z6504 u94 94),Z1923,Z1923⟩,⟨(R u127 Z2837 127),Z7744,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3861⟩,⟨⟨(R u22 Z1093 22),(R Z5618 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2152,(R Z6731 u82 82),Z2152,Z2152⟩,Z3085,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4412,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1218 88),Z5700,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2242,(R (R Z6863 u40 40) u104 104),Z2242,Z2242⟩,(R u63 Z3139 63)⟩,⟨⟨Z244,(R Z4622 u106 106),Z244,Z244⟩,⟨(R u28 Z1410 28),Z5996,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2475 u40 40),Z7162,(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3327⟩,⟨⟨(R u79 Z555 79),(R Z4988 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1814,(R Z6204 u82 82),Z1814,Z1814⟩,⟨(R u84 Z2680 84),(R (R Z7472 u40 40) u104 104),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3688⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z5523,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1967,Z6570,Z1967,Z1967⟩,⟨(R u88 Z2903 88),(R (R Z7801 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4470,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1282,(R Z5736 u106 106),Z1282,Z1282⟩,⟨Z2258,Z6936,Z2258,Z2258⟩,(R u126 Z3224 126)⟩,⟨⟨(R u79 Z335 79),Z4678,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u22 Z1505 22),Z6050,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2528 113),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3432⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z5012 u76 76),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1847,(R (R Z6266 u40 40) u104 104),Z1847,Z1847⟩,⟨(R u113 Z2727 113),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3759⟩,⟨⟨(R u84 Z949 84),(R Z5552 u106 106),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2028 u104 104),Z6612,(R Z2028 u104 104),(R Z2028 u104 104)⟩,Z2968,Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4522,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 Z1301 28),Z5784,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2319,Z6997,Z2319,Z2319⟩,(R u127 Z3252 127)⟩,⟨⟨(R Z401 u104 104),(R Z4747 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6092,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2547 49),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3528⟩,⟨⟨(R u78 Z719 78),(R Z5042 u76 76),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1873,Z6346,Z1873,Z1873⟩,⟨(R u126 Z2790 126),(R Z7718 u94 94),(R u126 Z2790 126),(R u126 Z2790 126)⟩,Z3826⟩,⟨⟨Z1065,Z5594,Z1065,Z1065⟩,⟨Z2138,Z6660,Z2138,Z2138⟩,(R u127 Z3045 127),(R Z4108 u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4560,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1382,(R Z5844 u106 106),Z1382,Z1382⟩,⟨(R u126 Z2382 126),(R Z7048 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u63 Z3274 63)⟩,⟨⟨Z463,(R Z4968 u76 76),Z463,Z463⟩,⟨(R Z1760 u106 106),Z6150,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2622 113),Z7383,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3620⟩,⟨⟨(R u79 Z748 79),Z5446,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1931,(R Z6520 u94 94),Z1931,Z1931⟩,⟨(R u127 Z2849 127),(R (R Z7751 u40 40) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3880⟩,⟨⟨(R (R u22 Z1099 22) u24 24),Z5628,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2156,(R Z6758 u82 82),Z2156,Z2156⟩,(R u28 Z3091 28),Z4348⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4364,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1156 88),(R Z5635 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2212,Z6783,Z2212,Z2212⟩,Z3108⟩,⟨⟨(R u1 Z213 1),Z4580,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1390 u92 92),Z5869,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z7101,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z484 u14 14),(R Z4974 u76 76),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1770,(R Z6174 u82 82),Z1770,Z1770⟩,⟨(R u113 Z2634 113),(R Z7439 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3641⟩,⟨⟨(R u79 Z753 79),(R Z5492 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1942,Z6534,Z1942,Z1942⟩,⟨Z2860,Z7760,Z2860,Z2860⟩,Z3922⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4428,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5715,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2247,(R Z6884 u82 82),Z2247,Z2247⟩,(R u127 (R u126 Z3154 126) 127)⟩,⟨⟨(R u78 Z282 78),Z4634,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1453,Z6010,Z1453,Z1453⟩,⟨(R Z2501 u104 104),(R Z7192 u82 82),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3352⟩,⟨⟨(R u28 Z579 28),(R Z4999 u76 76),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1821,(R Z6214 u82 82),Z1821,Z1821⟩,⟨(R u84 Z2686 84),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u84 Z2686 84),(R u84 Z2686 84)⟩,Z3718⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5530,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1973 u104 104),Z6580,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u49 Z2932 49),(R (R Z7823 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4484,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1288,Z5745,Z1288,Z1288⟩,⟨Z2273,Z6942,Z2273,Z2273⟩,(R u126 (R Z3229 u94 94) 126)⟩,⟨⟨(R u79 Z346 79),Z4696,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6066,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z7249 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3467⟩,⟨⟨(R u79 Z658 79),(R (R Z5022 u76 76) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1858,Z6288,Z1858,Z1858⟩,⟨(R u113 Z2739 113),(R Z7696 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩,⟨⟨Z969,(R Z5566 u106 106),Z969,Z969⟩,⟨Z2087,(R (R Z6632 u40 40) u104 104),Z2087,Z2087⟩,Z2995,(R Z4076 u76 76)⟩⟩,⟨⟨⟨Z141,Z4532,Z141,Z141⟩,⟨Z1308,Z5803,Z1308,Z1308⟩,⟨Z2344,(R (R Z7017 u40 40) u104 104),Z2344,Z2344⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z434 65),Z4836,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6102 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2568 113),(R Z7284 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3543⟩,⟨⟨(R u15 Z726 15),(R Z5051 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1899,(R (R Z6422 u40 40) u104 104),Z1899,Z1899⟩,⟨Z2806,(R Z7728 u94 94),Z2806,Z2806⟩,Z3832⟩,⟨⟨Z1075,(R Z5601 u106 106),Z1075,Z1075⟩,⟨Z2143,Z6678,Z2143,Z2143⟩,(R u127 Z3057 127),Z4318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4388,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 Z1162 88),Z5648,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2231,Z6842,Z2231,Z2231⟩,(R Z3119 u92 92)⟩,⟨⟨(R u65 Z226 65),(R Z4596 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u28 Z1397 28),(R Z5962 u82 82),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7135,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3300 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4980 u76 76),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1789,(R (R Z6190 u82 82) u94 94),Z1789,Z1789⟩,⟨Z2647,Z7448,Z2647,Z2647⟩,Z3654⟩,⟨⟨(R u15 Z764 15),(R Z5514 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1950 u40 40),Z6548,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7769 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4444 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1260,Z5721,Z1260,Z1260⟩,⟨Z2251,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2251,Z2251⟩,(R u126 Z3208 126)⟩,⟨⟨(R Z296 u86 86),Z4644,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1471,Z6030,Z1471,Z1471⟩,⟨(R Z2505 u104 104),(R Z7197 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3392⟩,⟨⟨(R u28 Z585 28),(R Z5004 u76 76),(R u28 Z585 28),(R u28 Z585 28)⟩,⟨Z1828,(R Z6226 u82 82),Z1828,Z1828⟩,⟨(R u84 Z2693 84),Z7600,(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5535 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z6588,Z1977,Z1977⟩,⟨(R u113 Z2947 113),(R (R Z7828 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z4026⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4502,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u28 Z1292 28),(R Z5754 u106 106),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R Z2289 u106 106),(R (R (R Z6985 u40 40) u94 94) u104 104),(R Z2289 u106 106),(R Z2289 u106 106)⟩,(R u63 Z3238 63)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4712,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6074 u40 40) u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z7253 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3495⟩,⟨⟨(R u78 Z704 78),(R Z5027 u76 76),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1865 u104 104),Z6310,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2750,(R Z7707 u94 94),Z2750,Z2750⟩,Z3774⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z5572,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2121,(R (R Z6642 u40 40) u104 104),Z2121,Z2121⟩,Z3006,(R Z4088 u76 76)⟩⟩,⟨⟨⟨Z159,Z4540,Z159,Z159⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5817 u106 106),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2349,Z7026,Z2349,Z2349⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),(R Z4952 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1727,(R Z6128 u94 94),Z1727,Z1727⟩,⟨(R u113 Z2573 113),Z7297,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3591⟩,⟨⟨(R u15 Z741 15),(R Z5424 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1919,Z6448,Z1919,Z1919⟩,⟨(R u63 Z2820 63),(R (R Z7741 u40 40) u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3849⟩,⟨⟨(R u22 Z1084 22),Z5606,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2147,Z6710,Z2147,Z2147⟩,Z3068,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4401,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5659,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2238,Z6850,Z2238,Z2238⟩,(R Z3123 u92 92)⟩,⟨⟨(R u65 Z237 65),Z4612,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 Z1404 28),(R Z5986 u94 94),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7157 u40 40) u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3320⟩,⟨⟨(R u15 Z531 15),(R Z4985 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1800,(R Z6198 u82 82),Z1800,Z1800⟩,⟨(R Z2670 u20 20),Z7458,(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3683⟩,⟨⟨(R u15 Z768 15),Z5518,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1958,Z6564,Z1958,Z1958⟩,⟨(R u88 Z2892 88),Z7788,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3998⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4460,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1267,(R Z5733 u106 106),Z1267,Z1267⟩,⟨Z2255,(R Z6916 u82 82),Z2255,Z2255⟩,(R u126 Z3215 126)⟩,⟨⟨(R u15 Z320 15),(R Z4664 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1497 u94 94),Z6040,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2525 113),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3417⟩,⟨⟨(R u15 Z632 15),(R Z5008 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1838,Z6244,Z1838,Z1838⟩,⟨(R u49 Z2707 49),Z7625,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3746⟩,⟨⟨(R Z940 u20 20),Z5539,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2024 u104 104),Z6600,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2956 113),Z7836,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4036⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4516,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1298,(R Z5772 u106 106),Z1298,Z1298⟩,⟨Z2300,Z6993,Z2300,Z2300⟩,(R u127 Z3249 127)⟩,⟨⟨(R u88 Z391 88),(R Z4737 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1659,Z6084,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R Z7268 u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3503⟩,⟨⟨(R u78 Z712 78),(R (R Z5038 u76 76) u106 106),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R Z1869 u104 104),Z6338,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u126 Z2781 126),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3800⟩,⟨⟨Z1043,Z5579,Z1043,Z1043⟩,⟨(R Z2134 u106 106),(R (R Z6650 u40 40) u104 104),(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u63 Z3024 63),(R Z4100 u76 76)⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4548,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1355,(R Z5839 u106 106),Z1355,Z1355⟩,⟨(R (R Z2373 u14 14) u62 62),(R Z7043 u82 82),(R (R Z2373 u14 14) u62 62),(R (R Z2373 u14 14) u62 62)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u65 Z452 65),(R Z4964 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1737,(R (R Z6142 u40 40) u104 104),Z1737,Z1737⟩,⟨(R u49 Z2598 49),Z7357,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3617⟩,⟨⟨(R u79 Z745 79),(R Z5436 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1924,(R (R (R Z6506 u40 40) u94 94) u104 104),Z1924,Z1924⟩,⟨(R u127 Z2840 127),Z7746,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3866⟩,⟨⟨(R u22 Z1094 22),Z5619,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2153,(R Z6748 u82 82),Z2153,Z2153⟩,(R u28 Z3086 28),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4414,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5708,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2243,(R (R Z6864 u40 40) u104 104),Z2243,Z2243⟩,(R u63 Z3140 63)⟩,⟨⟨Z247,(R Z4624 u106 106),Z247,Z247⟩,⟨(R u28 Z1413 28),Z5998,(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R Z2476 u40 40),Z7165,(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3328⟩,⟨⟨(R u79 Z556 79),(R Z4989 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1815,(R (R (R Z6206 u40 40) u82 82) u104 104),Z1815,Z1815⟩,⟨Z2681,Z7475,Z2681,Z2681⟩,Z3697⟩,⟨⟨(R u79 Z792 79),Z5524,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1968,Z6572,Z1968,Z1968⟩,⟨(R Z2906 u104 104),Z7810,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4472,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1283,Z5739,Z1283,Z1283⟩,⟨Z2259,Z6938,Z2259,Z2259⟩,(R u126 (R Z3225 u94 94) 126)⟩,⟨⟨(R u79 Z340 79),Z4680,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u22 Z1511 22),Z6052,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2529 113),(R (R Z7243 u82 82) u94 94),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3434⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R (R Z5014 u76 76) u106 106),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1848,(R (R Z6268 u40 40) u104 104),Z1848,Z1848⟩,⟨(R u113 Z2731 113),(R Z7691 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3760⟩,⟨⟨(R u84 Z950 84),Z5554,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2029,Z6618,Z2029,Z2029⟩,Z2981,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4524,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 Z1302 28),(R Z5796 u106 106),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2326,Z6999,Z2326,Z2326⟩,(R u127 Z3253 127)⟩,⟨⟨Z406,(R Z4749 u76 76),Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6094,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2548 49),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3536⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R Z5043 u76 76),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1874,(R Z6406 u94 94),Z1874,Z1874⟩,⟨Z2791,(R Z7723 u94 94),Z2791,Z2791⟩,Z3828⟩,⟨⟨(R Z1070 u86 86),Z5595,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2139,Z6666,Z2139,Z2139⟩,(R u127 Z3049 127),(R Z4112 u76 76)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4564 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1383,(R Z5845 u106 106),Z1383,Z1383⟩,⟨(R u78 Z2383 78),Z7073,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z475,(R Z4969 u76 76),Z475,Z475⟩,⟨Z1761,Z6158,Z1761,Z1761⟩,⟨(R u113 Z2623 113),Z7389,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3632⟩,⟨⟨(R u79 Z749 79),(R Z5457 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1932,(R Z6522 u94 94),Z1932,Z1932⟩,⟨(R u127 Z2850 127),(R (R Z7752 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3881⟩,⟨⟨Z1129,Z5630,Z1129,Z1129⟩,⟨Z2158,(R Z6763 u82 82),Z2158,Z2158⟩,Z3092,Z4352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4374,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 Z1158 88),(R Z5636 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2214,Z6839,Z2214,Z2214⟩,Z3109⟩,⟨⟨Z218,Z4584,Z218,Z218⟩,⟨(R Z1392 u92 92),Z5954,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 (R u78 Z2394 78) 126),Z7102,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,(R u127 Z3296 127)⟩,⟨⟨(R Z485 u14 14),(R Z4975 u76 76),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1782,(R Z6176 u82 82),Z1782,Z1782⟩,⟨(R u113 Z2635 113),(R Z7440 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3642⟩,⟨⟨(R u79 Z754 79),Z5509,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1943,Z6536,Z1943,Z1943⟩,⟨(R Z2880 u40 40),Z7761,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3930⟩⟩,⟨⟨⟨Z35,Z4432,Z35,Z35⟩,⟨Z1235,(R Z5718 u106 106),Z1235,Z1235⟩,⟨Z2248,(R Z6901 u82 82),Z2248,Z2248⟩,(R u127 Z3162 127)⟩,⟨⟨(R u78 Z284 78),Z4636,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1464,Z6018,Z1464,Z1464⟩,⟨(R Z2502 u104 104),(R Z7193 u82 82),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3357⟩,⟨⟨Z580,(R Z5000 u76 76),Z580,Z580⟩,⟨Z1822,(R Z6218 u82 82),Z1822,Z1822⟩,⟨(R u84 Z2688 84),(R Z7583 u94 94),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5532,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1974 u104 104),Z6582,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2940 113),(R (R Z7824 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4020⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4488 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z1289 28),Z5747,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2274,Z6945,Z2274,Z2274⟩,(R u63 Z3233 63)⟩,⟨⟨Z353,Z4700,Z353,Z353⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6068,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3488⟩,⟨⟨(R u79 Z659 79),(R Z5023 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1859,Z6292,Z1859,Z1859⟩,⟨(R u113 Z2743 113),(R Z7700 u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z5567 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2089,(R (R Z6634 u40 40) u104 104),Z2089,Z2089⟩,(R u126 Z2998 126),(R Z4078 u76 76)⟩⟩,⟨⟨⟨Z146,Z4534,Z146,Z146⟩,⟨Z1324,Z5805,Z1324,Z1324⟩,⟨Z2345,(R (R Z7018 u40 40) u104 104),Z2345,Z2345⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z437 65),Z4855,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1712,(R Z6104 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2569 113),(R Z7285 u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3553⟩,⟨⟨(R u15 Z727 15),(R Z5052 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1905,(R (R Z6424 u40 40) u104 104),Z1905,Z1905⟩,⟨(R u63 Z2811 63),Z7733,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3842⟩,⟨⟨(R u22 Z1081 22),Z5603,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2144,Z6688,Z2144,Z2144⟩,(R u127 Z3061 127),Z4320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4392,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1167,Z5650,Z1167,Z1167⟩,⟨Z2235,Z6843,Z2235,Z2235⟩,(R Z3120 u92 92)⟩,⟨⟨(R u65 Z227 65),Z4600,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u28 Z1398 28),Z5968,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7136,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3317⟩,⟨⟨Z512,(R Z4981 u76 76),Z512,Z512⟩,⟨Z1796,(R (R Z6192 u82 82) u94 94),Z1796,Z1796⟩,⟨Z2659,Z7449,Z2659,Z2659⟩,Z3672⟩,⟨⟨(R u15 Z765 15),Z5515,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1955,Z6552,Z1955,Z1955⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z7777 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4448,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1262,Z5723,Z1262,Z1262⟩,⟨Z2252,(R Z6911 u82 82),Z2252,Z2252⟩,(R u126 Z3209 126)⟩,⟨⟨Z300,(R Z4652 u106 106),Z300,Z300⟩,⟨(R Z1494 u94 94),Z6032,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2509 49),(R Z7198 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3395⟩,⟨⟨Z587,(R (R Z5005 u76 76) u106 106),Z587,Z587⟩,⟨Z1832,(R Z6228 u82 82),Z1832,Z1832⟩,⟨Z2694,(R (R Z7613 u40 40) u104 104),Z2694,Z2694⟩,Z3738⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5536,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2001 u40 40),Z6590,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2952 113),(R (R Z7829 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4028⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4504,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1293,Z5759,Z1293,Z1293⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6987 u94 94),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,(R u63 Z3241 63)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4714,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1606,(R (R Z6076 u40 40) u104 104),Z1606,Z1606⟩,⟨(R u113 Z2538 113),(R Z7254 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3496⟩,⟨⟨(R u78 Z706 78),(R Z5030 u76 76),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R Z1866 u104 104),Z6314,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2753,(R Z7708 u94 94),Z2753,Z2753⟩,Z3793⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5573,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R Z2130 u106 106),(R (R Z6644 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u126 Z3009 126),(R Z4092 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4542,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z5818 u106 106),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2350,Z7029,Z2350,Z2350⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z447 65),(R Z4953 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1733,Z6132,Z1733,Z1733⟩,⟨(R u113 Z2575 113),Z7298,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3613⟩,⟨⟨(R u79 Z742 79),Z5429,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1920,(R Z6494 u94 94),Z1920,Z1920⟩,⟨(R u63 Z2826 63),Z7742,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3854⟩,⟨⟨(R u22 Z1085 22),Z5613,(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2150,Z6713,Z2150,Z2150⟩,Z3071,Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4404,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5670,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2240,Z6851,Z2240,Z2240⟩,Z3124⟩,⟨⟨(R u65 Z238 65),Z4614,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u28 Z1406 28),Z5990,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7158,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3324⟩,⟨⟨(R u79 Z550 79),(R Z4986 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1812,(R Z6200 u82 82),Z1812,Z1812⟩,⟨(R Z2671 u20 20),Z7460,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3684⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5519,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1959,Z6566,Z1959,Z1959⟩,⟨(R u88 Z2898 88),(R (R Z7798 u40 40) u104 104),(R u88 Z2898 88),(R u88 Z2898 88)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4462,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1273,(R Z5734 u106 106),Z1273,Z1273⟩,⟨Z2256,Z6917,Z2256,Z2256⟩,(R u126 Z3217 126)⟩,⟨⟨(R u79 Z328 79),(R Z4668 u106 106),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1499,Z6042,Z1499,Z1499⟩,⟨(R u113 Z2526 113),(R Z7222 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3418⟩,⟨⟨(R u15 Z634 15),(R Z5009 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1840 u40 40),Z6256,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2719 49),(R Z7688 u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩,⟨⟨(R Z941 u20 20),Z5540,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2025 u104 104),(R (R Z6604 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u113 Z2958 113),Z4038⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4518,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1299 28),Z5775,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2315,(R (R Z6994 u40 40) u104 104),Z2315,Z2315⟩,(R u127 Z3250 127)⟩,⟨⟨(R u88 Z393 88),(R Z4738 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6088,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2544 49),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3505⟩,⟨⟨(R u78 Z715 78),(R (R Z5039 u76 76) u106 106),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1870 u104 104),Z6342,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2782,(R (R (R Z7714 u40 40) u94 94) u104 104),Z2782,Z2782⟩,Z3809⟩,⟨⟨Z1063,Z5582,Z1063,Z1063⟩,⟨Z2135,(R (R Z6652 u40 40) u104 104),Z2135,Z2135⟩,(R u63 Z3025 63),(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z4554,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1356,(R Z5841 u106 106),Z1356,Z1356⟩,⟨Z2376,(R (R (R Z7046 u40 40) u82 82) u104 104),Z2376,Z2376⟩,(R u63 Z3272 63)⟩,⟨⟨Z455,(R Z4966 u76 76),Z455,Z455⟩,⟨Z1751,(R (R Z6144 u40 40) u104 104),Z1751,Z1751⟩,⟨(R u49 Z2610 49),(R (R Z7363 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3618⟩,⟨⟨(R u79 Z746 79),Z5439,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1929,(R (R (R Z6508 u40 40) u94 94) u104 104),Z1929,Z1929⟩,⟨(R u127 Z2846 127),(R (R Z7749 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3868⟩,⟨⟨(R u22 Z1095 22),Z5621,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2154,(R Z6754 u82 82),Z2154,Z2154⟩,(R u28 Z3087 28),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4416,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5711,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2244,(R (R Z6865 u40 40) u104 104),Z2244,Z2244⟩,(R u127 (R u126 Z3151 126) 127)⟩,⟨⟨Z251,Z4628,Z251,Z251⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R Z6002 u40 40) u104 104),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2477,Z7166,Z2477,Z2477⟩,Z3335⟩,⟨⟨(R u79 Z557 79),(R Z4992 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1817,(R (R (R Z6208 u40 40) u82 82) u104 104),Z1817,Z1817⟩,⟨(R u84 Z2682 84),Z7479,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3701⟩,⟨⟨(R u79 Z793 79),(R Z5525 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1969,(R (R Z6574 u40 40) u104 104),Z1969,Z1969⟩,⟨Z2912,Z7813,Z2912,Z2912⟩,Z4008⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4476,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1285,Z5740,Z1285,Z1285⟩,⟨Z2260,(R (R Z6939 u40 40) u104 104),Z2260,Z2260⟩,(R u126 (R Z3226 u94 94) 126)⟩,⟨⟨(R u79 Z341 79),Z4684,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6058 u94 94),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R (R Z7244 u82 82) u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3460⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R Z5015 u76 76),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1852,Z6272,Z1852,Z1852⟩,⟨(R u113 Z2732 113),(R Z7692 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3761⟩,⟨⟨(R u84 Z951 84),Z5555,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2083,Z6622,Z2083,Z2083⟩,Z2989,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4526 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 Z1303 28),(R Z5797 u106 106),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2328,(R (R Z7009 u40 40) u104 104),Z2328,Z2328⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z414 1),Z4815,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6096,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2549 49),(R Z7278 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3538⟩,⟨⟨(R (R u78 Z721 78) u94 94),(R Z5045 u76 76),(R (R u78 Z721 78) u94 94),(R (R u78 Z721 78) u94 94)⟩,⟨Z1885,(R Z6408 u94 94),Z1885,Z1885⟩,⟨(R u126 Z2793 126),(R Z7724 u94 94),(R u126 Z2793 126),(R u126 Z2793 126)⟩,Z3829⟩,⟨⟨(R Z1071 u86 86),Z5598,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2140,Z6668,Z2140,Z2140⟩,(R u127 Z3050 127),(R Z4114 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4568,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1387,(R Z5848 u106 106),Z1387,Z1387⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z7075 u40 40) u104 104),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R Z480 u14 14),(R Z4970 u76 76),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1762 u106 106),Z6162,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2624 113),(R (R Z7416 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3633⟩,⟨⟨(R u79 Z750 79),Z5462,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1933,(R Z6526 u94 94),Z1933,Z1933⟩,⟨(R u127 Z2852 127),Z7754,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3882⟩,⟨⟨(R Z1150 u24 24),(R Z5632 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2189,Z6769,Z2189,Z2189⟩,Z3099,Z4356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4378,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u88 Z1159 88),Z5643,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2224,Z6840,Z2224,Z2224⟩,Z3111⟩,⟨⟨(R u65 Z221 65),Z4590,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1393,Z5956,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7131,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u78 Z491 78),(R Z4976 u76 76),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1786,(R Z6182 u82 82),Z1786,Z1786⟩,⟨(R u113 Z2636 113),Z7444,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3644⟩,⟨⟨(R u79 Z757 79),Z5510,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1944,(R (R Z6542 u40 40) u104 104),Z1944,Z1944⟩,⟨(R (R Z2882 u24 24) u40 40),Z7762,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3934⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4436,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1236,Z5719,Z1236,Z1236⟩,⟨Z2249,(R Z6907 u82 82),Z2249,Z2249⟩,(R u127 Z3164 127)⟩,⟨⟨(R u78 Z288 78),Z4638,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1465,Z6022,Z1465,Z1465⟩,⟨Z2503,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2503,Z2503⟩,Z3359⟩,⟨⟨(R u28 Z581 28),(R Z5002 u76 76),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨Z1826,(R Z6220 u82 82),Z1826,Z1826⟩,⟨(R u84 Z2691 84),(R Z7587 u94 94),(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5533,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1975,Z6584,Z1975,Z1975⟩,⟨(R u113 Z2943 113),(R (R Z7825 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨Z88,Z4492,Z88,Z88⟩,⟨(R u28 Z1290 28),Z5748,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2276,(R Z6982 u94 94),Z2276,Z2276⟩,(R u63 Z3234 63)⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4704,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6070,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z7251 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3489⟩,⟨⟨(R u79 Z660 79),(R Z5024 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1860,Z6298,Z1860,Z1860⟩,⟨(R u113 Z2744 113),(R Z7702 u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3767⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R Z5568 u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2102,(R (R Z6636 u40 40) u104 104),Z2102,Z2102⟩,(R u126 Z3002 126),(R Z4080 u76 76)⟩⟩,⟨⟨⟨Z152,Z4536,Z152,Z152⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),Z5807,(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2347,(R (R Z7020 u40 40) u104 104),Z2347,Z2347⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z440 65),Z4857,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1723,Z6108,Z1723,Z1723⟩,⟨(R u113 Z2570 113),(R Z7286 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3555⟩,⟨⟨(R u15 Z728 15),(R Z5054 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1906,Z6426,Z1906,Z1906⟩,⟨(R u63 Z2814 63),(R (R Z7734 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3847⟩,⟨⟨(R u22 Z1082 22),Z5604,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2145,Z6690,Z2145,Z2145⟩,(R u127 Z3062 127),Z4322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4396 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1181,(R Z5656 u106 106),Z1181,Z1181⟩,⟨Z2236,Z6847,Z2236,Z2236⟩,(R Z3121 u92 92)⟩,⟨⟨(R u65 Z232 65),Z4604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u28 Z1400 28),Z5970,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7153 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3318⟩,⟨⟨(R u15 Z518 15),(R Z4982 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1798,(R Z6194 u82 82),Z1798,Z1798⟩,⟨Z2664,Z7450,Z2664,Z2664⟩,Z3680⟩,⟨⟨(R u15 Z766 15),Z5516,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1956,Z6558,Z1956,Z1956⟩,⟨Z2886,(R (R Z7779 u40 40) u104 104),Z2886,Z2886⟩,Z3992⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4452,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1264,Z5730,Z1264,Z1264⟩,⟨Z2253,(R Z6912 u82 82),Z2253,Z2253⟩,(R u126 Z3211 126)⟩,⟨⟨(R u15 Z308 15),(R Z4656 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1495 u94 94),(R Z6034 u82 82),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2515 49),(R Z7201 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3397⟩,⟨⟨Z618,(R Z5006 u76 76),Z618,Z618⟩,⟨Z1833,(R Z6230 u82 82),Z1833,Z1833⟩,⟨Z2700,(R (R Z7617 u40 40) u104 104),Z2700,Z2700⟩,Z3741⟩,⟨⟨(R Z888 u20 20),Z5537,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2002 u40 40),Z6596,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2953 113),(R (R Z7831 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4506,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1296,(R Z5768 u106 106),Z1296,Z1296⟩,⟨(R (R Z2291 u76 76) u106 106),(R Z6988 u94 94),(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u88 Z382 88),Z4716,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1630 u24 24),Z6078,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2540 113),(R Z7260 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3498⟩,⟨⟨(R u78 Z708 78),(R Z5034 u76 76),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1867 u104 104),Z6318,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2756,(R Z7711 u94 94),Z2756,Z2756⟩,Z3794⟩,⟨⟨Z1023,Z5575,Z1023,Z1023⟩,⟨(R Z2131 u106 106),(R (R Z6646 u40 40) u104 104),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3015 u106 106),(R (R Z4096 u76 76) u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4544,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,Z5824,Z1341,Z1341⟩,⟨Z2353,Z7030,Z2353,Z2353⟩,(R u63 Z3269 63)⟩,⟨⟨(R u65 Z449 65),(R Z4955 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1735,Z6134,Z1735,Z1735⟩,⟨Z2594,(R (R (R Z7346 u40 40) u94 94) u104 104),Z2594,Z2594⟩,Z3614⟩,⟨⟨(R u79 Z743 79),Z5432,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1922,(R Z6498 u94 94),Z1922,Z1922⟩,⟨(R u127 Z2834 127),Z7743,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3860⟩,⟨⟨(R u22 Z1086 22),Z5615,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2151,(R Z6714 u82 82),Z2151,Z2151⟩,(R u28 Z3080 28),Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4408,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1217 88),Z5676,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2241,Z6855,Z2241,Z2241⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z239 65),Z4616,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1407 28),Z5994,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2454,Z7161,Z2454,Z2454⟩,Z3325⟩,⟨⟨(R u79 Z551 79),(R Z4987 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1813,(R Z6202 u82 82),Z1813,Z1813⟩,⟨Z2678,(R (R Z7469 u40 40) u104 104),Z2678,Z2678⟩,Z3686⟩,⟨⟨(R u79 (R u78 Z787 78) 79),Z5521,(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨Z1960,Z6568,Z1960,Z1960⟩,⟨(R u88 Z2900 88),(R (R Z7799 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4464,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1274,(R Z5735 u106 106),Z1274,Z1274⟩,⟨Z2257,Z6933,Z2257,Z2257⟩,(R u126 Z3220 126)⟩,⟨⟨(R u79 Z331 79),Z4676,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u22 Z1502 22),Z6044,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2527 113),(R Z7226 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3420⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z5010 u76 76),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1846,Z6264,Z1846,Z1846⟩,⟨Z2724,(R Z7689 u94 94),Z2724,Z2724⟩,Z3758⟩,⟨⟨(R u84 Z948 84),Z5549,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2027 u104 104),Z6608,(R Z2027 u104 104),(R Z2027 u104 104)⟩,Z2965,Z4040⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4520,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 Z1300 28),Z5777,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2318,Z6996,Z2318,Z2318⟩,(R u127 Z3251 127)⟩,⟨⟨(R u88 Z396 88),(R Z4740 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6090,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2545 49),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3506⟩,⟨⟨(R (R u78 Z718 78) u94 94),(R (R Z5040 u76 76) u106 106),(R (R u78 Z718 78) u94 94),(R (R u78 Z718 78) u94 94)⟩,⟨Z1871,Z6344,Z1871,Z1871⟩,⟨(R u126 Z2787 126),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩,Z3823⟩,⟨⟨Z1064,Z5584,Z1064,Z1064⟩,⟨Z2137,Z6656,Z2137,Z2137⟩,(R u63 Z3037 63),(R Z4106 u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4558,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1381,(R Z5843 u106 106),Z1381,Z1381⟩,⟨(R u78 Z2378 78),(R Z7047 u82 82),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R u63 Z3273 63)⟩,⟨⟨Z459,(R Z4967 u76 76),Z459,Z459⟩,⟨(R Z1759 u106 106),Z6148,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2621 113),Z7365,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3619⟩,⟨⟨(R u79 Z747 79),Z5441,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1930,(R Z6512 u94 94),Z1930,Z1930⟩,⟨(R u127 Z2847 127),(R (R Z7750 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3875⟩,⟨⟨(R u22 Z1096 22),Z5623,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2155,(R Z6755 u82 82),Z2155,Z2155⟩,(R u28 Z3089 28),(R Z4344 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4424,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5713,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2245,(R (R Z6866 u40 40) u104 104),Z2245,Z2245⟩,(R u127 (R u126 Z3152 126) 127)⟩,⟨⟨(R u22 Z263 22),Z4630,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1447,(R (R Z6004 u40 40) u104 104),Z1447,Z1447⟩,⟨(R Z2478 u40 40),(R Z7173 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3341⟩,⟨⟨(R Z562 u76 76),(R Z4994 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1818,(R Z6210 u82 82),Z1818,Z1818⟩,⟨(R u84 Z2683 84),Z7481,(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3710⟩,⟨⟨(R u79 Z794 79),Z5527,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1971 u104 104),(R (R Z6576 u40 40) u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2920 49),(R (R Z7818 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4478,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1286,Z5743,Z1286,Z1286⟩,⟨Z2261,Z6940,Z2261,Z2261⟩,(R u126 (R Z3227 u94 94) 126)⟩,⟨⟨(R u79 Z343 79),Z4686,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6062,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z7247 u82 82) u94 94),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3464⟩,⟨⟨(R u79 Z656 79),(R Z5017 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1853,Z6276,Z1853,Z1853⟩,⟨(R u113 Z2733 113),(R Z7693 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3762⟩,⟨⟨(R u84 Z952 84),Z5557,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2084,Z6624,Z2084,Z2084⟩,(R Z2990 u62 62),(R Z4072 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4528 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 Z1304 28),(R Z5798 u106 106),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2342,Z7012,Z2342,Z2342⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z415 1),Z4824,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6098,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2550 49),(R Z7279 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3540⟩,⟨⟨(R (R u78 Z722 78) u94 94),(R Z5047 u76 76),(R (R u78 Z722 78) u94 94),(R (R u78 Z722 78) u94 94)⟩,⟨Z1886,Z6410,Z1886,Z1886⟩,⟨(R u126 Z2796 126),(R Z7725 u94 94),(R u126 Z2796 126),(R u126 Z2796 126)⟩,Z3830⟩,⟨⟨(R Z1072 u86 86),Z5599,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2141,Z6670,Z2141,Z2141⟩,(R u127 Z3051 127),(R Z4116 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4572,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1388 u92 92),Z5853,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u126 Z2388 126),Z7097,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R Z481 u14 14),(R (R Z4972 u76 76) u106 106),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1763 u106 106),Z6168,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2632 113),(R Z7434 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R u79 Z751 79),Z5482,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1934,(R Z6528 u94 94),Z1934,Z1934⟩,⟨Z2855,Z7757,Z2855,Z2855⟩,Z3884⟩,⟨⟨(R Z1153 u24 24),(R Z5633 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2191,Z6773,Z2191,Z2191⟩,Z3100,Z4360⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20963 ok20963)
