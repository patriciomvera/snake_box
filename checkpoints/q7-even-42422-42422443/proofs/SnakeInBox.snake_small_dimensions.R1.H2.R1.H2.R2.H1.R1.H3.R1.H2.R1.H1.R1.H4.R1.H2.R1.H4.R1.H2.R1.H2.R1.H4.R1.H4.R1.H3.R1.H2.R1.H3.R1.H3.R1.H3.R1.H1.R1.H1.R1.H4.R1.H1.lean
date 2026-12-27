import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s31661 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539321) (lf 8707746011679214305340) (lf 57349)) (node (lf 25841409253391) (lf 900819985864507408) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 102266661503034) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 1099000918718709842) (lf 16712130775) (lf 16712130775))) (node (node (lf 11476770955) (lf 107214866432028) (lf 118761349382226) (lf 11476770955)) (node (lf 94905178124558541550600218) (lf 98966247964696) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510321755) (lf 1008906379606097974) (lf 6510321755) (lf 6510321755)) (node (lf 2105595) (lf 945837291111497748) (lf 2105595) (lf 2105595))) (node (node (lf 1237015) (lf 963877534855512118) (lf 1237015) (lf 1237015)) (node (lf 127008023109831) (lf 112162266251292) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990851) (lf 8265123241897275113548) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 990895278289027108) (lf 3178789) (lf 3178789))) (node (node (lf 270351) (lf 117660831416406) (lf 270351) (lf 270351)) (node (lf 1062970472097464516) (lf 963870381587218478) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13429788191944845590604) (lf 14966669354) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3391821) (lf 846770192461004842) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1204359) (lf 3539327) (lf 972880880585080892) (lf 1204359)) (node (lf 6863008549520194945170) (lf 7516717072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348761) (lf 1008916279774150728) (lf 53332287348761) (lf 53332287348761)) (node (lf 66527500640313) (lf 882782497342259212) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9887797112474236461066) (lf 12080930862) (lf 9002984000946279481426) (lf 9887797112474236461066)) (node (lf 1423205656265465914) (lf 837753101896597528) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 68725718491165) (lf 918836586887086138) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067569) (lf 7748515297854340235284) (lf 8658067569) (lf 8658067569))) (node (node (lf 1253401) (lf 1008913531397734458) (lf 1253401) (lf 1253401)) (node (lf 13490512069) (lf 1008908577555300380) (lf 13490512069) (lf 13490512069)) (node (lf 134156258156740) (lf 12818571320) (lf 134156258156740) (lf 134156258156740)) (node (lf 3326251) (lf 990902974870536228) (lf 3326251) (lf 3326251))) (node (node (lf 2214830105) (lf 83564762955792) (lf 2214830105) (lf 2214830105)) (node (lf 8781650092016033906830) (lf 112155286831150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084186217) (lf 118760074313784) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539285) (lf 846774593460338738) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1155205) (lf 109964249595920) (lf 13154189380) (lf 1155205)) (node (lf 31339772796967) (lf 83565970948120) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709622509721) (lf 119858847940698) (lf 123709622509721) (lf 123709622509721)) (node (lf 8389615707) (lf 76972793724940) (lf 8389615707) (lf 8389615707))) (node (node (lf 1224996691971784716) (lf 10939662382) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1597507) (lf 7600977376260437671960) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 112157702848576) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 9002956945263654748180) (lf 3285391) (lf 3285391))) (node (node (lf 14563942553) (lf 123158389325888) (lf 14563942553) (lf 14563942553)) (node (lf 129207314784459) (lf 109959484866588) (lf 129207314784459) (lf 129207314784459)) (node (lf 13282196226605860044900) (lf 1062954524816015372) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473723) (lf 134148204068900) (lf 3473723) (lf 3473723))) (node (node (lf 417827) (lf 100059182235664) (lf 417827) (lf 417827)) (node (lf 7852466259) (lf 927853678659469358) (lf 7852466259) (lf 7852466259)) (node (lf 16577880275) (lf 1004423676336767044) (lf 16577880275) (lf 16577880275)) (node (lf 3473761) (lf 1062952873400696888) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646727) (lf 107212584779800) (lf 115462009143366) (lf 1646727)) (node (lf 35737953558553) (lf 918817891967942680) (lf 35737953558553) (lf 35737953558553)) (node (lf 67626072694859) (lf 100063074844726) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 118756651761676) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14161240211) (lf 113261778591822) (lf 14161240211) (lf 14161240211)) (node (lf 8412634141899923931268) (lf 100059182383132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 876647) (lf 9150503904843137646664) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 11945787428) (lf 3293461) (lf 3293461))) (node (node (lf 33537051025429) (lf 981896882039767116) (lf 33537051025429) (lf 33537051025429)) (node (lf 59928551710733) (lf 136347764326428) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726059) (lf 778276) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 972885277557686310) (lf 3342661) (lf 3342661))) (node (node (lf 10994520702000933650442) (lf 123151745138704) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7852498965) (lf 1117015860944044078) (lf 7852498965) (lf 7852498965)) (node (lf 136355885498548) (lf 14967046232) (lf 136355885498548) (lf 136355885498548)) (node (lf 3342701) (lf 14764703800) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 90119) (lf 3391869) (lf 891816087292264508) (lf 90119)) (node (lf 1466419) (lf 981884780365135888) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 109963242963008) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1062970471157170268) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476885643) (lf 112161125400604) (lf 134154512400466) (lf 11476885643)) (node (lf 138001260109995) (lf 819738699360550936) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369947) (lf 1116992771468492854) (lf 8389369947) (lf 8389369947)) (node (lf 2105535) (lf 97866467393556) (lf 2105535) (lf 2105535))) (node (node (lf 3691175943) (lf 107214598438966) (lf 3691175943) (lf 3691175943)) (node (lf 8486430125394151096454) (lf 123157382692892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 1008918475039309900) (lf 7315726437) (lf 7315726437)) (node (lf 3309861) (lf 891820483057057828) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 1117012567442522202) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8707854107422429315212) (lf 1116992771199516718) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307833233612) (lf 882810542271004722) (lf 130307833233612) (lf 130307833233612)) (node (lf 3408207) (lf 108863060230186) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335435) (lf 107212584452112) (lf 1098981670956892220) (lf 1335435)) (node (lf 8929061901273685835922) (lf 1008916274136809488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288969) (lf 963882482523619404) (lf 6510288969) (lf 6510288969)) (node (lf 113643749955258445145505848) (lf 990868890009763852) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 112159649513604) (lf 107214597963822) (lf 9003002018643323879512) (lf 112159649513604)) (node (lf 1564735) (lf 963853888912883736) (lf 1564735) (lf 1564735)) (node (lf 15034196186) (lf 102262903799866) (lf 15034196186) (lf 15034196186)) (node (lf 8658034785) (lf 9002893894868871446548) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450345598996) (lf 102265521143866) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1663051) (lf 112155286831132) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 860280996711710732) (lf 7047274567) (lf 7047274567)) (node (lf 3522863) (lf 852004) (lf 3522863) (lf 3522863))) (node (node (lf 2214797329) (lf 837753097467133968) (lf 2214797329) (lf 2214797329)) (node (lf 5839151123) (lf 123151745286190) (lf 5839151123) (lf 5839151123)) (node (lf 1657395039200723048) (lf 1004410481660166204) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3490135) (lf 115460666966066) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 119857706909712) (lf 8117513256112264724548) (lf 13221601413)) (node (lf 65424767508519) (lf 83567178907672) (lf 65424767508519) (lf 65424767508519)) (node (lf 136904298930377) (lf 1117015864970772576) (lf 136904298930377) (lf 136904298930377)) (node (lf 16846315707) (lf 7969840193544191967244) (lf 16846315707) (lf 16846315707))) (node (node (lf 1543675923) (lf 8321876003) (lf 1543675923) (lf 1543675923)) (node (lf 680003) (lf 918817894384107544) (lf 680003) (lf 680003)) (node (lf 12987084341976450695200) (lf 113258019799104) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 9002983966861419020308) (lf 3350935) (lf 3350935))) (node (node (lf 3959660571) (lf 136350381572160) (lf 3959660571) (lf 3959660571)) (node (lf 129206509461643) (lf 1008918473160097820) (lf 129206509461643) (lf 129206509461643)) (node (lf 13282196226605860028488) (lf 882810540257738772) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277117) (lf 458790) (lf 3277117) (lf 3277117))) (node (node (lf 160535408844834) (lf 112155286536208) (lf 160535408844834) (lf 160535408844834)) (node (lf 6241804309) (lf 1117004865827602478) (lf 6241804309) (lf 6241804309)) (node (lf 16309182643) (lf 13288333382) (lf 16309182643) (lf 16309182643)) (node (lf 3162467) (lf 945863679390810168) (lf 3162467) (lf 3162467)))) (node (node (node (lf 109961364422788) (lf 963859940656201752) (lf 129755660517446) (lf 109961364422788)) (node (lf 1405158271937331224) (lf 1008889885857529880) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 104576584825608357357895706) (lf 8265042165009354391606) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658419772) (lf 134149814779916) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677893651) (lf 119858848358490) (lf 1677893651) (lf 1677893651)) (node (lf 47834058006599) (lf 112155286683676) (lf 47834058006599) (lf 47834058006599)) (node (lf 106994141370981130044981282) (lf 9150548940839411433544) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 115454224302116) (lf 3473689) (lf 3473689))) (node (node (lf 33537050976269) (lf 112163273277516) (lf 33537050976269) (lf 33537050976269)) (node (lf 59929625468941) (lf 109963242962990) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250155) (lf 134153237332004) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 1098987168514752550) (lf 3260743) (lf 3260743))) (node (node (lf 12550758539) (lf 100067638165520) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262711205908) (lf 136347764326446) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 2023543) (lf 852063) (lf 2023543) (lf 2023543)) (node (lf 3457393) (lf 990907372917112888) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548883) (lf 3506557) (lf 120958896275516) (lf 548883)) (node (lf 11289920815357025861650) (lf 100063880069136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 119858847760448) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440393785) (lf 666609714423037964) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1155085) (lf 119857706909724) (lf 134154915053656) (lf 1155085)) (node (lf 9224227824150619963546) (lf 8043600154838469885976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8389402717) (lf 981886979388473402) (lf 8389402717) (lf 8389402717)) (node (lf 2023663) (lf 945837291111645204) (lf 2023663) (lf 2023663))) (node (node (lf 12282175639) (lf 102265520652346) (lf 12282175639) (lf 12282175639)) (node (lf 48933166964805) (lf 100059853537308) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 9150593980134220103758) (lf 7852630117) (lf 7852630117)) (node (lf 3227943) (lf 972885277557686308) (lf 3227943) (lf 3227943))) (node (node (lf 1564833) (lf 123158389456992) (lf 1564833) (lf 1564833)) (node (lf 12322920488879339945998) (lf 918836583665713198) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211023) (lf 945860937054306354) (lf 7584211023) (lf 7584211023)) (node (lf 3539279) (lf 11409358890) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7158066364012550996100) (lf 12080930832) (lf 7969885260326791331908) (lf 7158066364012550996100)) (node (lf 134702859460757) (lf 963882476215304208) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973286937) (lf 112162266644556) (lf 5973286937) (lf 5973286937)) (node (lf 1153058410315284696) (lf 97865930522636) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3154255887) (lf 4496818222) (lf 3154255887) (lf 3154255887)) (node (lf 516143) (lf 1116976278525181976) (lf 516143) (lf 516143)) (node (lf 794719) (lf 981894675969933376) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 118757188632596) (lf 8657838145) (lf 8657838145))) (node (node (lf 10330573028833030774806) (lf 112163272884288) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 99740291233317385855918146) (lf 7516717084) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 6912794663) (lf 891817738975625228) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 990907372917112868) (lf 3277107) (lf 3277107))) (node (node (lf 6509830161) (lf 963853888912556048) (lf 6509830161) (lf 6509830161)) (node (lf 133605361344659) (lf 918844280247222318) (lf 133605361344659) (lf 133605361344659)) (node (lf 7852679251) (lf 945860937725395004) (lf 7852679251) (lf 7852679251)) (node (lf 3473755) (lf 129754318340146) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4765048839) (lf 13087146000) (lf 972885278631592004) (lf 4765048839)) (node (lf 65424633258007) (lf 1008889885857382424) (lf 65424633258007) (lf 65424633258007)) (node (lf 1117015867454570696) (lf 136351522455672) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1130536563082215610) (lf 8117450174931155845132) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 5570453523) (lf 100067639058486) (lf 5570453523) (lf 5570453523)) (node (lf 1728707) (lf 8265105198911463276568) (lf 1728707) (lf 1728707)) (node (lf 1153045214564942040) (lf 1117015860944044096) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326221) (lf 3758407716) (lf 3326221) (lf 3326221))) (node (node (lf 6107389979) (lf 13087244352) (lf 6107389979) (lf 6107389979)) (node (lf 8634058123378647646346) (lf 113258019799068) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742795) (lf 14966489108) (lf 7315742795) (lf 7315742795)) (node (lf 3440961) (lf 12616957990) (lf 3440961) (lf 3440961))) (node (node (lf 30239724199943) (lf 12079972368) (lf 30239724199943) (lf 30239724199943)) (node (lf 6241853509) (lf 113258019799086) (lf 6241853509) (lf 6241853509)) (node (lf 68727597867109) (lf 13556768842) (lf 68727597867109) (lf 68727597867109)) (node (lf 3342691) (lf 1098986069003108408) (lf 3342691) (lf 3342691)))) (node (node (node (lf 2885787659) (lf 107212585173016) (lf 118760812511306) (lf 2885787659)) (node (lf 1405189058732695576) (lf 819754098428919832) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 138003542139083) (lf 7896125297933001785398) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792886373586534460) (lf 882786895388770324) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 99516071190675) (lf 13087703152) (lf 99516071190675) (lf 99516071190675)) (node (lf 98530627489893313900199942) (lf 123151745138716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876163) (lf 9150593976835685220424) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 129749620293668) (lf 3473693) (lf 3473693))) (node (node (lf 85835946946058649289785356) (lf 113262784806990) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 130305886871749) (lf 119858847760430) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 1564710) (lf 68727060930667) (lf 68727060930667)) (node (lf 3408201) (lf 14764703782) (lf 3408201) (lf 3408201))) (node (node (lf 1548459) (lf 112162266251280) (lf 1548459) (lf 1548459)) (node (lf 65426781003847) (lf 918834391621926966) (lf 65426781003847) (lf 65426781003847)) (node (lf 8121147447) (lf 15838576735) (lf 8121147447) (lf 8121147447)) (node (lf 3178869) (lf 1098999263142838328) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 8117513251714218213436) (lf 1204357)) (node (lf 102816485367955) (lf 109955995140112) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120901719) (lf 12080611392) (lf 8120901719) (lf 8120901719)) (node (lf 66528306077785) (lf 7969660049559096819724) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 42332338626565) (lf 10939662364) (lf 15838576744) (lf 42332338626565)) (node (lf 68723839311931) (lf 819738703387082776) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057693) (lf 8265042167208377647162) (lf 68725987057693) (lf 68725987057693)) (node (lf 1958079) (lf 103364025614356) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 927848738104918074) (lf 12282159239) (lf 12282159239)) (node (lf 1477229061188665412) (lf 100063880069148) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 6778560549) (lf 1117012562677792858) (lf 6778560549) (lf 6778560549)) (node (lf 3195179) (lf 1098986069003108388) (lf 3195179) (lf 3195179))) (node (node (lf 1237135) (lf 136352529055856) (lf 1237135) (lf 1237135)) (node (lf 1071978770998051014) (lf 102262098051118) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 103360468844600) (lf 16040943823) (lf 16040943823)) (node (lf 3342675) (lf 846774590507515954) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630618117) (lf 102265520603152) (lf 8707773037675025088580) (lf 4630618117)) (node (lf 134152566751380) (lf 1117015860944044048) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769369) (lf 1008923976355545174) (lf 66526963769369) (lf 66526963769369)) (node (lf 140754200477912) (lf 9395699724) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 13892706443) (lf 117660831105070) (lf 13892706443) (lf 13892706443)) (node (lf 11806492703664705601592) (lf 8265042148516679974936) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1843423) (lf 109959484866624) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 134150351650836) (lf 3187075) (lf 3187075))) (node (node (lf 14563877015) (lf 117660831105088) (lf 14563877015) (lf 14563877015)) (node (lf 99740291233317385788735498) (lf 963880277192015900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642343) (lf 14966423564) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211577) (lf 1062968266563715108) (lf 3211577) (lf 3211577))) (node (node (lf 1335331) (lf 1116976278524854288) (lf 1335331) (lf 1335331)) (node (lf 1089990970752647314) (lf 1008916274136809518) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896691) (lf 13154902084) (lf 16577896691) (lf 16577896691)) (node (lf 3318163) (lf 945859281344233528) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13355835527) (lf 107212584484888) (lf 1062957271447568452) (lf 13355835527)) (node (lf 104465887019158) (lf 819738698689396760) (lf 104465887019158) (lf 104465887019158)) (node (lf 9150593986187843141784) (lf 918834384642506806) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 70926889558125) (lf 111060070252556) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14161191059) (lf 107214867431482) (lf 14161191059) (lf 14161191059)) (node (lf 125907840344261) (lf 9150593950447406153752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909216) (lf 136347764326464) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 882798990016725028) (lf 3457297) (lf 3457297))) (node (node (lf 14698111115) (lf 109964249923656) (lf 14698111115) (lf 14698111115)) (node (lf 59928551710789) (lf 119855089664028) (lf 59928551710789) (lf 59928551710789)) (node (lf 7181262891) (lf 1099000914557960212) (lf 7181262891) (lf 7181262891)) (node (lf 3547567) (lf 103361072824358) (lf 3547567) (lf 3547567))) (node (node (lf 10847144912192639614982) (lf 109955994992656) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973254165) (lf 119854284357678) (lf 5973254165) (lf 5973254165)) (node (lf 136905641320629) (lf 14093639762) (lf 136905641320629) (lf 136905641320629)) (node (lf 3309929) (lf 1062960569982206008) (lf 3309929) (lf 3309929)))) (node (node (node (lf 5033385995) (lf 12080930844) (lf 134153975529546) (lf 5033385995)) (node (lf 67624059232299) (lf 927840489486008344) (lf 67624059232299) (lf 67624059232299)) (node (lf 9224371956933029675162) (lf 9150512902146787754038) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 990873288056274964) (lf 1007735) (lf 1007735))) (node (node (lf 98966248267922) (lf 100066497396790) (lf 98966248267922) (lf 98966248267922)) (node (lf 118211393167559) (lf 100067638165532) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892547) (lf 1117002667073142856) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 909830483788398628) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663780156267462668) (lf 1008923977362178134) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 130306960629957) (lf 12080611374) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930637) (lf 882810541734133802) (lf 68727060930637) (lf 68727060930637)) (node (lf 3162443) (lf 1098993765584617510) (lf 3162443) (lf 3162443))) (node (node (lf 1548429) (lf 12080513040) (lf 1548429) (lf 1548429)) (node (lf 103367511432038939215052822) (lf 1008906384169500726) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 16375513183) (lf 7986667575) (lf 7986667575)) (node (lf 3408249) (lf 7748515319844572790844) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 90117) (lf 3187075) (lf 9002893916859104002108) (lf 90117)) (node (lf 61026049810471) (lf 918834384642424848) (lf 61026049810471) (lf 61026049810471)) (node (lf 118211661586583) (lf 900822192135667770) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 118760074444888) (lf 16712130743) (lf 16712130743))) (node (node (lf 13624254603) (lf 10939269148) (lf 120960372670546) (lf 13624254603)) (node (lf 103916399648923) (lf 1116991673835913240) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555817037) (lf 9150593966940080570422) (lf 53332555817037) (lf 53332555817037)) (node (lf 2105591) (lf 972858889278373908) (lf 2105591) (lf 2105591))) (node (node (lf 3691192343) (lf 981891933365026870) (lf 3691192343) (lf 3691192343)) (node (lf 127007486173319) (lf 113261777895452) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 9150566957436944203852) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 103361072824356) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 1008926176385433690) (lf 221207) (lf 221207)) (node (lf 990904631520952460) (lf 981884780365135918) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13429788193594314358860) (lf 105014769811498) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3440973) (lf 11408965674) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335431) (lf 10939293760) (lf 9002983988851651575868) (lf 1335431)) (node (lf 8929061901273753084066) (lf 136347495432208) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 66526426882121) (lf 109963243290696) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 909804095509135372) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9887797112474035109892) (lf 13087703086) (lf 8707854110164899299410) (lf 9887797112474035109892)) (node (lf 1423205656064114716) (lf 900803493190172696) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 105181121531399715726917660) (lf 927843786141843514) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8658067553) (lf 7969876226739257507860) (lf 8658067553) (lf 8658067553))) (node (node (lf 31337759301653) (lf 102265521045562) (lf 31337759301653) (lf 31337759301653)) (node (lf 14564270279) (lf 102262098051100) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 107764958093380) (lf 1892455) (lf 1892455)) (node (lf 3359023) (lf 14093533220) (lf 3359023) (lf 3359023))) (node (node (lf 2214830097) (lf 83565970915344) (lf 2214830097) (lf 2214830097)) (node (lf 1728595) (lf 113254932676654) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242088) (lf 120959097602104) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359063) (lf 107764085456946) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1220741) (lf 112161125400592) (lf 129755526299716) (lf 1220741)) (node (lf 31339772796951) (lf 98966247276568) (lf 31339772796951) (lf 31339772796951)) (node (lf 136903762043081) (lf 1117012566435889242) (lf 136903762043081) (lf 136903762043081)) (node (lf 8389615675) (lf 1062926485121597452) (lf 8389615675) (lf 8389615675))) (node (node (lf 149535729000462) (lf 7516741678) (lf 149535729000462) (lf 149535729000462)) (node (lf 565315) (lf 7896125281440327368728) (lf 565315) (lf 565315)) (node (lf 12987084341976450695256) (lf 1117004865827602496) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 8117540251321749930004) (lf 3293443) (lf 3293443))) (node (node (lf 972865490711134356) (lf 10939662400) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 120410282221707) (lf 927853678659469340) (lf 120410282221707) (lf 120410282221707)) (node (lf 13282160193960349040712) (lf 1098983321835044876) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3506491) (lf 1099008059235991588) (lf 3506491) (lf 3506491))) (node (node (lf 1400995) (lf 102258473926672) (lf 1400995) (lf 1400995)) (node (lf 5973368853) (lf 981896874993221678) (lf 5973368853) (lf 5973368853)) (node (lf 16577880243) (lf 107764958167108) (lf 16577880243) (lf 16577880243)) (node (lf 3490145) (lf 1098981670956531768) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1253509) (lf 900827138058944536) (lf 118760544075846) (lf 1253509)) (node (lf 66524816023607) (lf 927825091356901400) (lf 66524816023607) (lf 66524816023607)) (node (lf 50033349713947) (lf 1116992771199598646) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727329235005) (lf 120955675049996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14161436819) (lf 113262785364046) (lf 14161436819) (lf 14161436819)) (node (lf 1026930679425286276) (lf 102258474074140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942183) (lf 918844283468480584) (lf 942183) (lf 942183)) (node (lf 3375385) (lf 972875381952888868) (lf 3375385) (lf 3375385))) (node (node (lf 33537051025421) (lf 112161125695564) (lf 33537051025421) (lf 33537051025421)) (node (lf 59929625468997) (lf 100067638165550) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943819) (lf 1826852) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 1098986069003108390) (lf 3162439) (lf 3162439))) (node (node (lf 10994736881380318601250) (lf 7516569616) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7852302357) (lf 123153624596526) (lf 7852302357) (lf 7852302357)) (node (lf 1117027414004498612) (lf 14764728412) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3285391) (lf 852024) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3416479) (lf 111063291478076) (lf 155655)) (node (lf 11289668611578869858322) (lf 1008906378532012048) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 112162266251328) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1098999268176199772) (lf 16577781943) (lf 16577781943))) (node (node (lf 13624369291) (lf 113262784528412) (lf 120960775323736) (lf 13624369291)) (node (lf 7010609527555859234970) (lf 7379517368183718068248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 6241869853) (lf 900822184887844922) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 846758097833099284) (lf 2056439) (lf 2056439))) (node (node (lf 5838921751) (lf 1116999922186387510) (lf 5838921751) (lf 5838921751)) (node (lf 8486466154191170060422) (lf 12080513052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 1117004865827897420) (lf 7852597349) (lf 7852597349)) (node (lf 3326245) (lf 909834881834975268) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 119857707188314) (lf 1319067) (lf 1319067)) (node (lf 1062970472097415308) (lf 100063880069166) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 891817741525762098) (lf 1957999) (lf 1957999)) (node (lf 3440975) (lf 115460130095146) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1597579) (lf 10938974224) (lf 7453376426261984362564) (lf 1597579)) (node (lf 103915996995733) (lf 109958679560208) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120967257) (lf 1008918478797406284) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955257345633878072) (lf 846753699786440716) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1171471) (lf 102265520603182) (lf 1062968266563846232) (lf 1171471)) (node (lf 532543) (lf 981868287690801176) (lf 532543) (lf 532543)) (node (lf 123160135155916) (lf 1116994970491748410) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034753) (lf 108861583835156) (lf 8658034753) (lf 8658034753))) (node (node (lf 10330573015638421454868) (lf 107214866972730) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 50033081294923) (lf 113254932676636) (lf 50033081294923) (lf 50033081294923)) (node (lf 7047274535) (lf 860285394758287372) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 15838576676) (lf 3162419) (lf 3162419))) (node (node (lf 4362346521) (lf 83567178874896) (lf 4362346521) (lf 4362346521)) (node (lf 7718264915) (lf 7516717102) (lf 7718264915) (lf 7718264915)) (node (lf 1657395039200706664) (lf 891817742196850748) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3359067) (lf 118759201898546) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 123156241842192) (lf 945863680867319876) (lf 13221666949)) (node (lf 65424767508503) (lf 900803493189877784) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622395033) (lf 123157382922336) (lf 123709622395033) (lf 123709622395033)) (node (lf 16846250203) (lf 7453367388276404027404) (lf 16846250203) (lf 16846250203))) (node (node (lf 3422724115) (lf 10939760686) (lf 3422724115) (lf 3422724115)) (node (lf 1614019) (lf 9150503878454858579992) (lf 1614019) (lf 1614019)) (node (lf 12987084341976450662432) (lf 1117010363385823296) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3178765) (lf 9003001981259928535060) (lf 3178765) (lf 3178765))) (node (node (lf 6107144219) (lf 136347495456832) (lf 6107144219) (lf 6107144219)) (node (lf 8634058124478226456770) (lf 112157702848540) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 1004410478975811604) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 882808885621522470) (lf 3350935) (lf 3350935))) (node (node (lf 1315106069256880132) (lf 123151744991248) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7852417093) (lf 112158508154926) (lf 7852417093) (lf 7852417093)) (node (lf 2007157) (lf 14966898758) (lf 2007157) (lf 2007157)) (node (lf 3195235) (lf 972885277557686328) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1138699) (lf 963877532842246168) (lf 134153707094086) (lf 1138699)) (node (lf 1405189058732695606) (lf 83570400280600) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510733439179) (lf 900819988549009462) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672658288700) (lf 9002956940865608237068) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946361877) (lf 119859855130714) (lf 1946361877) (lf 1946361877)) (node (lf 47833655336967) (lf 113254932529180) (lf 47833655336967) (lf 47833655336967)) (node (lf 1892581) (lf 963880279742267464) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 118753161838628) (lf 3490073) (lf 3490073))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 51129237020685) (lf 51129237020685)) (node (lf 12249124504285601153092) (lf 112162266251310) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15772246187) (lf 103360468844582) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 13556596774) (lf 3293511) (lf 3293511))) (node (node (lf 15772115115) (lf 102266661453840) (lf 15772115115) (lf 15772115115)) (node (lf 12544308438262711091220) (lf 837769598329110582) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 8121147507) (lf 1826920) (lf 8121147507) (lf 8121147507)) (node (lf 3482023) (lf 1062964968028782648) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539325) (lf 12617318460) (lf 77978150488493595035746308)) (node (lf 102816619602099) (lf 102258876825616) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777753) (lf 123157382692928) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 7231790286609372577804) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15944059559947) (lf 119859854393372) (lf 14764802140) (lf 15944059559947)) (node (lf 9224227823600260169882) (lf 8264961083723387158552) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321693) (lf 1008908577555349562) (lf 6510321693) (lf 6510321693)) (node (lf 2023647) (lf 990873288056438804) (lf 2023647) (lf 2023647))) (node (node (lf 14429659287) (lf 107214866481210) (lf 14429659287) (lf 14429659287)) (node (lf 57729259987013) (lf 900819985864507420) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693637) (lf 1117005965608026190) (lf 7315693637) (lf 7315693637)) (node (lf 3309863) (lf 990899676335603748) (lf 3309863) (lf 3309863))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 1269911) (lf 1269911)) (node (lf 12322920488879339913230) (lf 927843783054671918) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584210991) (lf 990896933328093234) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 129753781469226) (lf 3162451) (lf 3162451)))) (node (node (node (lf 1089541) (lf 13087703056) (lf 111063828348996) (lf 1089541)) (node (lf 103366241173652) (lf 112157702848528) (lf 103366241173652) (lf 103366241173652)) (node (lf 8120901657) (lf 963883582035247182) (lf 8120901657) (lf 8120901657)) (node (lf 140754200477940) (lf 846753699786588172) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 5301739535) (lf 13086752814) (lf 5301739535) (lf 5301739535)) (node (lf 1564859) (lf 83571205734424) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 1008916274136809536) (lf 778331) (lf 778331)) (node (lf 17249018081) (lf 120956211920916) (lf 17249018081) (lf 17249018081))) (node (node (lf 10330573028833030774804) (lf 113260637044800) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 99739700883462732043010058) (lf 136347495432220) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911047) (lf 909832137485139980) (lf 16040911047) (lf 16040911047)) (node (lf 3326259) (lf 1098993765584617508) (lf 3326259) (lf 3326259))) (node (node (lf 6510092321) (lf 981868287690473488) (lf 6510092321) (lf 6510092321)) (node (lf 1089990970954113218) (lf 927851479636181038) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 105015977771068) (lf 7852679219) (lf 7852679219)) (node (lf 3490139) (lf 134152364916786) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1171591) (lf 136352529055760) (lf 9002983993249698086980) (lf 1171591)) (node (lf 65424633159703) (lf 1116976278524887064) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008925627905540248) (lf 837769590544482358) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 68727732084845) (lf 8707745985290935238668) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10134659219) (lf 107214598996022) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 9150548914451132366872) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 123153624596544) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375377) (lf 103358119854116) (lf 3375377) (lf 3375377))) (node (node (lf 12550627475) (lf 963880284506996808) (lf 12550627475) (lf 12550627475)) (node (lf 8634058124478159274122) (lf 981902372551442460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 990896931314827284) (lf 7315742763) (lf 7315742763)) (node (lf 3473729) (lf 945859281344233510) (lf 3473729) (lf 3473729))) (node (node (lf 56628540203047) (lf 100059182383120) (lf 56628540203047) (lf 56628540203047)) (node (lf 7852499033) (lf 1008923970718318638) (lf 7852499033) (lf 7852499033)) (node (lf 8389599349) (lf 14966931530) (lf 8389599349) (lf 8389599349)) (node (lf 3178857) (lf 13288128568) (lf 3178857) (lf 3178857)))) (node (node (node (lf 5033271307) (lf 1116999920173121560) (lf 120959835799626) (lf 5033271307)) (node (lf 1531963) (lf 98966247571480) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 918834387058524214) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056891) (lf 9932406804) (lf 1056891) (lf 1056891))) (node (node (lf 99516071190661) (lf 12080930940) (lf 99516071190661) (lf 99516071190661)) (node (lf 98531217785703672605851654) (lf 7516569628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876131) (lf 1008916276016054344) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 134148203675684) (lf 3490077) (lf 3490077))) (node (node (lf 85837127537679366701088780) (lf 113262784905294) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 112713566560397) (lf 123157382692910) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129722712141) (lf 778278) (lf 62129722712141) (lf 62129722712141)) (node (lf 3424585) (lf 852006) (lf 3424585) (lf 3424585))) (node (node (lf 1400973) (lf 117659824472080) (lf 1400973) (lf 1400973)) (node (lf 65426780905495) (lf 927841590876684342) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896983) (lf 15839518828) (lf 7986896983) (lf 7986896983)) (node (lf 3277173) (lf 129749620686904) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1335429) (lf 3441023) (lf 945859282820808764) (lf 1335429)) (node (lf 133603213615283) (lf 112155286831120) (lf 133603213615283) (lf 133603213615283)) (node (lf 5973401625) (lf 918844287226576968) (lf 5973401625) (lf 5973401625)) (node (lf 66528306077753) (lf 8117234002149041668108) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 42333143965709) (lf 136352529055772) (lf 16375513192) (lf 42333143965709)) (node (lf 68723570860061) (lf 837753097870065688) (lf 68723570860061) (lf 68723570860061)) (node (lf 8389369933) (lf 900822187572265018) (lf 8389369933) (lf 8389369933)) (node (lf 9445859000902036996286) (lf 7969840197942238478356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 963877535123947578) (lf 14429642887) (lf 14429642887)) (node (lf 1477237858288345158) (lf 900822184887795740) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 16443613413) (lf 1117015861212676192) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 13288128548) (lf 3244331) (lf 3244331))) (node (node (lf 1564823) (lf 10939760752) (lf 1564823) (lf 1564823)) (node (lf 999912930287337614) (lf 1116994970222805038) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040911055) (lf 516152) (lf 16040911055) (lf 16040911055)) (node (lf 3391829) (lf 11945836594) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 107214866432016) (lf 115461874925636) (lf 2483200005)) (node (lf 1098981675319574676) (lf 136347495825424) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 66526426767385) (lf 117659824685142) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200461528) (lf 945832893065134092) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 13892706439) (lf 119857706909742) (lf 13892706439) (lf 13892706439)) (node (lf 96718788228421268288241696) (lf 900803495874592792) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 963882476215304256) (lf 1827035) (lf 1827035)) (node (lf 3195139) (lf 7969939277134040809492) (lf 3195139) (lf 3195139))) (node (node (lf 10805780629) (lf 119857706909760) (lf 10805780629) (lf 10805780629)) (node (lf 120410416455883) (lf 1008916274136809500) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500755017) (lf 945860934504169484) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277113) (lf 1098997064119549988) (lf 3277113) (lf 3277113))) (node (node (lf 303139) (lf 83571205406736) (lf 303139) (lf 303139)) (node (lf 8929206034056095482002) (lf 109958679560238) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 13154115652) (lf 16846332147) (lf 16846332147)) (node (lf 3375457) (lf 972880879511109688) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 878301993096364056) (lf 1098986069003403332) (lf 13355901063)) (node (lf 135252682399922) (lf 837753097467314200) (lf 135252682399922) (lf 135252682399922)) (node (lf 1117015867454455960) (lf 927841584031465526) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 70926889558077) (lf 8117477196528920117260) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 12013723795) (lf 12080119843) (lf 12013723795) (lf 12013723795)) (node (lf 112713432342661) (lf 1116976278525575192) (lf 112713432342661) (lf 112713432342661)) (node (lf 843877) (lf 7896125307828606435400) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 11408850980) (lf 3490065) (lf 3490065))) (node (node (lf 14698373275) (lf 1117002671837872200) (lf 14698373275) (lf 14698373275)) (node (lf 42336231399437) (lf 1117015860944044060) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040960235) (lf 105015977410596) (lf 16040960235) (lf 16040960235)) (node (lf 3178821) (lf 1062952873400696870) (lf 3178821) (lf 3178821))) (node (node (lf 88859811120685952352403462) (lf 112155286683664) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7852466197) (lf 1117012562409111598) (lf 7852466197) (lf 7852466197)) (node (lf 136905641205941) (lf 14966997074) (lf 136905641205941) (lf 136905641205941)) (node (lf 3342697) (lf 1098989367538040888) (lf 3342697) (lf 3342697)))) (node (node (node (lf 5033517067) (lf 100066497314844) (lf 7969939306820854759498) (lf 5033517067)) (node (lf 32439015923739) (lf 963869286505037848) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029609626) (lf 963870383332311094) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 1098959680723779604) (lf 1007727) (lf 1007727))) (node (node (lf 810731505810817156) (lf 107214598045750) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 127007486189767) (lf 102266661453852) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892515) (lf 9150512914241415659596) (lf 1892515) (lf 1892515)) (node (lf 3473695) (lf 12616957988) (lf 3473695) (lf 3473695))) (node (node (lf 85837127663781805736230924) (lf 117660831318102) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 121509793800333) (lf 100059853537326) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788193594314408036) (lf 891817740988891178) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244363) (lf 118754235842598) (lf 3244363) (lf 3244363))) (node (node (lf 1941693) (lf 136351522422800) (lf 1941693) (lf 1941693)) (node (lf 119311441748167) (lf 100067638640694) (lf 119311441748167) (lf 119311441748167)) (node (lf 113038991888536552793096246) (lf 16376389748) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (node (lf 3424633) (lf 7969876248729490063420) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 108864268189756) (lf 155653)) (node (lf 11142328850567594852366) (lf 927841584031383568) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804116164759) (lf 102266661896250) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 1098997069152944216) (lf 16577880279) (lf 16577880279))) (node (node (lf 11476787339) (lf 13086752796) (lf 14093713490) (lf 11476787339)) (node (lf 138001394393267) (lf 98966248063000) (lf 138001394393267) (lf 138001394393267)) (node (lf 53332555816989) (lf 1116992771199991862) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105583) (lf 1098959680723795988) (lf 2105583) (lf 2105583))) (node (node (lf 5838675991) (lf 1008913531129298998) (lf 5838675991) (lf 5838675991)) (node (lf 8486466157489772093634) (lf 117659824472092) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8929278100447367282850) (lf 981896877275037772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 1062952873400696868) (lf 3227941) (lf 3227941))) (node (node (lf 221199) (lf 119857707090010) (lf 221199) (lf 221199)) (node (lf 1062962225558880396) (lf 1008906378532012078) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906726093) (lf 860290894866645042) (lf 15906726093) (lf 15906726093)) (node (lf 3490125) (lf 7305793452179133595690) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597575) (lf 83565232717840) (lf 990895279094595644) (lf 1597575)) (node (lf 8929043885775664726162) (lf 8322023440) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106505241) (lf 109963243389000) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950812216) (lf 9395535884) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9887797112474236461060) (lf 100059182383139) (lf 9003002015344788996178) (lf 9887797112474236461060)) (node (lf 12685107381) (lf 918817891968090136) (lf 12685107381) (lf 12685107381)) (node (lf 123709890977997) (lf 9150566947541339553850) (lf 123709890977997) (lf 123709890977997)) (node (lf 8658067521) (lf 8117450179329202356244) (lf 8658067521) (lf 8658067521))) (node (node (lf 31338296188949) (lf 107214866874426) (lf 31338296188949) (lf 31338296188949)) (node (lf 14564270277) (lf 1116994970222805020) (lf 14564270277) (lf 14564270277)) (node (lf 7449944167) (lf 120959097626716) (lf 7449944167) (lf 7449944167)) (node (lf 3457327) (lf 14496235556) (lf 3457327) (lf 3457327))) (node (node (lf 4362346525) (lf 98966247243792) (lf 4362346525) (lf 4362346525)) (node (lf 6107619411) (lf 117653516058670) (lf 6107619411) (lf 6107619411)) (node (lf 1657386792662171752) (lf 12818645048) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3408215) (lf 108863597101106) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1613957) (lf 113260637044752) (lf 134153572876356) (lf 1613957)) (node (lf 65424767508531) (lf 819738698689249304) (lf 65424767508531) (lf 65424767508531)) (node (lf 119311441666201) (lf 119858848039002) (lf 119311441666201) (lf 119311441666201)) (node (lf 8255135803) (lf 1098955282677432332) (lf 8255135803) (lf 8255135803))) (node (node (lf 149535729000460) (lf 13087146030) (lf 149535729000460) (lf 149535729000460)) (node (lf 581699) (lf 8043699234030272217112) (lf 581699) (lf 581699)) (node (lf 12986944728738600517664) (lf 112158508154944) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 972858890352525332) (lf 3318163) (lf 3318163))) (node (node (lf 1269787) (lf 13087146048) (lf 1269787) (lf 1269787)) (node (lf 129207314800843) (lf 963882476215304220) (lf 129207314800843) (lf 129207314800843)) (node (lf 13282196222757368004680) (lf 105013293023252) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3522875) (lf 11945787430) (lf 3522875) (lf 3522875))) (node (node (lf 1466531) (lf 4295196688) (lf 1466531) (lf 1466531)) (node (lf 6241804357) (lf 1008918473160097838) (lf 6241804357) (lf 6241804357)) (node (lf 16846315731) (lf 1099000917779185732) (lf 16846315731) (lf 16846315731)) (node (lf 3514795) (lf 909834881834975288) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1646725) (lf 918823944382414872) (lf 120959567364166) (lf 1646725)) (node (lf 66524279136281) (lf 963853888912736280) (lf 66524279136281) (lf 66524279136281)) (node (lf 104576584825608357357961290) (lf 100063880151094) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 68726792364093) (lf 9396092940) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 7748434236364146507923) (lf 117659825102934) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026932878448541828) (lf 4295344156) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 942187) (lf 8265105225299742343240) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 103358120001572) (lf 3408153) (lf 3408153))) (node (node (lf 18143888187405) (lf 1117004870861127756) (lf 18143888187405) (lf 18143888187405)) (node (lf 51132458639373) (lf 102266661453870) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943787) (lf 120959097602084) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 13288128550) (lf 3211591) (lf 3211591))) (node (node (lf 10994736874783047434250) (lf 136347495284752) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12544308438262711205956) (lf 136347495825454) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 134706416615604) (lf 14967079004) (lf 134706416615604) (lf 134706416615604)) (node (lf 3375473) (lf 15838576696) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3441021) (lf 115461338054716) (lf 155659)) (node (lf 11289920815357227327522) (lf 100063074762768) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061571222) (lf 113261777895488) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 134153237332072) (lf 16577650871) (lf 16577650871))) (node (node (lf 13624500363) (lf 117658683621404) (lf 14496366680) (lf 13624500363)) (node (lf 9224227824150620029098) (lf 7527091320773662916632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 68725718605853) (lf 918836583665762362) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056431) (lf 882786895388934164) (lf 2056431) (lf 2056431))) (node (node (lf 10268893331) (lf 100066497888310) (lf 10268893331) (lf 10268893331)) (node (lf 8486466157489704943750) (lf 136351522422812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 112158508449868) (lf 7047258181) (lf 7047258181)) (node (lf 3162407) (lf 13153894436) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 119859854671962) (lf 1319063) (lf 1319063)) (node (lf 1695823) (lf 102258876825646) (lf 1695823) (lf 1695823)) (node (lf 7584211051) (lf 12819251250) (lf 7584211051) (lf 7584211051)) (node (lf 3457359) (lf 118758665027626) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1335443) (lf 13086457872) (lf 108864805060676) (lf 1335443)) (node (lf 134702859460787) (lf 1117002666804314128) (lf 134702859460787) (lf 134702859460787)) (node (lf 6510288921) (lf 112162266546252) (lf 6510288921) (lf 6510288921)) (node (lf 136905775554777) (lf 9395552268) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1140973579) (lf 107214866432046) (lf 1098997064119681112) (lf 1140973579)) (node (lf 516155) (lf 1008889885857677336) (lf 516155) (lf 516155)) (node (lf 14832845004) (lf 918844280247222336) (lf 14832845004) (lf 14832845004)) (node (lf 8657969249) (lf 111060607123476) (lf 8657969249) (lf 8657969249))) (node (node (lf 84628054252200188107210772) (lf 109964249595968) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 58829979639883) (lf 117653516058652) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986798663) (lf 105012756152332) (lf 7986798663) (lf 7986798663)) (node (lf 3195187) (lf 16375513124) (lf 3195187) (lf 3195187))) (node (node (lf 6509830169) (lf 918817891967762448) (lf 6509830169) (lf 6509830169)) (node (lf 102158438020456222074355730) (lf 136347495432238) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1990771) (lf 12819333180) (lf 1990771) (lf 1990771)) (node (lf 3391835) (lf 120958225186866) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 123158389325840) (lf 9002956971651933814852) (lf 1105927)) (node (lf 30239992635415) (lf 918817891967795224) (lf 30239992635415) (lf 30239992635415)) (node (lf 136904298930329) (lf 136351522422896) (lf 136904298930329) (lf 136904298930329)) (node (lf 16846250171) (lf 107761535320076) (lf 16846250171) (lf 16846250171))) (node (node (lf 5570207763) (lf 8322048046) (lf 5570207763) (lf 5570207763)) (node (lf 1630403) (lf 918817895189413912) (lf 1630403) (lf 1630403)) (node (lf 141302345474265) (lf 1117012562409111616) (lf 141302345474265) (lf 141302345474265)) (node (lf 3244301) (lf 1098959680724336660) (lf 3244301) (lf 3244301))) (node (node (lf 3959644179) (lf 136352529055808) (lf 3959644179) (lf 3959644179)) (node (lf 8043708269824413548682) (lf 1117004865827602460) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976939) (lf 12819005460) (lf 7449976939) (lf 7449976939)) (node (lf 3375425) (lf 891816085010481190) (lf 3375425) (lf 3375425))) (node (node (lf 1315106069256880132) (lf 136347495137296) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 5570600981) (lf 1008919572671741998) (lf 5570600981) (lf 5570600981)) (node (lf 8121131123) (lf 990900776048754758) (lf 8121131123) (lf 8121131123)) (node (lf 3228003) (lf 990899676335603768) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1006739467) (lf 981891931351760920) (lf 972886378143219782) (lf 1006739467)) (node (lf 11511308769138242404376) (lf 1116976278525034520) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 138003542139091) (lf 9150485880549023481910) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672121417788) (lf 8117540246923703418892) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1677893637) (lf 123158390014048) (lf 1677893637) (lf 1677893637)) (node (lf 56630687948871) (lf 117653515911196) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925349) (lf 981894677446475848) (lf 1925349) (lf 1925349)) (node (lf 3375389) (lf 120952453529636) (lf 3375389) (lf 3375389))) (node (node (lf 51131384569877) (lf 1008919579315667022) (lf 51131384569877) (lf 51131384569877)) (node (lf 12249124504285601103884) (lf 113261777895470) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 9224444023324234301610) (lf 107758515421222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342663) (lf 14093533222) (lf 3342663) (lf 3342663))) (node (node (lf 15771984011) (lf 12080119824) (lf 15771984011) (lf 15771984011)) (node (lf 1761367) (lf 100067638247478) (lf 1761367) (lf 1761367)) (node (lf 8121147495) (lf 15838576703) (lf 8121147495) (lf 8121147495)) (node (lf 3506545) (lf 1098993765584617528) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1106053) (lf 3359103) (lf 129754989428796) (lf 1106053)) (node (lf 100617462112403) (lf 1116994970222805008) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510288983) (lf 12080513088) (lf 6510288983) (lf 6510288983)) (node (lf 66528440295481) (lf 81373255860236) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 42332338626571) (lf 123156241842204) (lf 129757136912476) (lf 42332338626571)) (node (lf 1548349) (lf 819738702581776408) (lf 1548349) (lf 1548349)) (node (lf 68725987057741) (lf 102262098100282) (lf 68725987057741) (lf 68725987057741)) (node (lf 2023615) (lf 1098959680723943444) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 900827140340645946) (lf 12282159251) (lf 12282159251)) (node (lf 57730333745223) (lf 918834384642424860) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315693605) (lf 9150593984532266614870) (lf 7315693605) (lf 7315693605)) (node (lf 3326247) (lf 107759119400996) (lf 3326247) (lf 3326247))) (node (node (lf 1269903) (lf 123156242071648) (lf 1269903) (lf 1269903)) (node (lf 131405532717255) (lf 981886979388424238) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449927727) (lf 105015306682418) (lf 7449927727) (lf 7449927727)) (node (lf 3195219) (lf 134151828045866) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1409392645) (lf 100066497314832) (lf 7969903274725300846660) (lf 1409392645)) (node (lf 134153036538034) (lf 1117004865827602448) (lf 134153036538034) (lf 134153036538034)) (node (lf 66526963769417) (lf 113261778174030) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315284696) (lf 882782497342423052) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3154239495) (lf 109964249595950) (lf 3154239495) (lf 3154239495)) (node (lf 1564855) (lf 7527172385566955733016) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 109958679560256) (lf 778327) (lf 778327)) (node (lf 17249009888) (lf 9932963860) (lf 17249009888) (lf 17249009888))) (node (node (lf 10268893333) (lf 113262784528448) (lf 10268893333) (lf 10268893333)) (node (lf 99740291179273090748661770) (lf 8322023452) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16577781959) (lf 12818939916) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 990910671452045348) (lf 3424567) (lf 3424567))) (node (node (lf 15100813465) (lf 1008889885857349648) (lf 15100813465) (lf 15100813465)) (node (lf 981902380672499858) (lf 963880277192015918) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896947) (lf 1098983325056270396) (lf 7986896947) (lf 7986896947)) (node (lf 3539291) (lf 882808885621522488) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1237127) (lf 10939760656) (lf 8707854102468317904964) (lf 1237127)) (node (lf 93696104730989123407855638) (lf 83571205439512) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1117015867454570648) (lf 9150422830154240180278) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 68727732084797) (lf 9002893890470824935436) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10403094675) (lf 102266662314042) (lf 10403094675) (lf 10403094675)) (node (lf 5167980613) (lf 9150566928849641881624) (lf 5167980613) (lf 5167980613)) (node (lf 9445746397716005191840) (lf 136347495825472) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408145) (lf 311332) (lf 3408145) (lf 3408145))) (node (node (lf 14698111123) (lf 981894683016511560) (lf 14698111123) (lf 14698111123)) (node (lf 1679437) (lf 1117010363385823260) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 105013293416468) (lf 7449960491) (lf 7449960491)) (node (lf 3506497) (lf 972880879511109670) (lf 3506497) (lf 3506497))) (node (node (lf 10847144912193109418018) (lf 102258474074128) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 6241853461) (lf 117656066375726) (lf 6241853461) (lf 6241853461)) (node (lf 8121131109) (lf 1062960575552520266) (lf 8121131109) (lf 8121131109)) (node (lf 3211625) (lf 13556596792) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2885804043) (lf 107212585271320) (lf 13556842570) (lf 2885804043)) (node (lf 33539064487979) (lf 900818891721736216) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956933029675210) (lf 9150503894947532996662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056887) (lf 945837291111481364) (lf 1056887) (lf 1056887))) (node (node (lf 810731505810817156) (lf 13087703164) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 98531217821732469624815622) (lf 136347495284764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1925351) (lf 1117002666804641864) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 882808885621522468) (lf 3522845) (lf 3522845))) (node (node (lf 85837127663781805736280084) (lf 981902377450422358) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 130306960629963) (lf 12080513070) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930661) (lf 860285396771553322) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457353) (lf 15838576678) (lf 3457353) (lf 3457353))) (node (node (lf 1941675) (lf 119858847760400) (lf 1941675) (lf 1941675)) (node (lf 103366625961301253300994070) (lf 963870387895713846) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986896951) (lf 16375513151) (lf 7986896951) (lf 7986896951)) (node (lf 3252619) (lf 1099008059235991608) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 3473791) (lf 9002956967253887303740) (lf 1597573)) (node (lf 102816619585683) (lf 113254932676624) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332287348809) (lf 927851486481334344) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528305946681) (lf 9002677717688710758412) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 9887580933094851559428) (lf 10939760668) (lf 134156257230956) (lf 9887580933094851559428)) (node (lf 68723839311901) (lf 7527109335172172431384) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241755165) (lf 900822188377571386) (lf 6241755165) (lf 6241755165)) (node (lf 2105473) (lf 9002857866071852417044) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 981886984287633466) (lf 14429905047) (lf 14429905047)) (node (lf 1477237858288345156) (lf 918836583665713180) (lf 1477237858288345156) (lf 1477237858288345156)) (node (lf 15906676933) (lf 136347764326512) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 945864778902454308) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 13087244400) (lf 1564815) (lf 1564815)) (node (lf 1071978770998050958) (lf 102262903357486) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 131407344877774) (lf 1564728) (lf 131407344877774) (lf 131407344877774)) (node (lf 3424597) (lf 7231970451485188653106) (lf 3424597) (lf 3424597)))) (node (node (node (lf 4630683653) (lf 10939269136) (lf 118760409858116) (lf 4630683653)) (node (lf 134153036538004) (lf 8322416656) (lf 134153036538004) (lf 134153036538004)) (node (lf 123709622509769) (lf 117659824783446) (lf 123709622509769) (lf 123709622509769)) (node (lf 2056315) (lf 972854491232010252) (lf 2056315) (lf 2056315))) (node (node (lf 113259295359110) (lf 123158389325870) (lf 113259295359110) (lf 113259295359110)) (node (lf 11806492703664705601568) (lf 9150485864056349065240) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1827031) (lf 981896874993221696) (lf 1827031) (lf 1827031)) (node (lf 3219847) (lf 8117513229723985657876) (lf 3219847) (lf 3219847))) (node (node (lf 119307817394325) (lf 119859854393408) (lf 119307817394325) (lf 119307817394325)) (node (lf 129206509478091) (lf 109958679560220) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129454227529) (lf 972882532268441612) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359035) (lf 1098999263142838308) (lf 3359035) (lf 3359035))) (node (node (lf 319523) (lf 3087237136) (lf 319523) (lf 319523)) (node (lf 6241853523) (lf 1117002666804314158) (lf 6241853523) (lf 6241853523)) (node (lf 16443662547) (lf 14966882372) (lf 16443662547) (lf 16443662547)) (node (lf 3408225) (lf 990895278289027128) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253511) (lf 878304192119652376) (lf 111063962566726) (lf 1253511)) (node (lf 1107989974220161174) (lf 83567179055128) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1794139) (lf 981884780365217846) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 8707773006888699510796) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161207443) (lf 12080930880) (lf 14161207443) (lf 14161207443)) (node (lf 1026932878649893058) (lf 1116976278794076184) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 876645) (lf 8265060189303468556360) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 972870983906312228) (lf 3522833) (lf 3522833))) (node (node (lf 981886983751221386) (lf 109959484866627) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 59929625469003) (lf 123153624596508) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846266603) (lf 107764957872164) (lf 16846266603) (lf 16846266603)) (node (lf 3195205) (lf 13153894438) (lf 3195205) (lf 3195205))) (node (node (lf 1400875) (lf 117653515911184) (lf 1400875) (lf 1400875)) (node (lf 7852499013) (lf 119855089664046) (lf 7852499013) (lf 7852499013)) (node (lf 136355885498596) (lf 14497079384) (lf 136355885498596) (lf 136355885498596)) (node (lf 3178861) (lf 14093533240) (lf 3178861) (lf 3178861)))) (node (node (node (lf 9597722763) (lf 107214597963804) (lf 9002983996548232970314) (lf 9597722763)) (node (lf 67623924949035) (lf 981883685014552600) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956382669815962) (lf 981884781841825846) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 882786895388786708) (lf 974959) (lf 974959))) (node (node (lf 98966046916740) (lf 900827140072210486) (lf 98966046916740) (lf 98966046916740)) (node (lf 127008023060679) (lf 12080119836) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 8265105227498765598796) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 945859281344233508) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 1117010368419266646) (lf 270363) (lf 270363)) (node (lf 130305886822541) (lf 900819985864507438) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429734148749317144652) (lf 12819185706) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3293515) (lf 1062968266563715110) (lf 3293515) (lf 3293515))) (node (node (lf 1941645) (lf 12080611344) (lf 1941645) (lf 1941645)) (node (lf 135804250415315) (lf 1116992775226589238) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 990907379560972370) (lf 16712130803) (lf 16712130803)) (node (lf 3449251) (lf 8117450201319434911804) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3375485) (lf 8117459208518689669180) (lf 286725)) (node (lf 11142328850567594819598) (lf 963870381587218448) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116066455) (lf 102266661994554) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 120959097700444) (lf 16577880247) (lf 16577880247))) (node (node (lf 13624270987) (lf 109964249595932) (lf 129756465823826) (lf 13624270987)) (node (lf 102816351084699) (lf 6863008534118911098904) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 100063880544310) (lf 6241869901) (lf 6241869901)) (node (lf 2105567) (lf 93468420816916) (lf 2105567) (lf 2105567))) (node (node (lf 5838659603) (lf 100066497790006) (lf 5838659603) (lf 5838659603)) (node (lf 7896134315035445444742) (lf 119858847760412) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 9150593979034708475980) (lf 1876069) (lf 1876069)) (node (lf 3260709) (lf 1098981670956531748) (lf 3260709) (lf 3260709))) (node (node (lf 188431) (lf 119859854573658) (lf 188431) (lf 188431)) (node (lf 1062970472097464460) (lf 100063074762798) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15906676941) (lf 846774592856358962) (lf 15906676941) (lf 15906676941)) (node (lf 3359055) (lf 107763548586026) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 83567380201488) (lf 1062952873401057340) (lf 1204363)) (node (lf 8929061900174174208146) (lf 918844280247222288) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426882073) (lf 927853685504589900) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 972854491231846412) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 13758472331) (lf 100060054863918) (lf 1098993765584797778) (lf 13758472331)) (node (lf 12685099188) (lf 927825091357048856) (lf 12685099188) (lf 12685099188)) (node (lf 123160135155916) (lf 1008908579434659898) (lf 123160135155916) (lf 123160135155916)) (node (lf 8658034801) (lf 882786897804951572) (lf 8658034801) (lf 8658034801))) (node (node (lf 48932092846101) (lf 1116999922454822970) (lf 48932092846101) (lf 48932092846101)) (node (lf 118760746303684) (lf 109955995140124) (lf 118760746303684) (lf 118760746303684)) (node (lf 7986815079) (lf 860268902083624972) (lf 7986815079) (lf 7986815079)) (node (lf 3506479) (lf 14764703780) (lf 3506479) (lf 3506479))) (node (node (lf 6509830173) (lf 819738698689216528) (lf 6509830173) (lf 6509830173)) (node (lf 7718232147) (lf 119852807749678) (lf 7718232147) (lf 7718232147)) (node (lf 1657395039200723052) (lf 134153237332024) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3424599) (lf 111062620389426) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 117660831105040) (lf 7969939303522319876164) (lf 10000375941)) (node (lf 31339772698647) (lf 837753097467166744) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043033) (lf 123157382824032) (lf 136903762043033) (lf 136903762043033)) (node (lf 16846315739) (lf 103363488743436) (lf 16846315739) (lf 16846315739))) (node (node (lf 1204243) (lf 136352529055790) (lf 1204243) (lf 1204243)) (node (lf 614467) (lf 8265060162915189489688) (lf 614467) (lf 614467)) (node (lf 106390194929471084095537184) (lf 1117005965339246656) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 8707836061681529323540) (lf 3326211) (lf 3326211))) (node (node (lf 1946378251) (lf 136347495432227) (lf 1946378251) (lf 1946378251)) (node (lf 120410416439435) (lf 981896874993221660) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044872) (lf 860290892853379092) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3244349) (lf 103358120001574) (lf 3244349) (lf 3244349))) (node (node (lf 160531180961796) (lf 109955994845200) (lf 160531180961796) (lf 160531180961796)) (node (lf 7852499027) (lf 112157702848558) (lf 7852499027) (lf 7852499027)) (node (lf 16846315699) (lf 13289119814) (lf 16846315699) (lf 16846315699)) (node (lf 3539297) (lf 13153894456) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1646745) (lf 927848735823216664) (lf 13288407110) (lf 1646745)) (node (lf 66524816023577) (lf 981868287690653720) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 7527172402059630149686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419804) (lf 129751768203276) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1220629) (lf 117660831875158) (lf 1220629) (lf 1220629)) (node (lf 1630279) (lf 109955994992668) (lf 1630279) (lf 1630279)) (node (lf 942147) (lf 963880278936961096) (lf 942147) (lf 942147)) (node (lf 3424537) (lf 458788) (lf 3424537) (lf 3424537))) (node (node (lf 33537319477261) (lf 112161125793868) (lf 33537319477261) (lf 33537319477261)) (node (lf 59928551661581) (lf 12080119854) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250187) (lf 12818645028) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 972886377069330470) (lf 3227975) (lf 3227975))) (node (node (lf 10994736881380117200906) (lf 8321875984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12544200349672228290580) (lf 8322416686) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 136355885383860) (lf 1564776) (lf 136355885383860) (lf 136355885383860)) (node (lf 3441009) (lf 16375513144) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 118759872987196) (lf 548875)) (node (lf 11289920813158002606098) (lf 1116992771199516688) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061472918) (lf 117659824472128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2039929) (lf 666609713080860684) (lf 2039929) (lf 2039929))) (node (node (lf 7453250302387237781643) (lf 117660831105052) (lf 129756868477016) (lf 7453250302387237781643)) (node (lf 9224227824150620029082) (lf 7600878297068635340824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 927843783054721082) (lf 6510321741) (lf 6510321741)) (node (lf 2056383) (lf 9932570644) (lf 2056383) (lf 2056383))) (node (node (lf 10268893319) (lf 107214598537270) (lf 10268893319) (lf 10268893319)) (node (lf 1646665) (lf 12080611356) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 1117004866096398412) (lf 7047258149) (lf 7047258149)) (node (lf 3211559) (lf 945863679390810148) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 123156241973344) (lf 1319055) (lf 1319055)) (node (lf 61028197556295) (lf 900822184887795758) (lf 61028197556295) (lf 61028197556295)) (node (lf 7584211047) (lf 11946156082) (lf 7584211047) (lf 7584211047)) (node (lf 3490127) (lf 120957688315946) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597587) (lf 13086605328) (lf 7748524331441874059332) (lf 1597587)) (node (lf 134702322573461) (lf 109959484866576) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 1117004869854494796) (lf 8120901705) (lf 8120901705)) (node (lf 141303956283609) (lf 93467883945996) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1140973575) (lf 10939269166) (lf 9003074078436385194076) (lf 1140973575)) (node (lf 516151) (lf 83570400428056) (lf 516151) (lf 516151)) (node (lf 15034196172) (lf 927851479636181056) (lf 15034196172) (lf 15034196172)) (node (lf 8657969217) (lf 115458653700116) (lf 8657969217) (lf 8657969217))) (node (node (lf 10330573028832560988180) (lf 112161125400640) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 50033081278475) (lf 123151745286172) (lf 50033081278475) (lf 50033081278475)) (node (lf 7986798631) (lf 882810539720867852) (lf 7986798631) (lf 7986798631)) (node (lf 3227955) (lf 972892974139195428) (lf 3227955) (lf 3227955))) (node (node (lf 4362346513) (lf 927825091356721168) (lf 4362346513) (lf 4362346513)) (node (lf 120410953375891) (lf 8322023470) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986913395) (lf 12617244732) (lf 7986913395) (lf 7986913395)) (node (lf 3440987) (lf 11946229810) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2617434119) (lf 10939662352) (lf 8117540277710028996676) (lf 2617434119)) (node (lf 65424633258023) (lf 963853888912588824) (lf 65424633258023) (lf 65424633258023)) (node (lf 136903761928345) (lf 12080611440) (lf 136903761928345) (lf 136903761928345)) (node (lf 16846119099) (lf 7748515293456293724172) (lf 16846119099) (lf 16846119099))) (node (node (lf 3422740499) (lf 13087244334) (lf 3422740499) (lf 3422740499)) (node (lf 1663171) (lf 9150512885654113337368) (lf 1663171) (lf 1663171)) (node (lf 123709890961569) (lf 123152819290176) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293453) (lf 97859890626596) (lf 3293453) (lf 3293453))) (node (node (lf 6107127827) (lf 10939760704) (lf 6107127827) (lf 6107127827)) (node (lf 8634004080183119200394) (lf 112158508154908) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 9932890132) (lf 8255283307) (lf 8255283307)) (node (lf 3408193) (lf 909830483788398630) (lf 3408193) (lf 3408193))) (node (node (lf 1315106069256880132) (lf 8321728528) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 7852417045) (lf 1117005965339246638) (lf 7852417045) (lf 7852417045)) (node (lf 8389566579) (lf 13557555274) (lf 8389566579) (lf 8389566579)) (node (lf 3309923) (lf 1062957271447273528) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1812045835) (lf 1008913529116033048) (lf 115462277578826) (lf 1812045835)) (node (lf 1405189058262908952) (lf 83571205586968) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 121510733439131) (lf 900819989354315830) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852565098911132447113276) (lf 8707854071681992327180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10182728842672787832836) (lf 12080930928) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 98531217821735768226848834) (lf 119852807602204) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990885) (lf 1008916275210747976) (lf 1990885) (lf 1990885)) (node (lf 3391773) (lf 6979780644) (lf 3391773) (lf 3391773))) (node (node (lf 51131384569869) (lf 113260637323342) (lf 51131384569869) (lf 51131384569869)) (node (lf 121509793849541) (lf 117659824472110) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941613) (lf 516134) (lf 1941613) (lf 1941613)) (node (lf 3375433) (lf 14496235558) (lf 3375433) (lf 3375433))) (node (node (lf 1053944578863022218) (lf 109963242962960) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48934106587207) (lf 900819993112412214) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 15839256684) (lf 8121147479) (lf 8121147479)) (node (lf 3539313) (lf 1062970465587003448) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 134153036005436) (lf 1138821)) (node (lf 133602945179827) (lf 102262903357456) (lf 133602945179827) (lf 133602945179827)) (node (lf 5973401673) (lf 136351522422848) (lf 5973401673) (lf 5973401673)) (node (lf 70926621122617) (lf 7748299120674179547148) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 15944059559941) (lf 123158389325852) (lf 134155183489116) (lf 15944059559941)) (node (lf 35738222026781) (lf 9150404799263056248856) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555702301) (lf 1116994970222854202) (lf 53332555702301) (lf 53332555702301)) (node (lf 1958111) (lf 7231970434992514236436) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 918841538850160698) (lf 14429642899) (lf 14429642899)) (node (lf 57730333745221) (lf 1116992771199516700) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 1008926171620704346) (lf 7852564517) (lf 7852564517)) (node (lf 3162411) (lf 1062957271447273508) (lf 3162411) (lf 3162411))) (node (node (lf 1564827) (lf 123158389555296) (lf 1564827) (lf 1564827)) (node (lf 113813078204559) (lf 1008908577555300398) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449731119) (lf 105015977410616) (lf 7449731119) (lf 7449731119)) (node (lf 3227987) (lf 8117540263416377835562) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2483134469) (lf 107214597963792) (lf 8117477227315245695044) (lf 2483134469)) (node (lf 1098981675319574676) (lf 117656066375696) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 53332287234073) (lf 113261778272334) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905708437720) (lf 909804095509299212) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 5301985295) (lf 113262784528430) (lf 5301985295) (lf 5301985295)) (node (lf 70922862567481) (lf 7896107267041817853976) (lf 70922862567481) (lf 70922862567481)) (node (lf 778319) (lf 1117002666804314176) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 129752305074196) (lf 3162371) (lf 3162371))) (node (node (lf 119307280507029) (lf 117658683621440) (lf 119307280507029) (lf 119307280507029)) (node (lf 99740291233316286277107722) (lf 918844280247222300) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 135255904018630) (lf 9396019212) (lf 135255904018630) (lf 135255904018630)) (node (lf 3178809) (lf 118754235842596) (lf 3178809) (lf 3178809))) (node (node (lf 15033704600) (lf 83570400100368) (lf 15033704600) (lf 15033704600)) (node (lf 1089988771729391762) (lf 981894675969933358) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7718199347) (lf 13153894463) (lf 7718199347) (lf 7718199347)) (node (lf 3277149) (lf 12616958008) (lf 3277149) (lf 3277149)))) (node (node (node (lf 1630343) (lf 13087244304) (lf 9003002007648207601732) (lf 1630343)) (node (lf 93696104730989123407757334) (lf 98966247424024) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1117012018962432152) (lf 900819985864589366) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727732019261) (lf 108861046964236) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013707411) (lf 102266661527610) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 1008889886931681304) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564941984) (lf 8322416704) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440913) (lf 118753161691172) (lf 3440913) (lf 3440913))) (node (node (lf 12550627467) (lf 1008916280780783688) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688581) (lf 1008926169741606940) (lf 51132458688581) (lf 51132458688581)) (node (lf 8255266859) (lf 1062954525352886292) (lf 8255266859) (lf 8255266859)) (node (lf 3522881) (lf 990895278289027110) (lf 3522881) (lf 3522881))) (node (node (lf 10847144907794593103878) (lf 4295344144) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852466245) (lf 1008926169741606958) (lf 7852466245) (lf 7852466245)) (node (lf 13724936103172250681444) (lf 14094426194) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3260777) (lf 990902974870536248) (lf 3260777) (lf 3260777)))) (node (node (node (lf 2885902347) (lf 10939121692) (lf 129755928952906) (lf 2885902347)) (node (lf 33539064422427) (lf 918833290231250968) (lf 33539064422427) (lf 33539064422427)) (node (lf 8191345281055680184474) (lf 918834387863830582) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056879) (lf 972858889278357524) (lf 1056879) (lf 1056879))) (node (node (lf 83572884127876) (lf 878304194132918326) (lf 83572884127876) (lf 83572884127876)) (node (lf 98531217821735768159698950) (lf 8321875996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990887) (lf 109959485194312) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 891816085010481188) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 981902379597906006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 121509793849485) (lf 136351522422830) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129722662989) (lf 105014769418282) (lf 62129722662989) (lf 62129722662989)) (node (lf 3490121) (lf 16375513126) (lf 3490121) (lf 3490121))) (node (node (lf 15906349227) (lf 123157382692880) (lf 15906349227) (lf 15906349227)) (node (lf 103367511432038939215151126) (lf 981884786405228598) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798647) (lf 16376127604) (lf 7986798647) (lf 7986798647)) (node (lf 3342711) (lf 107764756545596) (lf 3342711) (lf 3342711))))) (node (node (node (node (lf 1138823) (lf 3506559) (lf 8117540273311982485564) (lf 1138823)) (node (lf 133603213631667) (lf 123151745286160) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 981894682009878600) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621024345) (lf 846753699786424332) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 9887797105876965343236) (lf 13087244316) (lf 8117540285406610391122) (lf 9887797105876965343236)) (node (lf 1423172670715281436) (lf 9150422813661565763608) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 8389369885) (lf 9150503897146556252218) (lf 8389369885) (lf 8389369885)) (node (lf 8658067577) (lf 107762072190996) (lf 8658067577) (lf 8658067577))) (node (node (lf 7896026202252887867526) (lf 1008908582051905594) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 119310502125765) (lf 927843783054671900) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 105013293342740) (lf 16443547845) (lf 16443547845)) (node (lf 3309867) (lf 13556596772) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627507527822) (lf 136352529088632) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1071978770998018190) (lf 109955995140142) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129856946281) (lf 115461539381304) (lf 62129856946281) (lf 62129856946281)) (node (lf 3490133) (lf 8117414167024857743410) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 13086752784) (lf 120959433146436) (lf 4630814725)) (node (lf 1499191) (lf 136347764326416) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 1008926175378800730) (lf 136904298930391) (lf 136904298930391)) (node (lf 8389615731) (lf 990868890009927692) (lf 8389615731) (lf 8389615731))) (node (node (lf 149534722342924) (lf 7516569635) (lf 149534722342924) (lf 149534722342924)) (node (lf 11806492703664705568800) (lf 900803496679899160) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827023) (lf 1008918473160097856) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 945837292588253204) (lf 3227907) (lf 3227907))) (node (node (lf 14563877013) (lf 123156241842240) (lf 14563877013) (lf 14563877013)) (node (lf 113813212455051) (lf 1117002666804314140) (lf 113813212455051) (lf 113813212455051)) (node (lf 66528037642313) (lf 990896930777956364) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391803) (lf 129749620686884) (lf 3391803) (lf 3391803))) (node (node (lf 352291) (lf 12079824912) (lf 352291) (lf 352291)) (node (lf 5973368901) (lf 109959484866606) (lf 5973368901) (lf 5973368901)) (node (lf 16443662515) (lf 1004418178778546244) (lf 16443662515) (lf 16443662515)) (node (lf 3440993) (lf 103361072824376) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13490135175) (lf 89620398735384) (lf 7748542346939895201862) (lf 13490135175)) (node (lf 135252682399894) (lf 900803493190025240) (lf 135252682399894) (lf 135252682399894)) (node (lf 51133398278219) (lf 1008906378532094006) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 115458116829196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12013756563) (lf 12080144448) (lf 12013756563) (lf 12013756563)) (node (lf 918844288368394372) (lf 12079972380) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 942181) (lf 918844282663174216) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 846774590507466788) (lf 3277077) (lf 3277077))) (node (node (lf 15944730714125) (lf 109964250021960) (lf 15944730714125) (lf 15944730714125)) (node (lf 51132458688525) (lf 8322416668) (lf 51132458688525) (lf 51132458688525)) (node (lf 15906726091) (lf 1564708) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 945863679390810150) (lf 3293509) (lf 3293509))) (node (node (lf 32438747488267) (lf 119852807602192) (lf 32438747488267) (lf 32438747488267)) (node (lf 6241689621) (lf 123152819290158) (lf 6241689621) (lf 6241689621)) (node (lf 1117027414004498612) (lf 14496292952) (lf 1117027414004498612) (lf 1117027414004498612)) (node (lf 3244397) (lf 14496235576) (lf 3244397) (lf 3244397)))) (node (node (node (lf 10403029131) (lf 102265520603164) (lf 8707854105766852788298) (lf 10403029131)) (node (lf 94905178124558541550665754) (lf 1008905282778824728) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1810525) (lf 9150566945342316298294) (lf 1810525) (lf 1810525)) (node (lf 115457138689183988937637950) (lf 9932423188) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 98966248267908) (lf 927848737836482614) (lf 98966248267908) (lf 98966248267908)) (node (lf 118210990497927) (lf 109963242962972) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 9150548943038434689100) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 972880879511109668) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 117658683932758) (lf 270359) (lf 270359)) (node (lf 130306960629901) (lf 918834384642424878) (lf 130306960629901) (lf 130306960629901)) (node (lf 13429788193594314408012) (lf 11409285162) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3342667) (lf 1098997064119549990) (lf 3342667) (lf 3342667))) (node (node (lf 129754989936780) (lf 100059853537296) (lf 129754989936780) (lf 129754989936780)) (node (lf 119311441748119) (lf 100067638738998) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 1098993770618060882) (lf 16712130791) (lf 16712130791)) (node (lf 3506553) (lf 882808888037507132) (lf 3506553) (lf 3506553)))))))
set_option maxRecDepth 524288 in
private def p31661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6cc8b542e385960b8a87bc2cb21ed453625e914ca2bf070c8af515b85a2456a8c1c1b12271446e358911aa28f15648a35123859e448a8c0c515039d44661569118a2270b1488950f9809243e2876c2cb21d90e8625f83a0a1670b3c85942e185960b8223ac4bb08e90b7616582dc86a70b3c1a9434d859e0d321a5c2cf06950e6e25f839a873312fc1cc439f897e0e7a12dc2b504b5097e15a825e87670b441d9429385660a4a146c2b305190a2e159828a8bcf070c2f34221838a0882112c1c504490eee16883ba876b0b441da430b859a0c2a208c4bd0821103e25e840e881b12f42064259856a096212ec2b504b908a60e28228844707141114227838a089a0f7c1c303dd0c36166830c86130b341844305859a0c12183c2cd060d0d46167835087730b441dc4409897a1022205c4bd0815135625c84d488fb12ec23e4479897611e223bc4bb08ed11ee25d847a89a712e426944d18972134226bc4b909ad455e1689156a1e712f48795115838a445287fc2b521fd3dfe02590d09ec704b4742c7bf0dcf1ff437346f98df2062273ece7d1d0a3dfc1ec8f628f531f143d447358ffa1cd28b1ce8122c545fe15a8603022209728b5c4b10d62131a85bc157216d3d7e358842d092603ac8b5912b22f53a0e74183c107b60f5c7504ebb852e45f2741ce83079e0f2c7514e839d760f8c82343b785a20eda73ece7d1ec20f8c7414e7d87b60f5c73e4e81a2fe3a041f18f5ea2ff0f3c1e58e7ca2fb124c8b0517b834a0a5c8bcc14902e945de1e79048a0970f8c1e7904aa2eb1f1c0ba86f58eb21bd28b0c1b322c145ce0a88645074a119a798cf311e1e39c41e48f12899712c426542e3808a0b8a8b8c43308561064568516f856a044412c516d8f7e1fee3fe87faa2d712c40d38493098d45a67549053078641328b3cecb20ae0f3485243b78b920eda8b2c4bd0c120bf420751639d0a3de41e68f62a03b3a7480e83cd20050ede07183b6a2c312c435884c7223a0af28afc2cf0ad6141287bc04921ed0a3e159828ea2bb154c03884e903ca1f44390c74b0e410b961b782e4a2b703641dc5159897a12e422a5157897612f41d9420f8382083a8aac2d101b20eda8a9c3cd20313cc67988e75078a39e2798c3df079a3cc2737c2d1076d397605882068d9314bc2da824f09d2076436487d085230acc1484e5b8a1a15120f0c1bf00e20782729c1bf00e2079a728c43b19c9392e2138421084a33c25fecbfd1c9639441ac8e6e9c972ff472583571ca5392e1ae8bfd9cba396c1b18e4a95072a0c8a98bed04ce2ff28a9c26104ca305a541ca8314e2098c53951518d161a0431c514f8d4219aa8a6c11308194376163855921ba451a8a5c35f06b641528a4c2b30b7616fc1465147837e01ec0f3475f8f721d7a370c7b90dc1177e28d85dea28b13d427b8650a28706c48a0c0b1227f1f0436cc7eb0db2030a89ec593056202c4102513b8d4a0aea89cc4b10d5a132289bc5110cc2160289ac5150aa606fc03881cf03ca44ce8718700a26301ec0f2472b90061caa12ac2af04a9446e155911aa25f40f41b1908aa25b40f41b38e608e47205c3914173896213240b9912b8f7a1bbe40586eea1d343a43c35125a252410c8929032a25344a41ad83591ccd44a683b83671cb1449e0c280c0a24b0d841ac8e4ca247020c1a85121a242410c1b28e66a2430d8c1b48e4ca23f398c84a8367207d44763aa87c38f8a1f0a88dc1b3057d4466322815104fd445e25d82b30c9e1a6a88ac5c901c60892883c4e9220e16020e6c50f0399444e298805105e918ee22e84ac8c6f18ec3418636a2231f7c382510f8f46205c371510d808e02a2885c65f06d21602884c6b90eb5441e3ee88030f9107260dd81c8839f06ec01b81cea20b15442be51038aa615f23efc7f50fbd1b163af86c522031c240e550ff8c1a047412e47798ef2200c3ad50fd8ef2200c38050fb827604d40cf50f98a0213bc87bc37b05c943d628b81cea1e7183408e840ca1e3202440586d4a1df1c1c36fc7e30dbd43b602482e08b0718a407fc6eb0f8a1ffa07cc0ff003203e226cc4b909b10d3e167834e8aff160c26e857e8e2b15441ae8580869f15ac046834e800f001c002871481a70354069819ea1cb098c2a2470da1ca1c3216fc2cb05bd3f5e0e2822f1fad1c562d9820e873b12fc1ce46c98d921c5286bc7130ed71ee43b54717a1ae1c5a875c67f0b522054874c8170fc9439e40187788ec70b2c17246b98d721d8a872c8030fa5434616590d0a1c7200c38b47d58226067a398c52905e51af635e87d48d831b0439847658d7a1d92870c1f31db5437e16582e28e1f1c3c402872ca1bb0cd438fc77d0e3d436e2c090d98ef2435e40187dca1ab1a842d450d3900a1c3a868c51f05c9433e0fc8ef4a19b035c07e477d8d8a1df2865c8030e191cbe397871b8fea1c6a864c52b0a89431e06c80fca18b1f04861c7eb0db1430608b811b006142fe08c81150061043e087810d006142f605880c2a17712ec19d839ca1731cf440b8806857b0aac15e45e7810a07ba2f0c5e709de17827ecc42d085610545694fd781ae16fc1124fc59f8a3f341ad8fd69f8b0d7c1b28fc49f9f3f3c7ec83671f893f3e1b0835b1f9d072e0dd81caa16f1a2434081e9052142ce02490b2a16b011c07e50b386e60b92858c1b30575) (ReplayFast.packedGroup 6 0xcec92e5207a40e1e2a932c6f70f21498e08585f9223d49860aa819ea4bf4644061525d8d021a1423d81950739496e3798742a3b7052432191db02ed49668ec866aa4af052c23352558d7a1f2a37ec393072214a437e83368da31b443b052538a8a1d7635e875ca4a310b48b5524f808603ea915c2b324554936021913100613fee8118e9b07c63fea925d187098d492602282dea4871b9c3a882be98a314d41854c4d8222050a624c1e92485310e3d687bc985f0af40bb8c178de61d525bbc0b301812c36391913d03ba07fa4fdcc51182e2c344fd8091185d27ee4fd81a3239e1d5436d8b76985f27ec0d191cf0eaa1f0c90b8c490e9e1fcc37987770d4a0a746268e47013630bc621849f2021491e2bc921aa48b1e8c3dd84caa4870874018521382920a6c9095241820604c291fc393062a16a291ec5bd22a948ee86186faa4731f942d352378d06097a91ac2e7072548ce0f781fea463450c8c1522f8c0a1a6a916c597072148ae324828f2453170c34d52278b2e0812912c54524471af438152218b661f223bec7550f86132a37ec77d0df9487e01c80a28ad315a40f7521d8c9a0a4290dc0b10b26442a8e7c29d239d2dde5bb80c08b2b0a6c2ca52198162030290bc4990d46132290ac29d23d5484e3218280a4230b54819520f8a3e437a3eac4bd0fa94836352920b857a19b4904c7f30e9d481e3d383f896ef02c45bb4c4d93f631340d78c16989b313414a8c17236e1d5436d87b316ed48160d991aea34346842d3520384be2a0a900c329072147fe02482dea3fb1b9c36b51fb830a477a8fcd0c5099547de39186d2a3eb06d426a46eb8dd604c28f9d0bf04bd47c605b8392a3df46e48f6c7550db61eca8f5c1a5093246ba8f4c64f08f9479e075812ca3cb0ba43eec5f90bef042c1fc45958c86052415684990d46069c25887bb0f7a1cf437787f3050209fc0ba81770cda19ac40f80710aa616cc065809b0afa1f74871872b0f92079410785f70b2a1f328f1c11104b946b62c891aca3c302c48efc2bd236603028eec593237246942d351db8cda476637a881288d3054423451d78222097a8eac33b08ed46268c484c8a24f449c0bb51d38a3a0b728e8c1050261473e35282bc988711fc2528c43029619042338175079e19aa8e6c5910721472e1e7903aa393052c246864108d1471e3bb8810a38b14548c091c3a22216028e0c33f011d46fe0ad864f08f546f617c839aa37703ac0ba45ab8d22103a2d2c5ab0cee16928dcc1a5236f1abc15e51b5818646ce36d8754a3631ac415e51af8d620af488e84c8a35b02cc1c851ab83f607e41c551a98fd216a28d3c59105d20e4a8d2c7570fdd468e0da844b09b146868ca84ca8dd71bac3aa519f85d20c6a8cec14b0c82466e1d28466a33312941d95197899246563e187eca3271b7406151918f0e1b4a8c7c0c30dba16a28c6c64108cd462e1ad8f0ca31319b48c3c7f30f7945ce89f9182a2d31d7c37e47218e421bfa8aec38b070a0cec254514b820a04b289dc7cd0f7544c60298055033d448636186fca23f06243e8510b8182169c36ec6dd0fdd43d617c840ea1bb02cc06150b18e8a1f1a72ec0e30b92089a410c015004203f240fc66b0a2219b240ec1bf22b9206e28d85888d9306f43644173834e05ca40cce8322d1205e288910a9017448488f4809896645ca402c3612295200e03d90dc85cb0b3c17247fd856239723fac2ab22751fae2ac91308e630b1439847c5807643d23dcc517039507360dd81cc8417070410541c78376071a15fc2ab057d0816158820483c706fc0f141e7837e079a0f2c1bf03c90ce616383388f6706bc85e44c989621322177c2c505dd0bd616282f484af0abc12b41d9837a07620eac1bd03a9075e0de81d683b706f40ed42078562081a19ac2c7066908460e08210841b07041064759855642c215dc2ab05750ae615582b885af0b0c16b42f1858a0bc2179c2c505e50bde16282f6875b0b241d64469896611a21c8c4b70721119625984648def1d6437b47578eb21d5a3a2c7590e891ca63ac87288dbb1d6436e41898f8a06223cfc7c50f3d1bce3e286f28f0b1f143c2478f8f8a1e3a3bbc7c50f651b6e3e286da8e971f143bb46eb8f8a1baa009c74b00251c2e3a5870a8da31d2c36847338e961cca361c7b90d851b3e3dc86ce8fd31fac3f4478d8fd61e323bac7eb0ee91c963f587248f3b1ff43ce47a78ffa1e9a3b9c7fd0ee51fce40588088f5b202c3d6479b90161e6a3c0c80b0f011cfe405873e8f9b205c3e646c7902e1b1a3d5c8170f551e8e40b87a28f0f205c3c3473d902e1cf23f1c7e30fe51ede3f187b68e931f8c3a4473b8fc61cea3bdc7f50ef51d1e3fa87468d9b1fd43664739900a1ce23e4c8030f911ade40186b68f27200c3c9467f903a19fa40ac8210cfd1fde40c867e8fa3207c33f47cf903619fa3e6c8150cfd17ee3fb85fa89d31f3427447cb8f9613a23e4c7c909d11bfe3e884e88dfb1f3c27441898dfa062237dc6fb03111bde37f81888d8f1bdc0c440138d8e004a361c6c300251afe35f80128d771aec00946b78d6e004a8c2c04b0ec509fe156827e85030ab414044678966119a1fbc4b507ed0fd625a83f487f312d41fc4393896e0e4a199c2c706650cde163833686630b1c19844c78962131a261c4b10985131625884c4a2d7)) (q (ReplayFast.packedGroup 6 0x362622d860108a535e603985511af11aee86986ba9af30d8419a4d778aa6072c8998e529a930d9c16b4d41811602341484d3d8c1a4a4a69dc05706191d1e039855106c2436c19a46c183960a8c3a3870489bf07a40ab828a841703441088d290395001600284df03921c04871872b0415001610680050d821c1c0e34d31845e4a0a697c1cb03b2434c3814d2d8b7a349e235915a8417083410584e5001a079a0efc13f08b507460e881df1a4d34ae28b85b30396083c694c72b0e01349e0fc8d2e83bf07446af934f1ae200fc28c81f91a56349c06581df1a5234b412081cb0e02432c395820f09c616b42db81d91a7601340288d311a820f6469e4d4185660c8c1fd830b1cde13d401381ee9a470d646a04d1fa39e1b1c3a641df8196146401f83cd07be0f641f18d3b1a7e34f46a185bd1a5a35c412081cb0e02432c39590e7041e082c27284e303aa07640ef804d00a234c419183fb060e0ecc1c6845d08d60ce46994beb834a30ba5b2c519007e072a0e8c1d11b59235e28d85e483a34d3c0e88d2b046635c49af82411a5907466af934f1a3e3524119934f1b12032c01d8d231ae206f415982a9056a07cc6bc827511ae2d946008beb040209340e892b30e021adc4f5807726b53486120826e9a3f08cc6c68d7105660ad468f8d2104824d726abc51b25a134860f98d769a3f146401f8d7105660aa415a827503962d946008beb0e02080412690e31a42347c0fe89eb1aae06bc2a981e700ee48ea690c27505660ad45f58d7116ca0934120820103a2300416181bd0552032c35b80771a424d6c4f553678eae2002891c37722454d9610886ff8e661bfa9b1c6ab0c4a20043ab82bea6c313b427e85dca6bf0acc15a935d97d62fb414b8af8a6b706bc91d47f18fe2175a9acd0cb03ad4c3e020930ea6af16fc1168222a673031c99c53558536314a52cc26304ce29629a9c3cb1b3d4d3e97582b51b724d3c7eb93519bae0f2c6fb534f9a9a36e4975934d879a375a9a5c2292693006401380a8a68f1c2c0e648178aa6205a9a2d1110af94d0e2be87e1a61a1f829a0c6210a89150e2948542a67f16f473753118cca4c4299ecc5704ca32da99dc4fd03dd4ce606682b3056a4bac11485bf1bfd1c862ac8721228d370e3078a829abb370c287850d1ab9370e6e185191acd4c1e35e85408fb74c1c3ed533389d64cca6fed2eb1bf94cde15982b5266b035c11440ff81fe04b2999c4f50b114cc628d85dd09fa1622997c51b0bb94cb623583b2a6571a2434a8632a64f00fc99381caa653186c4fd5267802a499a911d2230a814c9e38186bd25914c962b987c8a64701c404f5321a61a1bfa98fc6c505ad4c762b5808d03dd4c6e3d487d0a53316dc94c5255a4aa151298cd2230a854c5e2a987c8a62b156419a53139596489663a826104ca330a702c50f244a0732701c4b7016e06224d3c9a704c626aa6d0cda12626381430d8e02a627188430e8e0c9b4336846d286191b4d4c4628a81cb22221c52987c069003e02a2986c70b03954c2e2be93098fc24c1e38581c8a60b473c981cc1702e94c0603992ff8e121b3c05142ef8a520bba891c46b22454bf61fd92fb80ae0c2a97cc07b0ab20cda97bc07301454bd628f90f6a5e71c1c3f185d6a5e32dec1328a5ca5df0df43b146df8dbe1c1c95952ed8b7a1772975c2b3056a4ba607185c904514b9e2af8588a5cb07e411e52e38fbe15ea970c1c725a74b4c04f52df86fa0b82002c003000a079c3978210a5bb11ac2564c6199aa099463052db8b7e088a603c297180d4b6603880a2a5af09d496ac5531ca54b4e3668704a5a316f42f24afb95fa2bec14c8b0ea59f14741bc82dca59b147c17152cb8c664b1431c52c9862614a472d52c787f64552962c51f25870c9417152c197de29d41308c08a57f16f48ad52bda18a4a7a95dc5930b4d4a6e213929aa5730ab432187cca3bf1abc0d791dea56f1d5c40a4c0395fe309414d8c02a453171c91452b58c8619b2959c03b038d43b628f90eca56317bc2118622a55f164c2d452ad8d0a1362916c0b724594aae043807d07094aa618b8e5aa54f056c3278478a30f1a8c8c352a58d6618d28d9d1b3057d4a8e0a4864304fd4a86358929f8362132a12bc5f90216095a94ec49902ed4a6e08285ef07ed476e25091daa5331c2c37f51db8536476a94bd0bf0062085412e4e518fd21bc2725ce4b15b22ae42118ad09c97392c7288d14a52310ac2148abca51f4a3c948529582da05bc70c528f886e4a3a949c11d08214a469488ce908722ada948c41f08422af2947c435083a2b4a83fc5ef0c4940de5fe8805206e0d9c83f528d81c203740cf4483892a125c2418b58a517040c0828c70a5131904244914ea50f12442169160a38302e48e0526b821649aa140c281250b1cfc3a75253a4a60b5a8d8c1b3236111a63228468a50716fc2f15281835e44f435787230e9a0afa93fc1a30d42026c92352398f9a48e2893c1a30db61bcc893527da18a030291dd23b018149ee93d8155044149ee88a927b0445485e0d39216a4b7496c0ba527b8b8e11e293cc04300d149de08a8258a4eb1e343e0527381ae0882938c11d081d49be089840ea30f131c8c3866aa3131a8c8c4526d85a20b3c23b526b8bf20952934c34302b211ea91fc5910da61b6c3c387ed247d499e01080f4a4bb) (ReplayFast.packedGroup 6 0x98c0524217842e478a313c62b0cea189aa1bd437175d512e2e9866aa893069c4e251758852069c2499174a827103ca098408a88f39bc23e4f63835a123c1f18f62a88b423481e831320c5510e66e843b1a0d51060758adea87f06b40818f62a40f02dc0859206a87b19040a5943b8cd650e68ec8174a86f174c5d6524ba4964ad2903c2e90bf2481aa1acfe31fa60c4c7e3543389360db616a836ca8630414095542f81d604ca35fc6bf014503fe07f8624a85b1b6c3a1542b8d52132a8bad175098950a63ce83e8a84f009c01080bc9ec73d8c2625425842643faa11c10b07ed508689584c6a83f08a411c541d9cca186c734541b80ae0e6aa0cc6a30922131a903d2070725505e1d283f6a82b10cc2188cf4990b099c1308c84a7534ea4794510fa21e04c2a09c11707713e267c483131f0d4e9e9d39044a7534ea478654118326097212ac10304a9503e23d847502aa39baa06c5ef07f1502e35684caa8131ab42615407830e0e4aa02c5291c09500e17c859c9f9f3f3c7218e3506b238daa00c53105ed4ffe0ad815307714ff608e825ea7f710fc31c5359a6b21c029fcc02100d14fde18e874b0fd94fd621b929ea63f00fc98f52e3a5c61c12899c53122654fce0c6840ea7e3063426c53ef834a4fb614e87f4a2031eb43a750fd8b9e1f220bfc03722024c8a0bdc037220202820bcd0fd066d04ce0bc817d02f504be099817f025d4fae0c18174a7d311f425453e786f60b7a9f2c04500d14f8e02a8410a7c3056c14953dfa6ce0aea2c1c5f10b064782948c42d25214f762f88103223d4f6e35481ad0872132a3b5c7130ed6444a1c8c3610721474621391d0a79f005c9e7519f888249ba3b7c2e9233e0fe43d1876ea7b31a1434885db0c654f5e35c82f4a7ab0ba41fc53d381ae0892052c5f10c510286052800301414f463fd87e6a79f007c03453cd80ae0c229e5c0df044912fe16484be88bf143422f530b8a2a4c2a105c5b704151c861638720895701c4255539580724e529aec42326b94c9e11880f8a53b14349935241834e4a728f0c1a92481477635791dca2e306bc8f04fd9a2e23f629b4c1b126d1455e20f9156a79300ec0e552838a564a0a701c2b11c0548660d79218a35f06c48d7519d891646729e2c51927894f1e08c825ea5470a6c95151cf834a473a3f5c1bf0fd51f160dd87c48eb31ac43ac53c5807e0b5a9e1c5290a563d929e0d3c1278624a414b889ca7870a6414e887ea78324444a7829b11054efe038855303c94ef62358350a4a3120492853bb867e02e41cd53b9808604fc07d53b78086147c19090dea4e3183493853b583761adc38081c684ab17c412a53b3899249d41c953b180b60c1a9d7c56306a54eb62998308a75701640cf53a986263c6a9d3d06b0626426a002cd711b4a360c6ca8275048200129d2d229044d21ae0d5812c90d321a44358504a74706940d781ab134141fe20f907ea74310b42498ec2a73f2bf49cdc0eb14e53f667ec8ad91fb2106c68a5399816646d29c1c6db01854dee2cc8504a4bb129419d925d09ae062c0c7847b0d1a0e729b4c0b124fa460a98cc0b30b220e4a98bc5bf0bb94b7e045847306a1498625d92609b7f0f0c1ed83d91b7e3712954c1a702e94916131826115b141fe354907e9b830c946e051598b66083a8abc6a9035a491494d4dbfa6da36fa6f9c13f08a9370625e84bb22ae0ed4277801921bd36a603384509b034c640e54c399b0230e453f4d81883e10e453d47e18a3a012496f47618092437a3aec13f22b11b160df8509262d12fe06885b726c912ae0b780a286970d2c6b1445f862e4aa43ae82d6869712fc6f98d8108be1b146f584ab06d20d9c6f2834b1b7912ae01b84b909761d8438486cf25b212ac3f046c586aa360401b8deb0a1e1b1488092d88d8b117c6c08deb0d8a0d546f587e1806e143c6f287e10aa6127c2c046c586aa00dc287836f1b7a1b149cc4d8188be4dec6c04761806e4e6a25fc45f26d20d5401b8deb0a1e36a43b09399097d36a601b93471bd512fe25d845f097e157c1a9806b26d20dc49c180371bd6143c6e0910106aa00dc051816f03f636a29cec0d701e94e6e28481ca88bf117c25c84bb09514e6616b8313062e372c9b98de0a72f16fc11788d6a72b0d6c18b82d6a72706cc35882bf223a45aa368c6d105ad117e6a8936b1bb6117c6f283c71bf549969328390a7231e3c1c85373897a12fc9b951f9a3f2030a9c7d36b1b7d374e8ca85a688bf374c6f2936d2716117c6ed538ba71612e425d8d178926127c68b538d892231129c5c4b909762d5c2488b58a713143c0e7538784ea451a9c2c5bf01ae08bc113538386ea4da23e7c6230ff61f3a9c0c0510a620bca977c0490a3a4bba9bfc55106ba117c198437d86fa3dfa9bec3790a3a46129bdc4bb097e4de6046856b06a54dde2df822686970dbc25d84bf069a0d2c00b84ed0ec54dd62df85e4a44f02dc9135373864647ea9b8c1a709924dbe8ca85a88d7f1b3435f51a9a3521d4a904d2090cd530e62138c38a6d712f425d936aa6db16f48ab536b81b20ed29b4c4bb097e157c1a551fb80ae0c1a617c4a10136068c350829d23f630ba9aec1050d56099c37582bea6b7193c0ad8290a5270a7414d8a9aa4171a94320920aa5070c5c2869340a26701440eb51018d9e440286dc56b06a1))) (q (q (ReplayFast.packedGroup 6 0x54ce913922d2a631e3c393549f836a11349b8c6b309b13aae3569370999314741bc8588991f3a7c1898eaa96572cac647829b19912d7e14c8b5e96432c84a4f4cd78d5a1a8c66b552f8b4654b69e88622aa573f1c18b8fe2a72b14349ca551783d2545aa88c5192a21535e0d494d6955f1a9c557425584ca09528f8c59723e1085e3038216aa5318349fe552780764ed2932c4b724c94d960e09364a7c705a47dd4ce980ae4f8a672cce519e2105467455259fca38e41b38fc6a5c300dc970552386ca38e2672c42b19c925ee4bd83a5130d5486188902d062a4102a8fd03d06ca3982a8ec05727590c46188831720cd546e40c8e8307b20efc76055198a3a0b8a853c533072a4f3277cc3571cb1393e1e78e4e9d9b429c1e68ecc9c3f3be470f551782ae5332a84d5172a1239eaa8bc3cb07c639d2a04c03d007e39ca0edc05103b5374e3568dd32811465e35691970b4d46968d294fcaa2b46948db535d83564d728d2d1a529f14c5603d93149df33bd41ad8ef8a24301448904e919d1a3a541e58e90aa2708f4a798234aa23144c2868f3ea0b3143c28a851920b1543e79583591e3d5436a4e8238aa17542c1f183cd1fd9542e7e883cf1f9154261e68f32aa0f011ca4e4f199e1e39c41e78f18aa0b0e940758eae99cb1064672550388b611440898410aa03339420d8ab8a9d753ac6704a8f84c62a3aa62c5b10bad52462e494c4a5c301c4970524595a64912528ca51292153fe1338ac6a3531abc8d491b898b7099462d54e984ca03fa54dca9b29d152660d5826729f95246a4c9490a9cf10b45265497a51a0ed254dc267153551fe29f85a8a48b525c219841b19d12a4e92294e704ce2a4a75ecebd07963a92948c14b090a4aa256cd29128fe2ae42178ad8a9fb1abc15f531f8a324c7aa7dc40f1c9552b61318267151951c6a56826728e153e635785a6a32b46542d254f7835604aa56bcc8104c22b5aa7ac77d223553ce06b80f6a3431ab48d053a181d64e82a78c1b323631ac4265911d236153be2958e04a9db46948db54eb88722ad2528d499035606945284b21a9d60a6414e8b20a9d7329c14b8b5ca873190c0a4943888cf19040a5848d08cd50e6a1c866ca9d32c5c1308a52a163485c8589212a9cf49146414cab953e098462a4b2599560a6414e8b2499572d8414b8caaa83f507c11e54e595ba098464454a786b63f52a01c53328054f2e14893cb051940e624a84c8a06f270c512469783260664047810e8acb1a6434b856503de529c042819e97fb174c2158491230d20165fe9037100a0da41b29038a9c71cfc95154e180a207628ddc49f2375270e4e189c50536284aa6fc579256942e685c9212a2cb459428254dd808202a24e1c299053a270aa6dc441028553662088456a9af06ac0d089c4a9ab3f8c30c8fe6a9a73f7ca68d0910c364232a67c55b0b11533615282909923190464854cb81ee08caa64c1b30995531e3f98666a4fb49f426454c581c60ee2a61c9fb13da099c4d24b6384c62d8aa60c9ed13f6098c4f454bf81ce08e2a0fc2a5283d52f63468691054a52ee1099411051d4fce9f984d8a8030144a004a0f808201a24d3ca0f134e099c13289fe941f288c4dc8261141d52e64fe829d137d52de0c584d6a96b2e842bc8baea96717bc503547f886651faa58d03d211e0d6483854af831a097a54dca4904c62912543ca9b04c62a1aa56d47104c6216a70cce77006e3862925c499249552ae152821309bd52a60f4808ea94f0224a4a54a588b63f7aa51c03f00763a8aa50c6ab0575527e5978c930536334a58ec2991639328e14b8ca2a93b036407b4b1b85322c6a642c5bf044930166028c14955f1aa43558cce952b2a541318aae98c33214630549b996a33d41338abaa93306cc0d381ad14914a5e9e39296a92f2adc20c8abc95a710c4217841715a552562b281eea92749c47254c958a660c122cec4eb0b392cc666b8b3105363252a21cead1d6e0d6474f528fa8862b1a725d28f1c953d9e2958f66a9232ab40d08b2ea91f1aac3578cf4a91b40f484083c521151676276859ca917313ca44c29d161532960a581491949521e56f829d16f1301658582971809521603f807d033d520e06f82830441501e2f782e9280e0fe2937c44524dd52064a8893512722214489869f0ba612dc2f79460a8ff10b42188cf0a8fb009c07b547384ca51caa3dc1c3038a24ec9f08910a8f34fac47c547784ce51da85cd0b9256951de219812ca8430e94a315241893250849205475894a4a9aa39c69f034210cc07585d301fd51c6430826511f534ee69d8326a8df0c641e683f4a6cf0ba4265927523e142d606b90b48feb069414e87f526ce5152a36c4f709fa1672096c0eb03560a7424f87f50ea21d5437386f3025903fe08185f101fd51ae0c6840ca8d31d0c13f543b893e50eaa33c43f24e112fe0e084bea8cb084c14753eb838a096a096d3eb0259518e219929b07d21e6c3d25461a572190c14d945f900e19aaa2ec4b5233a1904a2dc7ad0fed516624f92a30536052492d537b8b364deaa2bc21b051d515634f85d30c493a1624980eb098a3a1409552a58bb24a92a29d3cd233d0e262548388814b14fc0525451808e03daa27c70f0421513634286910bb218ca08dc40d0812046c184467585a20b34204462b838a0b442e48504814b) (ReplayFast.packedGroup 6 0x45c206563d9f920f047e84ea59d520f4c752563b8a6a180418655f5abea3992b1cc6010819416e75383db20b558de039809eac6b06d426c5633a62e08cab18c03d05ad58be77786191de558b6b1690709dff3cec77f82311ced58b61ad8e6086930d241ce471fa62a1c7c3f5562b86ea4b9ab14c09b15f9589e0898601088e1032b12c0b3083a469c93a9564890b069c24284c8ac47040c5f6542b836250aab10c5b32bb9587e2359490a68314ac9a04e8986ce3a247d1561b8ace11c41a85617aafe0ee2744d6172c363a24b0ec3552a69586eb0b836106d20d547d68e891f4e46147bf84ef1f66349c7d483c1064a3eaab0cc51f0bc9585e1aa95ff008a3eac86883db1f6558562de961388d60ee2b08c60323ad54ee2f784232a75486e0d1809b2435583e14b91b8abc709848d247178b021c5c8a3417782920a6c0bb559d89da13f42f252d7abc64b5a900c7550f1e1644059920101661d543a986db0fd20304ab68387812215bc1c3522f897a48ba914d2290451557e277858895b7318456d418180865672062c321259902fe05f8181018918a635387510ea61fec3f4955f0c51583615781030ded17462e885750ccd582e0c9828e97d71a940a5848d17d558260d7925f8166497c98c4281852e46e40a48280a8af1924a2b54df8d42537ab03c4eb09ee17928cad195230558163018638ac0710dc265536f8b261ab49b79564aa1711b41d94e91aa163a42b00d581186157fe1929248925f24c44978030abfb54a422b55fb93f6099c53b412f825e490e0d59242abf30d5416586bb2249565e06895969a5303446949596abef143c0e4518ba3163c7a2cec59d299d57d68208367213157ce2af8350abe30d6c6e755ef84ea4d92af6ce39294f529c7e355eb870655541c555e9a9224afc11a55e786ce3caa364c6c919fe106c56546c9883210cc56146bb89fe13c42c442018c0609720ebc21504b1033e35d81d68023154c8c0870121c6079c38287df0e0e1cec38486cf0e5644d410082030a2a00dc2a9827b04fa16cc120820f0022002c06786c90af6579c0d281a104d1579e04e81af162115ee0c487550fa2579463291b70af55796352869f04d5578e87187012301578601a816901454d1628a93452301481e2cb9206abbf154c2c055dd8a5609042a287d321961cac0ec800b041d1ade0df80710d6d44860de9120abb714749735359a6b2072aaecc499034e461a88ed565223a53f2aebc4891011495e2459256abab02c491d55d38c021022ae2c7ad0f4956960ac95c498bb0104ad24aabab9619a2548caab04ce098c5484aab98ba2aaaae8c2630fe92d4e25984b516a649745a255cd82b647a41db95ccab9f056cae6c64f051d572e40995bb8eae0af287ac601088643d2667d5bb064d2b5e56b8cce8a0713cc28185dcab930a6c6465259893e49648dd55c78a3e0b7262ec26518b956de167851b2b6d55ae34286832ad557160aa80308b0709942c1546ba6e21804a3542bb982e0aeaae1c39907361a440cc8410a3d3056c8f4464b8c8e192c28255c18096437a1cac691072a1042a3ec01728f956fe1fd846b277a13f41d955bd8d661342addc0450ec556e614e920cab6f157c282477980720ccc3bc82d6a5fb0c8c97e47b9806e1ee219cc4b7096601ec2ac8338ab6b0c3c16f55b38c0218c2ad8c02101ed56be3859180ab5b015c19195ab808604fc03455a98aa6470a199c4b709660ccaad3c0412b3556960418030ab4701fc87d8a0eab430084737559f827e541a178c6b905e10cc625b84b30aa20cc2177c4b7096a0bba199c0730665567606c8030a2cb0b2c16c9164ab37020c05455998b6e0eb20a6d0e300ee079c0a686b6ab2f16dc10755958aa20cdaac9c4472ab5564633085110af5501e05b9406ab1f0ad4301869a8b0710ec2c1558d8f9a195c2d350db811a436aac5c1b509a556263008632ab0f1a141cf55858c12103aac1d5811849496e0a4925b242523d647a95818ba627eaabfc5c50b821a6a302c6050d361714208557d87ba0f8c73c557b8342068c4d655798b7616e434d55778c8212243335575851e0394327864907654a4614e9290a9eb1ac40d994f4aae717fc2fe8504a55f1abc3d986dd255d559e15f81870ea21b9cab35571835e098492191e0aadf164c3fe556d8b22169a8d9c1af2365463e0d780b30d5e16448c7556b85f243d4ab4c199073d46ce8d980c2a53704142f786ab057e1d4437387a70ff621ac94d83cf0c49503608284272819559e0d48130aacb1ab494f55638d4e4a7c3df87c10ff61fa4ab0c6232abf19f42d4511b84ce446aaaec40300b60c2aaadc601081d556614e8bea87630ec423e55578d661124268541389d613bc08d94130772008418455558abe0d4a64ac305192a554e29a869aaaa30e1c1c1954f8a3a437a3f3c4230fcd553622584d2aa971acc22684d4aa9306bca8a554789d6437aaa2c59328fd550e0d782bcaa8313bc86f53d18a7e164c9e892b0aa6306bc3579399057951fe353947ea80f165c9169531040d1f9e2c886a70a7e16a43f387ed0f4e501a647cc8f1d6943be01d81cb21de03baa03c78f280d54fe2759537aa6e0e62a9ec5bd076554ee29f86289d9b3b3482d55398b7e08a29e8d3d10b5154de1858059073934be1308d2eaa6b012c16f477d8d5606cc88d84350ef9)) (q (ReplayFast.packedGroup 6 0x25ae14d917891ff0b3416888ff1a7a25aa459c2cd05a2041408188b2a0ff1aa424282cd05a2189483f93218be222ca436c48510da216487282670c4921b614e93ed22ea099c43650e5859a0b442f785f12cc53fb6a6387bc97d71ac4352899692fb0a745f5495bac7a0f5c1df8fec842316dc10844f98326050a242c4f908260b2c1668485064e59544ab4935856222f2242c4150909242e4c191e9124121ce35785a890d3164c45e44f9890a13e4033848509f2105c20c949f12b519d616795f889f313e420d841710c513e6209894c890b104c27c965d090a4d0c44d4485859a104c33a8691059e0b44205819903261a2c23e890b055e17a4872965d264221a4439966712fa264c4c4899f133224d425886410fa21f0c242497d83420b3416783a1055e10e44c1896d1322265c259814b0b2219049ee80b7117921ce16582cd064e218a434c4132cba21a421b843b132521a620990e52cba21bc21a887289f3104c28084f109fe13e44be8869086225344a9497da96e25e40338953085e527c4be54b78a0213c427f84f9085a10a4434806712a552063528666a8bf02ac1cd5303a606550a9f8c09b26d14d0e20990e508662162990c4130cea1a0c16682d127e2102a942c59312e1242e20982cd05a24394b2e8d3d10b610cc485527d923647a44bb5187834a052c0ba51758c821a94335455980e615640f350e5859a0b44b2f50d3a50a4a8a473c68327e1234e4698d3d11cd41ee301825a8e5b090439695968e5f432c496472d8e5a434c496421181a209d4108872f228d251683d8944a1530334877507b85960b34a225035896a12cc1d65031855e0aac1344f8b837614542a89320980f593c6034945928a3c945b287090ebe4f14167962d1d930d54621c02b003a02a24a8d081079a3ac24a6c2cb059a0c9a4a2c2cb1e220b3481883f320a23f2c7b085290a1e0724380870321961af4872892c928314549a1493d8426096c12c868b2c1524e698f8f24926b164c463493185960b3c1689035079641ea496c53129c1244e16582d11d06414c47dcec9079a4282459c90f1a7a2602442c2af056222a21f9c3f312a12186209951a907f06c406047b5836249f23d8cf8b079a3a1a1f9c88507e6068c41f43f392260fcc4a6869f128a24c449688b30562596c3da8941126a1fdc39f92a3041220540a487b1059e0b4437b8c4312720414085886111f642a449e84a508ea1a2c8f150a991660ac41f9894d2cb61a7c4a28931125a1ed44a08935102a244c0a487b10dee42a46218273091a5202854c7b51282310c49c891305360fcc4a6893124ba24f4740c48d28bd24d625984b7127a497449a49138f6a250474081a110c2244c49c905f822659b2489c3f3129a1a7c49688b30562596c16882cf122647a4a2e893c9d03251416882cf122647a449e814b07e6253434f965b11660ac449684b3102a1ed44a087b10dee310ca2e89389887040416682d11a7a59b447d810310c1251616782d10c8642a23dac92d07e6253434f965b11660ac416782d10962069c24c87b5098e1eec3e187d1257242a2496c8b3059a0b3c2c58597073224d23dac429083e10e449689392cb221823d8c8b3016220fa1f9c3f3128212640d386a305960b3c16887b123d2244c0a4829b0c861ed449c8415098e461c3dd87bd0e7a1bbc95191bb2552082443080e7079e0f8c8bf8fc911f6090474047b585a20b3c8f4891302921804b13867510c2110c075917512591ec61f98941034e0b34168893d0df224e469e86012c4e23ec33a88610206104c74246f98932069c3518415233a310c26343f392622514b2b89390df224f41f9883e8df31acc25294b687e71234320814b0966068c45980b10b261a84498835505620b3416782d1233a0e94a2e87b10f5a1ed437c87250f1a0a6c1f9913d2632200c82f4931926259cc4a2567585960b34167905d205a0d648345673916649fc41f567188a63624208566fa1861f04264566d859a0b44220840a92ab0b3c168891523d22552b35c2cd05a2040c0829669920a34f44bc5667acce264c3568998accf1a9c3548990accb0d64839566390fa34f444756618b2246822cac595242d1ed616582d10f6a1eac37a8807237605d48a7886101ce174c741844d1299597e089840aacbb180433a565b859a0b442f885ef11f634f449c501b842608d27ffd01b204a0f147ff5659859a0b4408984450815552e0da954aacaf180421f8674a56b0a6c95a50a9922619048f4893ca13f427c82783cb215159561688429086210bc20b886f1326589c4bc54b7a96e49b2a2fc641233a1a7c2e987ab28bd594e2e9843301fd59462bc9196ac9f0a7457d4c07980e2beab26c49f16912ff614c8bfcac9718bc35a5649ac9210ec21a8a7eac93308421c8a74ac8f176c31b56458a6a183497d54a982ae52a2b21d03d21220f8c75851899d720f348444dd586ce0d6c6ea510f8932069c8c4431985aa0c622fbc2610bed156e2ad855d0d3532a62c385850a092d7e23584a89663176c2904b2396622d7c591829d19512d7e14b8b5e8bef17e4082910f0bed59061ac8fd4ac7f2fec5408261182941667888f2f079a39da7fdc5bd07713c5e34886850c710d2605c83489e2b4164a888f170a123c5274ecf370c363cea74bcffb2c7e3a5c1eb8e9cac7f0f641ed9002822f) (q (ReplayFast.packedGroup 6 0x1fec08387bd0fe6053c19783f304ce1f1c3ab874710a61aa424281b3047e19d41f28759115a21749b3806712290f9616782d123d2084c8b7886c865f0fcc242846109224e4a196c2cd05a234f433a88530bd217bc469891b12a6084c8f18454829f121442984610922130c3df87fb0cea053c19688f6829f121442984610922130c3df87fb029e0cb62f886bb28a9053e16882cf23d2240c28084f10bba041c42986a908c2121424884c30f7a1fccabb864112a61eec3c387bf0f3a1f0c3e384c10e8e12dc16082cd05a222144548597016e48b48f887d1065e0cb42f485ef0bd617b4a8189012cb2104442d8101035a1bdc231814f07ca0fa47bc8513007a4482230c10710a6121416882cf0cea24ac8f4898d0902130c3df87fb20fe140427885dd059a1aec4878d3d100a2602083c8530d5213043a384b70cea121416582cd059e0b442e985d50b9a23d4495890b23d2263424084c30f7e1f0c3d38925065a041c48782af122e0f2c230902d071e1f4248bc2d1059e19d449591e90952420a083c2d1059e24ac8f4898d090a0b041668d3d042626041d2906107ee3ea4176810726c90cae1958675059e0b4448b91e912c1254e242894492630e94445c3f7030646323a3c88b0a0213c42ee8675090a0b2c16782d10e8e41148449091078a0f3484b93dd126224648f484a892630b3416782d12b8637ca3a3c88b0cea214c16682cf05a2174c2ea8925125625cc4cb91e9073226344678857133a162c240936903621d1c8cb488b9116140427885dd090a0b2c16682cf05a224c4ae18953274e511409f8c43191d24c6445850109e2177442982cb059a25cc2e993a69117214c44589138a0213c42ee867510a60b444a9806712be24c448949538cea214c017801d059e0b444a985d31256260443a91e9131a03dca82889e92a7140427885dd11ff00bc165801d05a2411484483cd01ee4f72445c2cd059e0b441f695c320be23fc4b9888b28e6219a498c953074a2552261c6a90985249616582cf05a240cc1e5906e92130b3c83c46258be2098c3124805874a422235dc26307e50cae33a8853059e0b4435d892523d2261c4029667132224c44bd8487090a0b2c16682cf05a2570c4b8832b2066130c8b682cd05a234f448485f1090a0b544ac965910e2040c1328f630c4924c642986bb12d2140427885dd126125a62e9899c92630b44844480585a20b3c33a86bb124a47a4429850109e220144bd85dd133a244e2e99088900b1aec489880512e1244e35d82d1059e19d449291e9130e121428084f10656244c4bd89691262177483e496986560b2c167843d24222562489c2d1059e41ba402c2cd059e0b44ae146bb86aa214c28084f10bba1aec40285d30af24272402c80506aa19d416782d1125647a4256480586aa1aec16782cb1d922012443cfc51c7d1d6616682d1123634f447b467592d2214c3ac869f0cea121487283f30532221c42c826703564f7ca2a48878cea140427885dd0eb2214c2e982cb12ee1214489844b110e0b349d34977805e007407b8485027e25124b4c67510a61d6444b896907e5226e44d9285116d25a632181b317f922ce4b295c52bad1d6644f867587e6214c4b48675132e069c24286a92282131c3dd87c70eae22cc31e82cf05a219144c6847d0326062c3de86ef059a0a5c7af875922f6098c43a80e7121e050c69e8da891671aa4258890b055a1f344678593133919d6429867512d225dc45986a7133925de16782d10c7a19144c684a508e922ce42982ad0cea25a48a0890b059a0b3c16888b312e64974467899d2b8625dc4c6859313322602459c969133a25a442b84b710a625a448582ad0b221f443c78149034602cc88f88b310ea417c4c091a700ce257a8a0c2cf05a211fc2458493131a45044cb4969893e25a28a0d26d08ea062c34084d692d3140427885dd10a60a6c2e9827305960b444b4901d054e0a6c2e9869f0c8619ac403873d25464156104823892d3190c429869f0536174c33588110de6039c8bd83f28ceb4154321867512d1415682a849d093e25a282ac8530cea25a434f829b0ba619ac4098757239e0fca621c3cf2ab1267e2f78999a8b620222c1c6a70a7e160a4c9c1ab29f9262682a8e5e92cb0e94a1148c78b2620ba44dc5910b2e2312429c8531886264c44d8965091e231c242892783624504262489b9886264c16582cf1332599c44d89890902249c3e087e9118e214c9b495b92575249e621899313321214ab288529137226c6218993133e0b4416791e9124e599c24282cb034e0a6c0a4924b248256e62b780910709556616582d120760f8c84453dd9d720f2c74f53d185a23aba857d05f01ed41561e58e68988741544b28675988619d282ad055113612944c4899f0c8211fc16582cf10a6068c85783850ade56e41f950afa0aa226c25289890296267c9ee847f012255641f9505585960b3c82a8381214707f41c150558a0213c42ee896513320b2c168899f0d76126c2bc90a320aa0f2c85753218d4e4f42485c2cd05a217bc99048eb859e0b443e692b90c82242a46cc2cf05a2190c32088d923d223aa469c2cd05a217bc2f888d2aa3706c489f54e1a412473aa63c2a5042608ca9b3c59726cd52de2f88900a7db0b3416885ef0be259a29eec6a10d3e26624bbc4b5096625da9a1c0b11179) (ReplayFast.packedGroup 6 0x46ca012c1af00491c4e0d79399239d1c460d794fc8def0a64aa146eb8bf222ca339c8a110ee232c33981c5046a08e415288ab0292039c457829d034a127c9824673915e232c339829d10ed19ce43b88cb0b9622bc37588bb0ce619c2375c8af1182232c2e586af05a222ac321849f29c119ce4098757239d19c6246917485a3056c168466f8d5646ca1c9c6710ce619ba174c2e90f0e1e8c1c9867d27a91b0e316862f0d351aee041910c8d5359148eb467587be0f347f4466d8a56143c2a245ed8bfe14da2f5ce831032218447d45018d4a482415c429383e20a4a27fd0890b6e3eca278c531224112161eb83c1209111561e983d1077a41321f9c48b1a2d0e8614d8c18865f391c808816b1d310cae0d381a50346287a168c1c50386193c14942cf834a068c41e40ff893219b2015c01d033202e405d8181028500969cc94fc803b0b441f986af059e00ac00e884d268646ca00ec32b090a251407f8025003a1134034432b86560b3e16783f286570fcc242894501fe113c224886f035659ac168802b0dd653f2168c32b0242009400e82d100d10cae1f9895301fe21c422682cf13210b46242894501fe11244c8802b090a0fcc9c9849113390b3e015848529e900be11685e4805703fc24283f3128a00ac226802f1322231442882cd8bd64a82017c02f11360b42017c02f090a0fcc0d9940b0f82430c16682cf05a2162c46383a10156030a168c02f090a0fcc0d9940b0f821fa486191b10f7612c435780ff05a200acb1382ab2c220cac22a87b3108e0cbc42b4455805e12141f981b328161f043f487bb236212c435780ff05a200acb1382ab1172233c197c5f92b190cae4549143106d0b2e2fc8964805f12144a280ff00561134426934307e606bc45e82d12c4e25e425a88690d5e0aac280802f027e030cb0886d3218624143918753021617e489e954311da1bec3e681dd052a08cc0a2863d299a08a2015c02b061e0094197402b80560b2c43183f301fe254c2268957108206bc24286b109961f0486187b311690b2e033802b059621bc015882910e206c424282cd059e1ab4ab287c10bda430c433945f01850b2e07f82cb059a112419342c19a7a114a015c32b01fe121422a894507e6112413086a907e606ac242894501fe112401584ff03de0c3c16682cf029e41ec080819904120e6c33a8beb0d760b0414c899710ae17b44b942c197d606ac24282cd05a20af43a8874d0dce1cf4a7b911909e20b0436183cd1e391b0e07f860f125a432c3e992c91e510b060de82c105960b3416782d11e123b647878f0b219e014449680cd00f6388438980350d8513c616582cd059e4acc38090cb21ce24b4278931f1f0a4be481544f189e213fc1aa85892ce91aee242883b124217b448c46a98656121413081ab11ee24144878299236119d607f8485128a112433a883b109a3aec4164675890a251407f84490cea22f44b68597098519d60d584850d6217b445b889b098517b605991f8898f439c98a44c38f6647dc3fe432d8e721c0a195c3f304c20cac19688371152130c48286b1098e23f49fa85eba18a1eca263c2d1059e47a4481827301fe121492884810f7e1eec3d387230f5625342218901020a0e941fb83f50cf219f423287fd040a24b4388871b228d130e07f848508aa11244a24455804a0484197c01d00d10cb6196832f10650cb607f83f3065a1152230c6b3089218e222ac8a308aa048407f8485004a007423187c108c1118e86187b288c34a7c4768945089201a222ac6af11e10e3e155814b1a3d0cbe19680fe86570fcc130832b065e02ac16682cf016202cc451838f116d0cbe19580ab059a0b3c4178833065e0e3ea5e83a0865f03fc05b88e3065b084c83d432b915202c441b414f8c06097a083c6a3098d03fe07f82d1059e19d449591e9131a041c4c083a50e8e0b3448982e920c1041e07f889f020e265c28084f10bba00bc165801d20be21d407b80eb27ba4f4207fc67501fe127c22a814f01fe127c449414f90a61d1c25b869f0c82140427885dd0ba611842448df5065655dc403832f12120e3c3e685f10bde053c01782cb003a0b448229089079a0cb475c90af1201118619588530ba61a7c0838747096e140427885dd0cea0b3416782d1124224d49f691e9130655dc835880711d60e3c83c432b859e0b2c07f847f0ade12241c0832a88ab0b3c16891e9110103fe07f814e87cb10f4848414f829e140427885dd10a6174c47f414f8a0213c42ee88530ba6053c6fa89090e8e0cbc1c7869f096e417c22a86410cd60f9440387cd0bde52da22ac7470cea1154174891288ab0b3c168927c87cb053c28084f10bba214c2e98df512121d1c197838f0d3e12dc33588070f9a417c33a88530bd217bc8f1891b0426234a197c2cd20d5053e42985d30d3e041c3a384b70cea0b3c1688921126a4fb48f489830c8219ac40388eb0b2e22f207fc0ff020e0fcc14e889681ff0fcc196829d029e417c42994710ba61a7c28084f10bba121416582d1208a422442c83cd035603fc43e414f853a214c2e987470a0213c42ee82cd029d0cb642985d30e8e140427885dd059a0b4469e83f3053a053e835891305d2223a083c14f090a214c230849109861eec35484c10e8e12dc1f982ab065a041c46c88a30b2e1f32083c853090a118424884c30f7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a84339859305621c9c3a187d10ffa4a8c2f4824f28f100b635086730b2605c4128801b00460a5492e8835005a1c9c3a18755227a1ff48db81c3127d00b600d825124ba20d436d90bd0ce5008e1aa8673071a05c414a88ef11ba06bc8db87550e9a1ddc391913d02e20a9c43c827305a2200c8e488e8803719cc0b88295005a008c014801b083e258c44491ef125d107e20f8171052a19cc44c894301361a948b8441f8ce6164c0b8829524fe15e4aa48882838712c433980b1056205c41528883038624441c9841f2546201447c485190a22052457c6a10af24aea44ac6af02e20a54339809b22e1215e74495a923012116320848d0a0120d60d881a31129201e35685a88e831234457452d8d660e741cc818f09b2112421f830a8a0702c41c7d13d059f4e0c3934253892e4fc2128c67304a60e3c1288171052a1c84441425390560946339838f0b2614b412888451072215435081490ce602dc25b8171052a0714167883d057a1d543a68e030e464ae408082070bd2094c12e883484a30e3c29688571222253c4998393096e1a8432181a30ce602c42c982b1117a201c28187410df619fc12892a2917b12dc33980b1056222f447c8103100e1bea45ec4b70ce602c415881c521fe24dc40381050df5215e0b8838f052a19cc390c6af0b2f47b4aa1452d82e214b415288308a5b05c4152852d11c1107e33982b1038a43fc42389371292107c2f7913b28550e3e4b7899b113219cc2cb84b7071e261416889230c8605244a1884f1132068c3398597096e05c414a82b1038a1a9433487550e9a380c3e681010bd2215c12e8906871f213c44c81a30ce602c40b882950562052c32089430d4a19a41c7874d02021f342f4885704be241a296c6730b2e12dc43c81a311e605c414a82b1054e237413982d10d4a473c47487550e9a1d3c320848d24161ddc3c787230f9a1fcc3358511239247c4913852d0b5e1c8245dc05b275522e604d9126916f056c32782a528c922d60ad864f254e0edc14748b3817600c2457c14b231a44049f748ad836245ca455cb67181230345f69207181d22a634886850c65228e24a96508ed706a42a4d19328fd151e3b5892c89b7152426d85468a6714ccaa948a1a1ae44ca00ec01d1951060600e8180913f007462e464b803a192a44dc01d2b49225e00e9572912700748f94697803a1a5a447c01d1891223600e9296910b00749bd4881803a493243ec01d217d043e00e810e90ef00748604031803a00c2282c01d0a0921d60da954c90e714fc95845a38a7e168c33e862290e330e44fd43bb8b8a11b41dd4503838a140c47c486f838a45ba436c0cb0b664d92434c4792bd520be216882e90cf1a849234863835e0afa37bc6a50ded19c614e8670890b0f4c24248618b2621ca42fc1ad2c052176353953a8ef30d6c3bc485b83664472358c6b1299121662e2950a83af143c9e44115822a075a426c43f28d50ec61b895da82ab05541d8483b8d62335a1a4c599069120de14d9438905f0684742482d891a50f240cc1a12375029635580a48e4306fc39045fd8bfa4a92281d16f10bd0e4e4888149110509362c9951482fb1fa495d417182e205f446e41c38c7a1904321947a82fb0e4c0be81710ce607140e186a5109a20c447288ef035e550c25a85930eaa1d34391824d028a20dc145825b10322352126c673106202c415881c5049a20b40c4439382e223ca0bec17111e607140b890ff072620bc281817d0d4a213415e874d106f1c8c0e281c3028a0a2c33982b11062234447788d5227a164c321827b0f9a1ff41248f98905f0714479884d1b0e35ac6cc824111a1140e0b888f30726071487f8171109a140c0d291cf0eaa1d34391824d8ce60ac40e2883111a223bc05885930312081c12682471f31140e0b88878872723740b8c6730562071401681c3003608cc11a81710726253c41e8943122202c42c986a105a20a34145883712764afc31e814511f2220c25982cf24c624dc07b96270a050e4e339839310b2164c35781c503864f041458145051a18f411a823305a24afc41b8673056200b400d80f70a0620ecb13882f10b6069414e885512fe02c4931485b8ce60ac4415888d016206bc931485991320a744cd48578e9a1c8c3aa82b1016206bc3fe885184a60622417c4b5096625d21c9c171038a08d42e5823301ce0e4c4cd885512522274357954305a21d544c586f30916461a1c9c6690eaa1d3c37987f310a2127c0e18393105e04ca428c87f11320b4494488908cd31a94aa191cf105505c60e2823301ce19cc0e18669129e266c42a85930d5e06bc42895430eaa1bcc44e814902e202440ff856f2a29214e08182610251214613993c08cd309cc9e0866912861a8432181c5046a172c11980e711060b3c409c149287519a60e282350b9608cc07386a50532214433488130eae550c4154669838a08cc07382350b96214414c86a50c86070c334856f03fe024433982990d4a45c4415485185321a9432181c3034a473c0a487550e9e1bcc3f98171105e19a241dc83b1219213614e8878908f071483d484180724b6241dc8f9053a21ea41bc1c503860a34145868b282120ce2b781fe905f15bc04881fe905b040412c48298226564a40cc5e92571201e86190dc900b09f4126824f223d1d6621594188e8f17a412e47398166) (ReplayFast.packedGroup 6 0x52b455248c1918248924cac04b2a9d26461e7902e931f0e2c2529378931b0cf42b6498ba882295a4c3c26316f92616306888c93071a540cd840e92f31a2c4bc49819f8e186c822497f92164f3a4bdc695033653ec6ee49798ada182a4bbc64f27c125d641c8e6e92e70cfc1ce497186960c2a4b7c5f12ba125b627b8e6e92d3104ca49496787be0f8c79e496587be220a324c88307c6459a2aec55d0c9214124b1d22f0c1214124b0c9ed134a09844f4495f88b6562422949119222336217ec2fd0a6d24ae62f892b19a1256684e861b2131255e235937892ab0f341f18e6a92a71d0c737494f9c2638741e58e16918323041328c58929b133c0db4949895e2d7c1c24945928a0f7c1f08fd0928b3f341f18ff092870f74749493f96c212445ad493b87b20f6c1ea9056861314cc184460b8c16181c28249378c96226c23d45678ace1a1a49ac02d047124ce10c8238925f395c72683131cc923d60c088f492570994556440780b6101a494c0850179246e48d89292052187481049298c36188481149259712098453642f580020bd2491cff720260c4c80249219f123e4248fc8970c652476a0e8e3892373f0c7df86191f75246630d850b2c41245e1a79124922b28341308a209227180c319491198ca0994559490f8d161a04319490d843200c2485c1390282067a263c4c70fa5242606b8030920f014ca0d49058a3e4b42481c9a501d626fa480c2b3043220f401848ff940228b41318a1891fb098c4fd48fbac9227ea47cc877082123de325847491eb4ba411c48f3a5fe071a478cc61152a2b6a477ccc704c231e2476c6650cc64272475c68f08f523a6659826318d123966078a7b04c22fd2471c8770815238601b963691bb15449a241798aa205e246cc08b010e1d72141c283050e07fa008c071002123562b383528e2f154c38b48d3a1023eac7c6900f042241c2468cfe11f6e19947f248cf9e563c9c3328efa8687226c1a1808e88ef0d0c23b48cb82ae231e0a98030880f101c6284899826a04ec44c48c581160d42460c26104ce31d245ecfc7024e3a7a45dd521288922769ad94908ac3457c2b08384913320f488644bd893e12f244ac1b50226536a448c50b21912226a9483b69107220c4448ec107ba3a82444c3c5078e3aa2441cebd1d95220621991e690ff02240cf487b8c860a6caec48798c02110c31c48558a2a07221a5c34b117514ce1a585328d870d2c361455b8696156a428c34b2c2d213e1a5922890970d2cad148498696525a302c34b0c09210e1a593a4907b0d2ca424839869655fa41ac34b2af120c61a58c9490570d2cac7475d869643ea3a1c34b25191cce1a588808d370d2c9154693869644c2069c34b01a51a1e1a5869a833f0d2c0cf44bd8d3e512a15dc1a5052e0aec8bd4483869622ec18441c38906070a25cc6b3087e56ca1c9c5c104b90d2e1c98de10972183c6f593731b960d2c94e8d6289730d2c3ae87431aa10e4e1a582d30e660efc1c9434b9b7a12e41a58dfb1bc220c44158dda897336f41a58687097212f434983250c661142418c34b078237ea415d36b1b8235441ed8de090474444882481fa5a64e223a3d181006e4b4a1c3c5310f910d2e6de936d258a376c6f083871bca4bd469c83c306951d0e1e68ddb26da0f8c6fd47339b7e1ccc6e28d59077e4dac70047339b7e0f5c1e0938f1a951cbea808673882a10b455b466986ce4c7a31ac04300ce4e7225dc04301f9107e120959687f31cbc380429385260a9a084c10916810e4e9b68dda870f12e425d83f3271612042448b5c85a300ec7024251abf6302a127c415085a2b0a0e1c49309022d1a0dcc5f924d603241fc85b7289e44ca0a8c6910d0a166c2cc802d0c69042658d8b2681ff4a4c5238299149103ee4088777101a1e9c49840c98bf2508a016c5db0bb21412011cd3101ae3f5c117961101f5006e1148225045a4d6a009c01310aa004c128817100360a944a78929113a266c0a481af0ce602c40b88295056207142c986af237222543aa874d12ce1c8c39e87fd227a008c4c584b3223219140c488050f9a04043a3890c80471abc339859302e20a5419d925d132a46bc8b8954908fe0e1a00dc8f3002705c414a81c5002620c442786a1107a0a944158669107206943aa874f0c86052437987f3004615e4421801b229e03240ba401b84a21264246801b1095008e321825102e20a5407f92b510961284246884300374974424401380360d54128838d02e20a5401182a50026250c44c8923035e1a9415e81490c861d543a787c30de61fcc016898524ba263c24c916b25520f6c335402d8d4a0af43a787f30eaa1ddc321848d12fa4724906881f220a4364127401382e2094400d8023054a0d541c682950ce6004c43f8911237248543aa874d123e1ddc391925d227a247440191c880271a84339859302e2094400d8023054a0d54058838d052a0ac40e28643005a004c0d791b70eaa1d343ab87230ffa042444884b302a206243e68851020217a412e887a8213127c0d78171052a46dc0a4874f0fe6190c35081c52606453c064c0e70b9608e2009c6a10ce602c40b88295056207140dc882311060e4c49d81a3096612340e186f30eee06240bb896b239246340648093012e093c3bf87330e16004c0e3804f0212565c767424fa62a35e485c41c38c86)) (q (ReplayFast.packedGroup 6 0x2a6c5888a4904ca2cca8c5c4af06bd2fae0cc8bea9c87390c1b283671fdd390e72183631c7d341e65f94ff1a0d45de4fd8c1304ce29fa8b9cfc722db4c7c7734eed9f9a4c7c776490daa2e2434146411784524ba408b516b907a02a241cc8390765459e1049458a28b07aca665141964210ac5924fed83d614126f2c235266a08f2559c9fb085610cc53f4aa19bca3f1a4cecfb5263e3b92069c0bd01a503fe07f899d15660a5c5504b25964a3fb289dc271065a072a202c40512a544c624991aea25b08c42f051278a3e4bb2890c60329753f2e775931f1f954476305825ea23354a418293b10a6a097a203c25b080e0962882d21d0a093376a758cdca1f70054ad850e58c16096a86cc50d0a263fca867c88925d1432606d8228a18305741a550bfaada43a498c50b9882a29ea857c5932341352e06d82268c0b352c3024abd957a3f1a856c88507314286427822909de533a556c3f309222ab27f6cfed192e0a6c66c507f9b72074483ec3671bdd352e1878d4aa0bf4c7c6af504d854e412425448d59f4a3e8c1898fae88e30e2c1c2847111a932866508cc5052e2d3a7f4cfe9061541264bb81f12b9d40be18b8f28931f263c1c24ff987de151a78ccf23079a39ca77cc3c91ff13706a848f189b03143c2958d8086bf370477c835e9ea30f041ed8e749e773bec1688f509e5f40fc98f8f269a0700dca774469993e11a46814aa99552106420d8ab09553332c2198aa89cef3cbc73b83cf1e753b8e79785b71dc528065008ee0a0573c8c1e58f2c99470a7465150298b2616445755023a1063e3c83982111f5940866058b01053a30c2127c24f19fa106c5634fed964a2cca7f4d1450a653be61b28ef89f8b0bec19e85049f871aec26b4fbb913611f26d4c637120a574a4bcc69112f1210e113946d1085259643b840d0646104206dc0db1b51220e34a86890c711926324888307c2259271bc6b30bc138d63599604910f3f144438e3506ae38da642d3bd09fa584a55bcc850b7e037c06d8ab704450d462b183509f33437436e956c9f173c34af38e248acf1794a3688348ac7158c2b34f8986de43421dac46b07690d7e726835f20653e16822931f1e593de6ace881a948f099c4fd4605948e33722b2c39b0732063c0cc85648b5716ac3024e359f8a38d2709c03f1c253d8e33d920c9ebf404473181691d653cf65b28e13038d3b0e73681691d853c8673785ea9e3b1a9c90d4287850e4cec114456189ea13b427e85609a97291c6a58ac69e2711aca9e4ec5a0a23b141f190ac9e17124c2488b40807b00e401e4e13806e00ec7094ecf9d9e4c72784d0db2b9e4c7276cceb11cc205a48074ecfab9e4de24abc38512ae0e2a765c3c5214105ee287817a92cf0a74645493b92764c7cabe89671cf53b26827931f1e693b0649c903c9d7b22141cf4ebb8d161a3429b4837834203ac24f88369d53182c4494ea584b6181c2ee4ea389fa557a714ce19006a389a711ce231c523c4c1af8e209c530d5c1ad8e289c47388c78583651e4103ee24480fa8057063c0154e0f8d3e383a425c1ab109506fe03e81be9c0706ac70143938b920e4a439c5152bbd18963558624803716fc00d45c78d4e21ca142c5c705091aee02493e688ef056423b464786ee1aea0aac64702a93a86235836f09da0d440138e8989de0ee2742c06500c23a0e00980309cd712d49314e1d83464c0a067c1bd019d385e0d092589c1f0994b29484b8b26578a0dfc01f109505360df814c9c07106494d4e0182a655d22e8c6a70ba137ee14d925a911f071444742d18a560b426faccc30ba633126f9c49b16b9245e1aa89169bd744b48474de5ac823f9249dcde512763a9240ec5b310393796827905307c23a8a6f0d0171fee0f8c74c4ddb9f8e3a3c1f18fe686a70d4c1c24c5d8b7e31726e5cc4b18260a745844673885219ca6e2c25d27d621f26e0d0731cc60d6c81f4965879225948264dbf84b2097c0e2860a91274fac4494a9995223462549c26704c62a62495ca93125536f66098a7f04c22fe2634cc69157209846594da981be067a6ccceb307c6425a6c3c0f1028535ae0a9828a9ac708641454d59825a3422099cc1702653546a8f908a9a97109467e43a18742300269cca73287e2fb2698d31d28ae457a68fc8770819345e14b8c9c9a0306b45524cd790f6322a324d1670c9245dc4414c95891e3252654caff18120a746124c958922124c5a74c798d463fb42644a47948e107421b8ac2948f291c55a4c7584124a8a4b1c9630d0d31867708f231e3e3b6c1088efa98bb16f40724285850a088a628c08b069908ee2de823a9103068444042b98d560ae2624c0f301e200c240fc037103d310e97181ca987314cc4b84bfd858e3e2a475c19711d52fae0c9808f10f92e261db85ea918b226c4624b61a44607325afc0d301ed2d6e0e18d0109162d22186c01f06192d1e18b8de68c0b1814ac28504807b00f47074b1b8c1214da17ec60905f92b6e8c58e24957b548c7f04ab78566067a556c48116b12a5627584f70bb90d4e1a9847307152a2e045889b06a529b6834904306264262523c42119b52886087803101a6050a278c2c509e128062d98f2c85c3147c170499d81fe2952386c70d1259265e4cb8abd1516098c551499b8b8e08d24ccc601023d265e99e826104ce31b2460d3131182) (ReplayFast.packedGroup 6 0x376a10fc2b51d52182c10f80272776210c12d4d3997d60972664c44522992d6e496902c9123186c44843f987f2072252bca5713f52d5e5ad8b671e0e304a438d4d329aa132e30e8621213512160d8944882fb12145ab8cc90ade27ec5578f1d03fa019c528933b10e2104c26594f50f822d9c0be8c1490e34cec5288f1d10e2498ca7a8e3d2c5227b2438d52910e115762ae829096af3324242856f1d9a104c0338a8314a23c7493d8b5716b64e6c69c4ecd9992019c242856f03fa03e454189fb1e3a10ac958927b267a4f8c69c49819302410249bd33325ce24da6b5c3a10b8a3a42242c48500ce332407c843d1d4615bc0fe8d6b0a3a1d8c99d80191ea135ae07c8ddb061e35ac2b7921a9ad740847664cc980ce2e2611e88878086544a31ac09b15c9121631a823d00ce0c3c0098b89090a07d40fe8065246e1152242cb890c6a08f40338ea300262a0c03281f503fa12141129241222a088c01380df2be6487414885890d1614747ef8965110e1b225c4c635047a004c6b581f503fa0194a94922317120ec46648beb04be1a0c26c818b243a4c12911d36524ee3a12473c25b11ce09626b5c635047a07d4911936513f63a1448d8d6b074112160fa89fb090a4d0a31ac06700ca544c31a5237876213445f592368c6b019c31a924f01aa07d49b4c28b26094d9e4d3809b15354d9626f9304a6870e8448d533d9c8a38441ed8e3ca677094490dd4c313f640dc353933b2436295e5b3826714ad4cee57e8267148540de60a82671501285e98f8fc6938740dc4e18a17052e273a958ca7717e2302c5b5884b1859429614e8a189ea339bc4fd90a525624cec7a88c28a677026c70a8e69079e397a885c1a30136442a7a8ca771c06302a799c6a1247139ee7a88f33078639ea99ac19d0d320e72989c2fb0b360e62982c3a1123627ea981c39d0736166c18552ff988230445fb8a7d10962dc292cc44924b20e72954d2a907c20f1c75752f3920e01a2971d24b20214b860ca88c507354b4e45988850739465e8cb92d1806a00ec71251979ce600dc70a432fa32e0cba964ce731e460f3c79652b5a552420c1e78eb2a5632c145218e0315f94aa675c90890792425a682c48b1a09238e06c88e2a00f14fc5914ffda00e40941898ffca54f0f8c64752a580324fe294dc8b3073d3e3e7318f2725c23e3a947d28f086a10dc5654d1fa8fa527468f4973806222cc4b9529783d20864742527ba4f62c2a949c5b325094a3677d816f1c494a1697981c8a4fb0c4c6e34b2d831e1362588cb110fba2cb293dcadf15fa290c4258af8a3170a5c5c94c0786aa4b9c8c5421f843e301a2b2d31d0ac949b602c80bca32f05b40b78e149a3719ec8cb493f927e124c24f8d1aa4c73c7461690af16d5496e35385a69e3b27ec5b98b09188e30ac78e89f6a4b3063c9b85153a6925142814c6190bad3c1e8578c1496af30b44f88c0b10b630aa0e1c1c316ad3a5e8a98ffc9a2f0e842e28648980f137c78345eb9d2e17ac2e283a08bbf45242ef49678876108c52741098212345c4b38273053604225e8ccb519ee0a7459e4afb8b22164c5959029053a2f421d0cc0707422bea928c5930fa11ade02886b6a49b126451f522f955e1a8c3568d1c916702e44594b5ba9ea311c5ad8b72a4231a1429b504b98c24c7c7fb931f2095345621784171a2947c61808b1a92c7258c206484990b2484461c846f109142964d289ed1c0627ca801d1f121d222ba70dc51725e6072a49dc2c3059240ea22ac0f908aa3a5c2e28afb01fe2514801893b01d6026c70d509f81fe10cc5925053a45e3bea5fccc1317f22dcc53f884b188d34e624794f51a71400e57d8c07093e3062783c87d04b93b36b008f07263e400a242c28d05161a040c584d488ab11542424b59984a127c57f4487893612742438b589a2f345c65c4ecb9e024c7c7fe445588aa3b2c1ee8ecc9d9711547659052a0af12049c645c5a6b652442e24485a13e121482b83bf2149492e925849309222c3a925cb09093e312a2e2c28d051617149ff4b5b8b2646925abcb5b090e12745ab4b5d96ba12245ab5247a9224d6c72e5241a6b649ea917d31f1fed48ae15895d4a453026c05f5225876651b441c52239d4612b49ad8222a1af435c496502fa05e3c32825cf871f4640cc108903aa08f00e471249638d161a4434a89629d9b0f1c823489d913a4ba211dd49104760ee275fcb5b1e5d07be046828903dd39564fd8a7904ce3032727cecd20963afc1e58ea692ab192c23e48e991d233c24a7c94f12aa393c72a5211832a067461c51058602114207dc0fb2aed43067f4801f00424302589cb1304c62cfa684cc952c9a34227f6c9fb1826098c5fc469b8d363fb4882520da5d2193ca4844838696067c24180b90061482e6338cad04c63382904c60b23ad21fe2499392810b021443f520793f62fbc1318c08a20b1a6c88251f9a22221528f9ce991fee0f3480651ef8aa247128f6c60127f5314e1328c5292e30c2c4b8801f02b9479e2df907aa3770c1cb1d93fa8693115ca948996861b0d2418651b9aa52491422b8deaa3630904718513f85f60c04229485f836244fc42f4c77998a31dc1308acca32732e455f826118dd2aae3528aaa9337266c6f24e95aa52114a746c553128122864509380928b52e44f64943928a3a344a18e949537))) (q (q (ReplayFast.packedGroup 6 0x10f49f94f1d8aa6079a149c23905251b4601c86d1243d00f6709803c9e0f434c8e74dd5a9da2182680cd01197e06ac5634d0183663402699d2eb2a19348e6ea8d231a653be628b928491f3180447c4d2b848234aa5f8c26117e13bb6874922c9d9b0d8cb324ec9a25e423a761ce6f22aa03740a14d1584564332672cce508523452444c06919d2491422b8ddc8803222444e405b8802016a760c05301792c6e1fd8b1a9d7f3afc7b3906c9d370c042074b55884a2d524cec1951339392615782ab18ad2ce659c92951d852ce674d8e4902d6407a525d08706b241ba08fd2a92569016e02d811e884f2cfc59c842714950ffe1ff89529d7f14a42988f7a9d17432c0ecc52b03b139d66128c230af2306a4c8c3e31321361e0868d869cd710bc4b745e58bca18da700c53306153506a878f0c9a73145454c4d1f8432380200ac307060a0054aa34ccf80e65652313c53f0c4d32961db823898cb3a3c7e383cd1fb9318667c8cb904c631ba62dc3df1df13146a2693d91109301e28f95c08abb05c42ae4beba6a6369a556cfcd0cea3a4a554d5292c221142553cb3b29e22c9a47ec8fd17f511ce2398c5095332a3c79f85111e812a3e287850b0a123d0a314c53f0c512a2e84d9085079e3ad2044c19f01b60222524c5f1296526760cc80e5116524de9268a3891df06a491540fb93f62c3c5828b070d3e56042f780fa8f4b1fcc3d248c7a7462922325ca8f154d16ee1e48fc882ab07ec0aa44df81ca062c0a1445f8c42117a247c3bf1ce911d6341921088131a7c33342db9d6240f41e6908085170a2c26f88c684231a1c29b864a838721c44fd417d82fa312c24d8c2a82fb123c2488c3082b358cc11e415583fa07d42b7801302aa056428e85bb0b0a0dc416d81c31d9a11d40be85dd262e4bb42dc91490642019c108830f0812318446987efa786120631087da8813102447888d30b4a427c55487ef0d5e4e8cadd44759e2e18dc01683210bd9070e0ac85bb05b60dc41bc858502aa07f40fa81c30a3a15bc009863722a2225cade890511ae11d42df8d3900ce120455645bb82b214740aa82fd8642333a0acc15503ea05f40ac82fd11de161449b806700ca0d5428d830f0026177498b92ed0b7216ec8a490e5133a08cc0738013134e23c454c909f1536347ca658fff1552035431086af08f232945458e1c933b3f2c84f899c95330d541878ec0926f23bc1ba835502b205f428d81f5061e4c5c976904a91df0564998817c85fb05640e1c5e102f905660be815503fa07d418780130c1e3c5c8a8806100ca23bc2ec890d0386007429182fd02b20d5476089371e460efc7864937a63e1f6c82041c38bb2019403380611e2e146c99992e70386193492c8d3a8fb7143c3ed85448387004c9738a99061e12bc49b81c3180e3b241278601022e347c11948ef82fa355c5f588d70b7e07d4477835518b52fae0be801311ae07d48a4851b11de161444b846106ea0e849714a9997d6053a477cf7902fb055431b817c82ab0c940aa40d3a8fa034c07b4869a662115640d862f0c5a156a0aac8691cd6019c22a8155082607f40fa830f0a36172c00993170bba4cc411984fd22920d5407390e51a8223ba545c48b093e2a62477ceed1536269c47881a31d962c9407f86a729d2099c4778c6490d339ac03280670646018422a851b02aa07f41878013088611242ec8c071d1616141c1801d0bda1a342cd8a8b10d208cc1db84791e5e0cbc3054869a47a51f44344e8b802624dc75f4e6b88aa178422a8155061e112428d81fd180e492c7974d41a2e63a2c6a090528bbf177c1d04e3d925646844784c3fa0ae312c2448c3e89034bfc2408bf89c230d547974455864a11524aac23d0096544a22ac15502fa113c22481f500ca544c97180f91a2d05560098e110886112422a851b2c5612bc2c284a902aa00b42ec8061064601942f6889b0d1a11f40acc3b722aa08ca0aac51b11ae581c6ab815512aa05647424915922a26da22ace11089e11240fa830f1c7a0d541bc84a926b62e2422a4e3d9c2211242574e1183ea05f428d9317266258ac976835506f2316e187904a91df2a6c13393548997316c477428789965342044c089050d380e1338e0296bb166c8f841ef8ad607ba484c4c1245d193635991ec838b19348a241b9838a2422008d2d70021042e08581b8900b0ab440248578a2a215a480c1c512012ace1578e6a955b408c808460b955a2d722f5c58d0b1e1f220bec06702f911561d09052843f01cc19b417d82fa115471e85eb043e07d44fd860b09a2134c340818b05224d0a305cab30c151156708821f0bd60c3c0fe81f508a917ae70881f502fa0de410f80f90bd53b365f5911c98b7099c62d4ea980e223ca492c92517593a2e726931f1c4938f616d95129c674c7c7944e1180ca544a6b5c84302de05b4708421f9712087a6a0c16f153508467c18fd51f6e3f741088f9a91e700dc479432f865e3d7a421ce8b1f7a05ac719421f864a087a305c56f14a2182c5ab421f81f2087a305c9fb22ee530c52b9037036242ba10fc84302fa0d5418781f503fa0194191821f150635ac4ce421f8b0e1614009860b04b6087c92384cd0c91210e0be801303ea07f435a8065064638f410fc5870b0a0ad4754860b043e097c12d8027277600745f588430a6e1a346a04e3d9506) (ReplayFast.packedGroup 6 0x1f764e18b21115a2c8a263c71b098e072c38186bd0a823e4440190748ee70d5499944c78e36131c0fe8ada8e371c6c794850d1e191c6e28785192081131e7948edb1e3e131c2a045f781ca166c1ce80b90332063c055839906020c0c98993350bee283c3b9814329ba283c38d949f070207e40f98413012212a49ad87dd0d8621648f989c3164220ec4a747dda5ca18161d08de08bef4c4c499859b07320c0c072931309d60e7416e80b9071a17dc3b98605293e44948cb8d09212641cc7318f2711ea42523b9c4fb09ee13ac624813f0bc91816a4f84ae8bef4c4c275859b07320e740c7893305ba449427a819909f6447407283010a6a4cd495285f70c0a166c1cc830109ee44fc73784af291917de17393710d66104c343863d12de1f743b98ab5195a319c66d81a90bed1f7650d89db1462280c51982ab0fb925be4b786af0d4a34324b7ccc10d4233123b9c77319822e8465d8c5905621f723b9c2ab0ee62b245618a61151a1f7625a85f90b264c6c3ee4773a51655c46388b7f0f661b5c37387730f4e51bca7b494fa57a20fa499c4eb05c60e12072c0e50b360e7405c8199031e0e64180830326260e3449984eb05c607d40fd84f509d613ec88e84f708a2253c93c92a5265e3c824a7cce508a213ec27b8ec3028631244a7493389ea13ac27d911d09ee24cc5078041006207e40f9845119ca3b0c0a18d87129f4f4c469493385c61144672908d20e23c9481e8e61211e00e447ad2951af1179e6608d0b04c631ca072c59b073a02e40ca8399060214d4181931309ee13ac17185e724ba03941c28a0f0766475c27b84eb0bba13ec0fc81f301f623d491793d326d123d64fd8e911c9e481c91b861b0a7e4074a448c1481f70a1411e40e58bce13ac98982e3214613d4275859b07320e740cc84fb26260c0c88e818f0172065427b85dd01ca1a0426680fb050a050c952941e850b312493c40fb89ee13ac2ee81fb03ea0a4498240e589ee166c1cc83010bce4974275839d031e17741bf84f5033213ec989830305c644742b781950a6a4cd434384d91fd2104c22b813f11ea039403192d281cb0ecc072828513f603ec7488e4f129e186c80e81691d7123d6499941e8bcf4ccc2f3931312de13ac171912511ea27ea4b7c59b073a02e4a6e48f5985a306c4f88b6b2422302a2f3c59b07320c0c180839d01724c4ca6e84eb05c644940cc818f09f6179c20986c91892050a2f3c4f509d6066427d911d05c644942f388c108ae3f7a2f3c4f509d6066427d911d09ea13ec624819900c600c447a8d1f0bce07fa47ac4fb054a2a5447a82390412338464f896f1c9d327e5a68d0f19863c1c64f496f8a7e33046868c7312de2d2a670ccad18ce338c59b896f19c14aa68a88f170ad905e61b08073230205e42a883611e8612348e25295a68e1dfa942c35505bd3f0e21f955a9bff0d8483a497b832213644bd4d91946a26b450d935d146134ae9a68d4c97d735341f18df692cb35340b48dac8233046412c495f9ae2527407b8beb018e257c7d9841f1bfd257e01f8d71079634ac6c848eb83f2257c6dc88eb1f860f2c94289651b614a164af934f11d6011c11a90c692cb257c475934f056625927e1d34f056636d44b2c2350741257e475932b0d1206444af84d90d1206441928fc292bf23ac3448965168e0c944af4b4783361a546ee8fd915b20c8420749658d1e1a640ce81970d2a019c09f8761249237741b9837b19ca11ec1ce941291d723ac6038db91abe2d9438186bd0a32259409f8ddd180e36e46b88b471bce4d046ce5263a54a03da4b2d05911d71a54023926325ea147c7bf90b3014e23ac00992bf00ce2594942526380ce498a942c68903221a5496292f52596377426a8fd8a4c70c3ca3e8db91abe4c7c1aa910ca4b31a8435782a0a49b10c40965241ab9e0e8291bc9fb17fe098c60c522f827e41669529450891f123c82c52239f6e404c30d9016a43f226c1dc521d806e4c8a90dc23d13f519161568644a42314fc957505782aa474a4cfd0571959191632284b3133d47c635782ab04c617c495b8710994310f47ef4b1d994247c458e8b28a3e30a74ae4516ba3021c04873855100e60cdc22e84a889bb13740e5413381d604ca09ec18f0332050a09bc13d026e45aa8f6c51f0ec146f601b8e1b09ca47128d2c057064201a28cdc51d258545de021813f293945ce8c093450e061384983471b80ae011417184eb25f64bf4b1380688d9b01c438d86cd0fbe4b54051829b2bbd4516045897e8edb4c343b6510f8c860a6c887512f8e3a1d241514bf198162fc453b50e9916646f2869d2a5249d427e5478515213141b656c94a498871454621505794362e846618cc10ed62a921ffc3ff033d412e9dc813f2549407e29f90369a7b446469e4f43806e4c040e74f418b223d0a79fc5910b262f3a787d62f0c4218747a0448f9e1e0f642474f0f9e1e0f0c7384b2d9e7e2cb27ffc44908c2591c44b4d4b8296466a4cccd4b284e089a415c82b13310c7616a842f06393f3616a903a8c5318a43884fcb889218da3b5c0b10b261daa7e4c47f2aad3dee30184609ef34464a334b2d887a0be4ab58b2d073d3d9e0d4843b0d56099cab391b29ebf02cc86e82e90da53d46aad818d26e13d0e05981a904ce52641c8d1a50eaa1b6c3c7839101813cfe17c86850d22)) (q (ReplayFast.packedGroup 6 0x1a6400280112a6a0dbc1ce95c109d64f34603932b03361a240c886951bba13642078ce480230014344869525961a240c884d70502077c008893f0552065c6aa861b1d71065e42b82810d1e077c49f8da108b60484008819707c238346b4832d03ae00ec6da870903f20a4c3708d43267205ac07742a985021a3c42b8011032e36946a28da7079e0cb46cf8d9725d60a4a140c857259a00120efc0050d121a549658857000a4b340088d531c0e368c705932904720f3c6fe401190ae00146b882b305520ad44758c072b8254d44ca932b0a0e13bc1aa933703be35946d18e071a7e34947058d931c12186c8de80110482194c8b98c5518c60a0458b41df800a215c60386892656012c0c8869503be135409f91771111077e0028857180e4cac49f81df1b41231eae084ef258d21ae921886a910734d46af8def22d6373a325c2a71105132e265864b159d215e002832510ae1a2434a806725962d1a441ca830742365a42bc689000a064419284d888470684a6b88c683a30dbc21140cf80ba018c01840059bce367400281fb019e36e400281f103a2357c01c81210a1a35c40e687010e121c1c382870321c61b3c39d87df0d7a4a0c6f78d7d1bba0d9c3349103027e2fac29f885705660ad49ab48579ae234846ba885700e23c7496c8f0704e1033e00281fb1abe36e406781d1007235c4295907d08be3774002931f039a0c3c18987010e56220c118896512be114a4b2c0cf1ae236e40e8907d007214ac22f8ddd263e0734380872b11060c4c1878005046236e44b2864d254a4cfc6954965800a08c46dc845712bf35346e383cd07f6375a441cdb9000a220c58c823891072c44021895e819f00140f881fb019e0ad4541932b03a20acc96d8d7120fe35346af8d7d1b1a01c4479824101d629c229bc50d24a5033e00282b515064c9c995400596a207d46ce8d5d1b72033c6d98d67007e072c380872b269e360c6b88d95000a090413a84e50419033e5a88db90a6e033c0e88d710a5600e4441813f1bba188418b8e051abd220e15a8155110608cc90389650a7e27ea4b2cd7105660ad46028d8504822fea441c15525d62d4c196c2b3164a401c08440cf983614dc6b8852b16a215bc6dc82c305660ad49958883089a0744209813f00720cb497585bf0452031c5a98b21090a2c8cab290af0f82430c06180ad015e033a196c13f0c1e04846b88233065a4d7c1208d8c8a6f2d442b78db918ce265c0e8853704660ad44b2927a8a6f220c29b81552b5514de99581710d321a5402b92670a6e1764adb95f124fa417a4cbcc6716a236e46b882b3056a2a0c1198155132e49e4478831300ae14fc6d58d8b1af6090413a8c5498cf2d4415982b50d2a4bac6338a8302aa4a9411485bf047a010c4444c6785660ad499585bf045205549524c1b9b5a0acc4e14b539a8e0f346d8432d9ae2356c6c281cd065a34825a8cdad1b720744159809103fe4c74691838516392cd609f90fb2b5507460e88d34963f032c0774b19a5d64d42588c2b3056a08ac93941d191d6074256dc3fb267d2956459839a948b0fec5224a4f88d6436a522c3b5004e56fa519cb5105322c7a518ce4d02d23fda38bc2750e2d0e1e1628386840f164c10349c18202053a4c1c529129e38143e9800127ad253e29483150a89200e96184eb25f900be2df802e8ec70d543b1804521a11d8e732836906ba0d5484d87631d6a419c84991852a6a3a8418f9085078242323b1c36906ba0d541e79093210a108e7508763002e006464242f385e6108c17b435d900641d41ac835d208124ce116937686bb0d541ae95ff21190d761ae92f521360d5448683db1d692436424915286bb41d41ae909291eb044c41e94dc908f51f405448039bfe39921a1c2a5100500a60148342835b211c0d641798a2a05e2437c86f241122662458d4a880b0634202484991d622620dfc8eb037d041e2488106908701148d246098c123a6a01ec2d3007920ee0a98d62890b06cc2424257852a345a085c10b04ad201613d8804900f0b4c953469b82e21a6a401c17112190d0e00f83428b57260c2d547dd8a2e4a4a3d2c50b205110160cc84048ee7435c9c0469f82b6193ca6641ad8c062232083c1ad085a041a31ec2af0d3e17c433f45f78096431a0d0c1a1034606944d544c7a34258fa23ecd6b108638fc0b48e928607591c86f430181861b7440340e5a62613ac17180e50bee166c1ce819507320c04181931309f613dc27a84eb266607f41c184c70c6e247c26695ab121e0e0c254944708fa038c11c904d2482378229ac1fb0479131e2fb80e509d613d42cd933507320e749999313060607f41c1847f033213ec88e818f0ee6183c18082e70a46172c29a93710d66527c92e84130d86212493c8069218218f401981fb03ea09cc8f9856f071a131c3ee87a5107605a4401483b9482291452a8a4f16a60ac42c985f91e651e962b784c70f4a200e75688031d0d1f7672c88031c5d1e9663280eb0fba2cd458886a10f4a199a3eec26116322b844e0948121e21eca29ac5f701ca166c1cc839d01724ccc989830303fa0e0c0cc818f032a0c0427d84f711ae0a1425485350286454495294468a6b03942fb859b266a0e6429a839d01724ccc989830303fa0e0c25484fb09ee235c142847f01560c04361862f10b2445c3ee81fb23e5) (q (ReplayFast.packedGroup 6 0x1e543b2836505e20ce425b84a306fa4bd428f8df11bc642cc9bf8dd08947327c6b64365879a128c1b283c68947353c1d6c2f10672363c11790b486cb1e543b28c391bd10cce13091b285e30ccc19c84a31a9e0d941788d8f01ae08bc1d68de886cb0d946f88d3706660d9c98f8d60875b0c5c9dc8dde85e334dc1b28df105e20ce41d680c701a23764b0a8cda875b34dc1b28df105e20ce42518d4f0666144c6b081cf0e02336c3c983ad1a5a37621d6c4b3096a56621b2c3ad06ca37621d6c2f10f6e37a21b2c4a30672353c9cb8d8f066612cc25a80d10b6e0eb43cc870b16ca3582178c4b11be2378c2518d4f06660ce41e28dd90b7a0bc411888d685e336bc6f18d3702de0ccc1e28dd907a2377c2518d4f067216f49638dc905a60d946338d61066634dc25b84b50a324f14368875b00120bc2258cde30666128c6a7833907a20f146ef8dd90b7a4b1c6e48c051bd1128e1998c850666128c1ec8dde894732446f88de9180a372419c84a31bb234dc19983670a2616f416984b509622b6c1fd80e1265a21646e883850ef233f418784cd099e2222602cd37066600e41898c04992337a42518dd906661edc642c3df1bc51ede199850d0672146c69b92ed0f6e37443bc830f062e0c4c6ef8dc90c5e015c1fd885912e11ede1ba855f277a009cb0a44a3879a0cce19c8333061e4b346dd43338666128c6dd4769a58a0ce2251cd4f1bd23584251870103ad128e19c86b905de03146e443339a6e0ce419993b71b750cce6e483391b763dfc1aa8de905de1da43b387b70ef632441998df11ba20dbc6f184a31b5e08c464292c51bbd321619c83bd120a3762251c4b3096205bc33284a2878f16dc068903486631dec1984339867237e469b83c719c237646428dbb07ae0f8c6ef959f1a9d32166fc83391a6e0f1c1bd8c851a1a353a642c3db1909343619c8d37078e43dc279804906f60b7c6fc8ce11bb2074487c84b70962541c06c9155026e001487481b50c6e21c46884ce187960f041e78dbb1bbe353c024837b026e211a1e3c3c71bc53216aff8dde97e70d54aff43c79bf20f1c1e983e11bb2377c8bb8d4e86730ce46fc8df117e6378c64283e11a9d231e18f88c6990b33846ec917707a6377a5f9cdf9067237c46708dd9190a377c6b08d0d1b760d9c1f18d4f01b22fcc6e883b507f63724633931e9a1b33846ec81d117e63742642cc8519c237640e88cdb99b63742670c3cb1b76336c6e883c71bc633741e08dde99bb0dbcaff4cdb896e1dfc6b04c9f896e12d4a004c558c3646f2602cc5518090ffe23783fe99230d541b883331ba1319e1898de886cb34dc6f183651b75315688482ee867307f469b8df903fa31540aa91d3190a37e4633815523a635843dc870103ea36ec87383cb1afe377c6ec83391ba2157c96f93bd010e25fa642c3d71b75319e0aa8df923a6378c1ee8dba98ab0d540fa81fb1a6e35fc6b08daf006e1ee4380870921ce1b3c19984ab1ba20dd46f14c3986260bba60dc039180b144c6a44bfb86b20cc24bdc08712f52fce25b877f9af256bc3bf4beb806e35da5b0c73323fa04aa5afc64319212d560aa81eb03fd23d647a8f5c96a737941d0435d86ba42625a8c44f0c6d2d1e30d8b6086970d2c1834b19830e1cca58bc6a123b52c4628a91c30395259e4b3842695a354c45f9427f829209fa567cb5514a529c68eb8068944347ec97d84f501ca4b7c1cb886891eb38b41b38f74800b001447a4999800a43224cbc00516bd25fe002897e91b3001446c4137800a04da4bdc00522890216002808492eb00144cc4971800a380222ac00508a9259600292248113001404440d3800a034a108c005042120e6002883892bf00144b84483800a120a202c0050809254e0028fe8921700144ba48eb800a42821a8c00506a1036e00280da919700144a94563800a158a444c0051871220e0028a2090d300144854309800a0c221a5c005069514ce00285328d870014361455b800a156a428c00510a1213e002884e907b001441e4835800a20d2418c0051061215e00292608fab00143ea475d800a1d723a1c0050e851a4e00286928d0f0014343419f800a067a397c72f0862105c56843ff800a0ffa305c22f21990fce1f9860a82ef12640d39217225605da399c1a901850e460d7859101660e4438846c1800a010c399813b01ed1a6613394a08d2b068c0d28a1a8d1f00140318a208d132c7474c464b81f2192cb0085e11d71192e0758a768acf531ca558c4889bb00142b344d9854a24f226ad28f19b91146a438b66882302cc0588aeb23162caa207c44d0bb90d5e1eb83d91d710cb6065816901dd0ad636586cf21c61c2426e8e52856700ec36042a99d9a41dc1ab909485272a1414e8a4285032be45f6829d17fd077e2528874833b0ac4928419b9e1e3a74775419780ba018c4654191a0424042008c869000b1a5400286892596065c008885703361a640ce8191259a0b8c92484eb09de0d541bd836f073a4f340ef81430502114425283b31bee065c6a683cf1bad0a06002885700224b3c34a919f1105077e42b800505c613ac0ce8699002249241b7839d279a4b3434a8689259601140cd82b3056a25ec22b84111a66192a0cbc01110ae00140cd8699033a1a5460395352b824cac1b784eb073a4f340cb813f22ee53620cbc857033a) (ReplayFast.packedGroup 6 0x32462948536990b06bc4724c67a556022e045819e98a70cbc15f48938c06224a602ce4b08b23f7a5a5c16f057d24fe22e92f892370cfc98148e58d4a572c8ba470d831e561a2f1c51522e503f616c815501f912060ac85e088434f0c3ed42d981fa0c84192804500ce0b648688637123627ec033951287f33c5c2f642d985b253cc2108f031f7e409c7ac90091f42145412083f88843403c18784211e0a3b947698ef71dbe14249a082410e191086807830f08423d347a3852909011086807830f0a562d2c3ed42d985b23a642108159061e183c79d90128843205474c82d9061e17843078f171b52178c49f842111c924fe71b88352c31178e8f385e291cb3b947df82d11e8d10866de88e5201e108485c48158c6e246c90d40fd808a24fc96682df202e20541b792cd0c6e1aec02282df01fa3a641aa90df09de553c1e787b7201a10fc8cc481581fa3a64966901707c240947de8f0101fa3a6401d92cd202e08f40e683e1079e1c0480c8f57102a002c7cf493f81fa4b3411e922313f503f6022954f259a24fc931813f123618dc60280fd026a04ec0b8805d050a30e604281fe980b03c44fd493f808a0b7c966837b20b204fc48d86372b1624fc8084bfb92362d22005c72b219609048ac800b03b12d3e02e8882969b47dc1024b4b9f6e18848094b498c6e27ea5a2c581222257da5a1c5290a4e4c643c783649677186ca0245258a4a149c3634b3782062d82594ca0b143e09844da4b15890a0cac5974b01aa563f7a574c5e12b023ae2567cb67182a2ab68a195648ceb139470d45bb955a19d42dd4845954a2b344228ac4950f2a9456687411589259e52c8967128a11446e5936f2915259ea7889671612068c4fb4a5993da30545b3936f1825259ea788b731baa311a36fc6ab0d4a3472213c967159e109a049c0350dbe03bc04993b492030104480416b82d60afa526d5811fcd217601d93109047217441149c9950215e4542430183620c024c9c0b1018646449164925888e39ba477c5151e85222600984eb09ea482223ec47d057d2176543826718a5208e6558c968efb425433090968e73420484883cf1d611ac656282cb158519de08294168877249452c92f0883b04140d48f5e857f19dc594841d0d561ac452689c9035e0afc3a887fb08762d145a5885d00ce2cda358c41d0876380c5a24677965210741318267162a29345808067166e2d2c4e4841d15d214fc0d78dd5052a24f458e443b883a2ca4411841d0cee2cdc21d8b490efa2ca221dcb29083a10ec5268677166e3d9c4e44677883a272433b8b491652222452682670872216c5a546779652222420e8a4d04ce2cb439c441d969623bc20e8a4d0d622c54594826113261d543e186772aca2722358c67711de2ca4a788295163a24f4580467791de539c20ecb2911de27240338b37083a1ac4950441d91de2d3421b841d149a19dc5a2452d873a02ec296473993922d2c3578739168523be5a48b4d169623bc4e4497f8aea15c492a48ef91de2ba4a4f8a4d16521abc05891b304c238d458a48efa93e293459481ab0d5e104cab88b1516022ba43d990c30ea641ec8db82131639222659488890cee2d32444cb2910461aac4e481af057e1d543e1843b169210ac94f443b8876208e1319529162910ee5a589c908762d0c5968b37085e18a233bcb4b293e2d2433b89c90d63450c57446778226272441482e716921ac45a190f50cee2cda358c1af0d5e02cc2c89319217e4ecc3c887572a8619945a7467788521ac221dc1af01661ce486e866f0cee1b4c5a68787246a20a2097c6ab087604ba27cc18b09f120561db95292229201687d92788fef05540ff47d18aa20b1c0e58b1121fa1c020edc53103b51f3e2df822f2c3100be017889c846f0a9410d8236803f005c00f88d900d11f36424930e86c70d8c79347b7a02a3bec723916b20151e6641193c88f2f33a450745e59a5221522f1c5e50bc51e569d490ef191d1e4e05f819da18a5592024c049033918f6024863c8ef301248f84769809223ba3b3c04924551d8602488048df7012488f46c7809248e233fc04921d515ee024960c8a2701242bd44b780921f3a25ac04928c112ce02492b88963012491d44a380921bea0c4c049031111be02486c6878f012433f43ad809220521bec0490fed0d9602487d0867301243e6433183723712178c3252a690bbe02a927880b33c2c679849f1675012602c8ddf05e2010417780490672372419180572b56353c1e68dd925fa0fec56d91fb01c203941cb886900d1016602c83d905df01246e48dbb06420bba02ccd4f00b20cc46dd93b706710cc60248dc880b30cc46a782f1008e01641b2813b29390166178801301b2011c024807d006201646e4436585e20ce400992bf008e01241b2889b08de015c1e88dcc86cb0bc419c85bd22aa004c023819f0faa51f443b4331877e376203fc07d00fe25fa024c04906ca0bc419c8dbb1bb20cc4276851b1be237a46b0831318721d9c35c877b0eb62fec9e28dd106c6448c6f14331809236ec63383310d721f4c19c83651bb201246dd8de90a52396c30792ec8663327c6b9404980920bbe19c851f0ec20bc2024c2f100920ce428f830f1bd20bbc97790d121661d9c6f88355066237421b2c37d1bbe1da41b28dba86fb0f0c6a7837d078e0eb21bec7970ef6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x41d482e831320650946187804903c64ea430780a90e360724380814d12424a940ff8a6d052a434c2a98beb191e09cc12882271cba24cc2d693a700522642128d4352752183c054871b03921c1c39d88d520f609044b0963f15a209aa0f1c1dd061e4f3c7608049117607c40fa943527523c5448b81c90e0a1f7c0f18251131e255c0db845b05822adc3078675274d09465b589f1181630b489e91f70f65078e48b8ecf070a2fc483d825083ab4f2438089fb2196078c8338f650a7e14ec60a826303a9078e8998f7306263d720a6c049125d02a67b98f5d253a3d92024d435192a323c45d830f00fe01040098413009204840a693a90e3600ec95987010e0e1c14871873b0fbe40c40fe81f903e629b449189210aa6017401880c70f2a02a41aa95df226e1a8432b829d053644ec13481e30a7e17c42c984b6829b07cc4908c95191e4ea401d814d1d1a07f4536414d861e22ec03f807580820d540544049992a323c18793a9007607f40f98a6d1242154c024894106aa4c3a024c30f112607cc49081fd14da325464793a925661c0487192a503f208cc97285bf008222ec03f8395035a08a41398f1d00ea003401d8069009a154c44e893b029a451c0f1801311f2014c5988ebd0e0e1d248658923286a104c92c85930ed226148e694070f161e1c3c787a70fca16a49e186c503b217d48f280490c7e28da4c2ca1d135e098450247698b2650d464a8091017e1b4c36d87230fda1ff42d481d9048e1d9c3b481a30f290e5664a8893061e4b940fc82330b7e323c9d492b30e02438c0f98921008201a402a92a5286a024400988bb130a269c4788229003602fc13986d3228e1e1c8d684cb2922241c94d839508ad26161878041117601fc009898508ad224e187804100d20134a1a8c95191e22ec03f93a90e364acc0fc870712461cec4498d29150627eca618a57047e1dac90882689127224cb1f896100764e7c4c58593255e130c9e18d2f0525325645d830f245d2d96afb8b6525663a9a3cac71b0f2918ce008863298cf206c45444dd8a36137233accdb275229b449191370cc219d262dd3a90e3624840bf892e918354a44604c21894a134260bd33f19490df632191d722de17a410494e306f92d260a486430df52c5e6338384961b3f9c43895dd1eed2b3629585291ed12b2e0cf8743243d088e6f282229593110c31b4ac785223aec2ae4ac5860a0c1c27b95a092eb104c2e5861d169125b6b379228821749ac06480d1021523be64a8d1f1a1122b60d1809b162d22668e79101239120be41781871159107644c867908391c962c987250fd244f441994f8861b13d418648e3804e238a36fc5bf133117fe84e90791e5a17fc734460780ba019c538916f0c0e25d2160d611058119de18b8fde8bff0d84477441d883619da1c3c425083903762ff8638805306f41c34017802e00a201ec0dd12d900d601e80348d331abc36f45c183561a62202c5c108092b0e07e8c5b1d2d2b061b0916a81a743ec06941c38c6e070a2efc2950bbd20ae4158686850b004c142428b82e20a2a55ac6b3237504de0238136954b1abc0d78f98953b17b42238306950f40fc84183cd1d6525b6201896d2ab929de60489ef235e3082530c8af10ce1f940488b0c935b15e424d88659ec65452422c6a3207119c61e786708d630afc24f8d048a03473c14e8c1710310aee5308501057634045638ac92272450c4d642bb959a0afc55291cf0eaa1b6cabd89ad0576437456042bb857e2b34552829d135a140415d86b1156a219442284490c6e118478b8e350b9617fc2968bf1190a00b41a28ac4908b1ac455a8b2d15862b3415f8aa5239e1d3415d8ac90d422b2c12888c10bde29842c984b31a8d1406566849f057d0aee56682bf154a473c3aa86f3053a127c15d8ac5150e21141e7918685772b3415f849f14ee2a948e7874d0e460a743588ab51a8626b42248ac90d42351454e8643057614041ed8fde9a8b2b241528d4526b5350e15f864b159a2b2c2e9849f0d622ad455291cf053a1d3428088450e4619e432187f5153a1b2434f8b2d03ba29849138ac0951b20ec74246b1954a26b45648a61255e26b453080b1154a06bc564853f15961934561841701861b5c36990c30f4e1c8c3a9913d236e350c0ee82951a924d6c3588a8c9a932b3414c8a771a8f136454e4d4583ba44f45304d43954a2a7437b8acc9a7f174c4724d37a202473a462c8c510d1265e025899685fb34dc1928d3f0a3e0bf469b4d3f9a6e0c9431b4d37abfe571c31b4b178af22c5a50bd5a71fc6285c1878d3729ba01fc5804a179a6e07f45508a169a6f34fc6a195ff1fa614a469b8f7f10e21f6a69bd5ff1a6d350eaff832121da1f347ef8e8f07b63f9a69fc0412b6934de02090d10c6e4b940e14d359fbe0f647474b5b96b63d72699c20b1f4534ae24892049a5330545238a8091fb23f460a483383ba20ca5b1cb6716c627ea692c2bd236e1b7a691c9a7087623044788a9b04a624aa68fc49d1be5345e0d281af137d3446a4f80f89a1f202c973835e9a1b20d446b49138d66244a67ec77708cd33a66088c1908ce2bf2670c3cf1fb9336e66d803f006e393266dd0471e19236646c8c4885df04d41774cab89520e0a045c8b30062022c1ce40bb81760e5c072830a993f386401d8e28806b384c71080351ce1) (ReplayFast.packedGroup 6 0x45407781db18fa2e1c1668c810882321c63d829d1d01076e29f921120ce076c7b941e38092036c9d494351e2a0724383873b01120e1419d83290332004c45d830f254a078c108843b11e2164c0588423153615241358c7f11323222108c04901b64ea478a81c90e02432c0448385067a004c6288b31253617b42828043005a323c49a93a70b922644496916283c754a410841998092036c0cc838b08fe02241c2833b2776004c45d943527523c540e487090e0e1b8439d81e313fe28344e98a0905561abc2c982c1024204fc067826f191e00d4063853f01de3aac50584411422281c524945c85830c3c02480db033250d40f189e901120e1419e8013254a269c6288b31253617b42828043005a323c49a93a70b9208761f191ca83c70c3c45d80db01124eec009952903c60454067821188ae053c628956883c70c3c45d804901b606641c59529275250d478a81c90e0e1cec23f8089070a0cec9dd801313a227b482589f513f227cc2c98c8f0d5e240c090916f019e09bc10e864513d5066606d8355009207d462d40db81b607ec49181f503324ea418788bb01120e340a6871b1242073c38090e7262a2c74160935b12f657ca06dc19927520c3c45d8089071a012478a81c90e021c14873814d19b629b46bc82c112f6036c1089529065a078c5548452865b036c536804919b64ea4a1a8f1503921c143ef87070e7606641968353178e440c4a080b10f6615345a6435381120c3c45d94352752066478a81c90e0e1cec06d832d0092336c536870121961c140a68211071a439c6bc82c112f6004c1a982bb04de033c908811516d50d4e18788bb2a522d6c9d481211ece115c054814f20f624b417783b720c20f34647432d99822e8413582f78ed609a206dc199065a036c17b8cc0865b0c3c45d8089071a05349d494351e2a072438090e714da35e4160897b033201240098c5b143627c40f885651e12098410c80cf05750bde0cc82f703460afa17bc19901b62e840588593275250d4536814d1e2a072438090e30a92030c05486d304921c8c4b78cc5227a12cc96a40db855e0c3c45d8089071a05349d494351e2a072438090e714da35e4160897b0092336c38486e10332004c1318261035e02a415d8241048e050409f80cf11aa323c06380db01de02ac0af82218186430c251421198b2280c6398b7f0f6606bc36990c30e461d4c89e86cd236d078e00989f114060454a9480cf1b22180c3598c51166208441a8419983320c3c0f192a5275222ec78a81c90e061af438086b9009257d447a852b101644940dd8089071a05345368367205a0b1402882f707da0c3c22b83b50c1e3f342a083a72649078e9d4830f11763c540e487090dc21c04024912512f623d40098121027e018c02e8c8f006a00c406380ef05aa078c0f8814d124240b416286b683c701245184199a75222ec0448049002607ec49182210332048409f806300ba323c01a8f3d25c21c2443486e11166031c07782d502d239320ccc0130112088418788bb03c60664a9484570d66180c3194199802602240fd830f279e22eca1a92a5033257cc0fa935b12460cb422a8ea316a50cb69b3814c8333088452a839b0732206c02181990d22319c11e9202844313b427e855f2159078e18788bb1d2a29442b788bb286a104c0f1858b18ce38f20f1c30f029a4a940fd89230ade0224009929b0086323c0b4927b103608f2044d3a9009222ec18781e303e207d449189171e2a072438486cf19b60534044834f05824bdc10dc16904410226187804903c607d40a6808919b64ea478a81c90e0e1d2438486cf122e07c449188bb286a004c2b0898f070a25ec98e8ecf1d820d4c1398219043624f43608869283e323c22d81692bc2183c016829f0012003405485231a5e1e520f1c8bb286a02249d480490e3605340e487012196078c46a832d072a29b447a836704822d6a1cac35503f6004411a432d91aa0c3c45d831314da07ec59a823286274ea438d81c90e121b3c0a6804919b6248496c8c5b03461c143ef87070e761c2ca1a8beb226a440c43982ad04fa09ec05885930d42152406180a90da63484120846f067204142da852f0bf5078e04493a90e36072438287df0e121b3c490814d0092336c10481e303f60a94115822d14da323c9d38beb226a0f3c18992d902ca0942189d0cf1f990946490814d0092336c9d492d918b621cc05892a3285a030a0f1c08927521c6c0e487090d9e0534490807100920c3c45d892303fe078c110cb35191d078e07395e1047a0d540084089809222ec0f18121027e323c9d480351e7a1c2438d814d0dc21b3c1288089124201c418988d5222a088449181692bc242a47e642219176078c09f8c8f2752048402480351e7a1c243708089062623544908251029a1c6c0fd948314da21a45f5942704e60882189c921029a1c6c9d48b1f02d2248c0fd8a6d17d609cc153408984a2012445d81e3027e323c9d48f3d0e121b840a6803500ba050409c8121125202240f888d5065a248a128c1e300ba018c45d814122de181c44788bb03c64ea4490814d0e36018c0a0801323ae181c3458273032e2fac14881fb14d9078ea1a81e313f639545418d292986295c3f392112a52303a0f1c30f03c64ea438d81c90e02438c9e7825103f6248c1d0892104e64d6c8a395550583)) (q (ReplayFast.packedGroup 6 0x44dc1aa80471f8e411409b8125207904de30e83c104de40ec090949c824b011c09b951282473f1c78680cb04e64e1474f90410b7e013c72681d70e0e1c1439d87df016a048c14d829710e60d54867903b078640f40928269047e4d2a092ce9f1e1a075c38186bd0e02432c0924123819609cc9c29041009e393478685150246057c0658273219e40ea0afce9f1e1a075c38186bd0e02432c1e190a9207a0496090930f1eba0c3c191866d04ca2d6a091cf0d0a2a013c72680cb016a09dc13c8273270a3a7c82081d70e0a1f7c38090e721c600ec2a98db706aa250443986a10b3e199481f837720660b1c3f592f9262a117405b9491207642a41d5812502461b1429386fa8197013c7268fa304ea02d60fc8ff6813b17ac1ca404f84e605d48228227009e08c4153404f844e3c342a9807102ea41148c0870121c6079438486cf0dc200dc1398e9f009e027405880b51f4608b415340b59b6e09ec58f86b703520882027c22702ea411478680711f8e460474f82950aa61c0487181e50e0a1f7c383873b0e5600dc139815f02ca0a9c1168fa3019609f41368fa31e1a083c27385b5276a02d47d18fc71e1a179481d85530a2a36dc7ae8203009e144c12c840504b509b61208f5c844f0244419417582ea3e8c1368e9f1e1a00dc04882730aa614542b78db71f8e072c89a87010e0e1c1487387e30fbe205c81f82271fee09e433095910b260e54a62862b20750e5630886170c3619fa113c0d70456089c93985c323ae03e20bacf0d006e14540e587010e563f1c0ba903b083e3d720bacf0d25ae09b401b851503961c143ef8817207e191438486cf04f602442b78fc7072a05d40d1863324390e5601b851503961c143ef88170e121b3c38091350b664b5c04885530ade1bb437886f30e461fa440883950ce615f4319c3550c6519ce2c994df21aa4c8c00587fc872b14540e587070fc6310c2eb861b0729191678680370a2a072c38287df102e40fc32287088c57587ca489033224a24fa136cf0d0aa619cc8e581dd0c563fdc3e287050fbe205c81f86c104da172c4c0426d9e1a1f1438387e3012214542b7826d238a175c89285b32c3e3e8a136cf0d0f8a1c1c39d80e70b9609cc153905504e63e8c78392e9047e09b47e346c181d619ca35bc1231f8d19d68da95428ce73c343e287050fbe205c81f80370e120f3c81d86458d9e4b641aa80910ade18ce96e91248c5702442b7829503fd181e2d9800b0fe117ee1bb903e8beb46b493a91828b93134438684d28943128443245bb9d12437a2bbd1c722e913ee27d84f7007a2b2a2b0c8ff01362c4c59342c9ac860b2482283db1d3d157e148884e8a8b272415d453b95fa290c1308af88a5f164c45044fda5da17742dc840c892b15e424a919481072a84041952489db13442698683295d0c062c980b1060112de339872e894729fc0758b0888c7042482944559faa38e47f28ac11dcd10e67aa8f4b077e3d4a213c5bb1d1d0d362359615004e0d321dad3171d490e562c986a70b510d4e0c280c2867b0244392432d835e218c3a886e723a10c4e89194b085ef0fec56241c18376070477042c986ae590a160cac31d3109462958536843b015c4b8416188363ac202dc05b033d01de35784630ea6550c08281af055602c4251827700ee1b5c3d940778d5e1b9c3d990c30db61d4c3f69543055606bc0588105043a11bc03b8723040e1abc95d88af10c215dc78e852b0e3a1c643a486bd054615140b084250255087635786d30e9a1f9490c9543257622bc04d912f25a9086e03382ba842310fcade41e3808a4bca0edc77b2b2902160a08085019d075654d84271fbd034616485b701a257ba0d0d09d1cd23cb446e90788333052c2804169829214020a6c0b101b7068c8da91ce818f32dc14e8b3e815328bc67c8cf3157e32e488d84390eaa1f0cab28cf6811311048cf86832c69012618788bb0026012404480db015208fca1a80ef070a0cf40638b35191e05344d3896118a22cc42f68935005a18ac10e93a6829b031c04480db009203bc1c2833b06523c54a1a93a9015208fc0cc860f03aa06849d480ef1e2a072438287df01b60d540a68a6d02d221cc49181f1124107569d480a9055e036c1aa81d5020606a40a688f300de01b411041d581de3c5406d93a906aa43bc00688f30299068601d81a101d644ec14e86a5057a1d5436d877723921ecc5334199807623c421d85930162108c54d854901d62b7489d889915a9031e0778f1502424ea445d813f191e004c04480db2776033c06390ef029a05940cc81f103921c143ef87090d9e1c04871835514da24845f5831304a24efa0ccc0ef1e2a04849d488bb027e323c009808901b64eec06780c721de248c0b4814c815302a4077c0db06aa22ec187814d03f607d49d48923124201c410d88f2815350d445d830f27523c540e487070e7603bc825819904de0484952804901b6323c9d48f1503921c048658089070a0cec5ad80a9100e0f3449693a71ff641820ccc30f1176012406d80ef2096323c9d494351e2a0724383873b0e02432c0448385067a0664009860f03c6076c17b81d483c7183c47e90372412178429040ef8092036c9d494351e2a0724383873b0e121b8438090cb01120e1419d81992776004c45d841303c6048409f80cf04de09a46478035018e) (ReplayFast.packedGroup 6 0x11caee408d801a104c0e14029801a426c014937d00eb0f4c8494029a132003484d8f290a2e012c07381f103f23e447328553006e460438087090e0a438c36787df25aa4efc40b82031a2a3ebc2d980290ec6440c90e8b1125b243540d18e5112d50036603804b0462147c01185f7001a3b9c1878ed51dc23c8c1208ff906423c6a037c5091e55003611885f7180e0c3c28f804b0046003403a93b700de143c31093410fa6432c0fc94ef000200dc8d881d880df01bc8334075980e0c847f1850f046217dc7ee8c07061e3f4c89683ef0c1e260a006cf490a3e012c7b982310bee104c31089fb22a234440098821001a0b947dd84a8801b3db41de8f70800f000c003800d2b82301ca9a89950a0e426c7968355213a0a5407381f103f23e54734855302fe00dc8c091c5268a1c0438485a121c61b3c96a92d90c86068c409406fa10a1cb47d7400d864a012c7b78fdf2122147c60382310bee008c8408fab0e5a0c8483140078006012c68a81f90b96000c14a80e70382001c7738f291daa3b8450089190c36142c005852b04820c3c30387370fa654d44ca95e504de09ac2a08f2b035615c432f82bd1e4e1d441b7879d1e3e0f9c16386ff083d001e0068001006e38e47168e311cca0904003870f03b1003628b81c103961c0c35e800d1f5e3d147cd8e310a5622441879535132a0d547d88c550cbe3eb41b787d11f4d003628b81cb0e02003419285b30a2e072c38287df2a6a26540378f491c723f8c7f2852b17fa3f541b78fe1102e07c47c1406f932a54d428b81cb0e021cac865800f1ee6090420f892d210a231c833400f86aa16cc28b81cb0e121b3c380861b0016386c6b78e2d1eea197c32c86530bc63dc42cf836f1ed62ff43bf8b4311c100368468f6f00163f7a001c00f001a0d540018f8703e600bc892880b149e40ec0f88f0920863c3472691810e0e1f8c03781250e3641144c094c480df003c0018f8703e200341aa81f3005e44947848ff72086198409b400f801a0d540018f8703e600bc892880b149e40ec98e827303e2410c7868e4d23021c0c35e87070e923fdc38d90411d3e28c485482b3053e15e47e382670a8214ac7ae400d805e410c78680031f0e07cc72691810e0e1d2438486cf03e23fdc6db8075070a4c74139808d1d3e28c4af080a1053e0024006800f00da01bc0d780a3012502360018f8703e23fdc0179043013a198482281f300ea0e1498e82730716023466d871b1e1a34b481d820b1f463f5c11785e10c064f1c0218330813b000c7c381f3005e01d41c2931d20863c3472691810e0a1f7c2bf91c509ca153c1c58273013a07c405a8a311d3e032c0914137a08a0496021860a824700bc82190410b3e09cc78680031f0e07cc72691810e0e1d24380872b19b607c47fb871b1f464124105820d054240ec3bc92bf0fba411204ecf0d00063e1c0f98e4d208205ec0018f8703e607c45188e9f19b61c6c7868043013a4114696860b1a6640ea04ec02f20863c340018f8703e639348208c551f8d01d60018f8703e607c403a9033263a09cc04e80b514623a7c78480cb9f8e000c7c381f31c9a00bc82190411e1a010c62a860b208902d601790431e1a000c7c381f31c9a4604383874903e20a8c7fb409d80063e1c0f8807520663c2404e82be81471adc110409d80063e1c0f88ff7005e410c330904503e628c474f822f204101d601790431e1a000c7c381f31c9a460438090e70aa205e403983370c7640fa027c2b90ea21fec312402f800607d47c340038006410c01781fb1fed011e00582410e6e10c4137402f8006410c01781fd1c9900be786802f208a145c0018fc71b6e00dc03887b90e021c24383870321c61b3c3f1873b0d7a011c729914703c2138427285550aae41044c085d70a821a8433186c70b4e1fb43f287850e460dac0519323053a1ff4124826a808f011c1398b22808f09d47d1827904e63c3401790450f721c1c39d87e30e02438c03885170006410c7e382951b6e011c7518223047e2604135804f0b2616340f2404f872a0adc14c86c70b5e175a023c003208609cc0aa82791e1a00bc82287b90e0e1cec38486cf0e02438c03880370a2e3f1c6db83552bc2028c255932302ce0a5c81f810906ea40cc3f5859301620e54135913b08622cda017c00320863c340238e4d005e4104afb870121c6394c2a585592066336c38486cf0a361624b158355095640fa017c0471c9a01c478690412bee1c1c39d87090d9e09cc13a8fa3270a3a7caf083551d3e000c8218fc72082146c0ee8011207a188445e83c304de40ec11f802e808f000c0fe904280073c342a98047009e02d47fb809d208257dc38090e303ce451c001806b2066191c81f866500ea2c4204ec0471e1a145404e40b5808e3c3428a81f9013b393466d8d76809f3c3474f803b008e154c28a8fc703961c0487192d503ce451c7268009001a40cc82080b51d3e013c0b685fb2b4d013e7868e9f0076072c38387490e02432c877829f04c207647ae404784e6013c72680cb0246011c04e903b25ca397204ed045079e3a7a023c123208a3c347e380cb04e6154c28a81bb1b6e035c023927325d208a4115893b0b5a3fdc13c866110aa3be438087050fbe0274ac840478196013c72680470246154c86690451e1a215438287df0e0e1cec11f822b1fee))) (q (q (ReplayFast.packedGroup 6 0x18dc22380bd00420c2c0e090931fc2425c7939065007a3eb475990950f8a0b1429485b300761c045a387c90ae2386a05ec637001e0b4c492803d256901ce025800f2a96437c16f920f09d622a431b844700e6037c05e953706760fca05ec10d0042009c007954b187e02f442b40dfa1be13bc907800f05a6249401e811e80e7483c169803d0471012e06f80730096182c5a840df83c201ce0ed8073088e0edc007954b2bfe243c06f847907e64ad206fc00f2a96004c06f92b507e611dc06741dba58a01ce31b804500ce483a007c067001e00569668636801f111c00792c51152076a007c6bb002a003c73240158d7600540078e24802b1aec169803d232e111c00a860f001e395ca0292c500e5003e962800e80e7111c4548073061e076eaff92c306de54fa039c30f259e111c35d82d3002a00f4aff92c306de141c0078e151cca399c7128e571cd239643e283cf0a5206ec16285510e02397c3e483b70b6638c2007d2c309de141caff836f06aa0b4c967803d088e00540078f291ce63cac78d8f2d1e3e14a41e782c500e6154479183b707660704500845d03b613a2007d2c309de050416992cf007a111c0078eb7213a0f3c8438e6f284e232a007c2d3007a1aec8cb92cf2bfe0dbc226844715821154756907520f20f3c83783b7001e3e9a0f0c2d30079075e0a48188839f17c41b241a187860f0475c417f9cf639da0bdc68307fa242a0bccec506ae416a0bad529076e49dc73741719c4a3cac1b48f2682db40bc792416785a601247c2931f1e523b9c78d861b19210596001952522d9057e2e99288826f346c63c4123854e0e8474c40e19fea3f441ac8fda81970aec05ac0eb057d028ea7685a481430a74250409da15e59845d1409787fe0ee2049c831069603841dd408d846e507a023c03d00060c94023803d000e000c0aa808d01fa199484588d10126188484940938cca233c28a81c90e061af41909093129e4192046c04b011a019ca4e408da12a423c1de9086808f00f40038003011a011c9be908f0096024c83b82e503a2147c84383c12139024e9be8f2b211e405404980971f26028404e8e668143143c9be81cf016a1c0484e90e30f9e4e1c7d8409781264df4795850f211e40540518e67006e02d484e8f7f0f9e0d547d88f430536082c8438097014102d628781cf0e061af401b8ded061e196c32a86191c0a149426d40a386f6020488640478006001c01e808d008d025e7bf8171009617dc06c923d0b7a100c07b82ff22ca07b4624404781264df4187804705b20c84330906b0a52025c04ec37b1219025e7968e69006e21c47024047812614249be830f0096147c7bf92f50f9e0b941aa8321012e0b1429482d903820284023906f1cb23e9c78f85b7039e1c0438187c90d7a15c42a140478382027471880471dc1028628f804b247a4bb4a4e860124dd02762a88529058a142404e8e251cbe4a6442a409d8aa214a41628509008e3c9479183ef0b6e12fc3e487cb05361b2c3b282f525ed011e2948037008d025e7bf83550096147c17287cf25ea401482e8e571f4a3c6c01b8f4315820a6c252820b257e4182049d37d21324df404982d90cc2426a049cf7f06aa012c28f82e50f9e4bd480990751cca3ebc7948515006e3d0c560829b094a082c95f9084811b000c192803c808f50145fe860f0b5a177201ec003000e2cd4018d61d011a011c0188c07007a404432f8995202902360238031180e405c01ec9950079011e0188c0700964df4a9a837b06de437c43881c30a0e0b6402386610cba42447bb8e6920f2068484d8f2d0bfe340c03980370aa2207c0b39295066a02cc03ad23f21b9011e7f28e6720ee3cac7a18037053a544c090913a8063301c025804726fa54d41bd836f21be0d5443881c30a0e0b6403a803103923be4380870509ca023487387df226e57a4733907708ba087a046cef90b62023472f4031980e011c9be953506f60dbc1aa80751e4a00c4794408d9df200dc27285b11622421a03ad09d1cd241e48f78f2c808f2654603804b008e42444388637213633e418a906b00ae070c11a81b9003e06fcaa89248808f011c8478511180e012c4388f2510aa3be438284e50fbe4a142c0404780ea00c660386190c6e33e418a8c0702e2012c68e8a3f19b22fa434c96090f66164c0588d130da646cc3918975040a077411a81ff01ae1f340df803106e6241a01ec8ed0ef900a680d8b24801b121c35840078006001c00680291eee00f47ba937d07a63dc201ec00d00523ddc20986371ee6186476a8f4913f608ac7a2803d009615bc1e08f6d293a019ca9a81f9167e28b400780971c5900f60148f73062a3d9402b830f001a3ddc025804701b257042dd803d09d613cc44d84830276210a023c3c11ed900a60068413005207ec547808d045618dc4388047213a3cb47f38fb304820274586830f062a41ac20380930bca4222049c30f0096036404985ba813b3f9c7d982410b5a13fc06c8e6f22b60fb4a94809318da151c190906a8127104c18784310852492454b8c83094a562a023c41310e208ac5478093082621c429587db062a0c3c1e083d305c6492427584ef013a011c7d88fa91f4a3eb469393cd06f63e9c1c6877f1c61027617184ef09d649247ee8fe51fa63f8469393cd06f63f541c6877f1c71024e7738a011dc2) (ReplayFast.packedGroup 6 0x120e9f789bc88f321740fc901688eb26fc57e859715bd0b4617d8474826342ac79c8ec705a23df2052c0a5137628fc5088479144a0a542e0875108661b9c08181ab026102962418801142228fc0528067145d02965128a3d085e0292241ca1108f228fc14a8757144a52840d289ce88f328fc1318a2488ef06bc4e541c19d620f7c845401380260702110c013044102160098084819f004c067446b8026238a22cc0131595115600988d88117004c045443980263142213c0130d1d065e009819681f7004c07d441f80263122202c0131ffd100e009899c87ff004c87243fd80263eea1f7c01325350ef600989728777004c45943b98026258a1d9c0131f890eae00985aa874f004c4bc43958026220a1b8c013123d00b6009802c82a3004c0a8402b802600aa00ec01300390606009818086d3004c44f43598026226a1abc0132b6d0d360098896866f004c34b433580262232198c01311090c7e009887c821f004c08743158026141217fc1a51a490bd643f8d5885cb52d45d541d7855a075a16fc5bd2ce10b66a94814f08b107661fd81cc80030b6416f901301fa09f40008fb9077e3ed2000c50f0c420b947a5934129de1f4c00090cb03b208fc1208fd71f390b9601f94ef08710b7e07e8ef5077e3bf216cd01301fa0b6416f90011f8200fc18b862129de3d6a16fc51b0086404c07e802304fa143c07e82df1f6a3d2c7ce862126820904a7787d300023a2a16fc5bd007e143c0fe81cb0e121c0c1e8875f0d7a0b7c336860f265d0b7e28d8e2b1eae4e54b158f4e85b3010c80980fd1dca3c1477a851b0a1a0c5c769802325063b7c3e987d90482432c3af81d900020b5c1e88f0103fa58ac70f42c381fa000c1ec8e9885830c5c98f4213848201440ec420f858645a460d420d8836452a027ccb519ee013c1078aba809f013ca4f82131969013e67a8b3d196a013c1068cef08562f448be420d967a32d40d28cf51846083406d8cf717a2174c24f91cf11ca1d3c67687f3116e0b02106cb3d196a083466f81a519ea1aac16c80e705be129467b8bd119da174c41642df85b2308c59e8cf519ee2f442e9849f1fe208c47de42d9967a32d467a889519ce17bc20c87f519ed013ea4d8cf51576505467b85d31fbe115c65a81ab26c6013c2f8829918d6326ca128c22809f174c027952918d50b061018c9a85730a6474c42b78db64372107ca2b03561a945e882bd0eaa1b6c10780c28567127ca1742a3ab820562150d1ed00050a7e966838484fb0c5c001427b8a3e120213cd309226d028e0d780a284ef0fec05d874284eb08d45fd426da1b258c2135cfed2982249c5b14237894a49a2113c943267e109a110c063036a2d3a0e6d18907960f8c757406f8a1e01ba05ec52b1da9002e06f80bd1cd20f5c7308e391c4a399448e800a817b073406f8e250a320b4c66d81cb263e1c24187875f017a2cd473083171cc902f61878e2501be0b4c70a83d9079a398472f804900ae02f497e83fb00c6050427d80bb23f5073606f82d3039a202c8948e671cca389428c8cdb044e0c3c0e587010e061af411b8e57064639841ec83bf0442385211bc6b906aa037c712851903760b0c29485430ae61f24716938122260e341d3834d1cbd089e71c80df05a60734405912906aa3994712851919b6072c38186bd1c5a4a0c7308b351c2a0f3472f85bd2c264cb423592a50882129a0e6c3551cca037c712851905a6336c71c81cb0e061af40088e61250638b205ec3231cca037c70a80bd07be0f343178e631cbe4bf41fd88590a65002e06f8e69007e073494e87011cae089c1fd8e2d00160edc71842279312037a110cd2d1cbd037e10f8e1501be398411083db1cd10886712821f044e385210fc0df1cc2393401e804702aa0c3c733821f1efe0d54712851503921c143ef858109c2399411087da843f39a471c80df1cc21874023803d061e389477c84e30fb6399206fce4d258a38947328e69046e393406f826b1c2a14a410f803c84d739a47328237123a1f6a11bc30f007a38543e287011c9a145c1e78e5f03760f8473181d1259e396473382c70aa209ac5f9823684d70fec71683b70a5648847184237861e00f470a8e4d07c2398c9678e6725a2145c1e78e5f03a239640dd8e570a521f4206fd2d101be39a41ed8e611c9a0f3c4018e5e844f4b4472692c5018a4b347308e57061e3994a0282218c4238e210fc31f1cad084e59e8bd119de481424c8cf6841b2f44106420f81622eea106d48f1456026c8b88bba8417026c5bb42038c8612f20f3c0b10ce90466109811903cd07b649e810883cf004c2b340db98c223fc0f381ed0162036c58941ed930e2ef20f3cb9f196a164c65b86a718ae17c447f92071c92076c59381ed1916318493f920b03ce32c410188e92286485a0f3c6410296079a101c69f02b6193c252925d03ba11ec65783292a6507b672488ff18ae32dc2f886a70b26076c593814903ce190c65c41e781620eb437d8729048e1ff20f2c0131c964f3c43b85aa83b7068c0d78b268383018c46240df9c72395c7328e25167639a205ed3c5062e398470a8457079a0fec72f407382aa5462025c155004307ec11991d3120a14741b892cf0026581c47b87e103ea0cbc1608b0f160e1224811400f80ce0114025800f05a6183c03990df2a9e483c275850709de)) (q (ReplayFast.packedGroup 6 0x1c4266808f036a11040aa80730006027c4fd804b0126488c0fb82a7039a25dc4b24093812632a2054c071027e023e0388155166a0554039809f009600bc0388457011e376a04fc071005e113435980a909ae03e4039818d0402012c25c8155013e376a054c07102aa00bc267804b09721acc22680f9259e02a4049c003039a024c02440a9a59e000c0e681fb03ea17146018de0809700bc0aa80710bc2193402592cf0022355c00183551a22581c1828049263e3c62025c02f00e21784326844d0c5e055426b818d040203e40258003013e3f841ef8e8e813f4b048fd80ee811f43fc2208a8280e3070c2f0802f1e2e1acc686402f82aa000200fc05724f1000608d817d03f6018c02e81850152161c2c28071069a03ec8a88f170d0e1a740fe81f50ade007c067802f011e3f5c078828b07420004807408f815204f427c839d21760a441d88375065e023c97483f3150d023e11983a108e900be08785870b0a0d348a88ec1072a062c09d8c5d052200741fc83072c4e045c0ca401f83fa002c0be81fb023602a42c3858500e20d3407d91511e2e1a1c34e860f024207d41aa806b216e00bc0738c07003e336c38d838308c611fc254816d1602005c0e588f3227602ac38481a50d9e027c06186d521861bbc3e0875322f613248e78ca6805f01ac0058355027a13e404783b106ea00bc38d832f0da223cc0b6418580e2584408d4071823607d4054817d03f6061402e80fb0b0e07f41aa800b201e3e3479285df00e223cc76c822f25da1154469418599ca05f408d80a901f6161c08984fc823703ec054858703f6065c24080a901f607ec0c88197046616fc00e85870b0a07f40fa817d06aa45441a683f90802061412f95292232064c25b811b167247541f98f971e6a3aa4736418581f605f40c892cd032e07f48cb81fb046616fc9e792a5015207d41aa801b045209cc25483f3030a12dc59c904f1f2e3cd473682b51081065e0c880fb015216140be927900ae065c1fc802c832f49e402b80a90b0e16141778dbf0086294407d817d0ade1ad497683b9032d0646952924f01f64a9405481f503f6161c240817d22a206449bb85cb0b0a0e8416183508323161c2c2834d22920a3414882250326097a07dc0a90b0e16140fd817d032218dc35a80fb03b2205447d89fb19523f7c80f896683b30bbc02192791b7e015c54181e51fbd03ee0c880a902fa18dc35a8a51279e161c2c281fb0ade08f407d82ef0086015c6df83ab032f079460288f1087642bc4954191815205f40fd81fd0322017403181c3047a1154aa841918152161c2c281fd03f607d40be837906ea065c655935b0c6e0174031886f0d6a0d641aa802f19b606440e181672382266c1844197815205f41bc81fd03f60d549e78191805e336c0e1816700ae03ea0bec0a906aa466c0be92a50322065c1bf8b35232e095c017816703b2114a12bca51015216140fd81f5082615bc31784532a52095c00e802d106a162c5ab84c717f1095ea9496070466006c254419783f60b7c12b81972b55095e12b817d08260b3416f81f50322243c12b919b051a491c32442df84ae05f420981fb05be49e41a588d686a329442b783ff17f22d5cb1f91a1215e19ec2288b6715562de21a5c1f522920b36166812285bf095c0be805500ae0b7c46b4257832205f49e792a52336095c2ec81f508a607ec0c29529003609ae402823284af05f49e7819703f603ea0cbd19b01520d5402b802f00923cbc98f83dd1e5906460be845a830b02a40fe801d16ba57aa0bec17d03ea04fc0c2961103f6064444e81958466355a0c8c0a900ba04fc031817d2c9606140fd9611088e07d40a0819110d2065c1ac84a90dbe08cc09183a11585064628d81910b7e00740ca8331017617b20cac1950696509c5638228832308cc20184dc830b07ec0be85e10a3604fc0ac417d827204fc02e919b01520d540fd81fd0b0a161c11e80351b7e05f40178167279a4eb41838a9d1636061408f417d83f604fc0548139047a16142c38dbf233605f40c8818503f607d405483552496095c7fe8eca832302a42c381fb03ea22a42f6839f249606542ae83a1009229da0bec0a90b0a04e42c38dbf03f604fc11e81f5233605f427b8191121e4f2c3024191a20a05f20c2d19b082611fc1358dda82fb02a42c281390b0e36fc0fd813f047a466c20992fb25fa111c925826b1d21046e054837527d102e6a8d9564815302e4054815500222cd429a40b9a6663a8c05c835702fa02a482b802f095e3c9c84b8fe12126186c1e5929d21064bf483240b983fa07ec82b80b88153061431b80a8817305f4257835f032102a60fe905702aa336c0fd81f5266606140e18535046a035c35a82ef06a21a2c346825f015223ac07d801f295212bc05c84a319ca171408d4351830a05540fd81f5038614d402182ef0d6a08d406b84ab0d22167412f88eb0d3e545c1a18351120d12ae0aa81fd03f607d40c281c30a6a08d406b905719b63a8c1778043015249e41a184af027637942518ce5219e022c69e40a990e200bc029805700ba01240b3839f14a2013c0548cf11e7e228a251c00b1aa2403c5a5908a85834a34793418582aa474c01781fd0a3612bc4778f271a1e422c160909282e705cc0c287b4859b240c251939f059a262a253d457038a0c52243c1cd0005) (q (ReplayFast.packedGroup 6 0x433c13a81fb224a022451a8cfb2a62342a064c13f293e17840e140b5827e58d402181b5026a035434280b501170fbc02b808a816b1acc3418849008606d4269800b2a6a11cc2568359016a015ca53804923ae158205ac04306b2015c19388bb057e02246718a27029a2ec2044c2bf1982022405a8cad1bea022466180c919764c845d040b5998a022466180c9197637d424f8c0b016a019c15d80eb28c60e9465e88b7191a05848ec819c816b33140448cc318b251cc10d408981121acc05a8cad0892037404480b5195a11245d08cc10b26032465d8e3518b217e4662896f0c6e0224224937103160afc35984d108fe172c25a8c8d00ea071401640b58112527c5d08a1b019232ec15d8425020a02c405a81848193022432680c90c1a475c4cf811d0435058615f8695191a2c748bc411d823a330c21982bf01d604840648089087a43cc1d18695198a192c6fa849f07d21e8437a896b284a323208ec0c92c220aec15f8695023a03ac03a94250402323410494591989048e30084608193330415f80c90c020afc50d8ba1016231640448461195a527c15d810301d610c40c240c9974233144b78c59198617c46fa94730576019c656853f2a8a10bca96409d888247d2049c431025502265d08cbf01120aec50d8cc1085a2ab2044ccc1197e286c0338cad17420c04058853f0172330c18b82fd000501d603a80c913f501d60b089ed182a022417393190f121eb404e8c13012601d4219841914e6303c0918ce923460e8c3418cc882472bf40b089ed182a022417393190f121fcc04e8c13183206746008093086629cc0da8419181e193c0ad87d502c227b460a808905ce4c643c387e5013a304c1c68b6724da22bc11b8c0a819305844f68c1501120b9c98c8791013a304c049841300ea2bf40d180b30d660324539939f01f2106c60786011c6a2fb4318857b2b3a052c0918c112806445a044c1f7013a304c04989fb086610645398089181d07de04e8c130126104c0648a7308363d4460740c9813a304c35991a300e9027604989ed15fa068c60a81610b2202cc356842b09264ecc216841513f60b9c5398829181d024e60c816113da305457e80931826124c2fa832903461ab426487bb0b2202cc9d981f7181e1be460880c904160272064cafd181e1be4608849313da30540b081a30d5a13243dd873d0bea0ca410483b7254647a4600409d95fa024c609849313da30540d186ad09921efc3d381f7181e03245f686f9182202743de87f322fe27ec0ce9049180107de04e8093182627b460a816115fa124c0d186ad0b2202cc9d982e700ea20a422295810bc2424204ec16113da305457e80931826124c2fa832900ea29cc9cf80f902462ba404e83a323d2304425486f92742110c607409da73e03e4574807513da305457e80931826124c0d186ad09921efc3ce83e90b9602745648c0e813b27b460a816115fa024c609849303461ab426480b30f7e1e9c2c893b305da0272049c07503ee30642f095812122112c07c809283ef01d422486b323464e7c07c8eb080eb30644f68afd034630540b0859100ea435415b87ec80eb305460c86a1181227b457e81a302c202cc03a8c15181214fc4fd825f02c227b4059838d04ca29cc9cf81f7030a3de4b114265982a302429f89fb04be05841c696110c9a22aa12fcc15181227b40b080b3182610a405c425786f6002a105c3a307e247a42598c00813b058460a89ed18265894539810503520e3446d88df22ae0fdc2f9809d12fe29620b0cc0d04ae082c12f8b2d0892527c6078a73273e03e40b0425f8416097c0338a7284bf30545b389ed0162304c21680b88417305412f949f0415097e4f68c0914e6097c2188b67016219340fb425f94e627b46048c13086e2b3a12bc257181227ec60a89ed16ce02c42c98afd0346152212bc25713f630344f6830f00ce29cc0d482650516304c5968c0f16ce02c406186d70da61e9c391825e851727ec12b806714e60994541830f27b61efc3dd87a70e4654a4607825fa81a1dcc60a89ed2ade2d9a12bcc190bc22932112c1870185082e5b38afd182627b460c8203893248c20fbc121181e4e7c082818483cb127445c41d99016314a086c10d09bd073e8a184c8822f04f408b41cb854a129a0e3c1a30415067614d8202810b04e4042417b8d2205ea0cbc56f1a71065600c846a8327113c54e4191805e45720c2c1a916c105f60178948825f0d54687411b8822270a08bc05d084d03ee287876c81df099c09740dfa93e00ba054c0df23fe000a04fc2af039d024e9cf8ae88097067441f40378656121423b8b1480430554000c0010bc207f40fa81fb0016008480b8f951e5a0e846548037038e09cc2e287012112438c2ac90790762000c16a83c520420dd484b4021800227ecac19581189e27f45bc92111831000600080210d66012c2c2858706e1012e0108ea300e2415c226843f254a4ee473784868043012c038851b0c5e18b42ad881b06aa024c198859b26ea000421f8d1103ea07ec010914908c64bec077409380e218bc686408f876e3702025c15500e2023c8cd809300924f34b03807102aa466c04980490096446488a8486812715bc02789ef183a2a94604408f81f204fc038404b805e0554038804b00e6000c0478441012604fc8fd804916b23662049c0a9005e) (ReplayFast.packedGroup 6 0x4b1a8683003e146c00e949f25da45343408071036a361c0fe81fb03ea58ac0398cdb000608bc05a828d11a62a541aa84a512be0c44072401f803a07d40fe801f000201c40fd8235047a035c0398cdb000600bc05a81b52c6a03cc1aa8375094a52443418685066e103404591fb02cd007e0fd8001003e01c200ec00100e200bc0fd958b003a007e402823c803b000401784d10d06134c0c695bd2b1601cc03881fb0a3607f4001812f02b208bc976825d081a0754160931f003e0122000c02f03f600040fe81f5003a01bc05e80d119b603941aa80110a6a02d444340e58006059c231851b22921772068c51d05450076037801d017b01cc024401d83f607f40008073005e183c0018cdb017a1764008801d06aa148c29b8e32817b527c5c4406f80e607ec0fe81f5000201bc05e95ad047902f60fd851b0022161401695ad02b101be00081fb005e13ac27b933306aa56b402b823d081e4a9456d806f06ea039455a932e80df002c19780031e623aa43d8403380d201bc1918f1b02c23ca413c871b00060c3c0198ee71daa025c0fe8f2b1a82088c1b18e730386183c9b091231e31025e79482d70eb61ae48659113042624b41f68ee1047e3f5c73983cd1e46038c99f406f9e4a01bc1538e7280df01a40b0806f1efe000c145832680df0d5403481551e56058404b8003008e001c1b980fd1e52049478f806f04e9025e773806902aa0b4c792830f012e3ca419386210179025e1698069056a0c9a034c0f51dce3ca476a852b00d21f341aa922f1e4a117c14580d080d33ca407a8e7307b23c9404b80690385025e02b8a0f01ea010403f81411d063c6413b82f680d3183c739807f01ea0b4c0b080410092060403492a500a60f7c78c845b1e4e16f42678096830303d40b080cf03f239cc76a8ee7079a3c8c2de80e302ea3b84119824117dd03d61508160806701840338ed51e365024019947d1dce06040dc8f230e5a3b82068c2d30066502478d8ed50a6205840df81f303f207f476d8efb0e363cac2a982af254a527407a8f23045e034477042afa81204fc02e82af1e490ad6a04828bab5a3c9402b828b037e0abe0c083bf1e450a2ead68f2500ce0efca838f22817b02f4145422385a6088a145c2d31e5614dc1aa8d4106c6191c7398f1907b2291479241c38516000c073940900923c6c29481fd1e5614dc6a081c306c50a9e145829187b2000a145c16104f24bd479283d51e4d05860b0828a84473504323836282c30584796902b07ae567c79241619e5a01040018047000e00f4977816106422a647928f291e3618644a787d70fc61e94a6285ad14020f4c791915529224334793927108da0dec886951704450a2e7968e730516000c0b083db1e490a2e79683e31ce509e6962816084eb3b8438b90e082c3058413a8eb925de4274aff837b212e0dcc83c84791e5909d60b095ff06f609d473983e11e4d09d6aff837306aa0dec977909f05160a44839855104f209d2148c65f07c23ab48fc871485173adc1f0909484eb07e48084265a0f23cb484e87991d71095613382ba83db3c1c50a41d7a54625ac10494be83a74544a8b416f82de2afc0e78cf3293e32e40e9804f0d5e28bc06d8c25177e165c14a81ec83a732e4517804f0e221d5436d87b3177d05be0e9816f0242464c26c8c2483a705bc090804f193a2d0465c91932c1e1d44373952901d633ac082841b29ed05be517804f19721c443aa87530db605bc5df833d243105be0b78a2f009e32e4388875503520a945a08c9d177e02c40eb8103020a31bca948cea82df0484952816f249e3a3a0b7c1d3082605ba0e9ccb904ca33e40278bbf0b2628bc388874d0e461ff43a887fb0e6a4a0435780b1035225747018ceb2a5231bc312810304aa074c3bc85d510d61d842ab886c84cb28bc02787110ea21b9c0d481cf19e63f7c21f8ceb041a03ac5a041cf8982016402786ad145e06c40e78bbe84bf16442974259809e28a489e8bb884af13bca0f421f989615e4623421b863e0962105c11501ed080601d86211c0907deae684ac83a3125c4b640af815e030a0e1c3772b4d06ee10c80ce832f3bbc7f986691c8105be073811d9a6a0312043c08724d9031600180098012070a036c6371f1256f2004c11d1fc63b9c0048fd50aa201b401e8047061e0c847e985290fb63b9c7f1850910e23dfc1aa8b4480db3f7c747806d0c1e21c489383c31fb901b67738e8f1fbe00ec7f1804507b63f9c90780c5061e50147e940099fc61424773811d1fbe01140cb8fe71f123f840048e8f279201b4307912707923f72036c7030d7a3f8c4a780c51fa50026022811d032e3f9c7c48fe106523b9c6cd8fe31fbe001c60393b71efe011c7db830f1fa60d541b98529043e57dc3ed91c502de1c04309861f0a9a153c47986b906ca0024036939105e5065e7ef819707a63f820cbc1d107823f7208ec11d032e3374192803d1d1e0f847f0411d823a065e9628fe6823b058474792c5032e07dc40195ff1fc63b9c7ea8fd303761f1416385510a521c043e490e70b663e6ca48845d219e047412b91be83ef05846708e8e838701cc7f24161864a2cd208ec361199d03262cc856c816b06d409f8043109202d4349875d0192361ca9a8455077624a4269949f2c6a12b4341868107fa047491e8a9528a50476438869f164a))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfa109c1470d5e03e41018ca92a85081e0108b68840706bc9cc4201834e079ca4f89fa83eb03e461987131609079e07c814703ea05bc29f81e703ea051c07c816f0a7e06bc6ea8b7883eb051c35780f903ea550c3a887530ff61fa4100853f28fe19f43079581085e188a100c14701f207d43908b6883eb0a7457f80f9028e14fc0f3d2af08a1051e6278b0b053a03e435281af03ce2dd207cc07503ea06ac4fc89fd01f227c42bc89bf128a128207cc355034e01d40fa81ab024227e44fe86a1137e251415e87550de6240c07c849f0a0206641598865028e27d43a384a51cf107d60fa81a7293e26920fac1f513f6019c03a8d17128a27e44f7853f1baa27420fac075137e27ec4fe9477134907560f48e82834f07540d38ade83ab492c0ea81a703ea48c44df41a783ea124c10081f5034e075489c8075240a450c4a2420183ea2de490a807483fb14e42c78eaa83ab01d40fa8c4f242a2c2a0c4c64302920ab40ea824b048a0624a3441d58c860ab41d681d50e8a090c95141f583ea430c3a980751896473c58441f580ea27dc3d98b7283ab068c5a441c38f461eac44541b994fa0a4c5218a7b1d022a12013c1b9128a06e414a807502aa06bc53080750892183c5428e3517fe098442592810722009c5968c36837301d42c981b9016255248ef857901362c3a0dcc9a513fa06ac2bc824c804301d43578021293e01d40d780b10d5e164c0e181b929f2442c3f687c3161e211458441c3985630c490a82be837315e410f8253161d00860588593004201dc0dc8e7510be087c61541b9821e01d203bc0210162164c03a8077021f1ccc36e94f880ef01d435780210c1e02c439986d321861c8c3a9864d227a550c81080278af201dc61e40218576164c03a81af00422a142a29549052a298200cc019004e4a9408780b50285068602e841e8027017400940c18846036c26588f11536208c4d3843b0b22052405980c10ece1b4c86186db0e461d4c3f687fd2c1e51fc1238c62832f20f4a6e4181957a11f20bdc331275d05e666a8bad19b2288c0bc8cd104062cca0bcc179192e3354511809d19862ccc4568cd8813b05e464b817b0302288c04e8ab1035205e464b8cd90c863354350925d198e164405982ad032e46b4932878d020a0f1c66585e927f9065e511809d1562336492e8cc706aa05e464b845d1296251c66a8b33164a02cc2c881a90c861a8424f80eb106e50ec40c8dfb0ae215d42e786ed0de201ec3c387e90dfa16a20c0ca23013a2ac40d48179192e336492e8cc701660ab46318103030211bc3768b33164a20620c0c179192e05ee0a48b32813b05e464b8cd90c863354350925d198e164451180b3094a21d45998cb7034605240bd868b0d02027466591a715661e24631873f18ea478a0bdccd524ba331c2c88a231666068c66c86a10166129443a8179192e27ec0a48643046e05ec6318ab31996225402e828482f7335492e8cc70b222ccc66c86a102f2325c156837c82f305ec0ad864f094a11ec1948cd902f22cca0bdccd519b2330c5118bad24fe2cca0bcca23034633545d6927f011249744c98cc682cf23c42c989a701620ac40b386d30db61c8c3f682070b520ce4124861518c5059e4d381a92179058654d842311e2164c4d380b1029a2ac454486d90c79055e54189a711e2051421180b102ae02443fb81dd071d055e00581f3014e2a320a9c911152653920a2c0db150623c421d8593134e02c42118a9b02ae08140ee869f028a02440a9814b1522333468c829d23bd055e21180b1059d051654182a5000207fa07dc1cb01f6000406d8a9b0846056c0a282a50876269c478815301220a0c13541538b2602c415884b101821b4c36d87230fda081ca3f824718fe318c4be8c8881f7054c0ab8e8481eb497c26540f3a812038407994ef01c903ce73983d91e49039673f83d91edd038675a83d9211903660198f8a81a30e041b4838a817b025c05e8e7307b63cb205ec01d1e4a025e02f801d050e0074187809701a205e4a5180bc81af3afc3ed40d18642025c02f801d0c6e27ec11e830f03f2327c848908d1676418a04bc097003a18dc4fd8239047a0a940d090cf1d5d025e02f801d061e00ec04b8179017b53bc73e409787b60c3c190909b04020f6c566408b832e031202fc0c505a600747ef8155061e04741eb808b1fea256c77980d9012e017c25d80c505a61154070931e812f0314a8386691c89022e062801d1fbe0efc1e8811d05a60554187806701163bc47f78feb263e541c6968fce811703140458097263e541c774409786aa454a045c0c505a6022c98f86691f9e390c6968e3a8117010ca4e8ee8810337ac31095f480e3029c58b4039a63e000a00ec039061e00741aa8071263e00ca038c325000501be694811511e1007600e803982aa0c94001800b00720c8c187951102ca01bcafa835b06ce007c7c588f5278641a46c0805104be496c07d93591dda1cc2037d31f02ce3c6c04b8ed4803f57d47c594ef11e900761928003006600fc0aa804106460c3c033931f2b4e4d24423835d28860f34525817b03f253740408033142e010442385c5219e4f0c12d82331b863812000c155000201c401781fb003e146c0fa801d254a2014119815926e23c5c8a88e350d66062c2af401d803e146c000807103f600bca4f8159005e) (ReplayFast.packedGroup 6 0x1eec3de873d0dde1fcc0ebc1d70b96453a095c491025507f64eb8187a42a26f2095c299235d03b60bb81fc81d3497453140c3a4ba2eca05fc80f0fd220343fd85a2815f2b8c4ea8b99173a2e346178b91053a068c0578b9b02ee2e5c0c78b9524ba54c45c940af848a2e5c5ce8ae3242a2e32056c0ad0186061c09540ad81d203b406180bf015e02b2122cb9d15c62e344ea91cf0ea21d5437386db048a2e3ca4f814b14b509164ea8b99171a30bc5c886b3035e1124610818f172907f604f8be882ef05dc04f8baf17ce10ac42d94f104c600845c58af7038f0a5414b893d173906c6249882e82ef279c04fc09f137a027c4f289d7053a10ac8be4137815604f420980b8813f027c57a8af315ca0aac0d886a30856174c3ac849129ea53c409b95630f76185432b859f0671027e04f92151755027e0e39215175a027c21a853f286e558a04fd215175a22c424c81fd23061eec39e87bd0fe605dc0108b8d054a0224260824523061eec3d587bf0f4e2eb43e181b10d4650dc21581372ac6195c2cf809f16f6509445b8ba500ea2e9a122c02f20a640441b7837b0f6d05de24c86a30c860a6c0bb90b1221e4a8c33585d11039071e35181c6848729bc5208c2f057508de14c9530846b328c51941999562294c56e8f07153d063e8e787550eee1bcc14e849f0c82066447241678b920dbc1cd8399031e4ab20b0c16702c108ce0178d8908a61b0c90682890f2e07fa112cba5286e50845d64223955e1a644848cd0843f0b4c0234213a3ae3a52106c2d3000d070e0e1807a840f28ec4e68a39126e44e20b2c00102c90806962807a83eb00bc1c5414b81d6052a0f3c4150595077e31a89d683a30a9401041c7836207420e1d539021d06e68fd8048834f04140758185883604aa056c0ad0d7d052e0d48b190125051e10e8048825304dc2c7858d0a16173c92a410f8466008207cc56d0a420c5205bc2390041012e058804a810f0e5c043407b847a008203bc3170f2501d62f784191261009e01389bb135601dc03a89b31342052c69b918c804f009c03d807513660e8c1d2884d1361009e01389b480f726ec4d089ab053a01d44d989b9084634fc03bc0751366268424689ba80eb26dc4dd86a11346164c22e89a1104a209c01389b5004226ac211829d239e47746ea87550e9a15d42bc85710f1e1c8c39e82bb24ba26bc05b9227245a077403d869f0dfa26a431f84b30b6a09fa013c9bb134248544d54025891215dc404402180ea00940d385e101f201dc52389fb0042009c3a886e70866380c4408b0f0ba60f9458240f980ee00944fd80f9148e061c3374025804e1d5436d80f9035e089401380f90eaa1b6c3a681af05560094087846f01622b7a087c1af06a5009601280270ea21b9c03b80f9035e03ac0944025834e008401380250d66112461087550eee1d443d38077024209843268e350a762fd420e8bf6804f051c35780f900ee00840d387112a86291c13084491c6a0a02012c14700ee03e401289fb021e0afc7a08026821f1d5436d810f00ee009407c8147024230bc325410f81f22c3c618809b24322de2013c077148e27ec0a386af01f200840d3832d021d00960d3814700ee048401080252042009c22840258eaa03e401081a7004a2c3c61880799f9222e2012c021034e112435980f9028e06bc01282bf0af2219423f84d0804b1d44373814701f230bc01081a7089201dc09081af0196127c0128c271c6a2cb45f8820d185101de0d3807713f601e4a4f8a8480f301e401081a700ee27ec22486b301f206145218293239e30bc3aa82bb0de61ddcaab8c2108fe29f43208c850333461c1e79256830b527c0d34079834e01dc4fd949f150101de01080f9035e069c307807700f2313c5408c3b16162cb4ac0849f053a473c61a88e50eaa310436d81c703be30b203cc02100f20084033860f034e178407c8a430526174c617864b093e321484b84a514f9043e5828b2d160501de010807700ce2a0203bc02100ee01e60338a8480ef183c0d385e107da0084ac0841900ee112c84840778c1e56040d385e101f2290c0dc8c2f0c96127c2529096804b008407c81af034e219401285791ef62fc2012c02501f100860a386af01f2008403b95312a861d5436d87b316d901de03c8121004201dc0cc81e713f603e40a381a7053a2c0c01283870a763de40fa4079834e079c4fd949f0042051c07c8a79052654c2010c0770042079c4fd81470d5e03e40d3949f24ba01e4521829314fa127c8e7814b190a38743aa83cf19f901e607c81470042069c0f389fb24ba1abc03c95430ea21d543d386db0eee1ecc0d3864d15be2dc420e8b6e80f303e40cc81470042069c0f389fb24ba01dc0d782ab053a2c1c21884890c82193456f8b050b2602c495787b3098604141d2810f0a7a1b5c3698185038615c43d387ab08de03a407685f307ea119403c84f080ef00840cc81e713f6051c35780f9034e527c5428b0f00ee30dc92e8c45029603ac218848b16f255c470e80b1050227040c2407781f2051c0f389fb0332069ca4f8a850d5e06bc0599531070e497c1998c3d05ce519c1404021834e079c4fd81470042527c03b8b788043079c4fd814701f2008407c8b6b185e2b7a03bc0f900ee069a0ccc1e713f603e40a38207042630741008a75034e309492e8c1f0332)) (q (ReplayFast.packedGroup 6 0x3f7c573843d15d9042e0128af4820f00944f2947713790326533925d094a480453140ad804a04cc4f28af517d206bc6178bc92a622f3c92e818f17b502860768be080f303b45f1402580f20094050849115ed028603c8493004b01e40c3802500f206cc09991390f8e1d5c05091af0e220a5422884d901922b8457782610c9e573c0568a408193028426c8079242a2e2c5ee82610c9e573c53780adaa2e06ea012c079036604cc89c87bd0fe61bbc3dd87ab0142008426c82a5004a279c4de80ad0ce2119a012c02500f210a422e87bf0f4e028409986af020e2b84165957115da03245204107804a01e4214845d0f82430c3df87a70dce48540a58b8b14de0b2c5ea80c9ac4e111ca4895e909f2454414740ad93ce4a444de40a1825601e2012c079004a2b9c90a81ce80f300840568af10192591c083813300f2473c3a787f30e9a1cf43aa86db0de61d44373802517720a74a988bcd01422f140d7849f031e052c0748bd714d202bc19d81d3054a056c0c695cd0c12072a064c107026601e48e7874f0fe61d3439e87550eee1bcc14e9531179a02845e281af019229a42238bd3233a127c5eb833b01d202bc15295cc81d3190c0eb40c9820e01e48e787550db61d44373802502962ee2056c107014204cc05682bf0192104c226810b04850326083813300f2028405682bf239e1d3439e829d0d6617f4b2380dd062a032490980af038a0a9426c81eb03162dfc7c081d304c2090a064c0dd2c8e0c540508107026601e414e9531178205448e787550eee06bc0ee871f23922f0c8a883450d0e0324300856f10ca11fca0740ad80f203a40968149025202b20a4c12d0266041c03c8129015e08dc0af412d81d204cc0838079004a1abc209843f02162b9c5769571070e2b8426c815e8217041c0d78079004a473c0758501025a1d440c1814904c21b9c057809309b22df2074c133020e06bc03c810b089a29040c7829d2a6203a4533410b821604a635980dd2c8e072c0c593708217041c03c80af0dee19343aa8777293e56f453284a52bae299a083c07913c20084083949f004d041e4de802513b2493413089d309b202b60b480ae814301e40568133137a15e40d280a0815b01e40998c2f15e204cc03c8c2f004a2b9c03c8133185e06bc35789ad0532114405784d915c20914520844d036a074a03cc079004a04cc4f38be302de06bc8db949f0ea21d5453786e70db6052c57b4079804a04cc35789e717c605bca4f8a6f08a22bdc14b80af09b209145c54025804a01e4307801d020e04ac033810b242a00848a89121148210b4056410b80ce041c0958025026629bc216885b04c2008426c8b8a820f019c0128133020e29a412186b314de007401281af184229040c78a66820f008408381fd003a193471a807917162e0420d900f053a2b82083c10701d62bc2083c07917c6007431b85cb026600940d7830f0c1e1abc155810717a6106c7ef8261170a24f4057864305321bdc55590131dfe1d342cf87db0a4e0ce2083c07917c6007431b805f04c22e1449e90ff015e08bc15c40ad8266216c2489215035e0c3c13088a5114e02b42bc84950252374a056c13310b6098445388a52aca1f0486187bf0dce06bc056402593ce00944f0812b04e6091c209844f0886009c4ee81070f7e1e9c39a802109b2274c130810a848f00944f0812b00ce009c216802109b23f7c13089d2830f061c4f3402580421124359807913ce591c31b864d080a037478b85cb13ba00944ea869b16aa056c04889bd12fa277a012c1330c860a6401289df184226f44ed81a50af22aaa03cc1330d5e0a54123807913ce2784224825f00420a944de80af00ce05243218e17004d01e612581330d5e0a54aa187510dce06bc12686b3089238d403c825304ba527c12180cb10a50976125829502661abcaa1874f0fe60934224825f251206bc3598e3500f2094c610825d15dd097e2e5863684bb1acc8d184491842092c09986af052a550c3a886e7035e063c53380eb10a5094e5bf8ae11842063c5c1424d848e092c09986af052a550c3aa86f3035e2bc424f806714d203ac4b581d1015d092e09986af052a550c3aa86f3048e2f8c359844900f22bdc5e595571842468c23f8bdd14de03ac8c34247852a091c8d794f1092210b4124c06714dd091e4f382951a5501e609981af00f22bdc2bc8fc910c901e609986af2a8601e43aa413397ce04cc5794245886255c20fec26100bd04ce1228a6b053a04cc9438bde8267091453581fd170e09849f787510dce278c099843123c104ce1228a6b03fa2e1c13089e3009e51dc0998be5048e2f1a0fec29d03fa47ac5ef41fda39e1d5437987510dce0a744f181af04922f94301846103fa013a124c24528ee29aa122c24900ce013c1228af28493527c12441d39b0e074c067424995e648545ef413389360a7404d813327dd091e22486b30d4a278c0d791a318422bcc5358bd9053a03ac1308741105a0f04096424597ca473c3a787f313c606bc0c7819d1cd62f645cc8b87116e00820fecbe7293e29ac07588190306024a0afc15f15de4974575415f815e1bdc3a787f30eaa1ddc14c81fd02be2bd20fec64d2bae2bb2095c0af02562ebc57b89e7052e44c2095c0af0256278c45f88c30b2a2bca095c485015e190c0fe812b15ca0a6c24c92170042) (ReplayFast.packedGroup 6 0xc98f804900ae283c0c8401b86aa006c001931f009200940158a95279900ae00d80050322024405381f9019e043c071821923e6270c8a08b2300962c82012c00325ca0734164819105ed006e02e812116ca1c1c39d83550c1e5844001931f009200949e683072a3a064c08996390c6e2c04070826f062e3dbc0e0824102fa12a47d581f3075e006a012c355000600fc98f96110c1e01740318121005e3c540028439077a064404881f303f2043c44e883b23e631944e18b23164244ec03b92ae801f01141818141001d008ea4888511072065405b4005804a2eac5d78075005602240118bad286e126c002843300f22e7c29f82d5063a0fac3cd877080f300945728023004a50dc0158089175e2eb4002843313ae2eac1728155213a178403a81a91c1e2dec45680af284a22dc0518ba6800b0094015808900f22ebc0119437175a275c172807515ca297404d81b501262e7c0aa809508322e94002800a812b112c847409389360b54a19842f07d61e743c1402380461b9401280790126527c52e84491c6a2dec08189d703521acc03a8879030a2e92011c07901261124012802b293e29740aa86b301120b9403a8bab175e1a843f980210c6e591c43c85cb174a126c3339577083601943218ba71d8e008c82480ae812700840128b9f012a024c012802b011201e45d78bab13ae2b9452e88ad036a11340e980ae81271dc4372802513ae00ac044807500f206a42188093063202a408082e71f862e9204ac09508fe00945cf802b01120b943c081df06d902560128b9f00f2275c03a954b14ba027c5d2842501521b9437487810f361dd40128b9f13ae00ac04482e500ea2ebc458849b05aa0db418c83e706d6024404c809505d60ea49248329276a388a04fc21100f100ae03c8025015a00ac5d2841908360282015c02500562e7c03c80ad013e29742198123175902b603c802500562e7c1aa8075175e02b421e8eb11272011a056c02515ca009403c802b173e01d45d7849f013e29740518ba7094a3acc10f8e108147009403c8baf093e2e9403a8225233a0e9422487af04be50a204fc0250056019c5cf402b80ea009403c8baf1756028c04f8bad286e00ac5d285c70ffe1fe43bb879f0fe62b9424f919d033a0fa45d380af074651d2054c1a9286100ae012809f175a50dc0518baf15ca127c054811300f211040da8025175614fc1878075175e1a8402e8063015a1ffc31185e90be2467c8a68b7b22320e4c0158458815b1d2c3cf831b07d20b9c1d1840a815300944eb8ae503462eac5d68075175e2974010858316f6509487f9167015d027e0128079013e19345d2409f804a275c05180a914ba06a403c8075013e2eba054d49f00f1028e03c8025085e10c4050cbad293e297204fc10501261b8c3d5809f174649745d3919d15c9027e05982e880eb009403c8baf01ce01d45d686b30142027c52e91a3089a552cb08889500422e7c09484a516f62e940578ba7082e1baa050c079004a01d45d680e705ca02845cf81550892527c52e805f024e04c2050c02501120b5418781df015101d60128bab175e1a842e980a1173e14fc217807505ca022405f849b081219e433d952e80eb00940508b9f00f22ebc2e98bab013e2b9452e80a3093e11040108ba50b8e1ffc3fc87a90eee1fcc03a819d174e02bc25282a51169027e012809e814700945d580a1173e10bc29f80e700f229740da8c4d16f6225409e814300ba045c2f88ba502021dbc48d8ba28143009457280eb00ce297204fc0eb15c901e603c809f03a204aa04fc02500f2028c05689d701221a8c572809f0142297204fc0a300f2009457292170f7e1e9c04f80ad004204ac0f9802509b22dec34f85c5174e589c06140ad80f202b401289d7175629740d88ae48187079c5d240ad80f200bc095802103fe07a40d081bb021d028e0128bae8143124c075817280f32ea4012c025014601e40518021004a02840bb8af113c206bc8e7829d0e9e1fcc056818f093e06745eb80af116e0a945c282631f7902b60518021004a02840bb813313c22bc48e787550de606bc3a6873d0e9e1fcc14e847f01d202bc39184a9116e1a7c5c281dd04c639ac02f82588147028c0128be915ea0a7405640a38186028c03380ed004e06bc09986af1482090c8e7818f0191030e05185d30266042c06181070c52189c40087570905041e06180a30ba603b452f89d903b64d8c08385f116f9030e05180ed026610bc20c8a5f13b2076c5da8711112a2b9c3aa80b5031e1b6c86e80c3176d042e012810b085e106406d95291769042e13180a3004a04cc08c80db0a7e042c5704119814603b4099811914be14fc520810b8d5e473c14e810a8233041c051410b8ba61d443a787fb0fe6188c33c84bc820f041c4de810b239d041e01081190dee041a08cc5d302661abc3a887530ff61fa40858ae70a7e5582085c74f0fe600840ce8107823202ba051c02102661abc4f388cd119206bc57b810702de14fc217862904c62e2c0e391b72352028c3a887550cfa16342c787fb0c4617542e681e5220d041e12480ed81da041c4f3802517d23d9c5df82670866380c6508bd4820f03b4012807881db00940768107014251dc57841078266041c0d580250216473c6179477031e2f245ed925d04062f3a085c1070216099c7b384331c06))) (q (q (ReplayFast.packedGroup 6 0x2cc42308f1722a2006cb1d40278032019c0134039810200e2013c019012e009c03290d10032007419382e700a2009c02f8a51007654a417c89a701ea23c201dc01d02aa017c04b830f1fb200ec02d808103e607e4087840105b5016e12a808880773f645b287030d7a00ec16d8ec91e2652c2028c019003a183c18780f3000500ee98f824f0069009e00c80670032008c190805f061e0014013803b134e24ac47880b106021fbc05c403b804e00640118321003a49c408a8fd91d0a305c0358f6f1d62418c8408051058a0334a9340278032008c1908355003a055402f8097061e183c1fc802d0a96016c21090991d6a419c7b9851510aa4c2c01d81270e0244ec01386b9231e4e0202dc0d72119008e0118018806b41443368f6080470c3c1aa8038803717641d982fb070a00b40f9898c8033006492480190036008c0da82e30a3e13bc02d941f1b0e104c11e82a5016e0b4c004800f01b6141c0e487070e7622541db820906aa04840398005023e2a2c1b78035052a09c434c8597014a07b44e6405b8036008c00c82e30a0e0724383873b112a147c05b83b7047a0a541aa800f036a04841698009047e313410a826904f20014067869900d6165c005881f151500d601a861b04c9008e00c8023249100d62c9853f27ee51fa011c01b0032011495293cf00564f94169800900e600d4011809125ca07cc1b9851f03c6016c0a280c0806b0114a94920f04ae0b8a011c01b0846006402292a5279e00ac00282d30012008c06d88f102a6269c54d81450016164c350814d0162012c0b18549013a332c6318b5f1565008e00d8019008a4a949e7802b10860cd4341869108ae13b496684a50046491439c402b835a483c0468040803300d402e8063003600ac03f8075010a225400c8a1729ba566c03e80db260606e200cc01b005600d403f800100ea021408781ff003207a40dd4019800a006498e912516390216087823d036a04446268215032e4cc404281fe80ff006c015803500fe07e415281fb052a0064002408392de022415f85e70d2a165c6ea853f1469006644a81b516ca1c243af949f0106006400980db02c9004e02e8049037202ec185930309ea004a041d49f019e021c04195f5224a036c4bd827d1bd5021e067949f112a022415f82ff0eaa1ddc04380c51d1e09b40248b011442089a043c089293e017406d85e7009206e405d830d2606004c19483472b1611fc23482632422280a03fc1f103f606d4626821700c601744448a7122de04543458691045a033c4bd80f880f3042459289c316461dac07f403580f208f400d802b00224c3c01a94c7028a3a3c0c080cb2a4a57b428d962a806b4c3c9e78035000207fc919856b224900d658e803480f3006c0158011052a07ec15281f9000a00d4a9291b9009500d6211896f01120aec15f82bd0ea21b9c001931f01d6069c74780ef118233fa008d3cf0c1e1acc3268079006a08f42ed92a5261e04bc256801103ee1a7c0ad864f069e34c410e84390bd9004635981c31c6a180c00891250ac648ca01ac1fb03f200d4892880b003e586c0a34079a54a01e403f84d901120afc0658e8f1d320a7463b407f81961a2203cc2bb011206ac4b7864d052a0a9415e8041057e032c3a8822d1d1e1b9c83d8261034e31c203bc049263d01d60da823d0d661134b0885db09f2361c78b81c301ba1a6a02dc3a7278d012e47881531046269c35086430b2e0582020c041016d00ae00d835500560004001931f0092001402b804b021e16fc02d8a9525f64f34a94889524ba4a9411d822902ae319202dc5db293e4f3c50780528097012402b800300020a948d581f9045a129414f8407010e015454a92fb279a225419f92a51ff60574025894d00b50156359864d12a5014e35985bf053e0e2c0ff84a522be07bc0bd85330bd9013631686c30ac61942015c23d016e4b940fd802a808322a43598913109d006e00d8041008a0b8497291970036010416e850703921c04865804505c208f401b82a5052a02dc27782d3001200140298121001e088c02695ff10e1014e02292a5279e210c9f2822900aa08fc0d682d912d2418c4968f6e8083014c0f981f9021e010400d8003005e5374acd807f095e0aa498f84010095014e00d807700a6006c017829503e2088c257880b011223bc7c785970009014e00d802f00ea183c029812116ca1c1c39d801b00f208b425788ef1ee23eb46908fe080f35844152823925d212bc08f40538006294400280530122283c02b8049009e4c7c0b7859310ce228c5144053803600bc029807480ef00bc03ac4af03b1014e00d802f052a014c257880b01120aec26a82bf29e2341c17a4053803600bc59884af11de04bc0658eb28057000c1c583852c3e0732012d4f10b2e2ca200dc01b259a00ac090802f003600941698009000a427c11c823d25ca0a54152800b232e00dc111804d12b2433c08f8a8b06de2b0430d9078809b44ec15e87550f861b6c3d982068057006c966801b27ca014c02a804d10864f3c952802f004a0b4c004909f047208f49728209054a465c0db819f02ba116c4388ad9033205e47b78ebf1a5d0096022800f241e4a949e781ad2a82507a00dc355005e006c95293cf00064c7c0248057004a283c06883852c2a429c025845b0d8600ac238404b81c20c5c4a8402b86aa) (ReplayFast.packedGroup 6 0x8340384009801a002403d810f001601d4017800f0c5a016c031805d0272050453880510079003e004800b021e003427c915100c6003c02e9611002e4ba404d4017807e0252005c05d00c6005c004807b021e16fc006800b265e04e40a0803b00b600dc028803d0d52012201ec03d021d014601f80a903fd00f636f8b21138604dc5914037801a002402d80370132042201dc00900f6043c00b800d112a2a541db92fb00b600ec04c8049021100ee02480db18c9002e00b8009021e001402d803b00ba018c0068069005e07fc005803f08fe2c844e19231164500de00680368077002403d813d021e16fc0da8221189a00f44cc40178012004e13d807a8013003414a81f903a2002401d85cb001e0174a4f80170826111c028801300920644183405182de2a9c00e8cd71965005e00681fb03e207e4004803b0032003ca4f813d001612a40be84af002e0434067400b83ea002a01dc00f0c6e111c0404009801a00ec004806300ba014400c92c522de00dc54a804925fa4f34201886906b212a40494051801200ec0068aa9004302dc0e892e90149002601d81d103f207ec0068009003245bc9668a95004222ec9e6809b02fa06440054047811a19dc0624009801a21c416480b702420b4c0048047047e1aa4137873721960224496805e808f4ba4056403b83a2003444a802d00324b3454a916f25f6012401bc0db00f900b605b90cf0149008606d811c803b00dc027816f00b22a9c8db91610eaa1d343a78c990de61cf43f980b8803701ac31b400d82aa008400e863722a200b4033803b024a0194211947d01ee527406a828f00da0034028910c801b0194030815503fe4c741fe9125001a006c1c4400d963a12b4006804680db3dfc028c01b00a100ee0aa802d004200748a8810f0076433c03b8087078601b201dc06500c2028c050402182aa00ec01040298052008201fc03f004101d603a8020802300440104027804e0082028c051004102e607480208037006c010402b80560082007c00f0041001e00380d880d3001c0344033800e00ca059c1a1004102c64aa8020815f001c0b640ad800e05fa055c439004102a64808020814f0a1401040a5800e4b22051d297004102861a18020813f2cc4010409daa26008204dc007091d0266a638020812f24f40104095a99a0082049c0071e6102462ec8020811f176c010408d800e3bba044c0071da9021e0038e72810b001c768406d800e3c8a035c2310041017e0038f1a808f001c780403b805a019c002805f008e045403280f7005a019c002805f008e24f400e810f0412001c7928f29007639ca023c007084600cc02381dd0fed011e4788503134d00ee0938621033100a6003819b005100b6010801d00be019c0168043046218dc00282a5052a082c025402d803a020c003801d00da3c5c01d80bd00ce07c4022884321a217b4023802d1f120d04035406d800e00ec05e822d00ce0a940f881f9003a017c14a830f00da3c54002804b2a52096c2dc8fd902ea3cdc79c8ed71c4e3b747888ee3037a14ac2a9820e80db017c28f8005076a012a01dc1f100ce108c00e80851e2e101432692a900da006c01d406d803a01140364085817a08b403382a5003a017c14a800511ce012a041c0071e4a0a447394081800e023c05b407f806e2cbc6498cd3143e317c058818880fb001c7734077800e3c92039c0071f15002e0038f27001639cc0b8816a80df001c794406b87e63c9a02dc0071df5011e954802c807f08640ea403da16e58d201cc0db20d900d6115802080472a8c9028ab8803308b401040078042001c033801903c2001c0338019000e00d405a802f004e00f4424813b027e04d402e81a108aa007c0029125052a08ac98f8023080e020c580403580020064003813b026a01c40d04027827604fc07881350c6e08c4067801f837e30e2003c0270032007c7bf82d3000e255200fc027007200740aa8f1503921c0c35e805f061e0064021801f108e00fa00fc01f004e00e400e81551e2a072438186bd00be0c3c01a401f8072007400f802700d5007e01380190086007c1698f7f05e2002431b8046803f009c00c80430072017c00f80478416348a01fc0812bea19b447a4035918200d200fc0190086009c01c860f061e00bc001803f263e211c00f4039900a0062013c3550032010c013830f00be4c7c02d8423003603dc08a804702a5006e00e80611f9600e400d405b80b60d54013830f263e017c00e80190086000c42181b7132e03dc055806f022a06544d3892b1fb202e202dc0270032014600e8637045e08c48a88f172c8e055402180f7036e0354069828f00a207cc4c6834d005a0b4431c4051832207fc4218564804f006493c805706aa00f4011c2d300ed006600c809700460114868801900ce00640118027012e147c211805f000a00e454a83b502b203ec14a804a8073001400e832102ce01140aa840500da3c5c09491510ada07740f880fd0236270c5918afb040a1c9c36d90dd046a2caa011c01900ce01440118005004e006402f801d064e0b9c01c8b2d118254a426588f12006054a01cc0510032025c9b0802316ca1c0c35e801d02aa017c187803500060394070852b1cb64a0c01c8ec906260b6a01ad31f00b61b2401a406b880a193478b803b89ea555c69d84ad068a14b200dc32702aa)) (q (ReplayFast.packedGroup 5 0x31410d80da8017074401640038002002400680030016301c058400b80020804001c00d166a01f400680070006036c00495fc8007074400092c50006002400692a5008100060008009001a2012000c083000200340048007069201f2000c00d00122014019800b00f6023c0878003001200349e780110002014a005c0030012003495286b3279e07e40fd81d10016027c020809123560e14252817b0099001e003801b00b600340028017002a00240238013180e00a40a28078803700340028007002e00240e88295002a011c025952915a601da00bc00700120114962809d001200140018007002e003416980c5052a0744afe804a802f011400693cf254a20140154007815e001cad68048800f01f400b800d00124a9400395fd028a070a00bc00d00124f3c0038005052a074400b8043006a56b410d804b2869005e006800903a20a54003800508ae54a402580252869001e00b8001000d005e004800d141e015c0244007801a0024402800900061acc00692a5279e001c0ff80170c9a070c0878289028d005e3018097029e4f1ca4a85691055001e00581d1000d002e0068003001220140084007801a000c02491ab00ae129402a4003800e000c00680090016009c01c400b800e006c00680af00620034966807a800f002400f8003801a00244028007001a00240018637259a006c002810f00b6007400581f30802026a005c60f005e465c039800b18d205bc02780592462005a00ec00d012e0422003c00d000618dc96680ae8007006c006801d166a183c017807b258a01bc0018033000e022466d8250803b006c0068009006e201400692a5021e01ec0e18233258a02aca8e8048803700340048005052a074400d8223003a008c007887100d60084025811c804f54a472580768047007400d81d1052a0024002804700960086a948fd900ed0076013801b83a207e414a800d001200bc30780210c6e006c00c92cd232e41ec03980af003a01640058023085a31a2010c00903a20a54006841300420076553804f00b200740118cb3105e2862010c00d166a00340048021018a0b4ca1a8453004b0fec63240218076104c0e88295000a002401085cb258a009423f91ab11dd00965288025122a42f486187c1098a2b5a012c0250d5a1a843578cd2804b164c012807f246228944e2887b142500ee00680378c06084a013c009003f003422d400b818a022c12880848013002c004800d01be009a00bd0a5138d002e0058009001a017405382ef0276000400f400b801204fc004806b052a001400688710016088c007820d015d003e65b85971459002e00481fb001a06d405a80b305de) (q (ReplayFast.packedGroup 1 0x16c0098c0710e2031a002c00d000a00040018015000e013c0b786a1052a00246038871001d002600680010006005400380090016006416993cf008a) (ReplayFast.packedGroup 0 0x6800702de00040018015000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31661 : (runProg 6 (evenMask 217) (s31661,get4 s31661 0) p31661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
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
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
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
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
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
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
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
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h42 h68 h78 h82 h84 h86 h88 h92 h104 h106 h126
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31661 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3864,Z7695,(R u1 Z3 1)⟩,⟨Z1141,(R Z4828 u72 72),Z1141,Z1141⟩,⟨Z2224,(R (R Z5521 u26 26) u96 96),Z2224,Z2224⟩,⟨(R u127 Z3050 127),Z6672,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4144 u78 78),(R (R Z7818 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1471,(R (R Z4976 u26 26) u120 120),Z1471,Z1471⟩,⟨(R u42 Z2349 42),(R Z5647 u120 120),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3248 127),(R Z7062 u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z512,Z4448,Z512,Z512⟩,⟨Z1808,(R (R Z5106 u26 26) u78 78),Z1808,Z1808⟩,⟨(R u113 Z2537 113),Z5807,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3488,(R Z7244 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z728 15),(R Z4692 u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1971 u104 104),(R Z5437 u87 87),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2778 u22 22),(R (R Z6324 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3672,(R Z7423 u92 92),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R Z7724 u116 116),(R u65 Z25 65)⟩,⟨Z1282,(R (R (R Z4856 u72 72) u96 96) u120 120),Z1282,Z1282⟩,⟨Z2249,(R Z5547 u26 26),Z2249,Z2249⟩,⟨Z3091,(R Z6907 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4314 u26 26) u87 87),Z7836,(R Z271 u22 22)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5001 u126 126),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2368,(R Z5679 u126 126),Z2368,Z2368⟩,⟨(R u63 Z3266 63),Z7131,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z565,Z4500,Z565,Z565⟩,⟨(R u68 Z1848 68),(R Z5134 u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z5907 u92 92),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3525,(R Z7268 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4733 u72 72) u78 78),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2029,(R (R Z5455 u87 87) u96 96),Z2029,Z2029⟩,⟨Z2870,(R Z6474 u92 92),Z2870,Z2870⟩,⟨Z3715,(R Z7585 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4012 u72 72),(R (R (R Z7751 u40 40) u104 104) u116 116),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1343,(R (R Z4906 u78 78) u87 87),Z1343,Z1343⟩,⟨Z2275,(R (R Z5578 u26 26) u120 120),Z2275,Z2275⟩,⟨(R u63 Z3127 63),(R (R Z6979 u92 92) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4358 u87 87) u120 120),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1659,Z5021,Z1659,Z1659⟩,⟨Z2454,(R (R Z5722 u96 96) u120 120),Z2454,Z2454⟩,⟨Z3324,Z7162,Z3324,Z3324⟩⟩,⟨⟨(R u68 Z609 68),(R Z4540 u96 96),(R u68 Z609 68),(R u68 Z609 68)⟩,⟨Z1905,(R (R Z5156 u78 78) u126 126),Z1905,Z1905⟩,⟨(R Z2669 u20 20),Z6094,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3594,(R (R Z7291 u82 82) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4755 u72 72) u78 78),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u42 Z2139 42),(R Z5473 u87 87),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u113 Z2952 113),Z6556,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3761,(R Z7641 u92 92),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),(R Z4080 u96 96),(R (R Z7776 u40 40) u104 104),(R u84 (R u68 Z177 68) 84)⟩,⟨Z1400,(R Z4957 u87 87),Z1400,Z1400⟩,⟨Z2312,(R (R Z5605 u96 96) u120 120),Z2312,Z2312⟩,⟨Z3195,(R (R Z7017 u40 40) u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z450 65),(R Z4390 u26 26),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1761,(R (R Z5089 u78 78) u87 87),Z1761,Z1761⟩,⟨(R u49 Z2514 49),Z5759,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨Z677,Z4604,Z677,Z677⟩,⟨Z1934,(R (R Z5192 u78 78) u126 126),Z1934,Z1934⟩,⟨(R u113 Z2733 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R Z7357 u83 83),Z3641,Z3641⟩⟩,⟨⟨(R Z1044 u22 22),(R (R Z4809 u72 72) u87 87),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2155 42),(R Z5504 u87 87),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R (R Z3014 u106 106) u126 126),(R (R Z6636 u40 40) u104 104),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩,⟨Z3817,(R (R (R Z7669 u40 40) u92 92) u104 104),Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3874,(R Z7702 u116 116),(R u1 Z8 1)⟩,⟨Z1235,(R Z4833 u72 72),Z1235,Z1235⟩,⟨Z2236,(R (R Z5532 u26 26) u96 96),Z2236,Z2236⟩,⟨(R u127 Z3061 127),Z6694,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4154 u78 78),(R (R Z7822 u40 40) u104 104),(R u65 Z237 65)⟩,⟨Z1491,(R Z4980 u96 96),Z1491,Z1491⟩,⟨(R u42 Z2354 42),(R Z5652 u126 126),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3252 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4460 u120 120),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1814,(R (R Z5111 u26 26) u78 78),Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R Z5813 u126 126),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3495,(R Z7248 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),Z4704,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1975,(R Z5441 u87 87),Z1975,Z1975⟩,⟨(R (R Z2800 u120 120) u126 126),Z6410,(R (R Z2800 u120 120) u126 126),(R (R Z2800 u120 120) u126 126)⟩,⟨Z3682,(R (R Z7454 u40 40) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u72 72),(R Z7731 u116 116),(R u65 Z29 65)⟩,⟨Z1287,(R Z4864 u72 72),Z1287,Z1287⟩,⟨(R u42 Z2253 42),(R Z5553 u26 26),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3096,(R Z6913 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4320 u87 87),Z7845,(R (R Z295 u72 72) u78 78)⟩,⟨Z1553,(R Z5006 u96 96),Z1553,Z1553⟩,⟨(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R Z5706 u120 120) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126),(R (R (R Z2397 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3270 63),Z7136,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z586 u4 4),(R Z4510 u126 126),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1871,(R (R Z5139 u78 78) u96 96),Z1871,Z1871⟩,⟨(R u49 Z2597 49),Z6042,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3543,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z763 15),(R Z4739 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u42 Z2087 42),(R (R Z5460 u87 87) u96 96),(R u42 Z2087 42),(R u42 Z2087 42)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6496,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3722,(R (R Z7612 u40 40) u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u72 72),Z7755,(R u65 Z68 65)⟩,⟨Z1350,(R (R Z4910 u78 78) u96 96),Z1350,Z1350⟩,⟨Z2285,(R Z5582 u26 26),Z2285,Z2285⟩,⟨(R u127 Z3163 127),Z6987,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4365 u87 87) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5026 u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2478 u40 40),(R (R Z5731 u96 96) u126 126),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3328,Z7166,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z621 15),(R Z4546 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1913,(R Z5161 u78 78),Z1913,Z1913⟩,⟨(R Z2673 u20 20),Z6130,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3602,(R (R (R (R Z7336 u40 40) u83 83) u92 92) u104 104),Z3602,Z3602⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R (R Z4759 u72 72) u78 78),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2143 42),(R Z5479 u87 87),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u113 Z2958 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3765,(R Z7646 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),Z4098,(R (R Z7780 u40 40) u104 104),(R (R u68 Z189 68) u72 72)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z4962 u87 87),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2319,Z5613,Z2319,Z2319⟩,⟨Z3199,(R (R Z7021 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u42 Z463 42),(R Z4402 u26 26),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1770,(R (R Z5093 u78 78) u87 87),Z1770,Z1770⟩,⟨(R u49 Z2524 49),Z5777,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3436,(R (R Z7232 u82 82) u92 92),Z3436,Z3436⟩⟩,⟨⟨Z688,(R Z4620 u126 126),Z688,Z688⟩,⟨Z1944,(R (R Z5421 u26 26) u87 87),Z1944,Z1944⟩,⟨(R u113 Z2744 113),(R Z6230 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R Z7369 u83 83),Z3647,Z3647⟩⟩,⟨⟨(R u86 Z1057 86),(R (R Z4813 u26 26) u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u42 Z2159 42),(R (R Z5508 u87 87) u126 126),(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨Z3018,(R (R (R Z6643 u40 40) u104 104) u116 116),Z3018,Z3018⟩,⟨Z3829,(R Z7674 u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R (R Z7714 u40 40) u104 104),(R u1 Z16 1)⟩,⟨(R Z1260 u26 26),(R (R Z4837 u72 72) u126 126),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,(R (R Z5537 u26 26) u96 96),Z2241,Z2241⟩,⟨Z3075,(R Z6889 u92 92),Z3075,Z3075⟩⟩,⟨⟨Z247,(R Z4170 u78 78),(R (R Z7826 u40 40) u104 104),Z247⟩,⟨Z1497,Z4986,Z1497,Z1497⟩,⟨(R u42 Z2360 42),(R Z5658 u96 96),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3257 127),(R Z7112 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4470 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1820,(R (R Z5116 u78 78) u96 96),Z1820,Z1820⟩,⟨(R u49 Z2546 49),Z5833,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3501,(R Z7252 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z745 79),(R Z4712 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z2001 u40 40),(R Z5445 u87 87),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2814 63),Z6426,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3688,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3994 u26 26) u72 72),Z7736,(R u65 Z34 65)⟩,⟨Z1333,(R Z4870 u72 72),Z1333,Z1333⟩,⟨(R u42 Z2257 42),(R (R Z5558 u26 26) u126 126),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R Z3118 u116 116),(R (R Z6964 u40 40) u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4327 u87 87) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5010 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5712 u96 96),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7153 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z590 u4 4),(R Z4520 u96 96),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1892,(R (R (R Z5145 u78 78) u96 96) u120 120),Z1892,Z1892⟩,⟨(R u49 Z2610 49),Z6066,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,(R Z7279 u82 82),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z767 15),(R Z4745 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2128,(R Z5464 u87 87),Z2128,Z2128⟩,⟨(R u49 Z2920 49),Z6510,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3738,(R (R Z7616 u40 40) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4040 u72 72) u120 120),(R Z7760 u116 116),(R u1 Z104 1)⟩,⟨Z1357,(R Z4917 u78 78),Z1357,Z1357⟩,⟨(R Z2289 u106 106),(R (R Z5586 u26 26) u126 126),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3175 u126 126),Z6997,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4370 u26 26),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5043,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2501 u104 104),(R Z5748 u96 96),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3380,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4552 u96 96) u126 126),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1922,(R (R Z5171 u78 78) u126 126),Z1922,Z1922⟩,⟨(R u49 Z2706 49),(R (R Z6144 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3616,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3616,Z3616⟩⟩,⟨⟨Z934,(R (R (R Z4799 u26 26) u72 72) u87 87),Z934,Z934⟩,⟨(R u42 Z2147 42),(R (R Z5487 u87 87) u126 126),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z2976,(R (R Z6603 u40 40) u104 104),Z2976,Z2976⟩,⟨Z3774,(R Z7651 u92 92),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4112 u120 120),(R (R Z7798 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z4966 u26 26),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2329,Z5619,Z2329,Z2329⟩,⟨Z3203,(R Z7043 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z488,(R (R Z4412 u26 26) u120 120),Z488,Z488⟩,⟨Z1787,(R (R Z5098 u78 78) u87 87),Z1787,Z1787⟩,⟨(R u113 Z2528 113),Z5784,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3455,(R (R Z7236 u82 82) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z692,(R Z4640 u120 120),Z692,Z692⟩,⟨Z1956,(R (R Z5426 u26 26) u87 87),Z1956,Z1956⟩,⟨Z2755,(R (R (R Z6266 u40 40) u83 83) u104 104),Z2755,Z2755⟩,⟨Z3653,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3653,Z3653⟩⟩,⟨⟨(R u88 (R u86 Z1104 86) 88),(R (R Z4817 u26 26) u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2203,(R Z5512 u26 26),Z2203,Z2203⟩,⟨(R u63 Z3025 63),(R (R Z6647 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3842,(R Z7684 u92 92),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,Z7719,(R u65 Z21 65)⟩,⟨Z1267,(R (R Z4849 u72 72) u96 96),Z1267,Z1267⟩,⟨(R u42 Z2245 42),(R (R (R Z5541 u26 26) u96 96) u126 126),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3085,Z6896,Z3085,Z3085⟩⟩,⟨⟨Z260,(R (R Z4178 u78 78) u120 120),(R (R (R Z7830 u40 40) u104 104) u116 116),Z260⟩,⟨Z1504,(R Z4990 u126 126),Z1504,Z1504⟩,⟨Z2364,Z5668,Z2364,Z2364⟩,⟨(R u127 Z3261 127),(R (R Z7121 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4484,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1840 u4 4) u40 40),(R (R Z5126 u78 78) u126 126),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨(R u49 Z2551 49),(R Z5868 u126 126),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3519,(R Z7256 u82 82),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z751 79),(R Z4724 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2024 u104 104),(R (R Z5451 u87 87) u120 120),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6451 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3706,(R Z7567 u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4002 u72 72),Z7746,(R u1 Z42 1)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z4899 u72 72),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2261,(R Z5573 u26 26),Z2261,Z2261⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R (R Z6975 u40 40) u92 92) u104 104),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4348 u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1628 u24 24),Z5017,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5716 u96 96) u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R (R Z7157 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z600 68),(R Z4532 u96 96),(R u68 Z600 68),(R u68 Z600 68)⟩,⟨Z1897,(R Z5151 u78 78),Z1897,Z1897⟩,⟨Z2652,(R (R Z6076 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3582,(R Z7285 u82 82),Z3582,Z3582⟩⟩,⟨⟨Z811,(R Z4749 u72 72),Z811,Z811⟩,⟨(R Z2134 u106 106),(R Z5469 u87 87),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z6542 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3756,(R Z7637 u92 92),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4052 u78 78),(R Z7766 u116 116),(R u65 Z127 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z4953 u87 87),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2293,(R Z5599 u96 96),Z2293,Z2293⟩,⟨Z3188,(R (R Z7009 u40 40) u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u65 Z441 65),(R Z4376 u26 26),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1750,Z5052,Z1750,Z1750⟩,⟨(R Z2505 u104 104),(R (R Z5752 u96 96) u126 126),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,(R Z7192 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z659 79),(R Z4580 u120 120),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1930,(R (R Z5186 u78 78) u126 126),Z1930,Z1930⟩,⟨(R u49 Z2719 49),Z6168,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3620,(R (R Z7350 u83 83) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z941 u20 20),(R (R Z4803 u72 72) u87 87),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u42 Z2151 42),(R (R Z5500 u87 87) u120 120),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2995,(R (R Z6631 u40 40) u104 104),Z2995,Z2995⟩,⟨Z3799,(R Z7665 u92 92),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4134 u26 26) u78 78),(R (R Z7802 u40 40) u104 104),(R u1 Z212 1)⟩,⟨Z1456,(R Z4971 u26 26),Z1456,Z1456⟩,⟨Z2344,Z5630,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z7049 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),(R Z4426 u96 96),(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1796,(R (R Z5102 u26 26) u78 78),Z1796,Z1796⟩,⟨(R u113 Z2532 113),(R Z5788 u126 126),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3462,(R Z7240 u82 82),Z3462,Z3462⟩⟩,⟨⟨Z696,Z4680,Z696,Z696⟩,⟨Z1967,(R (R (R Z5430 u26 26) u87 87) u126 126),Z1967,Z1967⟩,⟨Z2767,Z6310,Z2767,Z2767⟩,⟨Z3661,(R Z7387 u83 83),Z3661,Z3661⟩⟩,⟨⟨(R u88 (R u86 Z1116 86) 88),(R (R (R Z4823 u26 26) u72 72) u120 120),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2214,(R Z5517 u26 26),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R (R Z6651 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3859,Z7691,Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3866,Z7696,(R u1 Z4 1)⟩,⟨Z1142,(R Z4829 u72 72),Z1142,Z1142⟩,⟨Z2230,(R Z5522 u26 26),Z2230,Z2230⟩,⟨(R u127 Z3051 127),(R Z6678 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4146 u78 78) u96 96),(R (R Z7819 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1479,(R Z4977 u26 26),Z1479,Z1479⟩,⟨Z2350,Z5648,Z2350,Z2350⟩,⟨(R u127 Z3249 127),(R Z7063 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4452,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1810,(R (R Z5107 u26 26) u78 78),Z1810,Z1810⟩,⟨(R u113 Z2538 113),Z5809,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3489,(R (R Z7245 u82 82) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),Z4696,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1972 u104 104),(R Z5438 u87 87),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2779 u22 22),(R Z6338 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3674,(R (R (R Z7427 u40 40) u92 92) u104 104),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3931 u96 96),Z7726,(R u65 Z26 65)⟩,⟨Z1283,(R (R Z4857 u72 72) u96 96),Z1283,Z1283⟩,⟨Z2250,(R (R Z5548 u26 26) u120 120),Z2250,Z2250⟩,⟨Z3092,(R Z6909 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4316 u26 26) u87 87),Z7838,(R Z272 u22 22)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5002 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2372,(R Z5686 u126 126),Z2372,Z2372⟩,⟨(R u63 Z3267 63),Z7132,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z568,(R Z4502 u120 120),Z568,Z568⟩,⟨(R u68 Z1853 68),(R (R Z5135 u78 78) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2594,Z5915,Z2594,Z2594⟩,⟨Z3536,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4736 u72 72) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2083,(R (R Z5456 u87 87) u96 96),Z2083,Z2083⟩,⟨(R Z2880 u40 40),(R Z6478 u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3716,(R (R Z7590 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4014 u72 72),(R (R Z7752 u40 40) u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1344,(R (R Z4907 u26 26) u78 78),Z1344,Z1344⟩,⟨Z2276,(R Z5579 u26 26),Z2276,Z2276⟩,⟨(R u63 Z3128 63),(R Z6980 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),(R (R Z4359 u87 87) u120 120),(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5023,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2475 u40 40),(R Z5723 u96 96),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,Z7163,Z3325,Z3325⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4542 u96 96) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1906,(R Z5157 u78 78),Z1906,Z1906⟩,⟨(R Z2670 u20 20),Z6098,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3595,(R Z7292 u82 82),Z3595,Z3595⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4756 u72 72) u78 78),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u42 Z2140 42),(R Z5476 u87 87),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u113 Z2953 113),(R Z6558 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3762,(R Z7642 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4084,(R (R Z7777 u40 40) u104 104),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1401,(R Z4958 u87 87),Z1401,Z1401⟩,⟨Z2313,(R Z5606 u96 96),Z2313,Z2313⟩,⟨Z3196,(R (R Z7018 u40 40) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z452 65),(R Z4392 u26 26),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1762 u106 106),(R (R Z5090 u78 78) u87 87),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2515 49),(R Z5760 u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3432,(R Z7222 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z679,(R Z4610 u120 120),Z679,Z679⟩,⟨Z1941,(R (R Z5418 u26 26) u87 87),Z1941,Z1941⟩,⟨(R u113 Z2738 113),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R Z7361 u83 83),Z3642,Z3642⟩⟩,⟨⟨(R Z1045 u22 22),(R (R (R Z4810 u72 72) u87 87) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2156 42),(R (R Z5505 u87 87) u126 126),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3015 u106 106),(R (R Z6639 u40 40) u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩,⟨Z3823,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R (R Z7705 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R Z1256 u26 26),(R Z4834 u72 72),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2237,(R (R Z5533 u26 26) u96 96),Z2237,Z2237⟩,⟨(R u127 Z3062 127),Z6698,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4160 u78 78),(R (R Z7823 u40 40) u104 104),(R u65 Z238 65)⟩,⟨Z1494,Z4981,Z1494,Z1494⟩,⟨(R u42 Z2355 42),(R Z5653 u96 96),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3253 127),(R Z7107 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4464,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1815,(R (R (R Z5112 u26 26) u78 78) u120 120),Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R Z5814 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3496,(R Z7249 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R Z4706 u126 126),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1976 u104 104),(R (R Z5442 u87 87) u126 126),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2806,Z6414,Z2806,Z2806⟩,⟨Z3683,(R (R Z7468 u40 40) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3978 u72 72) u78 78),Z7733,(R u65 Z30 65)⟩,⟨Z1320,(R (R Z4865 u72 72) u120 120),Z1320,Z1320⟩,⟨(R u42 Z2254 42),(R Z5555 u26 26),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨Z3097,(R Z6921 u83 83),Z3097,Z3097⟩⟩,⟨⟨Z300,(R Z4322 u87 87),(R Z7846 u116 116),Z300⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5007 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2398 u78 78) u126 126),(R Z5707 u126 126),(R (R Z2398 u78 78) u126 126),(R (R Z2398 u78 78) u126 126)⟩,⟨(R u63 Z3271 63),(R (R Z7138 u40 40) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z587 u4 4),(R Z4512 u126 126),(R Z587 u4 4),(R Z587 u4 4)⟩,⟨Z1873,(R (R Z5140 u78 78) u96 96),Z1873,Z1873⟩,⟨(R u49 Z2598 49),Z6050,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4740 u72 72) u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u42 Z2089 42),(R (R (R Z5461 u87 87) u96 96) u120 120),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6498,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3733,(R (R Z7613 u40 40) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4034 u72 72),(R Z7756 u116 116),(R u65 Z70 65)⟩,⟨Z1351,(R Z4911 u78 78),Z1351,Z1351⟩,⟨Z2286,(R (R Z5583 u26 26) u126 126),Z2286,Z2286⟩,⟨(R u127 Z3164 127),Z6993,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4366 u87 87) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5027,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2479 u40 40),(R Z5741 u96 96),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3372,Z7169,Z3372,Z3372⟩⟩,⟨⟨(R u15 Z622 15),(R Z4547 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1918,(R (R Z5162 u78 78) u120 120),Z1918,Z1918⟩,⟨Z2700,Z6132,Z2700,Z2700⟩,⟨Z3613,(R Z7343 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z4764 u72 72) u78 78),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u42 Z2144 42),(R (R Z5480 u87 87) u126 126),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z2965,(R (R Z6576 u40 40) u104 104),Z2965,Z2965⟩,⟨Z3767,(R Z7647 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z194,Z4100,(R (R Z7781 u40 40) u104 104),Z194⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z4963 u87 87) u120 120),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2326,(R Z5614 u120 120),Z2326,Z2326⟩,⟨Z3200,Z7026,Z3200,Z3200⟩⟩,⟨⟨(R u42 Z472 42),(R Z4404 u26 26),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1774,(R (R Z5094 u78 78) u87 87),Z1774,Z1774⟩,⟨(R u113 Z2525 113),(R Z5778 u126 126),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3437,(R (R Z7233 u82 82) u92 92),Z3437,Z3437⟩⟩,⟨⟨Z689,Z4628,Z689,Z689⟩,⟨(R Z1945 u40 40),(R (R Z5422 u26 26) u87 87),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u113 Z2745 113),(R Z6251 u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R (R (R Z7370 u40 40) u83 83) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u86 Z1058 86),(R (R Z4814 u26 26) u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u42 Z2162 42),(R Z5509 u26 26),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u63 Z3019 63),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3830,(R Z7676 u92 92),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3879,(R (R (R Z7715 u40 40) u104 104) u116 116),(R u1 Z18 1)⟩,⟨Z1262,(R (R Z4838 u72 72) u96 96),Z1262,Z1262⟩,⟨Z2242,(R (R Z5538 u26 26) u96 96),Z2242,Z2242⟩,⟨Z3079,Z6891,Z3079,Z3079⟩⟩,⟨⟨Z249,(R Z4172 u78 78),(R (R (R Z7827 u40 40) u104 104) u116 116),Z249⟩,⟨Z1499,Z4987,Z1499,Z1499⟩,⟨(R u42 Z2361 42),(R Z5659 u96 96),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3258 127),(R Z7114 u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4472 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1821,(R Z5117 u78 78),Z1821,Z1821⟩,⟨(R u49 Z2547 49),(R Z5837 u126 126),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3505,(R Z7253 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z747 79),Z4716,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z2002 u40 40),(R Z5446 u87 87),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2815 63),Z6434,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,(R (R Z7472 u40 40) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z35,(R (R Z3996 u26 26) u72 72),(R (R Z7741 u40 40) u104 104),Z35⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R Z4873 u72 72) u120 120),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨(R u42 Z2258 42),(R Z5560 u26 26),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z6971 u92 92),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4328 u87 87) u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5011 u96 96) u126 126),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5713 u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3296 127),(R (R Z7154 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R Z591 u4 4),(R Z4522 u96 96),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1893,(R (R Z5146 u78 78) u96 96),Z1893,Z1893⟩,⟨(R u113 Z2632 113),Z6070,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3561,(R Z7282 u82 82),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z768 15),(R Z4746 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2130 u106 106),(R Z5465 u87 87),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R Z6522 u116 116),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3739,(R (R Z7617 u40 40) u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4044 u72 72),Z7762,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1361,(R Z4919 u78 78),Z1361,Z1361⟩,⟨(R Z2290 u106 106),(R Z5587 u96 96),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3182,Z6999,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z434 65),(R Z4372 u26 26),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1712,Z5045,Z1712,Z1712⟩,⟨(R Z2502 u104 104),(R (R Z5749 u96 96) u126 126),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3392,(R (R Z7177 u82 82) u83 83),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z656 79),Z4568,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1923,(R Z5178 u78 78),Z1923,Z1923⟩,⟨(R u49 Z2707 49),Z6154,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3617,(R Z7347 u83 83),Z3617,Z3617⟩⟩,⟨⟨Z935,(R (R Z4800 u72 72) u87 87),Z935,Z935⟩,⟨(R u42 Z2148 42),(R Z5495 u87 87),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u42 Z2977 42),(R (R Z6604 u40 40) u104 104),(R u42 Z2977 42),(R u42 Z2977 42)⟩,⟨Z3793,(R (R (R Z7653 u40 40) u92 92) u104 104),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4116,(R (R Z7799 u40 40) u104 104),(R u1 Z201 1)⟩,⟨Z1447,(R (R Z4968 u26 26) u96 96),Z1447,Z1447⟩,⟨Z2330,(R Z5622 u120 120),Z2330,Z2330⟩,⟨(R u63 Z3232 63),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z499,(R (R Z4418 u26 26) u126 126),Z499,Z499⟩,⟨Z1788,(R (R (R Z5099 u78 78) u87 87) u120 120),Z1788,Z1788⟩,⟨(R u113 Z2529 113),(R Z5785 u126 126),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3456,(R (R Z7237 u82 82) u92 92),Z3456,Z3456⟩⟩,⟨⟨Z693,(R Z4648 u126 126),Z693,Z693⟩,⟨Z1957,(R (R Z5427 u26 26) u87 87),Z1957,Z1957⟩,⟨Z2756,(R (R (R Z6267 u40 40) u83 83) u104 104),Z2756,Z2756⟩,⟨Z3654,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3654,Z3654⟩⟩,⟨⟨(R u88 (R u86 Z1105 86) 88),(R (R Z4820 u26 26) u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2209,(R Z5513 u26 26),Z2209,Z2209⟩,⟨(R u63 Z3030 63),(R (R Z6648 u40 40) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3847,(R (R Z7685 u92 92) u116 116),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3883,(R Z7720 u116 116),(R u65 Z22 65)⟩,⟨Z1268,(R (R Z4850 u72 72) u96 96),Z1268,Z1268⟩,⟨(R u42 Z2246 42),(R Z5542 u26 26),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3086,Z6897,Z3086,Z3086⟩⟩,⟨⟨Z262,(R Z4184 u78 78),(R (R (R Z7831 u40 40) u104 104) u116 116),Z262⟩,⟨Z1510,(R Z4991 u96 96),Z1510,Z1510⟩,⟨(R u42 Z2365 42),(R Z5669 u120 120),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3263 127),Z7123,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4492,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1843 u4 4) u40 40),(R Z5128 u78 78),(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨(R u113 Z2572 113),(R Z5871 u126 126),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4726 u120 120) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z2025 u104 104),(R Z5452 u87 87),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z6465 u40 40) u92 92) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3708,(R (R (R Z7571 u40 40) u92 92) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4004 u72 72),(R (R Z7748 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R Z1339 u82 82),(R (R Z4901 u72 72) u120 120),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2262,(R (R Z5574 u26 26) u120 120),Z2262,Z2262⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6976 u92 92),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4350 u87 87),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1629,(R Z5018 u120 120),Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5719 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3319,Z7158,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z602 68),(R Z4534 u96 96),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1899,(R Z5153 u78 78),Z1899,Z1899⟩,⟨Z2655,Z6078,Z2655,Z2655⟩,⟨Z3585,(R Z7286 u82 82),Z3585,Z3585⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4750 u72 72) u126 126),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2135,(R (R Z5470 u87 87) u120 120),Z2135,Z2135⟩,⟨(R u113 Z2943 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3758,(R Z7638 u92 92),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4072,(R Z7767 u116 116),(R u65 Z129 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z4954 u87 87),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨(R Z2294 u106 106),(R Z5600 u96 96),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3190,Z7012,Z3190,Z3190⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4377 u26 26) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1751,(R Z5054 u120 120),Z1751,Z1751⟩,⟨(R u49 Z2509 49),Z5755,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z660 79),Z4584,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1931,(R Z5188 u78 78),Z1931,Z1931⟩,⟨(R u113 Z2727 113),(R Z6190 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3632,(R Z7351 u83 83),Z3632,Z3632⟩⟩,⟨⟨Z943,(R (R Z4804 u72 72) u87 87),Z943,Z943⟩,⟨(R u42 Z2152 42),(R Z5501 u87 87),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨Z3006,(R (R Z6632 u40 40) u104 104),Z3006,Z3006⟩,⟨Z3800,(R Z7666 u92 92),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4138 u78 78),Z7803,(R u1 Z213 1)⟩,⟨Z1464,(R Z4973 u26 26),Z1464,Z1464⟩,⟨Z2345,(R Z5640 u120 120),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R Z7052 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z509 u106 106),(R Z4428 u96 96),(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1797,(R (R Z5103 u26 26) u78 78),Z1797,Z1797⟩,⟨(R u113 Z2533 113),Z5794,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3464,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3464,Z3464⟩⟩,⟨⟨Z697,(R Z4684 u120 120),Z697,Z697⟩,⟨Z1968,(R (R Z5432 u87 87) u96 96),Z1968,Z1968⟩,⟨(R Z2775 u22 22),Z6314,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3665,(R (R Z7389 u83 83) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u88 (R u86 Z1117 86) 88),(R (R Z4824 u26 26) u72 72),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2217,(R (R Z5518 u26 26) u120 120),Z2217,Z2217⟩,⟨Z3042,(R (R Z6652 u40 40) u104 104),Z3042,Z3042⟩,⟨Z3860,Z7692,Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3868,(R (R Z7698 u40 40) u104 104),(R u1 Z5 1)⟩,⟨(R Z1153 u24 24),(R Z4830 u72 72),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2231,(R (R Z5529 u26 26) u120 120),Z2231,Z2231⟩,⟨(R u127 Z3056 127),Z6686,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4148 u78 78) u96 96),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u65 Z232 65)⟩,⟨Z1480,(R (R Z4978 u26 26) u126 126),Z1480,Z1480⟩,⟨Z2352,(R Z5650 u120 120),Z2352,Z2352⟩,⟨(R u127 Z3250 127),(R Z7067 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4456,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1812,(R (R Z5109 u26 26) u78 78),Z1812,Z1812⟩,⟨(R u113 Z2540 113),(R Z5810 u126 126),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7246 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z732 15),(R Z4698 u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1973 u104 104),(R Z5439 u87 87),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u86 Z2789 86),Z6406,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3677,Z7444,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3973 u72 72),(R Z7727 u116 116),(R u65 Z27 65)⟩,⟨Z1285,(R (R (R Z4858 u72 72) u96 96) u126 126),Z1285,Z1285⟩,⟨Z2251,(R (R Z5550 u26 26) u126 126),Z2251,Z2251⟩,⟨Z3094,(R (R (R Z6910 u40 40) u82 82) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R Z273 u22 22),(R Z4317 u87 87),Z7839,(R Z273 u22 22)⟩,⟨(R u86 Z1531 86),(R Z5003 u96 96),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2376,Z5700,Z2376,Z2376⟩,⟨(R u63 Z3268 63),Z7133,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z577,(R Z4504 u120 120),Z577,Z577⟩,⟨(R u68 Z1859 68),(R Z5136 u78 78),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u49 Z2595 49),Z5939,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3540,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4737 u26 26) u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u42 Z2084 42),(R (R Z5458 u87 87) u96 96),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6482 u92 92) u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3718,(R (R Z7598 u40 40) u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4018 u72 72),(R (R Z7753 u40 40) u104 104),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1345,(R Z4908 u78 78),Z1345,Z1345⟩,⟨Z2277,(R (R Z5580 u26 26) u126 126),Z2277,Z2277⟩,⟨(R u63 Z3140 63),(R Z6981 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),(R (R Z4360 u87 87) u120 120),(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5024,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2476 u40 40),(R (R Z5724 u96 96) u126 126),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3326,(R Z7164 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z618,(R (R Z4544 u96 96) u120 120),Z618,Z618⟩,⟨Z1911,(R Z5159 u78 78),Z1911,Z1911⟩,⟨(R Z2671 u20 20),(R Z6122 u92 92),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3596,(R (R (R Z7325 u40 40) u83 83) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4757 u72 72) u78 78) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u42 Z2141 42),(R Z5477 u87 87),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u113 Z2955 113),Z6568,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3763,(R Z7644 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4086,(R (R Z7778 u40 40) u104 104),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1404,(R Z4960 u87 87),Z1404,Z1404⟩,⟨Z2316,(R (R Z5607 u96 96) u126 126),Z2316,Z2316⟩,⟨Z3197,(R (R (R Z7019 u40 40) u104 104) u116 116),Z3197,Z3197⟩⟩,⟨⟨Z455,(R Z4398 u26 26),Z455,Z455⟩,⟨(R Z1763 u106 106),(R (R (R Z5091 u78 78) u87 87) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2518 49),Z5775,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,(R (R Z7227 u82 82) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z682,Z4616,Z682,Z682⟩,⟨Z1942,(R (R Z5419 u26 26) u87 87),Z1942,Z1942⟩,⟨(R u113 Z2739 113),(R Z6218 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R (R (R Z7363 u40 40) u83 83) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R Z1046 u22 22),(R (R Z4811 u72 72) u87 87),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2157 42),(R (R Z5506 u87 87) u120 120),(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R (R Z3016 u106 106) u126 126),(R (R Z6640 u40 40) u104 104),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩,⟨Z3826,(R (R (R Z7671 u40 40) u92 92) u104 104),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R (R Z7712 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R Z1257 u26 26),(R (R Z4835 u72 72) u120 120),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2238,(R (R Z5534 u26 26) u96 96),Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R Z6706 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4166 u78 78),(R (R (R Z7824 u40 40) u104 104) u116 116),(R u65 Z239 65)⟩,⟨Z1495,Z4982,Z1495,Z1495⟩,⟨Z2358,(R Z5654 u96 96),Z2358,Z2358⟩,⟨(R u127 Z3254 127),(R Z7108 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4466 u126 126),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1817,(R (R Z5113 u26 26) u78 78),Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R (R Z5815 u120 120) u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3498,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R Z4708 u126 126),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1977,(R (R Z5443 u87 87) u96 96),Z1977,Z1977⟩,⟨(R u63 Z2808 63),(R (R Z6422 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3684,(R (R Z7469 u40 40) u104 104),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3980 u72 72) u78 78),(R (R Z7734 u40 40) u104 104),(R u65 Z31 65)⟩,⟨Z1321,(R Z4866 u72 72),Z1321,Z1321⟩,⟨(R u42 Z2255 42),(R (R Z5556 u26 26) u120 120),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3100,(R (R (R Z6925 u40 40) u83 83) u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z302 15),(R Z4324 u87 87),(R Z7847 u116 116),(R u15 Z302 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5008 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u126 126),(R Z5708 u96 96),(R (R (R Z2399 u78 78) u106 106) u126 126),(R (R (R Z2399 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3272 63),(R (R Z7145 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z588,(R Z4516 u96 96),Z588,Z588⟩,⟨Z1885,(R (R Z5142 u78 78) u96 96),Z1885,Z1885⟩,⟨(R u49 Z2608 49),(R Z6054 u92 92),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3555,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z765 15),(R Z4742 u72 72),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2109,(R (R Z5462 u87 87) u96 96),Z2109,Z2109⟩,⟨Z2912,(R (R Z6506 u40 40) u104 104),Z2912,Z2912⟩,⟨Z3735,(R (R Z7614 u40 40) u104 104),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4036 u72 72),Z7758,Z88⟩,⟨Z1355,(R Z4912 u78 78),Z1355,Z1355⟩,⟨Z2287,(R (R Z5584 u26 26) u120 120),Z2287,Z2287⟩,⟨(R u127 Z3165 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4367 u87 87) u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5028 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2492,(R Z5745 u96 96),Z2492,Z2492⟩,⟨Z3375,(R Z7171 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z630 15),(R Z4548 u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1919,(R Z5163 u78 78),Z1919,Z1919⟩,⟨(R u49 Z2701 49),(R (R Z6142 u40 40) u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3614,(R Z7344 u83 83),Z3614,Z3614⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4766 u72 72) u78 78),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u42 Z2145 42),(R Z5484 u87 87),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u42 Z2968 42),Z6587,(R u42 Z2968 42),(R u42 Z2968 42)⟩,⟨Z3769,(R Z7648 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4104,(R Z7788 u116 116),(R u1 Z195 1)⟩,⟨(R Z1417 u26 26),(R Z4964 u87 87),(R Z1417 u26 26),(R Z1417 u26 26)⟩,⟨Z2327,Z5615,Z2327,Z2327⟩,⟨Z3201,Z7027,Z3201,Z3201⟩⟩,⟨⟨(R u42 Z474 42),(R Z4408 u26 26),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1782,(R (R Z5096 u78 78) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2526 113),(R Z5780 u120 120),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3451,(R (R Z7234 u82 82) u92 92),Z3451,Z3451⟩⟩,⟨⟨Z690,Z4636,Z690,Z690⟩,⟨(R Z1950 u40 40),(R (R Z5423 u26 26) u87 87),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2750,(R Z6255 u83 83),Z2750,Z2750⟩,⟨Z3651,(R (R (R Z7377 u40 40) u83 83) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u86 Z1059 86),(R (R (R Z4815 u26 26) u72 72) u96 96),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2189,(R (R Z5510 u26 26) u96 96),Z2189,Z2189⟩,⟨(R u63 Z3023 63),(R (R Z6645 u40 40) u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨Z3831,(R Z7677 u92 92),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3880,(R (R Z7716 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z1264,(R Z4847 u72 72),Z1264,Z1264⟩,⟨(R u42 Z2243 42),(R (R (R Z5539 u26 26) u96 96) u120 120),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3080,(R (R Z6894 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z251,(R Z4174 u78 78),(R (R Z7828 u40 40) u104 104),Z251⟩,⟨Z1500,(R Z4988 u120 120),Z1500,Z1500⟩,⟨Z2362,(R (R Z5660 u96 96) u120 120),Z2362,Z2362⟩,⟨(R u127 Z3259 127),(R Z7117 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4476,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1826,(R Z5118 u78 78),Z1826,Z1826⟩,⟨(R u49 Z2548 49),Z5858,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3506,(R (R Z7254 u82 82) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z748 79),(R Z4718 u126 126),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2015,(R Z5449 u87 87),Z2015,Z2015⟩,⟨(R u63 Z2824 63),(R Z6438 u116 116),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3699,(R (R Z7473 u40 40) u104 104),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3998 u72 72),Z7743,(R u1 Z40 1)⟩,⟨(R (R Z1336 u82 82) u92 92),(R Z4874 u72 72),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2259,(R (R Z5563 u26 26) u120 120),Z2259,Z2259⟩,⟨(R Z3120 u92 92),(R Z6972 u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4332 u87 87),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5012,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5714 u96 96) u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z7155 u40 40) u104 104) u116 116),(R (R (R Z3316 u96 96) u120 120) u126 126),(R (R (R Z3316 u96 96) u120 120) u126 126)⟩⟩,⟨⟨(R u68 Z593 68),(R Z4524 u96 96),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨Z1894,(R (R (R Z5147 u78 78) u96 96) u126 126),Z1894,Z1894⟩,⟨(R u113 Z2634 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3575,(R Z7283 u82 82),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z791 79),(R Z4747 u72 72),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2131 u106 106),(R Z5467 u87 87),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2927 49),Z6530,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3741,(R Z7633 u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4046 u72 72) u126 126),Z7764,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1364,(R (R Z4920 u78 78) u126 126),Z1364,Z1364⟩,⟨(R Z2291 u106 106),Z5596,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3184,Z7000,Z3184,Z3184⟩⟩,⟨⟨(R u65 Z437 65),(R Z4374 u26 26),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u42 Z1723 42),Z5049,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2503,(R (R Z5750 u96 96) u120 120),Z2503,Z2503⟩,⟨Z3393,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z657 79),Z4572,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1924,(R Z5181 u78 78),Z1924,Z1924⟩,⟨(R u49 Z2713 49),(R Z6158 u116 116),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3618,(R Z7348 u83 83),Z3618,Z3618⟩⟩,⟨⟨(R Z939 u20 20),(R (R Z4801 u72 72) u87 87),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u42 Z2149 42),(R (R Z5498 u87 87) u126 126),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u42 Z2979 42),Z6622,(R u42 Z2979 42),(R u42 Z2979 42)⟩,⟨Z3794,(R (R (R Z7660 u40 40) u92 92) u104 104),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4120 u126 126),(R (R (R Z7800 u40 40) u104 104) u116 116),(R u1 Z206 1)⟩,⟨Z1452,(R Z4969 u26 26),Z1452,Z1452⟩,⟨Z2342,Z5623,Z2342,Z2342⟩,⟨(R u63 Z3233 63),(R Z7047 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4420 u26 26) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1789,(R (R Z5100 u78 78) u87 87),Z1789,Z1789⟩,⟨(R u113 Z2530 113),(R Z5786 u120 120),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3458,(R Z7238 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z694,Z4674,Z694,Z694⟩,⟨Z1958,(R (R (R Z5428 u26 26) u87 87) u120 120),Z1958,Z1958⟩,⟨Z2764,Z6298,Z2764,Z2764⟩,⟨Z3656,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u88 (R u86 Z1106 86) 88),(R (R Z4821 u26 26) u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2211,(R Z5515 u26 26),Z2211,Z2211⟩,⟨(R u63 Z3031 63),(R (R Z6649 u40 40) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3854,(R Z7687 u92 92),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3884,Z7722,(R u65 Z23 65)⟩,⟨Z1273,(R (R Z4851 u72 72) u96 96),Z1273,Z1273⟩,⟨Z2247,(R Z5543 u26 26),Z2247,Z2247⟩,⟨Z3087,Z6900,Z3087,Z3087⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4186 u78 78) u126 126),(R (R Z7832 u40 40) u104 104),(R Z268 u22 22)⟩,⟨Z1516,Z4993,Z1516,Z1516⟩,⟨(R u42 Z2366 42),(R Z5671 u126 126),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3264,Z7127,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),Z4494,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1844 u4 4) u40 40),(R Z5129 u78 78),(R (R Z1844 u4 4) u40 40),(R (R Z1844 u4 4) u40 40)⟩,⟨(R u113 Z2573 113),(R (R Z5872 u120 120) u126 126),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3522,(R Z7259 u82 82),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4728 u120 120) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2027 u104 104),(R (R Z5453 u87 87) u126 126),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R (R Z2855 u87 87) u120 120),(R (R (R Z6466 u40 40) u92 92) u104 104),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3710,Z7578,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4006 u72 72) u96 96),(R (R Z7749 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R (R Z4902 u72 72) u120 120) u126 126),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2273,(R (R Z5576 u26 26) u126 126),Z2273,Z2273⟩,⟨Z3124,(R Z6977 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4356 u87 87),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1630 u24 24),Z5019,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5720 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3320,Z7159,Z3320,Z3320⟩⟩,⟨⟨Z604,(R Z4536 u96 96),Z604,Z604⟩,⟨Z1900,(R (R Z5154 u78 78) u120 120),Z1900,Z1900⟩,⟨Z2659,Z6082,Z2659,Z2659⟩,⟨Z3589,(R Z7289 u82 82),Z3589,Z3589⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4753 u72 72) u78 78) u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u42 Z2137 42),(R Z5471 u87 87),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u113 Z2946 113),(R (R Z6544 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3759,(R Z7639 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4076,(R (R Z7769 u40 40) u104 104),(R u84 (R u68 Z175 68) 84)⟩,⟨(R Z1390 u92 92),(R (R Z4955 u87 87) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2295,(R Z5603 u96 96),Z2295,Z2295⟩,⟨Z3192,Z7014,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4378 u26 26) u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1759 u106 106),(R Z5056 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2510 49),Z5757,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z7197 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R Z669 u78 78),(R Z4587 u126 126),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1932,(R (R Z5189 u78 78) u126 126),Z1932,Z1932⟩,⟨(R u113 Z2731 113),(R Z6194 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3633,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3633,Z3633⟩⟩,⟨⟨Z1023,(R (R Z4807 u72 72) u87 87),Z1023,Z1023⟩,⟨(R u42 Z2153 42),(R (R Z5502 u87 87) u126 126),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6634 u40 40) u104 104),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,⟨Z3810,(R (R (R Z7667 u40 40) u92 92) u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4140 u78 78),Z7811,(R u65 Z221 65)⟩,⟨Z1465,(R Z4974 u26 26),Z1465,Z1465⟩,⟨Z2347,(R Z5644 u120 120),Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z7058 u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4432,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1799,(R (R (R Z5104 u26 26) u78 78) u96 96),Z1799,Z1799⟩,⟨(R u113 Z2534 113),Z5803,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7242 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),Z4688,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1969,(R Z5433 u87 87),Z1969,Z1969⟩,⟨(R Z2776 u22 22),(R (R Z6322 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3668,(R Z7390 u83 83),Z3668,Z3668⟩⟩,⟨⟨(R u88 (R u86 Z1118 86) 88),(R (R (R Z4825 u26 26) u72 72) u126 126),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2218,(R Z5519 u26 26),Z2218,Z2218⟩,⟨(R u127 Z3045 127),Z6658,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨Z3861,Z7693,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3873,Z7701,(R u1 Z6 1)⟩,⟨(R Z1154 u24 24),(R Z4832 u72 72),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2235,(R (R Z5531 u26 26) u126 126),Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R Z6690 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4152 u78 78),(R (R Z7821 u40 40) u104 104),(R u65 Z233 65)⟩,⟨Z1490,Z4979,Z1490,Z1490⟩,⟨(R u42 Z2353 42),(R (R Z5651 u120 120) u126 126),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u127 Z3251 127),(R (R Z7075 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4458 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1813,(R (R Z5110 u26 26) u78 78),Z1813,Z1813⟩,⟨Z2541,Z5812,Z2541,Z2541⟩,⟨Z3493,(R Z7247 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z735 15),(R Z4700 u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1974 u104 104),(R (R Z5440 u87 87) u120 120),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u86 Z2798 86),Z6407,(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3680,(R (R Z7446 u40 40) u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3975 u72 72),(R Z7730 u116 116),(R u65 Z28 65)⟩,⟨Z1286,(R Z4859 u72 72),Z1286,Z1286⟩,⟨Z2252,(R Z5551 u26 26),Z2252,Z2252⟩,⟨Z3095,(R Z6912 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u86 Z283 86),(R Z4319 u87 87),(R Z7841 u116 116),(R u86 Z283 86)⟩,⟨(R (R (R Z1549 u78 78) u96 96) u126 126),(R Z5004 u96 96),(R (R (R Z1549 u78 78) u96 96) u126 126),(R (R (R Z1549 u78 78) u96 96) u126 126)⟩,⟨(R (R Z2395 u106 106) u126 126),(R Z5704 u126 126),(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨(R u63 Z3269 63),(R Z7134 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z581,Z4508,Z581,Z581⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5138 u78 78) u96 96),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2596 49),Z6030,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3542,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z762 15),(R Z4738 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u42 Z2086 42),(R (R Z5459 u87 87) u96 96),(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6490 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3719,(R (R Z7605 u40 40) u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u72 72),Z7754,(R u65 Z66 65)⟩,⟨Z1349,(R Z4909 u78 78),Z1349,Z1349⟩,⟨Z2278,(R (R Z5581 u26 26) u120 120),Z2278,Z2278⟩,⟨(R u127 Z3162 127),(R (R Z6985 u40 40) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z406,(R Z4364 u87 87),Z406,Z406⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5025,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2477,(R Z5730 u96 96),Z2477,Z2477⟩,⟨Z3327,Z7165,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z620 15),(R Z4545 u96 96),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1912,(R Z5160 u78 78),Z1912,Z1912⟩,⟨(R Z2672 u20 20),Z6126,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3601,(R (R Z7332 u83 83) u92 92),Z3601,Z3601⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R (R Z4758 u72 72) u78 78),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u42 Z2142 42),(R (R Z5478 u87 87) u120 120),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u113 Z2956 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3764,(R (R (R Z7645 u40 40) u92 92) u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4092,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1413,(R Z4961 u87 87),Z1413,Z1413⟩,⟨Z2318,Z5608,Z2318,Z2318⟩,⟨Z3198,(R (R Z7020 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z459,(R Z4400 u26 26),Z459,Z459⟩,⟨Z1765,(R (R Z5092 u78 78) u87 87),Z1765,Z1765⟩,⟨(R u49 Z2521 49),(R Z5776 u120 120),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3434,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z685,(R Z4618 u126 126),Z685,Z685⟩,⟨Z1943,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1943,Z1943⟩,⟨(R u113 Z2743 113),(R (R Z6222 u82 82) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,(R Z7365 u83 83),Z3645,Z3645⟩⟩,⟨⟨(R Z1048 u22 22),(R (R (R Z4812 u72 72) u87 87) u126 126),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2158 42),(R (R (R Z5507 u87 87) u120 120) u126 126),(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R (R Z3017 u106 106) u126 126),(R (R (R Z6642 u40 40) u104 104) u116 116),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩,⟨Z3828,(R (R (R Z7672 u40 40) u92 92) u104 104),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R (R Z7713 u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R Z1259 u26 26),(R Z4836 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2240,(R (R Z5536 u26 26) u96 96),Z2240,Z2240⟩,⟨Z3071,(R Z6884 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z244,(R Z4168 u78 78),(R (R Z7825 u40 40) u104 104),Z244⟩,⟨Z1496,Z4983,Z1496,Z1496⟩,⟨(R u42 Z2359 42),(R Z5655 u96 96),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u127 Z3256 127),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4468 u126 126),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1818,(R (R (R Z5114 u26 26) u78 78) u126 126),Z1818,Z1818⟩,⟨(R u49 Z2545 49),(R Z5816 u126 126),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3500,(R Z7251 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),(R Z4710 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1989,(R Z5444 u87 87),Z1989,Z1989⟩,⟨(R u63 Z2811 63),(R (R Z6423 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3686,(R (R Z7470 u40 40) u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3992 u72 72) u87 87),Z7735,(R u65 Z32 65)⟩,⟨Z1324,(R (R Z4867 u72 72) u126 126),Z1324,Z1324⟩,⟨(R u42 Z2256 42),(R Z5557 u26 26),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3109,(R (R Z6939 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4326 u87 87) u96 96),Z7851,(R u15 Z305 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5009 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u126 126),(R Z5709 u96 96),(R (R (R Z2400 u78 78) u106 106) u126 126),(R (R (R Z2400 u78 78) u106 106) u126 126)⟩,⟨(R u63 Z3273 63),(R (R Z7152 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4518 u96 96),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1886,(R (R Z5144 u78 78) u96 96),Z1886,Z1886⟩,⟨(R u49 Z2609 49),Z6062,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3557,(R Z7278 u82 82),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z766 15),(R Z4743 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2122,(R (R (R Z5463 u87 87) u96 96) u126 126),Z2122,Z2122⟩,⟨(R u49 Z2914 49),(R (R Z6507 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3737,(R (R (R Z7615 u40 40) u104 104) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4038 u72 72) u120 120),Z7759,(R u1 Z102 1)⟩,⟨Z1356,(R Z4915 u78 78),Z1356,Z1356⟩,⟨Z2288,(R (R (R Z5585 u26 26) u120 120) u126 126),Z2288,Z2288⟩,⟨(R u127 Z3166 127),Z6995,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4368 u87 87) u126 126),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5034,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2493,(R (R Z5747 u96 96) u120 120),Z2493,Z2493⟩,⟨Z3378,(R (R Z7175 u82 82) u83 83),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4550 u96 96) u126 126),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1920,(R (R Z5164 u78 78) u126 126),Z1920,Z1920⟩,⟨(R u49 Z2705 49),(R (R Z6143 u40 40) u104 104),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3615,(R Z7345 u83 83),Z3615,Z3615⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R (R Z4767 u72 72) u78 78) u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u42 Z2146 42),(R Z5486 u87 87),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u42 Z2971 42),(R (R Z6602 u40 40) u104 104),(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3773,(R Z7650 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4108,(R (R Z7797 u40 40) u104 104),(R u1 Z199 1)⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z4965 u87 87) u126 126),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2328,(R Z5616 u126 126),Z2328,Z2328⟩,⟨Z3202,Z7032,Z3202,Z3202⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4410 u26 26) u120 120),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1786,(R (R Z5097 u78 78) u87 87),Z1786,Z1786⟩,⟨(R u113 Z2527 113),(R Z5783 u120 120),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3452,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3452,Z3452⟩⟩,⟨⟨Z691,(R Z4638 u120 120),Z691,Z691⟩,⟨Z1955,(R (R Z5425 u26 26) u87 87),Z1955,Z1955⟩,⟨Z2753,(R (R (R Z6265 u40 40) u83 83) u104 104),Z2753,Z2753⟩,⟨Z3652,(R (R (R Z7378 u40 40) u83 83) u104 104),Z3652,Z3652⟩⟩,⟨⟨(R Z1075 u87 87),(R (R Z4816 u26 26) u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2191,(R Z5511 u26 26),Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R (R Z6646 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3832,(R Z7683 u92 92),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R (R Z7717 u40 40) u104 104),(R u65 Z20 65)⟩,⟨Z1265,(R (R Z4848 u72 72) u126 126),Z1265,Z1265⟩,⟨(R u42 Z2244 42),(R (R Z5540 u26 26) u96 96),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3084,Z6895,Z3084,Z3084⟩⟩,⟨⟨Z258,(R Z4176 u78 78),(R (R Z7829 u40 40) u104 104),Z258⟩,⟨Z1503,Z4989,Z1503,Z1503⟩,⟨Z2363,(R Z5661 u96 96),Z2363,Z2363⟩,⟨(R u127 Z3260 127),Z7118,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4480,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1832,(R Z5125 u78 78),Z1832,Z1832⟩,⟨(R u49 Z2550 49),(R Z5865 u126 126),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3517,(R Z7255 u82 82),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z749 79),(R Z4720 u126 126),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2016,(R Z5450 u87 87),Z2016,Z2016⟩,⟨(R u63 Z2826 63),(R Z6450 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3701,Z7479,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4000 u72 72),Z7744,(R u1 Z41 1)⟩,⟨(R Z1337 u92 92),(R (R Z4893 u72 72) u126 126),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2260,(R (R Z5565 u26 26) u126 126),Z2260,Z2260⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6974 u92 92),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4340 u87 87),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1619,Z5015,Z1619,Z1619⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5715 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,(R (R Z7156 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z595,(R Z4530 u96 96),Z595,Z595⟩,⟨Z1896,(R Z5148 u78 78),Z1896,Z1896⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6075 u40 40) u104 104),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3581,(R (R Z7284 u82 82) u116 116),Z3581,Z3581⟩⟩,⟨⟨(R (R (R Z810 u72 72) u78 78) u96 96),(R (R Z4748 u72 72) u120 120),(R (R (R Z810 u72 72) u78 78) u96 96),(R (R (R Z810 u72 72) u78 78) u96 96)⟩,⟨(R Z2133 u106 106),(R Z5468 u87 87),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2932 49),(R (R Z6541 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3746,(R (R (R Z7636 u40 40) u92 92) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4048 u72 72) u126 126),Z7765,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1366,(R (R Z4952 u26 26) u87 87),Z1366,Z1366⟩,⟨(R Z2292 u106 106),(R Z5598 u96 96),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3186,(R (R Z7002 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u65 Z440 65),(R Z4375 u26 26),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1735,(R Z5051 u120 120),Z1735,Z1735⟩,⟨(R Z2504 u104 104),(R (R (R Z5751 u96 96) u120 120) u126 126),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3394,(R (R Z7183 u82 82) u83 83),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z658 79),Z4576,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1929,(R Z5183 u78 78),Z1929,Z1929⟩,⟨(R u49 Z2718 49),Z6162,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3619,(R Z7349 u83 83),Z3619,Z3619⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z4802 u72 72) u87 87) u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z2150 42),(R Z5499 u87 87),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R Z2987 u26 26),(R (R Z6630 u40 40) u104 104),(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3797,(R Z7663 u92 92),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4130 u78 78) u87 87),(R (R Z7801 u40 40) u104 104),(R u1 Z211 1)⟩,⟨Z1455,(R Z4970 u26 26),Z1455,Z1455⟩,⟨Z2343,(R Z5624 u126 126),Z2343,Z2343⟩,⟨(R u63 Z3234 63),(R Z7048 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4424,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1791,(R (R (R Z5101 u78 78) u87 87) u126 126),Z1791,Z1791⟩,⟨(R u113 Z2531 113),(R (R Z5787 u120 120) u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3460,(R Z7239 u82 82),Z3460,Z3460⟩⟩,⟨⟨Z695,Z4676,Z695,Z695⟩,⟨Z1959,(R (R Z5429 u26 26) u87 87),Z1959,Z1959⟩,⟨Z2765,(R Z6302 u92 92),Z2765,Z2765⟩,⟨Z3658,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3658,Z3658⟩⟩,⟨⟨(R u86 Z1111 86),(R (R Z4822 u26 26) u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2212,(R Z5516 u26 26),Z2212,Z2212⟩,⟨(R u63 Z3036 63),(R (R Z6650 u40 40) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3857,(R (R Z7690 u40 40) u104 104),Z3857,Z3857⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3885,Z7723,(R u65 Z24 65)⟩,⟨Z1274,(R (R Z4855 u72 72) u96 96),Z1274,Z1274⟩,⟨Z2248,(R Z5546 u26 26),Z2248,Z2248⟩,⟨Z3088,(R Z6906 u82 82),Z3088,Z3088⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4188 u78 78) u126 126),Z7833,(R Z270 u22 22)⟩,⟨(R (R Z1521 u22 22) u26 26),Z5000,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u42 Z2367 42),Z5678,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3265 63),(R (R Z7130 u40 40) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z562,Z4498,Z562,Z562⟩,⟨Z1846,(R Z5130 u78 78),Z1846,Z1846⟩,⟨(R u113 Z2575 113),Z5883,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3524,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z757 79),(R Z4732 u126 126),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z2028 u104 104),(R (R Z5454 u87 87) u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2860,(R Z6470 u92 92),Z2860,Z2860⟩,⟨Z3713,Z7584,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4008 u72 72) u96 96),(R (R Z7750 u40 40) u104 104),(R u1 Z45 1)⟩,⟨Z1341,(R (R Z4903 u72 72) u126 126),Z1341,Z1341⟩,⟨Z2274,(R Z5577 u26 26),Z2274,Z2274⟩,⟨(R u63 Z3125 63),(R Z6978 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),(R (R Z4357 u87 87) u120 120),(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨(R Z1631 u24 24),(R Z5020 u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5721 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3321,(R Z7160 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z606 68),(R Z4538 u96 96),(R u68 Z606 68),(R u68 Z606 68)⟩,⟨Z1901,(R Z5155 u78 78),Z1901,Z1901⟩,⟨Z2664,Z6086,Z2664,Z2664⟩,⟨Z3591,(R (R Z7290 u82 82) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z4754 u26 26) u72 72) u78 78),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u42 Z2138 42),(R (R Z5472 u87 87) u126 126),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u113 Z2947 113),Z6548,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3760,(R (R Z7640 u92 92) u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u68 Z176 68),(R Z4078 u96 96),Z7770,(R u68 Z176 68)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z4956 u87 87),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2300,(R Z5604 u96 96),Z2300,Z2300⟩,⟨Z3194,(R (R Z7016 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4379 u26 26) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1760 u106 106),(R (R (R Z5088 u26 26) u78 78) u87 87),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2511 49),(R Z5758 u120 120),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3417,(R Z7216 u82 82),Z3417,Z3417⟩⟩,⟨⟨Z676,(R Z4588 u126 126),Z676,Z676⟩,⟨Z1933,(R (R (R Z5191 u78 78) u120 120) u126 126),Z1933,Z1933⟩,⟨(R u113 Z2732 113),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R Z7356 u83 83),Z3639,Z3639⟩⟩,⟨⟨Z1037,(R (R Z4808 u72 72) u87 87),Z1037,Z1037⟩,⟨(R u42 Z2154 42),(R (R Z5503 u87 87) u120 120),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3013 u126 126),(R (R Z6635 u40 40) u104 104),(R Z3013 u126 126),(R Z3013 u126 126)⟩,⟨Z3813,(R (R (R Z7668 u40 40) u92 92) u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4142 u78 78),Z7813,(R u65 Z225 65)⟩,⟨Z1470,(R Z4975 u26 26),Z1470,Z1470⟩,⟨Z2348,Z5645,Z2348,Z2348⟩,⟨(R u63 Z3247 63),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4440,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1800,(R (R Z5105 u26 26) u78 78),Z1800,Z1800⟩,⟨(R u113 Z2535 113),Z5805,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z7243 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z4690 u126 126),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1970,(R Z5434 u87 87),Z1970,Z1970⟩,⟨(R Z2777 u22 22),(R (R Z6323 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3670,(R Z7391 u83 83),Z3670,Z3670⟩⟩,⟨⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4827 u72 72) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2219,(R (R Z5520 u26 26) u126 126),Z2219,Z2219⟩,⟨(R u127 Z3049 127),Z6670,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z3863,(R Z7694 u116 116),Z3863,Z3863⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31661 ok31661)
