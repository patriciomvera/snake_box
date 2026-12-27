import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 7453250299084138692628) (lf 57349)) (node (lf 7046766601) (lf 819750793317302288) (lf 7453367412465659838520) (lf 7046766601)) (node (lf 99740291179273090748661770) (lf 900822185693216826) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 1004418179583852624) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624254603) (lf 3482023) (lf 81371108933652) (lf 13624254603)) (node (lf 3825623077) (lf 6420223628153316507676) (lf 891820485607211076) (lf 3825623077)) (node (lf 5436416017) (lf 9298276015816687157320) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028069) (lf 120952453365768) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3691175943) (lf 837761900606865448) (lf 936857579513495588) (lf 3691175943)) (node (lf 1116998273120780456) (lf 8855220874082240544808) (lf 1098992666073038928) (lf 1116998273120780456)) (node (lf 5973401685) (lf 122604942032908) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 111057654333448) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 188431) (lf 1135012667535679552) (lf 828755795830571050) (lf 188431)) (node (lf 1614019) (lf 9150422825756193669166) (lf 1614019) (lf 1614019)) (node (lf 876645) (lf 1004423674323501094) (lf 876645) (lf 876645)) (node (lf 3326211) (lf 828739304498331660) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1138823) (lf 3293515) (lf 6936804515414115024916) (lf 1138823)) (node (lf 102816082649227) (lf 1080963973643681808) (lf 936849884542795832) (lf 102816082649227)) (node (lf 59928551710733) (lf 8043681241621995257920) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449927759) (lf 122610311299164) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537246853) (lf 3506557) (lf 91265370996772) (lf 10537246853)) (node (lf 7852236837) (lf 7895990175650529263644) (lf 945863680867319876) (lf 7852236837)) (node (lf 102158438020456222141603906) (lf 963883575726997582) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 1098971775351734280) (lf 16577880247) (lf 16577880247))) (node (node (lf 12349259924) (lf 900827139535339566) (lf 115454627168292) (lf 12349259924)) (node (lf 7010609527555859234970) (lf 9150422822457658785832) (lf 1098999263142838360) (lf 7010609527555859234970)) (node (lf 121510733439179) (lf 1004406080929234964) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056891) (lf 134148204068872) (lf 1056891) (lf 1056891))) (node (node (lf 4362346525) (lf 131954482479180) (lf 7674692309255023198258) (lf 4362346525)) (node (lf 43435608825863) (lf 95663149383726) (lf 43435608825863) (lf 43435608825863)) (node (lf 1990851) (lf 1004418177570586674) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 891789699013197836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 7305793440084505690132) (lf 2483200005)) (node (lf 855780147877691534) (lf 981890277923356688) (lf 882808886963765308) (lf 855780147877691534)) (node (lf 61028197556295) (lf 1080969471202066496) (lf 61028197556295) (lf 61028197556295)) (node (lf 8657969257) (lf 936825693675814920) (lf 8657969257) (lf 8657969257))) (node (node (lf 1140957193) (lf 105564055535632) (lf 97862440861732) (lf 1140957193)) (node (lf 101717107957911) (lf 864776895999770652) (lf 936857581124190278) (lf 101717107957911)) (node (lf 48933972369429) (lf 9298276037806919712880) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643491687329514818043960) (lf 936849882931986440) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 14698373275) (lf 1080963977066709046) (lf 7748434242956652068902) (lf 14698373275)) (node (lf 12953559227) (lf 8855337967672552390696) (lf 12953559227) (lf 12953559227)) (node (lf 68725718605909) (lf 122608700391460) (lf 68725718605909) (lf 68725718605909)) (node (lf 2023663) (lf 747674506507878412) (lf 2023663) (lf 2023663))) (node (node (lf 1368103) (lf 1080983768276009050) (lf 8117459203021131530290) (lf 1368103)) (node (lf 44535120453701) (lf 9298239972726016966702) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 122608163815484) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 990868890010189836) (lf 3227943) (lf 3227943)))) (node (node (node (lf 40133315338247) (lf 3162467) (lf 8117477200926966628372) (lf 40133315338247)) (node (lf 1369155862459121680) (lf 138546787221520) (lf 9002947960054632546364) (lf 1369155862459121680)) (node (lf 1712209) (lf 7896134315027861192776) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 81369766199304) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013723795) (lf 138551552344080) (lf 936852081955274788) (lf 12013723795)) (node (lf 66524816023607) (lf 981870486714220572) (lf 9002947967751213940810) (lf 66524816023607)) (node (lf 64327135043605) (lf 108864469516296) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255135803) (lf 891820483057057800) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914654638229) (lf 900827140743299136) (lf 909818391173873702) (lf 103914654638229)) (node (lf 1564859) (lf 8043744278822639026216) (lf 1564859) (lf 1564859)) (node (lf 138553297944732) (lf 860285396503117862) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056833) (lf 7231925394598193938444) (lf 1056833) (lf 1056833))) (node (node (lf 31338833174565) (lf 1080949679992307728) (lf 945853785262669874) (lf 31338833174565)) (node (lf 48933703852041) (lf 9150485880549023481910) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500509225) (lf 1004423676470984774) (lf 66527500509225) (lf 66527500509225)) (node (lf 3408183) (lf 891794094777729044) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548869) (lf 3293509) (lf 765693307761541140) (lf 548869)) (node (lf 1384614) (lf 95662612267024) (lf 8117450199120411656248) (lf 1384614)) (node (lf 1053955576127045770) (lf 1080966172667117626) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930667) (lf 122609506025552) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624369291) (lf 3375481) (lf 9003001981259928535060) (lf 13624369291)) (node (lf 4094058517) (lf 7379454319987958022172) (lf 909834882774548548) (lf 4094058517)) (node (lf 132505178595529) (lf 1135020364117164108) (lf 132505178595529) (lf 132505178595529)) (node (lf 136355885498596) (lf 828753594659684360) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1499287) (lf 900827139132686376) (lf 1098987168514752548) (lf 1499287)) (node (lf 67623924883483) (lf 7084369471799921393704) (lf 114356457898064) (lf 67623924883483)) (node (lf 66526426882121) (lf 1004406080392364044) (lf 66526426882121) (lf 66526426882121)) (node (lf 139105067245757) (lf 114356189265928) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1319055) (lf 109956800512035) (lf 882798992432857130) (lf 1319055)) (node (lf 1613893) (lf 7600923345159537033262) (lf 1613893) (lf 1613893)) (node (lf 106994141370981130044981282) (lf 122606687453222) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227913) (lf 846753702739410956) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335435) (lf 3359055) (lf 828743702544842772) (lf 1335435)) (node (lf 1540266) (lf 900822184887795728) (lf 8117513249515194957880) (lf 1540266)) (node (lf 59929625501773) (lf 927847081589702720) (lf 59929625501773) (lf 59929625501773)) (node (lf 16175194319) (lf 14966161512) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3506559) (lf 1098969576328445988) (lf 5301739535)) (node (lf 11363716799950966112292) (lf 7084369465202851627036) (lf 107759119564868) (lf 11363716799950966112292)) (node (lf 102158438020456222074355730) (lf 1117010363385823316) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 891810587452260360) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3959660571) (lf 981880387217866798) (lf 120952453791780) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 7600923341861002149928) (lf 120953527664732) (lf 9224227823600260169882)) (node (lf 120410684874907) (lf 1004423673115541524) (lf 120410684874907) (lf 120410684874907)) (node (lf 1007727) (lf 6567707499954620760076) (lf 1007727) (lf 1007727))) (node (node (lf 532513) (lf 113262784577614) (lf 9002857882564526833714) (lf 532513)) (node (lf 98530627489893313900199942) (lf 1135002771931103278) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315726437) (lf 122607492726834) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 8117477196528920117260) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221601413) (lf 3277145) (lf 882786896731209748) (lf 13221601413)) (node (lf 8781505959233624260750) (lf 109956263641104) (lf 9002893916859104002108) (lf 8781505959233624260750)) (node (lf 114912858300615) (lf 9150548936441364922432) (lf 114912858300615) (lf 114912858300615)) (node (lf 17181843694) (lf 1098955282677071880) (lf 17181843694) (lf 17181843694))) (node (node (lf 82209907356971112272592904) (lf 113260637044752) (lf 1098976173398310948) (lf 82209907356971112272592904)) (node (lf 100617327796375) (lf 900805692481929244) (lf 108858631192646) (lf 100617327796375)) (node (lf 64327135158341) (lf 122604941836296) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956283577) (lf 101162317971464) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 51131384569877) (lf 864793393975787578) (lf 828753596807315494) (lf 51131384569877)) (node (lf 16980091067) (lf 92364614500392) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 115461539381284) (lf 6241820749) (lf 6241820749)) (node (lf 1958079) (lf 846753699786424332) (lf 1958079) (lf 1958079))) (node (node (lf 96218610196615) (lf 1135039058432458864) (lf 7748542335944778924082) (lf 96218610196615)) (node (lf 57729796874311) (lf 8855274924974350483510) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911047) (lf 1004413780731969604) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 990868890815528972) (lf 3195179) (lf 3195179)))) (node (node (node (lf 79791760605864921497911300) (lf 3342691) (lf 936830092259754004) (lf 79791760605864921497911300)) (node (lf 7718002739) (lf 117653516222480) (lf 103361073053756) (lf 7718002739)) (node (lf 5436465225) (lf 963880277192114248) (lf 5436465225) (lf 5436465225)) (node (lf 16846315699) (lf 1098959680723648520) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161436819) (lf 878301993364799516) (lf 103361341259812) (lf 14161436819)) (node (lf 8120639529) (lf 9298140883638609985564) (lf 111057654448202) (lf 8120639529)) (node (lf 1761367) (lf 115461539381256) (lf 1761367) (lf 1761367)) (node (lf 16980598971) (lf 990899676335603720) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914386137229) (lf 927848738507571264) (lf 990883183661350950) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 9150666016837537234984) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827035) (lf 882810541465698342) (lf 1827035) (lf 1827035)) (node (lf 17249018097) (lf 801717705391882252) (lf 17249018097) (lf 17249018097))) (node (node (lf 7046766631) (lf 819747494782369808) (lf 97863783350322) (lf 7046766631)) (node (lf 114912455614661) (lf 1135007169977614390) (lf 114912455614661) (lf 114912455614661)) (node (lf 108807751456828358694338600) (lf 122608834936902) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3359035) (lf 81369766330388) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 7453286327881157722132) (lf 155659)) (node (lf 1400875) (lf 1116988373152940048) (lf 891813887195267128) (lf 1400875)) (node (lf 51132727140427) (lf 8855401027962940342330) (lf 51132727140427) (lf 51132727140427)) (node (lf 13429788193594314408036) (lf 122609640243282) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 42332338626571) (lf 3506553) (lf 765703198936973348) (lf 42332338626571)) (node (lf 7852154901) (lf 8855193845887406506012) (lf 9002920942854914785348) (lf 7852154901)) (node (lf 16107839694) (lf 138546787287116) (lf 16107839694) (lf 16107839694)) (node (lf 8121147479) (lf 91266444738568) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159239) (lf 1080956280485314600) (lf 111057922768932) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 8855256902879259574312) (lf 115455700959314) (lf 94905178124558541550600218)) (node (lf 12691900403601495457864) (lf 122604942458892) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 141304224522429) (lf 1098993765584617480) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269903) (lf 1080973874818842696) (lf 1098971775352274986) (lf 1269903)) (node (lf 97926681115941660810297348) (lf 9150449847353957941294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876163) (lf 1004423674591936554) (lf 1876163) (lf 1876163)) (node (lf 3244301) (lf 7674728317161321299980) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1089541) (lf 3211601) (lf 7453331363877431509012) (lf 1089541)) (node (lf 1540236) (lf 1080966172666970128) (lf 101162318233656) (lf 1540236)) (node (lf 51132458639373) (lf 1080969471202000960) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 666609712007053320) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706443) (lf 92369915805712) (lf 1098971775351734308) (lf 13892706443)) (node (lf 1499191) (lf 7084387479601361141788) (lf 990899677409542212) (lf 1499191)) (node (lf 1089990970954113218) (lf 1135026961187029076) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 66528306077785) (lf 97862440861704) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537361555) (lf 1135002774548742190) (lf 120953259130916) (lf 10537361555)) (node (lf 68723839311931) (lf 8855301938875533361192) (lf 68723839311931) (lf 68723839311931)) (node (lf 9224371956933029609626) (lf 105014500835364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 7305577262904345001996) (lf 2105591) (lf 2105591))) (node (node (lf 303139) (lf 117660831105108) (lf 882803389405626418) (lf 303139)) (node (lf 127007486189767) (lf 963865983540953134) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 7748569336651822268428) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 9002893894868871446548) (lf 2617319431)) (node (lf 4362461201) (lf 981894675969933328) (lf 909830484728037436) (lf 4362461201)) (node (lf 114912858267791) (lf 9298239982621621616704) (lf 114912858267791) (lf 114912858267791)) (node (lf 17181843664) (lf 801722100888010760) (lf 17181843664) (lf 17181843664))) (node (node (lf 5570224147) (lf 117658683621392) (lf 909828284765110308) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 9298059818845317169180) (lf 990900776921169990) (lf 9076653869361651925142)) (node (lf 64327672078421) (lf 105014500835336) (lf 64327672078421) (lf 64327672078421)) (node (lf 136905708437688) (lf 909830483788398600) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 85837127663781805736280076) (lf 927848738104918074) (lf 846767996659007526) (lf 85837127663781805736280076)) (node (lf 139101174472861) (lf 1134999473396219944) (lf 139101174472861) (lf 139101174472861)) (node (lf 6241755165) (lf 120959097602084) (lf 6241755165) (lf 6241755165)) (node (lf 8658067569) (lf 76971719819276) (lf 8658067569) (lf 8658067569))) (node (node (lf 127005875364007) (lf 819740897712504848) (lf 7748569357542543196210) (lf 127005875364007)) (node (lf 57729259986953) (lf 864791189650931766) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 107764958167108) (lf 15503777959) (lf 15503777959)) (node (lf 3522863) (lf 1098955282677825548) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1138699) (lf 3309929) (lf 9002947938064399990804) (lf 1138699)) (node (lf 102816619585683) (lf 138546787287056) (lf 9003002003250161090620) (lf 102816619585683)) (node (lf 5436465169) (lf 8043744296414825070664) (lf 5436465169) (lf 5436465169)) (node (lf 8121131123) (lf 101158828146696) (lf 8121131123) (lf 8121131123))) (node (node (lf 5704491029) (lf 107212853313564) (lf 936856480001851428) (lf 5704491029)) (node (lf 136902151184567) (lf 6715398561528040243240) (lf 990902975944425546) (lf 136902151184567)) (node (lf 12618104419557713788950) (lf 122610311200776) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16846250171) (lf 909835981346619400) (lf 16846250171) (lf 16846250171))) (node (node (lf 6936696433977169445004) (lf 963877535526600768) (lf 9003001991155533185062) (lf 6936696433977169445004)) (node (lf 1153027620231151800) (lf 8855256906177794457646) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657805401) (lf 909832139229970470) (lf 8657805401) (lf 8657805401)) (node (lf 3162371) (lf 9002812825677532119052) (lf 3162371) (lf 3162371))) (node (node (lf 3825541157) (lf 92364077334544) (lf 9003001997752602951730) (lf 3825541157)) (node (lf 13490503876) (lf 9298239977124063477814) (lf 13490503876) (lf 13490503876)) (node (lf 7449976939) (lf 1004418179181199434) (lf 7449976939) (lf 7449976939)) (node (lf 3522875) (lf 1098959680723779604) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 8117369114535909539860) (lf 1138821)) (node (lf 11745452171) (lf 900819985864507408) (lf 909828285704781880) (lf 11745452171)) (node (lf 59928551710789) (lf 9298239979323086733370) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429788193594314358860) (lf 14966128728) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 891803990382395428) (lf 9887797105876965343236)) (node (lf 3825508373) (lf 7084333436405832597532) (lf 936856481880997956) (lf 3825508373)) (node (lf 50033618231379) (lf 1135026961187029068) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130791) (lf 882798990016725000) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416458901) (lf 819750800632234030) (lf 990906273405468708) (lf 12416458901)) (node (lf 103916399583387) (lf 837761894768394280) (lf 9003002015344788996178) (lf 103916399583387)) (node (lf 51133398212635) (lf 122604942622732) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445872513900345000124) (lf 134148203937800) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826967) (lf 5637767203) (lf 828760194950823986) (lf 1826967)) (node (lf 109964384813188) (lf 8855337970971087274030) (lf 109964384813188) (lf 109964384813188)) (node (lf 1892547) (lf 882810542271004722) (lf 1892547) (lf 1892547)) (node (lf 3391763) (lf 882782499758440460) (lf 3391763) (lf 3391763)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 8117414150532183326740) (lf 4630585349)) (node (lf 96218744414351) (lf 105558217064464) (lf 1098979471933636664) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 8855365002464456196160) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584211053) (lf 846753699786227720) (lf 7584211053) (lf 7584211053))) (node (node (lf 927837190347636870) (lf 100066497314832) (lf 891810587452260388) (lf 927837190347636870)) (node (lf 93696104730989123407855654) (lf 8855274910680699322396) (lf 1098986069003436100) (lf 93696104730989123407855654)) (node (lf 8929206034056095482002) (lf 9150566962934502342742) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66527500640313) (lf 1098976173398310920) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12550627475) (lf 864791188510081078) (lf 134148204068900) (lf 12550627475)) (node (lf 4362575901) (lf 7600959370658021179432) (lf 4362575901) (lf 4362575901)) (node (lf 6241869901) (lf 122607492284452) (lf 6241869901) (lf 6241869901)) (node (lf 2056439) (lf 8117234002149041668108) (lf 2056439) (lf 2056439))) (node (node (lf 1368227) (lf 138551552344148) (lf 9002893911361545863218) (lf 1368227)) (node (lf 8486430125394151096454) (lf 8855401021365870575662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564517) (lf 122607895412792) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 936825695555420172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3473761) (lf 891794097059708948) (lf 13355835527)) (node (lf 7583834153) (lf 113254932774928) (lf 936852082492309564) (lf 7583834153)) (node (lf 8191291231262545068174) (lf 963880277192048712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 891794094777597960) (lf 7718199347) (lf 7718199347))) (node (node (lf 10134659219) (lf 131954482479120) (lf 101162317971492) (lf 10134659219)) (node (lf 4362543159) (lf 1116978477548535836) (lf 936859779073704010) (lf 4362543159)) (node (lf 64327403610133) (lf 122607492284424) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389615731) (lf 990895278289027080) (lf 8389615731) (lf 8389615731))) (node (node (lf 103914386186389) (lf 1080966176089964602) (lf 882796793409601574) (lf 103914386186389)) (node (lf 516155) (lf 963862685006069800) (lf 516155) (lf 516155)) (node (lf 68725718491165) (lf 12818677796) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056889) (lf 1098955282677268492) (lf 1056889) (lf 1056889))) (node (node (lf 8486322021408760414342) (lf 85767007469584) (lf 936846586276347954) (lf 8486322021408760414342)) (node (lf 57730333745221) (lf 9150449851752004452406) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642341) (lf 1099000917779185732) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375413) (lf 801722100888141844) (lf 3375413) (lf 3375413)))) (node (node (node (lf 5033517067) (lf 3244397) (lf 945837292856688660) (lf 5033517067)) (node (lf 1089971177395601554) (lf 1080983764853276688) (lf 7674737355146901635140) (lf 1089971177395601554)) (node (lf 7583965261) (lf 8855419050058031251528) (lf 7583965261) (lf 7583965261)) (node (lf 8121131093) (lf 111055640756232) (lf 8121131093) (lf 8121131093))) (node (node (lf 85771907383428) (lf 1080971123422527516) (lf 107759119400996) (lf 85771907383428)) (node (lf 12953526441) (lf 783718699239850024) (lf 945870276863344720) (lf 12953526441)) (node (lf 999917328870719638) (lf 14966161416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 68727329366077) (lf 108858631045128) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270363) (lf 1116998271643877440) (lf 7231925411090868355114) (lf 270363)) (node (lf 565315) (lf 7379535394676855488558) (lf 565315) (lf 565315)) (node (lf 1585337443753328672) (lf 1004418176765280294) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3252619) (lf 7748461250260765179916) (lf 3252619) (lf 3252619))) (node (node (lf 57728185999397) (lf 981877083783626768) (lf 846777890921480248) (lf 57728185999397)) (node (lf 50033081294923) (lf 864793388674187322) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255266891) (lf 122609103339594) (lf 8255266891) (lf 8255266891)) (node (lf 3440961) (lf 747678908983590932) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 7674611227969055965204) (lf 90117)) (node (lf 57728185999369) (lf 837765192095219728) (lf 7674728341350577111096) (lf 57728185999369)) (node (lf 99740291233316286277107722) (lf 8855337977568157040698) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 122609505861712) (lf 16846250155) (lf 16846250155))) (node (node (lf 11476787339) (lf 3178869) (lf 1098959680724205588) (lf 11476787339)) (node (lf 3825623061) (lf 6715371533333206204444) (lf 9002902928456405270596) (lf 3825623061)) (node (lf 62127843385361) (lf 113255335444556) (lf 62127843385361) (lf 62127843385361)) (node (lf 1135043461982863588) (lf 6979616776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838921751) (lf 878304193193394216) (lf 108857557303332) (lf 5838921751)) (node (lf 1531963) (lf 9150368779262130241576) (lf 990906274210873424) (lf 1531963)) (node (lf 66526426882133) (lf 860278797688422412) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672121417788) (lf 111057922768904) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10551816850932691550222) (lf 1135014321366990912) (lf 7674692304856976687146) (lf 10551816850932691550222)) (node (lf 1630403) (lf 9297996778346138517550) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 105014501376038) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 9002839847275296391180) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3342667) (lf 7674674278363839266836) (lf 1204359)) (node (lf 8633913991695749628042) (lf 1116992771199516688) (lf 936849884811231288) (lf 8633913991695749628042)) (node (lf 51132727140421) (lf 8855337980866691924032) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449731119) (lf 122610311331932) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 3539325) (lf 990883183660941348) (lf 85771370446980)) (node (lf 7852236821) (lf 8855220867485170778140) (lf 945863681135755332) (lf 7852236821)) (node (lf 102157552558725185994768402) (lf 9150666037728258162766) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 828760191729549320) (lf 16577781975) (lf 16577781975))) (node (node (lf 12349341846) (lf 95668450983982) (lf 115455700910116) (lf 12349341846)) (node (lf 9224227824150620029098) (lf 9297996775047603634216) (lf 7248609368) (lf 9224227824150620029098)) (node (lf 138003542139091) (lf 1004413777510744084) (lf 138003542139091) (lf 138003542139091)) (node (lf 1056887) (lf 134148204101640) (lf 1056887) (lf 1056887))) (node (node (lf 270365) (lf 136352529055820) (lf 846774592386596914) (lf 270365)) (node (lf 47833655336967) (lf 963865983540887598) (lf 47833655336967) (lf 47833655336967)) (node (lf 1990819) (lf 122607492595762) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 7674755338759085572108) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 7453367392674450538516) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1080969471201902608) (lf 8117450201319434911804) (lf 1071961176664260774)) (node (lf 43435743043599) (lf 1116998268757901376) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161873) (lf 76971719622664) (lf 7584161873) (lf 7584161873))) (node (node (lf 44531361882121) (lf 107215269134352) (lf 990889780730806308) (lf 44531361882121)) (node (lf 135802102669491) (lf 8855301932278463594524) (lf 9002947965552190685254) (lf 135802102669491)) (node (lf 51132995625029) (lf 14965792804) (lf 51132995625029) (lf 51132995625029)) (node (lf 113643749955258445145505848) (lf 101160975794184) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 8043618171440365453450) (lf 1080971125167358006) (lf 801731999043043366) (lf 8043618171440365453450)) (node (lf 106115557187741) (lf 9150485872852442087464) (lf 106115557187741) (lf 106115557187741)) (node (lf 51133398294557) (lf 108864469516324) (lf 51133398294557) (lf 51133398294557)) (node (lf 2023647) (lf 765688905285795852) (lf 2023647) (lf 2023647))) (node (node (lf 88859811084653856798556166) (lf 1135026965952036954) (lf 891810589734125618) (lf 88859811084653856798556166)) (node (lf 48933166964805) (lf 9298276001523035996206) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 1099000917242314812) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 76972793987084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3195235) (lf 909808495569223700) (lf 40134926016521)) (node (lf 1466419) (lf 1080977167783411728) (lf 945859281747066940) (lf 1466419)) (node (lf 5436465229) (lf 8855365006862502707272) (lf 5436465229) (lf 5436465229)) (node (lf 16577880275) (lf 990873288056143880) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161207443) (lf 756694358065217564) (lf 103359999082532) (lf 14161207443)) (node (lf 66524279136297) (lf 1080949679992766492) (lf 945866978328461386) (lf 66524279136297)) (node (lf 102762089264516544363790356) (lf 122608834625544) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980599027) (lf 909834881834975240) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914654638221) (lf 105564055633984) (lf 9002920926362240368678) (lf 103914654638221)) (node (lf 1564855) (lf 8855401018067335692328) (lf 1564855) (lf 1564855)) (node (lf 138553297944732) (lf 1004400584578973734) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050873) (lf 7305712370893166362636) (lf 17249050873) (lf 17249050873))) (node (node (lf 22542605918217) (lf 1116978477548142608) (lf 9002956961756329164850) (lf 22542605918217)) (node (lf 57729796874249) (lf 9298059833138968330294) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487820872) (lf 108864469794886) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3424567) (lf 909808493555646484) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 6936777493816350752788) (lf 90119)) (node (lf 12349415590) (lf 95663149137936) (lf 882806689014251576) (lf 12349415590)) (node (lf 1053962173196812426) (lf 1135009369000869946) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129722712141) (lf 122609640079442) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 13624500363) (lf 3408249) (lf 81371109064724) (lf 13624500363)) (node (lf 7852236851) (lf 756690504405811228) (lf 8117477227315245695044) (lf 7852236851)) (node (lf 131955422773448) (lf 117653516222540) (lf 131955422773448) (lf 131955422773448)) (node (lf 138554908754148) (lf 846767993437601800) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1761431) (lf 92369916100648) (lf 111056580591652) (lf 1761431)) (node (lf 94902964506261946789871642) (lf 7379517376979811090472) (lf 1098992666073170000) (lf 94902964506261946789871642)) (node (lf 5973385289) (lf 1004410478438940684) (lf 5973385289) (lf 5973385289)) (node (lf 139105067049149) (lf 114356457701384) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564833) (lf 109964249694280) (lf 891806191687614506) (lf 1564833)) (node (lf 46734412161093) (lf 864786791604420654) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892581) (lf 1098983323579875366) (lf 1892581) (lf 1892581)) (node (lf 3293449) (lf 846753703007846412) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3408207) (lf 9002839851673342902292) (lf 1597579)) (node (lf 1392780) (lf 102259682131984) (lf 9002956965054864048184) (lf 1392780)) (node (lf 51132727140365) (lf 105558754033728) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175194287) (lf 134153237332072) (lf 16175194287) (lf 16175194287))) (node (node (lf 3154239499) (lf 3539327) (lf 828755793682972708) (lf 3154239499)) (node (lf 11363716799950966112276) (lf 7379517370382741323804) (lf 107759388000324) (lf 11363716799950966112276)) (node (lf 133605361377491) (lf 1135024762163740756) (lf 133605361377491) (lf 133605361377491)) (node (lf 2039929) (lf 909824986230177800) (lf 2039929) (lf 2039929))) (node (node (lf 6107144219) (lf 1080959579020197934) (lf 6980042788) (lf 6107144219)) (node (lf 1548349) (lf 864783493069537320) (lf 1098999263142936668) (lf 1548349)) (node (lf 9224371956933029675210) (lf 122605479460884) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 974959) (lf 6789068428839538032652) (lf 974959) (lf 974959))) (node (node (lf 1319069) (lf 1080977171206242382) (lf 7305793456577180106802) (lf 1319069)) (node (lf 98531217785703672605851654) (lf 8855364992568851546158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852597349) (lf 105015306715186) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 909804097522712588) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 8117450179329202356244) (lf 13221666949)) (node (lf 4362461225) (lf 927851479636181008) (lf 891816087292264508) (lf 4362461225)) (node (lf 131405666967755) (lf 9150566950839874437184) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175186128) (lf 81366276538376) (lf 16175186128) (lf 16175186128))) (node (node (lf 1204243) (lf 113262784528400) (lf 846777889042399268) (lf 1204243)) (node (lf 135801968418983) (lf 7896107269240841109532) (lf 108858899628102) (lf 135801968418983)) (node (lf 46734814781461) (lf 122605478772744) (lf 46734814781461) (lf 46734814781461)) (node (lf 140754200477940) (lf 1098979471933243400) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 85835946946058649289785356) (lf 878307492936286266) (lf 828753597881057318) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 963862685006004264) (lf 139100906021021) (lf 139100906021021)) (node (lf 8389369941) (lf 122609640030244) (lf 8389369941) (lf 8389369941)) (node (lf 9445859000902036996286) (lf 882782497342259212) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 127005338443943) (lf 1135043458626453624) (lf 909824987169898546) (lf 127005338443943)) (node (lf 44535120453641) (lf 7379562420672666271798) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040911015) (lf 1004418178778546244) (lf 16040911015) (lf 16040911015)) (node (lf 3309867) (lf 990868891083964428) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205152082650513412) (lf 3178857) (lf 8117504222524730900500) (lf 9740205152082650513412)) (node (lf 63225610002451) (lf 119852807913488) (lf 1098981670956761148) (lf 63225610002451)) (node (lf 62127843434569) (lf 1080973869248577608) (lf 62127843434569) (lf 62127843434569)) (node (lf 16309182643) (lf 91262015537160) (lf 16309182643) (lf 16309182643))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 1098981670956531748) (lf 7748434236364146507923)) (node (lf 66524816023593) (lf 9150666010240467468316) (lf 111057922883658) (lf 66524816023593)) (node (lf 48934106587207) (lf 122609640030216) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315739) (lf 107759119400968) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506572181645) (lf 105564055699520) (lf 91266445148198) (lf 121506572181645)) (node (lf 106115557171361) (lf 9298239969427482083368) (lf 106115557171361) (lf 106115557171361)) (node (lf 1827031) (lf 1004410480183771174) (lf 1827031) (lf 1827031)) (node (lf 17249018049) (lf 8117369110137863028748) (lf 17249018049) (lf 17249018049))) (node (node (lf 31338833174537) (lf 837761893560287248) (lf 1098976173398622258) (lf 31338833174537)) (node (lf 114362699792580) (lf 1080963973643927606) (lf 114362699792580) (lf 114362699792580)) (node (lf 108807751488355205487591464) (lf 1098987173548294214) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3391803) (lf 990873288056274964) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 7674647256766074994708) (lf 286739)) (node (lf 10994736874783047434250) (lf 1135002771930857488) (lf 891813888269008952) (lf 10994736874783047434250)) (node (lf 59928820162635) (lf 9150566947541339553850) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429734148749317144652) (lf 1098993770618060882) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 15944059559941) (lf 3539321) (lf 801731996492808228) (lf 15944059559941)) (node (lf 4094107685) (lf 9150341751067296202780) (lf 936856480538820676) (lf 4094107685)) (node (lf 131955422773448) (lf 1117010363385823308) (lf 131955422773448) (lf 131955422773448)) (node (lf 8121147447) (lf 91266713174024) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642887) (lf 1116985077504344104) (lf 1098989367538040868) (lf 14429642887)) (node (lf 103916399648939) (lf 9150404808059149271080) (lf 115455969394770) (lf 103916399648939)) (node (lf 1794139) (lf 1004423672578670604) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 120952453791752) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826971) (lf 1135017070347386952) (lf 6936804531906789441586) (lf 1826971)) (node (lf 97926681115943859833552900) (lf 9298023799943902789678) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876131) (lf 122606955855914) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 7748515293456293724172) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3293521) (lf 7674692292762348781588) (lf 872488965)) (node (lf 1433647) (lf 1116994970222805008) (lf 1098979471933505592) (lf 1433647)) (node (lf 59928551661581) (lf 1116998268757835840) (lf 59928551661581) (lf 59928551661581)) (node (lf 8855513644349823500462) (lf 76968229961736) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11745222791) (lf 107213658325008) (lf 828760191729549348) (lf 11745222791)) (node (lf 30239992635415) (lf 7379535384781250838556) (lf 9003002007648207601732) (lf 30239992635415)) (node (lf 981902380672499858) (lf 1117024657037197396) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306077753) (lf 990889780730806280) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361547) (lf 878304194132918326) (lf 120953527566372) (lf 10537361547)) (node (lf 4094124061) (lf 9150449844055423057960) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956382669815962) (lf 122606686879780) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 7453151215494289850380) (lf 2105583) (lf 2105583))) (node (node (lf 319523) (lf 119859854393428) (lf 8117450195821876772914) (lf 319523)) (node (lf 127008023060679) (lf 1080959575597416494) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 1004417078461595704) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 936825694213242892) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 7453376399873705295892) (lf 4764803079)) (node (lf 7583834159) (lf 1080973869248479248) (lf 8117477222917199183932) (lf 7583834159)) (node (lf 113813078204559) (lf 9298276011418640646208) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 828743699054886920) (lf 1990771) (lf 1990771))) (node (node (lf 5570256915) (lf 117660831105040) (lf 936849882931986468) (lf 5570256915)) (node (lf 9076653869361651826838) (lf 85767544733724) (lf 9003002008747719229510) (lf 9076653869361651826838)) (node (lf 51133264076821) (lf 122606686879752) (lf 51133264076821) (lf 51133264076821)) (node (lf 140754200477880) (lf 936852081955274760) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85837127663780156267462668) (lf 107214866645050) (lf 9002857875967457067046) (lf 85837127663780156267462668)) (node (lf 16980091037) (lf 7896134297435675148328) (lf 16980091037) (lf 16980091037)) (node (lf 8389369885) (lf 122610311200804) (lf 8389369885) (lf 8389369885)) (node (lf 1056893) (lf 990868890009763852) (lf 1056893) (lf 1056893))) (node (node (lf 6715398561535624495238) (lf 837755296490422288) (lf 936846584934170674) (lf 6715398561535624495238)) (node (lf 48933703852101) (lf 7896071254737473241142) (lf 48933703852101) (lf 48933703852101)) (node (lf 1108016365720617126) (lf 122608700686404) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3211569) (lf 1098955282677858316) (lf 3211569) (lf 3211569)))) (node (node (node (lf 2885787659) (lf 3342697) (lf 945837291514511380) (lf 2885787659)) (node (lf 133603213631667) (lf 1080981565829988368) (lf 103361341620284) (lf 133603213631667)) (node (lf 62127843434513) (lf 8855401035659521736776) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867093) (lf 103358119837704) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981046450943836164) (lf 927848736091652124) (lf 945863679390810148) (lf 10182981046450943836164)) (node (lf 12416639145) (lf 6862972514117985091624) (lf 111057923014730) (lf 12416639145)) (node (lf 135804116164807) (lf 12818645000) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846119099) (lf 936857579513495560) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117288054694580748428) (lf 981891934036115520) (lf 91266713714726) (lf 8117288054694580748428)) (node (lf 9445602264933595545760) (lf 9150404811357684154414) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 6241853473) (lf 1004413778718703654) (lf 6241853473) (lf 6241853473)) (node (lf 3187075) (lf 7231952416195958210572) (lf 3187075) (lf 3187075))) (node (node (lf 2751766537) (lf 927833887449874448) (lf 97863783481394) (lf 2751766537)) (node (lf 13960290502) (lf 7379562422871689527354) (lf 13960290502) (lf 13960290502)) (node (lf 8255283307) (lf 122609103208522) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 6567788569145960087572) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 801722104512135188) (lf 1204357)) (node (lf 15772016811) (lf 100060658843664) (lf 909828286778523704) (lf 15772016811)) (node (lf 42336231399437) (lf 900825483691229248) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 14966161496) (lf 1957999) (lf 1957999))) (node (node (lf 9887797112474035109892) (lf 3391869) (lf 909818389160312868) (lf 9887797112474035109892)) (node (lf 7852204069) (lf 7379481341585722294300) (lf 9002947964452679057476) (lf 7852204069)) (node (lf 63228026216531) (lf 1117024657037197388) (lf 63228026216531) (lf 63228026216531)) (node (lf 16712130775) (lf 891806189405683720) (lf 16712130775) (lf 16712130775))) (node (node (lf 101165808402580) (lf 837765199141748782) (lf 114356189265956) (lf 101165808402580)) (node (lf 138001394393259) (lf 837761895305265192) (lf 1098993765584797778) (lf 138001394393259)) (node (lf 12765696388745191374922) (lf 1099000914021089292) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1153060609606779068) (lf 120953259130888) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140627507527822) (lf 13086916684) (lf 828760195219259442) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 9150485876150976970798) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892515) (lf 891817741525762098) (lf 1892515) (lf 1892515)) (node (lf 3227925) (lf 882782500026875916) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 846758100785922068) (lf 1409392645)) (node (lf 131403384971431) (lf 927847081589604368) (lf 1098979471933669432) (lf 131403384971431)) (node (lf 100344827939109294114897932) (lf 9150512907644345892928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 62129722695761) (lf 882782497342062600) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9346855575561) (lf 107214597963792) (lf 909824986230177828) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 9297996768450533867548) (lf 909835982286176326) (lf 93696104730989123407855638)) (node (lf 51133264076883) (lf 9298140915524447191126) (lf 51133264076883) (lf 51133264076883)) (node (lf 113643749955258445950943320) (lf 846777889042399240) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14698111123) (lf 878307492667850806) (lf 134148204101668) (lf 14698111123)) (node (lf 8389140541) (lf 900812290088566824) (lf 8389140541) (lf 8389140541)) (node (lf 8389369947) (lf 105015708942372) (lf 8389369947) (lf 8389369947)) (node (lf 2056431) (lf 666609717644263436) (lf 2056431) (lf 2056431))) (node (node (lf 1400995) (lf 1080981569252753494) (lf 7453376416366379712562) (lf 1400995)) (node (lf 8486466154191170060422) (lf 9150548926545760272430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6778560549) (lf 1004411581171810364) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 9002947933666353479692) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3490145) (lf 891794097328144404) (lf 11208417415)) (node (lf 7583637521) (lf 5637767184) (lf 8117504244514963456060) (lf 7583637521)) (node (lf 8781650092566125297806) (lf 981894675969966152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 909808493555515400) (lf 16577896691) (lf 16577896691))) (node (node (lf 10403094675) (lf 136350381572112) (lf 1098979471933243428) (lf 10403094675)) (node (lf 3825655849) (lf 1134992876326453276) (lf 8117504252211544850506) (lf 3825655849)) (node (lf 64327672045637) (lf 122608163454984) (lf 64327672045637) (lf 64327672045637)) (node (lf 8389615723) (lf 103361072824328) (lf 8389615723) (lf 8389615723))) (node (node (lf 121506572230797) (lf 1080971125435793466) (lf 9002893904764476096550) (lf 121506572230797)) (node (lf 516151) (lf 1080956277062533160) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 14966161444) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 747674510937079820) (lf 8658034753) (lf 8658034753))) (node (node (lf 8486322024707295297670) (lf 927827290380009488) (lf 9002947954557074407474) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 9298023804341949300790) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642313) (lf 1004413780866187334) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 828743699055018004) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9597722763) (lf 3342701) (lf 9002956945263654748180) (lf 9597722763)) (node (lf 1089973376418857106) (lf 1117024657037197328) (lf 891820484265033796) (lf 1089973376418857106)) (node (lf 5436448785) (lf 9150566955237920948296) (lf 5436448785) (lf 5436448785)) (node (lf 8389566549) (lf 114354578292744) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 1116999920441557020) (lf 107759387836452) (lf 1237015)) (node (lf 136902151184553) (lf 7600842277067709333544) (lf 990906273405534288) (lf 136902151184553)) (node (lf 1108007568553951382) (lf 134153237331976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 68726792364093) (lf 108858899480584) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270359) (lf 1116999922857476160) (lf 7674647268860702900266) (lf 270359)) (node (lf 581699) (lf 837765193303277614) (lf 581699) (lf 581699)) (node (lf 1585337443753263136) (lf 105014501244966) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3285391) (lf 828739303156154380) (lf 3285391) (lf 3285391))) (node (node (lf 57727112224777) (lf 1080956277062172688) (lf 846777892263657528) (lf 57727112224777)) (node (lf 58829174317131) (lf 8855301948771138011194) (lf 58829174317131) (lf 58829174317131)) (node (lf 7181262891) (lf 111063493083210) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 747678909252026388) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 765693306419363860) (lf 155653)) (node (lf 12349415590) (lf 864786790262095888) (lf 7748515317645549535288) (lf 12349415590)) (node (lf 1053962173398212802) (lf 9150485882748046737466) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 15772246187) (lf 1004423677142073424) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624270987) (lf 3277173) (lf 990873288862040084) (lf 13624270987)) (node (lf 7852204083) (lf 6862945485923151052828) (lf 7674755369545411149892) (lf 7852204083)) (node (lf 7583965201) (lf 1080977167783411788) (lf 7583965201) (lf 7583965201)) (node (lf 1135043461982863588) (lf 7248052232) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1237139) (lf 864783498371137576) (lf 108858631045156) (lf 1237139)) (node (lf 32439015923739) (lf 9297942731852075089960) (lf 990906274479308880) (lf 32439015923739)) (node (lf 5973401673) (lf 1004393985764278284) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792886373586534460) (lf 1098989367538040840) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319067) (lf 109964249628744) (lf 7305793452179133595690) (lf 1319067)) (node (lf 1663171) (lf 7379562416274619760686) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 122606687420454) (lf 942183) (lf 942183)) (node (lf 3178761) (lf 7674692288364302270476) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3375437) (lf 828743701202665492) (lf 1597575)) (node (lf 12684976269) (lf 1135007169977434128) (lf 9002947957855609290808) (lf 12684976269)) (node (lf 59928820162629) (lf 9150485886046581620800) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194347) (lf 1099000919389798492) (lf 16175194347) (lf 16175194347))) (node (node (lf 1171471) (lf 3359103) (lf 91266444738596) (lf 1171471)) (node (lf 7852040213) (lf 9150368772665060474908) (lf 9002956971651933814852) (lf 7852040213)) (node (lf 102158438002440724053245970) (lf 981902372551442516) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 846774590507466760) (lf 16577781943) (lf 16577781943))) (node (node (lf 12349341844) (lf 95668451049518) (lf 115455969345572) (lf 12349341844)) (node (lf 9224227824150620029082) (lf 7379562412976084877352) (lf 134148204068952) (lf 9224227824150620029082)) (node (lf 121510733373595) (lf 1004418175557320724) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056879) (lf 666609713080860684) (lf 1056879) (lf 1056879))) (node (node (lf 4362346513) (lf 138546787221571) (lf 846774593460338738) (lf 4362346513)) (node (lf 47834057990151) (lf 1080959575597350958) (lf 47834057990151) (lf 47834057990151)) (node (lf 8929278100447367282850) (lf 1004423675128807474) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 7748542315054057996300) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 7674728321559367811092) (lf 4630814725)) (node (lf 1071961176664260750) (lf 1116998268757737488) (lf 882808888037507132) (lf 1071961176664260750)) (node (lf 12322920481182758551566) (lf 1135012667535818816) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111225898279995991999184976) (lf 76972793364488) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 5435957261) (lf 109964249595920) (lf 97863514603556) (lf 5435957261)) (node (lf 101717107859607) (lf 9150449837458353291292) (lf 945864779305205830) (lf 101717107859607)) (node (lf 64327672045651) (lf 122608700391487) (lf 64327672045651) (lf 64327672045651)) (node (lf 113643749955257345633878072) (lf 990893079265738760) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1286173) (lf 1116999922186387510) (lf 801732000116785190) (lf 1286173)) (node (lf 139101174472891) (lf 9298059825442386935848) (lf 139101174472891) (lf 139101174472891)) (node (lf 68725718605901) (lf 122608834625572) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023615) (lf 801717702841630732) (lf 2023615) (lf 2023615))) (node (node (lf 88859811120682653817520134) (lf 1117024659922944112) (lf 9002902918560800620594) (lf 88859811120682653817520134)) (node (lf 57729259987013) (lf 7379535399074901999670) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 76973062422540) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740061023700435124228) (lf 3228003) (lf 909808495837659156) (lf 9740061023700435124228)) (node (lf 3959873587) (lf 1117005965339246608) (lf 945859282820808764) (lf 3959873587)) (node (lf 62127843434573) (lf 9150512912042392404040) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 81370839941128) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013756563) (lf 878294296783290396) (lf 990895278289027108) (lf 12013756563)) (node (lf 4362543145) (lf 1116978477548601372) (lf 945866979670638666) (lf 4362543145)) (node (lf 102762974726248130400632852) (lf 111063492804616) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980599019) (lf 936856480001851400) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506840682637) (lf 107215269232704) (lf 936839988938145830) (lf 121506840682637)) (node (lf 1564847) (lf 9150548923247225389096) (lf 1564847) (lf 1564847)) (node (lf 138553297944732) (lf 860288695038050342) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050865) (lf 7674647252368028483596) (lf 17249050865) (lf 17249050865))) (node (node (lf 57727112241189) (lf 1134992876326060048) (lf 990889780731117618) (lf 57727112241189)) (node (lf 57730333745161) (lf 1080963973643862070) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487820840) (lf 122608834904134) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506487) (lf 936830091722522644) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 7231925398996240449556) (lf 155655)) (node (lf 12349415590) (lf 963865983540641808) (lf 882806689282687032) (lf 12349415590)) (node (lf 8634058124478159274122) (lf 1080966172667183162) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68726792478797) (lf 1004423677276291154) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1155085) (lf 3424633) (lf 1098959680724336660) (lf 1155085)) (node (lf 3422855189) (lf 7600815248872875294748) (lf 909834883848290372) (lf 3422855189)) (node (lf 14027440328) (lf 119852807913548) (lf 14027440328) (lf 14027440328)) (node (lf 138555110105316) (lf 882796790993436680) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 12282159251) (lf 107213658619944) (lf 990902974870536228) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 819747496258879528) (lf 1098992666073202768) (lf 94905178124558541550665770)) (node (lf 8120901717) (lf 1004411577950584844) (lf 8120901717) (lf 8120901717)) (node (lf 141304224719069) (lf 1098992666072973320) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826977) (lf 963880284506996808) (lf 9002947950159027896362) (lf 1826977)) (node (lf 97926681115943860034904130) (lf 7896071250339426730030) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925349) (lf 1099000915765919782) (lf 1925349) (lf 1925349)) (node (lf 3326217) (lf 7305793435686459179020) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597587) (lf 3457359) (lf 7231970434992514236436) (lf 1597587)) (node (lf 12617859212) (lf 102260219002896) (lf 990893079266000952) (lf 12617859212)) (node (lf 59928820162573) (lf 963875879145537600) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 134155384815720) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301985295) (lf 89620666875920) (lf 891806189405683748) (lf 5301985295)) (node (lf 11363716799950563344404) (lf 819740899189112860) (lf 1098986069003272260) (lf 11363716799950563344404)) (node (lf 120410953375891) (lf 1080983764853276756) (lf 120410953375891) (lf 120410953375891)) (node (lf 66528440295513) (lf 936846584397053960) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3959644179) (lf 1080971124630487086) (lf 7248478244) (lf 3959644179)) (node (lf 4362575931) (lf 7896071247040891846696) (lf 1098999263142969436) (lf 4362575931)) (node (lf 8191345281055680184474) (lf 1098983322371915796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14093889000144529899582) (lf 6936642381429482881036) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 12953329821) (lf 1117005970372755534) (lf 7453367409167124955186) (lf 12953329821)) (node (lf 98531217821732469624815622) (lf 9150512897748741242926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047258181) (lf 122607492759602) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 909804097791148044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 107762072780933) (lf 3391835) (lf 882786897804951572) (lf 107762072780933)) (node (lf 3154452497) (lf 109956800512016) (lf 9002902924058358759484) (lf 3154452497)) (node (lf 114912858300559) (lf 9298140903429819285568) (lf 114912858300559) (lf 114912858300559)) (node (lf 140753663541456) (lf 747678904554258440) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3422724115) (lf 10939432976) (lf 882806686598234148) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8855337961075482624028) (lf 1098987168514900038) (lf 7010591510958326464662)) (node (lf 64327135158293) (lf 12818087944) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284664) (lf 882808885621522440) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127537679366701088780) (lf 900827140340645946) (lf 7674692302657953431590) (lf 85837127537679366701088780)) (node (lf 12953559197) (lf 1080956277062467624) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 12818513956) (lf 6241820701) (lf 6241820701)) (node (lf 2105473) (lf 909804095509135372) (lf 2105473) (lf 2105473))) (node (node (lf 100616656707719) (lf 756690501989793808) (lf 909824988243640370) (lf 100616656707719)) (node (lf 57730333745223) (lf 864791189114060854) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577781959) (lf 122608700555332) (lf 16577781959) (lf 16577781959)) (node (lf 3326251) (lf 9003001976861882023948) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205152083120300038) (lf 3211625) (lf 936830093333495828) (lf 9740205152083120300038)) (node (lf 63225878437907) (lf 131948912214032) (lf 990895279094595644) (lf 63225878437907)) (node (lf 44535523123217) (lf 1117002666804412488) (lf 44535523123217) (lf 44535523123217)) (node (lf 9224480056519836713138) (lf 93461307228168) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1220629) (lf 878307490923020316) (lf 891820483057057828) (lf 1220629)) (node (lf 106115288719529) (lf 9298239962830412316700) (lf 1098989367538155594) (lf 106115288719529)) (node (lf 65426915254343) (lf 14965997576) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846315707) (lf 107759387836424) (lf 16846315707) (lf 16846315707))) (node (node (lf 121508719730837) (lf 107215269298240) (lf 1098969576328855590) (lf 121508719730837)) (node (lf 141300197728441) (lf 9298275998224501112872) (lf 141300197728441) (lf 141300197728441)) (node (lf 1827023) (lf 891817740720455718) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 801717706465624076) (lf 17248952513) (lf 17248952513))) (node (node (lf 57728185999399) (lf 864783491727163408) (lf 990889781536456754) (lf 57728185999399)) (node (lf 114362699792580) (lf 8855401025763917086774) (lf 114362699792580) (lf 114362699792580)) (node (lf 108807751488355205353373736) (lf 1099000917913403462) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440955) (lf 81370840072212) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 7748434233061047418900) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 837769590141796368) (lf 891813888537444408) (lf 10994736881380117200906)) (node (lf 44535388921869) (lf 9298140900131284402234) (lf 44535388921869) (lf 44535388921869)) (node (lf 13429788193594314408012) (lf 1099000918718709842) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 42333143965709) (lf 3187075) (lf 846767993437601828) (lf 42333143965709)) (node (lf 4094107669) (lf 9297915703657241051164) (lf 8117504248913009967172) (lf 4094107669)) (node (lf 16107839688) (lf 1080983764853276748) (lf 16107839688) (lf 16107839688)) (node (lf 7986667575) (lf 1098969576328445960) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 1134999476013858856) (lf 945870276460675108) (lf 14429905047)) (node (lf 103916399648923) (lf 7084387486198430908456) (lf 1098993765584666706) (lf 103916399648923)) (node (lf 51133398278219) (lf 105012756545548) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 6980042760) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1237135) (lf 113260637044812) (lf 7305739413381651562546) (lf 1237135)) (node (lf 125907571875973) (lf 900815588086579246) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925351) (lf 1098983323848310826) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 882782498684698636) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3342673) (lf 7748479269057321205780) (lf 1409359877)) (node (lf 3154468903) (lf 1135009369000722448) (lf 990893080339775544) (lf 3154468903)) (node (lf 59929625468941) (lf 1135012667535753280) (lf 59929625468941) (lf 59929625468941)) (node (lf 1974385) (lf 801717702841434120) (lf 1974385) (lf 1974385))) (node (node (lf 13892706439) (lf 95668450738192) (lf 846774590507466788) (lf 13892706439)) (node (lf 65424633258023) (lf 837755297698627612) (lf 107759388131396) (lf 65424633258023)) (node (lf 1089988771729391762) (lf 1135039055815114836) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528305946681) (lf 97863514603528) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12550643867) (lf 864791188308672547) (lf 1098999263142838308) (lf 12550643867)) (node (lf 8389107771) (lf 9298023796645367906344) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 105014769303588) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 7674512144379207122956) (lf 2105567) (lf 2105567))) (node (node (lf 352291) (lf 131954482479188) (lf 882803390479368242) (lf 352291)) (node (lf 8486466157489772093634) (lf 1116988373153251374) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7315693605) (lf 1004418177973239864) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 8117504218126684389388) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 891794095985967124) (lf 4765048839)) (node (lf 7583686673) (lf 1117002666804314128) (lf 909830485801779260) (lf 7583686673)) (node (lf 131405532684431) (lf 927851479636213832) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679251) (lf 846758097832804360) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570453523) (lf 119859854393360) (lf 101160975794212) (lf 5570453523)) (node (lf 9076653868811560468630) (lf 981870486714155036) (lf 108858899759174) (lf 9076653868811560468630)) (node (lf 64327403610181) (lf 105014769303560) (lf 64327403610181) (lf 64327403610181)) (node (lf 140754200461496) (lf 945859281344233480) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 85837127663781805736230924) (lf 963877535123947578) (lf 7305793449980110340134) (lf 85837127663781805736230924)) (node (lf 1135012671898730652) (lf 8855364989270316662824) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 68725718556749) (lf 12818645028) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 76972793561100) (lf 8658067521) (lf 8658067521))) (node (node (lf 8486322024707362447522) (lf 864776894657298448) (lf 8117504239017405317170) (lf 8486322024707362447522)) (node (lf 57729796874309) (lf 8043645207327418089526) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642343) (lf 122608700719172) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244337) (lf 747678904554389524) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033271307) (lf 3178861) (lf 8117513229723985657876) (lf 5033271307)) (node (lf 837769598262853778) (lf 1117010363385823248) (lf 1098981670956892220) (lf 837769598262853778)) (node (lf 5436448841) (lf 9150548940839411433544) (lf 5436448841) (lf 5436448841)) (node (lf 8389599349) (lf 107756703219720) (lf 8389599349) (lf 8389599349))) (node (node (lf 10537312403) (lf 107212853379100) (lf 107758045659172) (lf 10537312403)) (node (lf 136901614297257) (lf 7084333443002902364200) (lf 1098989367538286666) (lf 136901614297257)) (node (lf 118211661586583) (lf 14966128648) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 108857557303304) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939732) (lf 1080969474624847936) (lf 1098969576328986662) (lf 8117414157133615939732)) (node (lf 1153027620231151776) (lf 9297978763947629002798) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1585337443753328720) (lf 936853736994242598) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3195139) (lf 7453313345080875483148) (lf 3195139) (lf 3195139))) (node (node (lf 7046766629) (lf 92364614205456) (lf 1098976173398753330) (lf 7046766629)) (node (lf 13960290500) (lf 864793388137316410) (lf 13960290500) (lf 13960290500)) (node (lf 7315742795) (lf 1004423676739420234) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 7231871355800711905300) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 801722104780570644) (lf 1335429)) (node (lf 12550758539) (lf 100061195714576) (lf 909828287046959160) (lf 12550758539)) (node (lf 59929625469003) (lf 900825484228100160) (lf 59929625469003) (lf 59929625469003)) (node (lf 7584211023) (lf 134155384815704) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887797112474236461060) (lf 3416479) (lf 936839987327189028) (lf 9887797112474236461060)) (node (lf 7852204053) (lf 783712102170083356) (lf 945863679793578052) (lf 7852204053)) (node (lf 50033618214931) (lf 1135039055815114828) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130743) (lf 93464394285064) (lf 16712130743) (lf 16712130743))) (node (node (lf 10738647188) (lf 864786796906020910) (lf 114356457701412) (lf 10738647188)) (node (lf 102816351084699) (lf 7896044225443127574568) (lf 120953259130968) (lf 102816351084699)) (node (lf 12765696388745191374874) (lf 860278798225293332) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1139548161054572732) (lf 1098999263142838280) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1318945) (lf 119859854393420) (lf 9002839868166017318962) (lf 1318945)) (node (lf 125357547602052) (lf 9298059828740921819182) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990891) (lf 1004411580500721714) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 9002893890470824935436) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 846758101054357524) (lf 2483134469)) (node (lf 131403384971407) (lf 105558753935376) (lf 7453367414664683094076) (lf 131403384971407)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 7584194665) (lf 891789696731021320) (lf 7584194665) (lf 7584194665))) (node (node (lf 1140973581) (lf 102265520603152) (lf 936846584397053988) (lf 1140973581)) (node (lf 93696104730989123407757334) (lf 7379562406379015110684) (lf 8117477228414757322822) (lf 93696104730989123407757334)) (node (lf 48933972369477) (lf 9150666042126304673878) (lf 48933972369477) (lf 48933972369477)) (node (lf 113643749955258445950943288) (lf 882806686598234120) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550627467) (lf 107214598144054) (lf 7231925408891845099558) (lf 12550627467)) (node (lf 68723839311901) (lf 7896107275837910876200) (lf 68723839311901) (lf 68723839311901)) (node (lf 6241869853) (lf 122608163455012) (lf 6241869853) (lf 6241869853)) (node (lf 2056415) (lf 666609717912698892) (lf 2056415) (lf 2056415))) (node (node (lf 1466531) (lf 1117010368419266646) (lf 7748524321546269409330) (lf 1466531)) (node (lf 8486466157489704943750) (lf 9298122879135705120814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16443547845) (lf 1004418178241675324) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 945832893468000268) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 9002902902068126203924) (lf 13355901063)) (node (lf 7583834129) (lf 131948912148496) (lf 936852083566051388) (lf 7583834129)) (node (lf 8781650092566125265038) (lf 1080973869248512072) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 936830091722391560) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013707411) (lf 136352529055760) (lf 882808885621522468) (lf 12013707411)) (node (lf 8120639543) (lf 8855364982673246896156) (lf 936859780147445834) (lf 8120639543)) (node (lf 51132995510293) (lf 107764957872136) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 103361341259784) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730843) (lf 1116999922454822970) (lf 891803992664358950) (lf 121508719730843)) (node (lf 516143) (lf 1116985074618368040) (lf 516143) (lf 516143)) (node (lf 16913244378) (lf 134153237332004) (lf 16913244378) (lf 16913244378)) (node (lf 1056881) (lf 9002758782482003574796) (lf 1056881) (lf 1056881))) (node (node (lf 1384489) (lf 85767544340496) (lf 945853784188928050) (lf 1384489)) (node (lf 57729259970569) (lf 900819986669961270) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642281) (lf 1004418178912763974) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 846758097832935444) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10403029131) (lf 3285391) (lf 990873288056700948) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 1135039055815114768) (lf 8117459212916736180292) (lf 8929061901273685835922)) (node (lf 62127843418129) (lf 9150666034429723279432) (lf 62127843418129) (lf 62127843418129)) (node (lf 112434676557187077582389332) (lf 115454224138248) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3691175955) (lf 1135014318951071772) (lf 1098986069003108388) (lf 3691175955)) (node (lf 16711688377) (lf 783718699776720936) (lf 114356189331536) (lf 16711688377)) (node (lf 1108007568553853078) (lf 134155384815624) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114852675792889672658419804) (lf 1098987168514752520) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270351) (lf 1135012667535654947) (lf 801734198066298922) (lf 270351)) (node (lf 614467) (lf 837765193840148526) (lf 614467) (lf 614467)) (node (lf 1585337443484827680) (lf 122606687289382) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3293443) (lf 8117396131735627300876) (lf 3293443) (lf 3293443))) (node (node (lf 3825541129) (lf 1116985074618007568) (lf 9002857885863061717048) (lf 3825541129)) (node (lf 58829979623499) (lf 9298023806540972556346) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943819) (lf 122609103372362) (lf 16040943819) (lf 16040943819)) (node (lf 3522881) (lf 6567806583544469602324) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260741) (lf 765693307493105684) (lf 286725)) (node (lf 12349415590) (lf 900815587817930768) (lf 882806687940509752) (lf 12349415590)) (node (lf 981897982089117834) (lf 9298059835337991585850) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1126030764498567338) (lf 122609505992784) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 11476885643) (lf 3252619) (lf 990873289130475540) (lf 11476885643)) (node (lf 4094058533) (lf 7084306414808068325404) (lf 7748542345840383574084) (lf 4094058533)) (node (lf 101553901283135817486237712) (lf 1117005965339246668) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 138555110105330) (lf 134148203511816) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1237127) (lf 900812295390167080) (lf 108858899480612) (lf 1237127)) (node (lf 67623924949035) (lf 6863008542915004121128) (lf 9003002014245277368400) (lf 67623924949035)) (node (lf 8120901719) (lf 1004400582834143244) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245789) (lf 114355115524104) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319063) (lf 927851487487967304) (lf 882798991359115306) (lf 1319063)) (node (lf 1728707) (lf 864786791067549742) (lf 1728707) (lf 1728707)) (node (lf 942115) (lf 105014501408806) (lf 942115) (lf 942115)) (node (lf 3211529) (lf 846753701665669132) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3457357) (lf 828743702276407316) (lf 1204363)) (node (lf 12617859212) (lf 864793387331960848) (lf 945857082723811384) (lf 12617859212)) (node (lf 44535388872717) (lf 9298059838636526469184) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 12818677864) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3383707) (lf 91266713174052) (lf 3154255887)) (node (lf 11363464596172407341076) (lf 9297942725255005323292) (lf 990899676335767620) (lf 11363464596172407341076)) (node (lf 102158438020455122562727954) (lf 1080981565829988436) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 882803388063301640) (lf 16577650871) (lf 16577650871))) (node (node (lf 1269787) (lf 107214061338670) (lf 1098993765584617508) (lf 1269787)) (node (lf 9224227824150619963546) (lf 864783492532666408) (lf 134148204101720) (lf 9224227824150619963546)) (node (lf 138003407855819) (lf 122605479329812) (lf 138003407855819) (lf 138003407855819)) (node (lf 1007735) (lf 6272559594774731063308) (lf 1007735) (lf 1007735))) (node (node (lf 270353) (lf 138551552344140) (lf 846774593728774194) (lf 270353)) (node (lf 98531217821735768226848834) (lf 1116988373153185838) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1876069) (lf 105015306682418) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 909804096448970764) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 7748515297854340235284) (lf 10000375941)) (node (lf 1071961176664227982) (lf 1135012667535654928) (lf 882808888305942588) (lf 1071961176664227982)) (node (lf 12322920481182758518798) (lf 8855401031261475225664) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140753663541456) (lf 76973061799944) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5435957257) (lf 10939367440) (lf 97863783039012) (lf 5435957257)) (node (lf 135802102669479) (lf 9298023790048298139676) (lf 990900775847395398) (lf 135802102669479)) (node (lf 51132995624981) (lf 105012755791880) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775554745) (lf 101162049536008) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 51129237020685) (lf 1135014320695902262) (lf 9002812839971183280166) (lf 51129237020685)) (node (lf 12685107357) (lf 927833887450169384) (lf 12685107357) (lf 12685107357)) (node (lf 68725718605853) (lf 111063492804644) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958111) (lf 828739301008506892) (lf 1958111) (lf 1958111))) (node (node (lf 100617059377319) (lf 1117024662070427760) (lf 7674755359649806499890) (lf 100617059377319)) (node (lf 40136939708425) (lf 837769591349788726) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1004411581708681284) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 1098955282677694476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3309923) (lf 9002920916466635718676) (lf 9740205138888510980100)) (node (lf 7717969971) (lf 1135020364117164048) (lf 990895278289256508) (lf 7717969971)) (node (lf 44535523155985) (lf 9298086864632337252424) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315731) (lf 81371108376584) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161240211) (lf 783715955829489692) (lf 103361072824356) (lf 14161240211)) (node (lf 8120705081) (lf 1134992876326518812) (lf 990902974870650954) (lf 8120705081)) (node (lf 102762974726248130400518164) (lf 122609103093768) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980599003) (lf 107758045659144) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719763613) (lf 927847087293972544) (lf 936839989206581286) (lf 121508719763613)) (node (lf 1581121) (lf 8855419032465845207080) (lf 1581121) (lf 1581121)) (node (lf 16913244316) (lf 860290894061338662) (lf 16913244316) (lf 16913244316)) (node (lf 17249050817) (lf 7748434228663000907788) (lf 17249050817) (lf 17249050817))) (node (node (lf 2751782921) (lf 783718697226534928) (lf 97863514914866) (lf 2751782921)) (node (lf 99135754527527676485877768) (lf 1116992771199696950) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 108864469827654) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522871) (lf 945837291111481364) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 286727) (lf 3211591) (lf 7305712375291212873748) (lf 286727)) (node (lf 1507497) (lf 1080959575597105168) (lf 9002893914660080746552) (lf 1507497)) (node (lf 44535388921925) (lf 1135009369000935482) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727060930637) (lf 122609640210514) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 15944059559947) (lf 3449251) (lf 1098959680724369428) (lf 15944059559947)) (node (lf 7852154917) (lf 756690504942682140) (lf 909834884116725828) (lf 7852154917)) (node (lf 131955422773448) (lf 136347495596108) (lf 131955422773448) (lf 131955422773448)) (node (lf 2023543) (lf 990883183660941320) (lf 2023543) (lf 2023543))) (node (node (lf 14429642899) (lf 927833893154439208) (lf 111057654333476) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 819747496795750440) (lf 990907372917162066) (lf 94905178124558541550665754)) (node (lf 8120901705) (lf 1004418175020449804) (lf 8120901705) (lf 8120901705)) (node (lf 141304224719037) (lf 115454627168264) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1269911) (lf 981894683016511560) (lf 93465468403754) (lf 1269911)) (node (lf 97926681079912863791333380) (lf 8855301942174068244526) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990885) (lf 860285396771553322) (lf 1990885) (lf 1990885)) (node (lf 3178765) (lf 7453367388276404027404) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7158066364012550996100) (lf 3490127) (lf 7305757411287486660628) (lf 7158066364012550996100)) (node (lf 12617859212) (lf 963872580610506768) (lf 101162049798200) (lf 12617859212)) (node (lf 59929625468997) (lf 981890277923455040) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 134153237332076) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222795) (lf 107212852920336) (lf 909820588183601188) (lf 11745222795)) (node (lf 11363716799950965997588) (lf 8855256896282189807644) (lf 990899677141106756) (lf 11363716799950965997588)) (node (lf 133605361344659) (lf 1117012562409111636) (lf 133605361344659) (lf 133605361344659)) (node (lf 70926621122649) (lf 945853783786012680) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 6107389979) (lf 1116988376039227438) (lf 134148203937828) (lf 6107389979)) (node (lf 35738222026781) (lf 8043645199630836695080) (lf 134148204101736) (lf 35738222026781)) (node (lf 9224371956933029675162) (lf 1099000914557960212) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 7231790286609372577804) (lf 2105595) (lf 2105595))) (node (node (lf 1581217) (lf 1135020368882270286) (lf 7674728338052042227762) (lf 1581217)) (node (lf 118211393167559) (lf 9298086850338686091310) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258149) (lf 1098983324385181746) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 9002920912068589207564) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3473755) (lf 882786898073387028) (lf 1105927)) (node (lf 7583686697) (lf 963880277192015888) (lf 7674755365147364638780) (lf 7583686697)) (node (lf 131405666967751) (lf 9150666030031676768320) (lf 131405666967751) (lf 131405666967751)) (node (lf 140753663541456) (lf 765693303332175880) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 5570207763) (lf 13086916624) (lf 891813885987192868) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 9150485866255372320796) (lf 990900776652734534) (lf 9076653869361651925158)) (node (lf 51133264076869) (lf 14965571592) (lf 51133264076869) (lf 51133264076869)) (node (lf 1153058410315284664) (lf 891816085010481160) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85837127663781805736280084) (lf 107214866579514) (lf 846767996390572070) (lf 85837127663781805736280084)) (node (lf 16980123837) (lf 1116985074618302504) (lf 16980123837) (lf 16980123837)) (node (lf 8389369933) (lf 14965997604) (lf 8389369933) (lf 8389369933)) (node (lf 8658067577) (lf 936825693676011532) (lf 8658067577) (lf 8658067577))) (node (node (lf 100617059360903) (lf 783712100156669968) (lf 9002920932959310135346) (lf 100617059360903)) (node (lf 48933166964745) (lf 7600923349557583544374) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577781927) (lf 1004423676336767044) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 76973062553612) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205152083120300036) (lf 3260777) (lf 936830093601931284) (lf 9740205152083120300036)) (node (lf 92487031319406406267060242) (lf 136347495596048) (lf 990895279363031100) (lf 92487031319406406267060242)) (node (lf 7583965263) (lf 1135017065582329928) (lf 7583965263) (lf 7583965263)) (node (lf 2007157) (lf 97859890610184) (lf 2007157) (lf 2007157))) (node (node (lf 1946329093) (lf 900827138327379996) (lf 909834881834975268) (lf 1946329093)) (node (lf 12953526455) (lf 9298275991627431346204) (lf 990902975675990090) (lf 12953526455)) (node (lf 48934106488855) (lf 120959097602056) (lf 48934106488855) (lf 48934106488855)) (node (lf 16846250203) (lf 1098986069003108360) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730829) (lf 963875884313002048) (lf 990883184466690086) (lf 121508719730829)) (node (lf 869299194305118368) (lf 7084369475098456277038) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 6241853521) (lf 1004411579695415334) (lf 6241853521) (lf 6241853521)) (node (lf 1157563659344281792) (lf 801717706734059532) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 57727112241161) (lf 900812289282998288) (lf 990889781804892210) (lf 57727112241161)) (node (lf 114362699792580) (lf 9150666024534118629430) (lf 114362699792580) (lf 114362699792580)) (node (lf 1925227) (lf 1004417079669555274) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 81371108507668) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 801722103438393364) (lf 1106053)) (node (lf 12550791339) (lf 864791188308672528) (lf 9002902921859335503928) (lf 12550791339)) (node (lf 51132458688581) (lf 9150666026733141884986) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788191944845590604) (lf 122610311200856) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 882796790993436708) (lf 9887580933094851559428)) (node (lf 7852236857) (lf 6862972507520915324956) (lf 936856481612562500) (lf 7852236857)) (node (lf 1728595) (lf 1117012562409111628) (lf 1728595) (lf 1728595)) (node (lf 16712130803) (lf 846770192460890120) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376981) (lf 1135014319756378152) (lf 114355115524132) (lf 12416376981)) (node (lf 138001394393267) (lf 7379535391378320605224) (lf 990907373722501202) (lf 138001394393267)) (node (lf 67626206978123) (lf 122604942589964) (lf 67626206978123) (lf 67626206978123)) (node (lf 1153060609606975676) (lf 7248478216) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1564823) (lf 113262784528460) (lf 828760193877082162) (lf 1564823)) (node (lf 125357748953282) (lf 900815588623450158) (lf 125357748953282) (lf 125357748953282)) (node (lf 1990887) (lf 1004406082942500914) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 8117450174931155845132) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 846758099712180244) (lf 2483101701)) (node (lf 91277957943849737030778894) (lf 900825483422728208) (lf 9003002001051137835064) (lf 91277957943849737030778894)) (node (lf 100344827939109294114947140) (lf 927847081992372288) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856946281) (lf 828739301008310280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13892968591) (lf 107214061027344) (lf 882803388063301668) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 837755298235498524) (lf 1098986069003403332) (lf 93694038668630720082395158)) (node (lf 1089990970752647314) (lf 1135043453861691476) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621024345) (lf 97863783038984) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14698127515) (lf 864791194952532022) (lf 7248609316) (lf 14698127515)) (node (lf 68723570860061) (lf 900812289551695912) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241869909) (lf 105015306240036) (lf 6241869909) (lf 6241869909)) (node (lf 2105535) (lf 666609716570521612) (lf 2105535) (lf 2105535))) (node (node (lf 417827) (lf 136352529055828) (lf 882803390747803698) (lf 417827)) (node (lf 7896134315035445444742) (lf 1135002771931168814) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564549) (lf 122607895248952) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 936825695286984716) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208351879) (lf 3440993) (lf 8117459186528457113620) (lf 11208351879)) (node (lf 4362412049) (lf 1135017065582231568) (lf 909830486070214716) (lf 4362412049)) (node (lf 8781650092566125297862) (lf 109956800544840) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679219) (lf 882786895388639240) (lf 7852679219) (lf 7852679219))) (node (node (lf 82814444134824463330082835) (lf 131952334995472) (lf 101162049536036) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 1080949679992700956) (lf 1098987168515031110) (lf 1515577)) (node (lf 48933972254741) (lf 105015306240008) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056315) (lf 103359999082504) (lf 2056315) (lf 2056315))) (node (node (lf 86322065875085) (lf 981891933633462330) (lf 882796792335859750) (lf 86322065875085)) (node (lf 532543) (lf 9150512894450206359592) (lf 532543) (lf 532543)) (node (lf 68725718556701) (lf 14966128676) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034801) (lf 76973061996556) (lf 8658034801) (lf 8658034801))) (node (node (lf 8486285992611741450374) (lf 900805692213133328) (lf 936846586007912498) (lf 8486285992611741450374)) (node (lf 44535120437257) (lf 8855301946572114755638) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243913) (lf 1098986074036666436) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162419) (lf 765693303332306964) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885902347) (lf 3195245) (lf 945837292588253204) (lf 2885902347)) (node (lf 1089973376620322978) (lf 1135024762163740688) (lf 1098981670956924988) (lf 1089973376620322978)) (node (lf 44535388905489) (lf 9298122893429356281928) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121131109) (lf 108856349065224) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537312389) (lf 963877533110681628) (lf 990899676335603748) (lf 10537312389)) (node (lf 16711622839) (lf 7379481348182792060968) (lf 1098989367538319434) (lf 16711622839)) (node (lf 1108007568553951430) (lf 12818677768) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 68727329366109) (lf 990900775847247880) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939724) (lf 1080971125838446656) (lf 1098969576329019430) (lf 8117414157133615939724)) (node (lf 1153027620231119008) (lf 7084387489496965791790) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585317652275527712) (lf 945860936248999974) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3219847) (lf 7674674273965792755724) (lf 3219847) (lf 3219847))) (node (node (lf 31338833158153) (lf 963862685005709328) (lf 1098976173398786098) (lf 31338833158153)) (node (lf 1663051) (lf 7600923351756606799930) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 111063493050442) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 747678907909849108) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 9002812830075578630164) (lf 1597573)) (node (lf 15772115115) (lf 963870381587218448) (lf 936849883469054008) (lf 15772115115)) (node (lf 51132458688525) (lf 7896107289032050409536) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584210991) (lf 120959097700444) (lf 7584210991) (lf 7584210991))) (node (node (lf 10537246859) (lf 3473789) (lf 945847186716147748) (lf 10537246859)) (node (lf 4093943829) (lf 783712102706954268) (lf 8117513256112264724548) (lf 4093943829)) (node (lf 63228026183699) (lf 1135043453861691468) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880279) (lf 93465468026888) (lf 16577880279) (lf 16577880279))) (node (node (lf 101165808402580) (lf 878307492130979886) (lf 1098992666072973348) (lf 101165808402580)) (node (lf 138001260109995) (lf 8855274917277769089064) (lf 120953527566424) (lf 138001260109995)) (node (lf 12765696388745191309338) (lf 801722101760671764) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153060609204125884) (lf 7248609288) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 2214830097) (lf 131948912148547) (lf 7231970451485188653106) (lf 2214830097)) (node (lf 1630279) (lf 927837185985052718) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 945860937054306354) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 891789697939456012) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 9002857866071852417044) (lf 4630618117)) (node (lf 131403384938639) (lf 963875879145439248) (lf 7674728343549600366652) (lf 131403384938639)) (node (lf 44535523139655) (lf 963875879145603136) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194641) (lf 909804095508938760) (lf 7584194641) (lf 7584194641))) (node (node (lf 18143082815497) (lf 107214866432016) (lf 945853783786012708) (lf 18143082815497)) (node (lf 101717107957927) (lf 864776895462899740) (lf 936857580050448454) (lf 101717107957927)) (node (lf 64327403610195) (lf 9298239994716249522262) (lf 64327403610195) (lf 64327403610195)) (node (lf 113643749955258445950812216) (lf 909828284765110280) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14698111115) (lf 107214598209590) (lf 7674647266661679644710) (lf 14698111115)) (node (lf 8389107741) (lf 8043681228427855724584) (lf 8389107741) (lf 8389107741)) (node (lf 51133398294605) (lf 107764957872164) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056383) (lf 9002677717688710758412) (lf 2056383) (lf 2056383))) (node (node (lf 10773348921001831055364) (lf 1135024766928781398) (lf 891810588660383794) (lf 10773348921001831055364)) (node (lf 1646665) (lf 9150666020136072118318) (lf 1646665) (lf 1646665)) (node (lf 16376438980) (lf 122608163684412) (lf 16376438980) (lf 16376438980)) (node (lf 3211559) (lf 9002956940865608237068) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3539297) (lf 909808494495481876) (lf 13356032135)) (node (lf 1369155863667130408) (lf 136347495530512) (lf 936852083834486844) (lf 1369155863667130408)) (node (lf 8781650092016033906830) (lf 1117002666804346952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 945837291111350280) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161191059) (lf 138549404860432) (lf 891816085010481188) (lf 14161191059)) (node (lf 35737953558569) (lf 963856087936303132) (lf 936859780415881290) (lf 35737953558569)) (node (lf 64327672045589) (lf 122608700391432) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389615675) (lf 1098981670956531720) (lf 8389615675) (lf 8389615675))) (node (node (lf 88521223348365) (lf 1135014320964337722) (lf 9002902911963730853926) (lf 88521223348365)) (node (lf 1581247) (lf 1134999473396285480) (lf 1581247) (lf 1581247)) (node (lf 14832844956) (lf 134155384815652) (lf 14832844956) (lf 14832844956)) (node (lf 8657969217) (lf 6789203536828359393292) (lf 8657969217) (lf 8657969217))) (node (node (lf 2751782949) (lf 963856087935844368) (lf 8117513246216660074546) (lf 2751782949)) (node (lf 57730333810761) (lf 8855337975369133785142) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129453998121) (lf 122608834773062) (lf 62129453998121) (lf 62129453998121)) (node (lf 3359031) (lf 882786895388770324) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476770955) (lf 3457393) (lf 81370840498196) (lf 11476770955)) (node (lf 4094107699) (lf 1135043453861691408) (lf 891820485338775620) (lf 4094107699)) (node (lf 7583965257) (lf 9298239987019668127816) (lf 7583965257) (lf 7583965257)) (node (lf 139104933028083) (lf 5905874952) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 783718705078321192) (lf 909835981346619428) (lf 5838659603)) (node (lf 16711622825) (lf 7895990182247599030312) (lf 114356457766992) (lf 16711622825)) (node (lf 9076798001593970114710) (lf 105012755988492) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672658419772) (lf 111056580591624) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 221207) (lf 1135012670153392192) (lf 9002812842170206535722) (lf 221207)) (node (lf 680003) (lf 8855274920576303972398) (lf 680003) (lf 680003)) (node (lf 843877) (lf 990896932522786854) (lf 843877) (lf 843877)) (node (lf 3318163) (lf 828739304229896204) (lf 3318163) (lf 3318163))) (node (node (lf 7046897705) (lf 1134999473395925008) (lf 7305793459875714990136) (lf 7046897705)) (node (lf 58829979639883) (lf 900822185156345914) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943787) (lf 1099000918181838922) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 7305676346494193844244) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p32122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48c42fa81bf0f6a1de443c87c70c7a18423e3cec321aa07ec29385a7101a48c40df87b50ef21e443d8877310321f1c06592190bea06c43bf92330b26162c37b86f9245a47e44368f7b009205bc112820f230201e4109823303ae267e01080a290db1bdc91686f50bea0df403a84210806026c28981450ac920c62d381be901b1dfc2df478384aa179a36ac6e90e951b4636a87310da1149e01b90d481974e843bf92330b221634065837b06fe48449139231081610242908527089248b490f86f7085218ec4d2899f0eef1d9438a40cba7423b0c2d385910b1a4e5490390d5246207ec20488311ef601240df87b10f761dcc3c18841101a032c9d2921e819718ec76183e30b2216349d0840b0a261dfc91985a70b261ecc3da87770ef221b443c85e70bda160c2c285c30b8a48448a4805f005e032c3098429245a148491384a70ce61842418c43d03f606fc3d887b30ee61ddc4068831274a487c9d6c3e3085a4eb29d2d3b708920f4490853a3a76a1ed29cad395245a1dfc91993a527423b0c1ee93a310021dcc40683890b22163420493b7243e0fd42118c56a72b1dfc91993a527423b0c1ee93a310021dcc41b880d071216442c693b1272a409420493b7243e0fd462b84271ef64ee6023816b01454ec69d085910b1a102a9d6c0c30c76121a9d2c4e109b61324812922d244e037c9d653a38b4e16442c6839109b613249d8840aa7433b0c3bf92330b4e009c0408f7b00664e8c903837907ba4e949d0839127724eb491653a5a74a48c29d5c1fb037d4e9640287790f223b0c9d1920701023dec019807127764e929d1cec301023dec019808b230206d4038802700421dfc91985a70b22162c86a923103f617dc0df87b10f6a1dcc3bc88610f2221e49e3921f279248b49d5922706fe19542c485c324220fa49d153ab8b22163c9d553c98dee10d430b53c7806610b40618098a77310c420b93b8a75b16442c784c927594f161be85f50b11465e32a8657244e03a48cb53c38bea184a9e0c1ab023d4efe40293b5910e21e29cfc279232d1dfe918877f276a43542de9207008a169c9de477fa1aa16f4903804506f248c42d393bb0efe0e3c1df939e8eff43542de9207008a169c404877f0f724ef60fa81bea777106421993b9a43202047bd53b58f721dfc40487b10ee6203486a85bd240e01141bc922f0b4e16442c693b5071e10642129219243e3b0c20493b7887a112490885c300a60eaa9dac5bd2767481c91783dd1d854ec69168521244d4ea6353811505a14e7e9cf93a924314e7e9cf93b0a74b4e9404c53b186f2169c2c5807100560084918922f21aa17d41e29211077210f420088190ee61ec443a93af837e177c30953a9a75248441e2922ea75b489c9d5c521096d4ea62c5802b00420ee4224921f07aa48ba9d3c819112a20029d2c0c11d854e8e22483b8a7430de41c7939f80723b0a9cec5a10b1e0e729cdc6690de609ea9ccc6a7022a13ea9cbc1a3030615e43d488a710a54e562898521244e0dfc32a80cf094d4e4e024839a813b051c21a809ca72318a4326538f8312061c123874105a54e363158246a70f1b9c29740098826002230cc385270d185630c85810c294e2e08c8651822e066a325c64b0e6619429c4c5f5083a185a9c3c605011610229c2c5830bcd036606d80d90335001e2e280070bd24df69be87bc88b718c422d424586ca09129a0c56d0c62117a38fc15702be027c0cd80d926811c7638e872f0e3d4d060dc80a3005e055c0af9340a6df0174017534f837a4d3a004c00900064dba9c1c56d08b51f163c187c4902721444095381912a20629bfc7731019001e00380010b8a070a9bec89510d5209e4408826a6cf0e049b350af8bee17d4857537b912a1f1a40dc80f10354de600380030bee084a41ec10b03351dee3bd883ca6ef002400093758b860eaa9b9c77710d94dc62f485850cf9203e3bb880ea6df17d4200536d903a221c41d536b88024da641087ca8f7f225c3df53678b7a0e72120c365048120863bf8820a6cb1efc44b87c8a6c722543de53618b8a17a23cbc85911021e5a088c10f022600ba086c111021a00ba9afc107020a00ba1bac35f06e94d7637381370a5d4d6e02f81d8a6b30d0c0d68374a6af1fa44538898a6ab037413c468d8e6e1ccc10c82448d0f1a342c78686a6a74d4c17382d905ca2c4a9a9d35317b20b6c599535385ba0ba45844a6994de141c53453519efa0304762534f81ba198413c521d835604240915201a69e48742199200a69f108420d920ca69b06240c88176a457136c261922aa33b0f141ee83d91de906fe0d881be925b06e42cb827303b509fe13f919d125a43ac14091a8a1671cdc397821d064d09fe859829704fe0a4c86453498e6e1cbc09a8324925b0a1414d90b4916f22dc4bb88c304aa247a45bc8b7125a094446c519da69242ce8ce828b054242ca8ced0db050e46729a5c25304ba280a9a4d0cb23260a3c8fe53478c7e190c9395345a68a11e423f848514914d169a28a5d090231729a2c47508f6294a45bc25304ba22da9a1c0572683016c0cd533f84a60974508533d85e60424090533b8a1a140465c533980920e7299bc04701f14cd699a9337006600dc7925337a66a392c01e8e30a66b00d401d80411c654cce9998fc508624c7a999c433085e3f02998c1a906d1) (ReplayFast.packedGroup 6 0x1f523c8c8870f211f4e44b87d28f5f22543d74771912a1dc241bc895106d1cb6455872c90cb22a43964863914a1cb22c4c8650b11218643185888f5f21842c447ad90d216223d4c8670b11060e3d681828f331ebc0c147818f52060a06bc79901ad00563c080148efb1df400a47758eea00523b8c77100291e8e0d1857b10aa22743d18129029e226c36f870110a6229c3f48291061d5226025839c86170d64185430f86b20c3a188c3590621100e1be8402894f0dfc25354678352519aa29c36128a54e1e2b49386a6730e0499c53ff8ad64ffaa12c361284950ce1c39432a79f17449e753e7834e4f9a9fbc5fb27ed4f361c293cca7ab19ac9ea51f9870a47e29cdc1bd273521e61ac8878a74b0e149d2480d86f620329cec049273921b61c0886ca7270e049c9538d86ca4e329aec55b26b9090e1b2824284930d94124445f8ada117aa43c38526710e6e1c0839a8a5715a4295439987020e621cec38107390e5e1c08396881b0e142064407870a101a202c38508094d560de935488b315b422c44578ada115a22ec56d08b90b3e1b182ce85a70d8c16942d586c60b52258c38709610ca61b0832886470d84191432186c20c820ecc1b903b107560dc81d483b706e40ed4275837a09d213cc1bd04f112e61c384b889670e1c25941d38372074a1ddc383077513fe2b584fe89fb15ac27e44fb8ad613ea166c36305990b461b182d08d1b02bc346535986c24d6213ec1bd04f909de0de827684f706f413d42238376088a1dec38307790ee61c183b8876b0e0c1da43b787060eda204c3850811102e1c2840a896f0e1c25b44f78ad613da27cc56b09f10dc61af837086e70d7c1b9436f86be0dba299c5690a6514be2b4852e8a5b15a429645318ad214c2a36c38328d951a617b9468a85f0e1ca1753eb835a4faa9ccc56b273120660de8818a7530d8c9d4548580964d9aa41d35b07e1520606f80f88f571eac0c1547f8b2e1a12a3ec10b02391f8e44787e2a8f718ac324547982120c04090547783560472a3ac13502e151ce0d68374a8e306bc1ba546f80be0fc2a36c05f0ba20ef2a35c0b3015e00ba1c8c379072151a61b1869d02120b42a33c7610af14f2623c93c8a16704f48595465a8ca12fc26c84d5208d5196a3284cd09924122a32d07309c24a7225ac387096950f6085943ca8c7068419794618252053aa2fc4cd253d517627084cd2541516e3ac850d0a9a512ca2cc1a310be053c3d3c7ff0f4d515e09786e128ab126428e54538dd20c8aa28c6270c4a1692a27c36302120b32a26c857111b223c446544b834615342bc4faf883210cc7d75449a0a24ab426092a4a88f3efc79f84c11f8d511684492b309964c62a21c7310e721c5225ac66b09695106099809f02e150fe3b28716a87b15ac35183b309f912d607484b4a8770fc41fa844907790c961b08324a8730614a1bc18f02351f363f987cca86b4f040d5818f02e950ce06f84b6a86350c426184bb21e950c689084cf21e550be2b4856b096150b62e785cb0e9550ae10b8322a85309545c85427870e037c25a54258dd20c92a11c387096950862e18053283f17a4a0ec06b10e321c43c5c8510f15506e08482d2a83316240e287c510d10c9e1b08326a82f0d843748326a82b04d40bb54138e9e19d4380424786ca091aa08c35f035a0dbaa07c5ad0bd15036121940b8c5e18b42d2451189d61442a04c1b500e60852a02c3f507e2113c1de527ba80a4aa41e8927aa80b0f741e392c89f533ea4a028f9708323f2aa02cfa9280a105c7cd540787ba16b41c8536b80e610849b55405883a3ea67d68fa9085e3e3a5cdcb9b184a094452a53e18bee06d403993e1042a4dec3c75403818a031c71b54018e721cbc36953ff821613ea9b5c37d0bf64dac9fb53fd883e106c95853fb807e4fd29fcc185031e04729fbc1b500f208529fac5b3072520264288808a7e706140c781228f3b21443ce479f8fe61e7a9adc5d126b54fc6078814ea7df14342bc53ed8ece1c6a9f5c3510ece0dd29f4c75506d14f9e3ae84850af54f9604f871f00ae00ba9f1c379084a16cc1c753e180e64f1a9efd37b0f614f7637287630e954f6e1c1856d0ad60ef29ecc07904251f5e44a87d6a7af093c12c8a04824b04942dc85b52571049687d85b121f90486090818702494f5607484b885770d6c15d47798ef2200a9e9c039071d4f461c18059016e0ef29e7c2bf26b54f360408406a79715ac088802f0262066a9e4c48508de29623e7c8a70f9d05362bd814d278b21549ddc89d0f454ede0d793b18216048a372c6e50dc616920ebc1b903ad4e960408408a6b706e49ad437786be1dac1788376a4673e8c94c923325093e8e7d1841b08323ee27d1d2df08663e8a9d0c35f06ed4e7e373855b0e354e56095851ea467108420c8f9088b715b405b845aa3f302042055197a32e4a642188fb8a32f10bc21a8f909f6b3ed49828433252946063fd885b90ba216a4d2c109035e0bbc09148798dc204bc187486d80960e6a40cc66b01d209e2406c5c700aa0eb23e3c1e30f7b06fc3c3c0690eff1ecc3bcc8970f0d1dce315864c8a4f011c05140cba45e48c47618779229201442e290d503f606c43bf85270196486491985a70b26163c0df87b10ee61ef443081c5278a0ac432b9197273d1de676190d503f6149c06592190b4e)) (q (ReplayFast.packedGroup 6 0x2c5aad1c36106c6568aad3c1fb1b0556961b0836304ca3584ad1c2772a86198468e8d8b054a34c2ad0c33b111d567e1ac86df10c5567619a833b17e5566e19881030d2a099416c82bb111e56663ef87f4871b01141c694c7a98e06faacbc1bb0372090aacac7690c9153c633494f0ab271a4c13282dd0571434e36f8702a047408c91282a521a554a6017946b2a51564604a819f02a1563e2de9392ab1b0914123821b03961692a79c0ad29e5562e9ff95898e621d043245547834e02a4aa3857cab0f06bc1b7536f8336038c9b7558582821bcc297553f8ea654faac1c1290dbe0c3aac0c349282d55fe3a9853b0af555f629c83f908c64b6aabdc34d06e90af634a8103057955c617d9570aaf3154c0a855778fc61fb2abacf1f03e644daab9c5bb0721506ea0d8704aae31dac9d0556faade08040f990d6aadf3b1c0fa8e70a93b068c095853d293a15e2ab6c11509fd4bc634886bea5173ea4452928b08664bc2071c0e701c6066aab5d2eb1f8a106c9554ae98a9e154429c8ae8a6674ccc95355698a9e15442a48ae6aacf11ec2318a64aacb0d8409a819aaac704d4193445d8c6202dc22e5531820654c2ab0d54304fd557e3f587f69947118c23d84751495317e62f8c9b08c6328a62fc47908fe317aaadd55b14f611e452f555d826a5092aadc47b090a326a511c2d9144555663308688aaaf04ac2a193f0aa1304d4a84555582061a540c187e50575554e05981cf048d5526aa4813b04e9554602881c4aa9f18c4a99554d8482065416a55499032552413b554b834611e4a7055498cd214ba9cdc73927360b42aa3c4452a8b20b442c42cd859a1a8413d487984ca21e2a9dc1032a75550e06e8274aa83045427e553f8af254f6a0d8700aa770d6434a826505761f9c39655398152029c5d654218ea65082a9bd46b048d54d61c383850a5954ce05b8246aa631a5415d4c138dbe1b74609552f85da4e84a90c7310e665482a96d4ad02a154ae3d287ee8f47154c3d1552984320912a93c10b27dd549613182d0aa474dcc430551f838e090c12087412a3d208622384450b8620842015521838e091ca8fc19505a554361a0950caa3b085ca45c0b72915546e9b98802aa3349ac81b84e12481545ea0d8578aa2b4d7c09155138b1a16743445511909a2152a87c7a50ff521fe314887eaa1b536c10b8375030a0624a6a550b8e7652d2a84c217282d0c460948310826304c4099802eaa0f042c27e4311866e0c42a82c84d1055540e1cf83f0aa031cc439c871aa9ff026c30b94fd8f2a21eaa7dc6e90e3553e610b8226a9ef1a7c3a554f587f253ce3118444a9e319943a554ef835a53b63b68374a9d74dcc3d954e98ff6216c2be54d7826a535a410c8210f51539e3018222a9cb085ca5a8191282d538e3b69470a9c3154ca6fc7530af553763b39470a9b7085c3978733064e0644a5a54d9a70e2064a1254d7842e5356a5a873b064d0c4636f8310a9a716f41cd483d8ad620f2a68c8690fed205e40b8858a99f03dc07a802ea87350e40b954cda6e621daa65c049073153260e08208a98f1eec40554c58dc20fe428f54c3821a0b4aa60c0ad088d52fe3b694b0a97b1bcc29954b1835e52c2a5dc5670a61046e0c48195023552cea5984fea973042416854938c3a524aa5bc58f04f152d610b8244a967206419454b185f24e82a57c84b0f4152b63d388a2a957088c11554a9842208aaa53c189032a0472a10d4210af5529609b8530a94717441dd54a182821bcc298549f8e8213f2a4ed3c502a1526e076811ca93304241805497a30215eaa4ac109023d524e0548444a92305449e2857aa91f1b9c298545582561b74a2a548d8c560912a45c63104895126108943b811a08aaa15c77b100d5086381941b90d22152a06c7cd0f59501e4318852a7fb1e0442953fb8efa1ea29fac18310c94fbe1d784fca7d31d4c2a98578a7cb18ac12153d98fe2217a9ebc0e90cd609ea9e9c017004603e29dec8690e094e3e02393e4a6eb0e14a1d53718b564dc2998c3632835465e1b2940c9f6b0f44a10414d834605323e3c0370f8d22aea32944891531d649f7409d80760272453d1971f69229621093fc913b10cc9fd489b8072501a44bc3652855225612d93d6911f0d5c9f4488786f24fd2442c37927a522062fd93d890ff1db4326485d83164e3a428c37b26e920be2d793bc842b06d410a4213836a084a1d3c37b074d0eb61bd83ac857b0d6c15e41c5836607120e1c1b3038510061be840085730d6c15c42b786b60ada186c359061908de1ae823684df06dc13747ff86ae4cc21b4c35706d10e3e1bc838e871b0de41c6439386f20e4a252c37f09490ea61bd83a887570dec1d544a186fe1282254c37f0951128e1bf84a28f331ffc3cc47fd8ffe1ff23f8c7ff0fe11f9e3ff87e68fa31ffc3e8418390ba060a3d2c85d0f491fce42e882e802b1fcc00a47bb8fe61eea3cac7f30f291e363f9878c8efb21443be483390a220ca3c9c8510f2520fe428883e90fb220443f482d910220b240bc881102d211644788448fbb223c3ee4847911e211a06bc89d01ad21a644e889a909b22744264843913a210a3f5c89d0fd51f6e44e87da90c7229c4314781914e1e02425c8a7109520a645388288fd3229c3f447df914e1f7a433c87d1109212643e8848903b221c40e47d5910e) (ReplayFast.packedGroup 6 0x37ae1528e829bcf13ac24b8c691bc7042c27c4dd7898212fc8464dd18d4e55b26e2c58d0b1611241dc80210811369e01e80371c75366e10e813d06411f063ea87c09b3316ec02281be9b2b1efc3d94d878cbe35b629094329ab303546ac4d5d8e260d526acc659094d355612a81c29aa31ff4449426b8b1a09aa6a6d363038535260ef81be9a8f006c01380a29a870e4c9df86129a7f0e4469dd42b094934de01382749a6b167413b4d158a2a100a67fd3a30c2533ce2e1863b19e533de04d8547271133ce1e485e6903701a443885e6801310fc004881b26ed33be2e185e699d316a42e183c90c76179ca66861299af095430945fb8b3a088a133c03907221de403441978bf650349fb418b8316065c13385af0b5a34fa133cdd10b7635520cbc18b04ce065a666d3730bc9331e12e825517150de60a28566850b0304034426b8b3a1a12133c26719ca0de41358d55051e369a135cce50cde361c1b1835f198e350c6ac8d370cae0a1469d8ccd04d607746b64cc799ca361c1478cd71b350de669f828f1b3109ae2e181b706f235346a38d951a6a17dc70987a884cf099c663826a99bb014c0354cc79b0e331c66e8ce51a6e335e0228cd703f63572672c36106c60d94670c27704ea165c01181da998f0d841b18cc699bb0d841b18dd71a3a366266ac2230451331e6cd8d1d1bd509ae1b083631c5634746d3426784ce37441358cf2978f03e41a9868a8b1301fc111426b9b0e378c1e380531aaa0114713836306ca07cc0df87b10f724dfc3c5880900d22214060842f0832345470f8df70102365413581db002e028c136c16f045109ae2ca85c1274a10f41d5426980e60262133c26b04da337467b826719ca365413485f719a909a61338ce504d2194c32c80451b0e0d8c1b28bc703ba074c0ea8589004216546708ce926fe102c1e288010a420e3c2178cee978f01146c3836306ca338467483c5037e1ee4404838f085e10cc67795b5198d09a6133804506f209a40db88610f5a203c3dd858903ba06fa2c4cd8706c60d940e981d5009e00842ca8ce119ca10241e2843d10a1099e022837904d206dc20c85f504ce1ea43d6858910121eec9da93af071d09a66c385c319c1099e1b0836304d2099c5e3426d999a09ae0db8d8706c20d8c1b28d5103ba07ec0e981d51a7e350c6ac804f004216542cb85c106f200e41ee82231a6a17dc1358d47081210f4428937f101e200443088850cb233fc6a4426b8bee0de40db836106c6106403c838f10021ebc3b8826d04d62f1a6a8cd871aa237146a195c11bcd5716a63838eab830f7402281bf0f721ecc3c593730c7a0d8c1b285e70b82076caddc04f00d5354667d8d3f1ab235346a88d469a9b00e41e88053083235326a8c0390b860f44029837b036e365469a85f71c261ea432986591a9233fc6a6cd4d071d33fe1b18365085e10cc6a88cff2b6b148404084b70816008c717c59503b5384e01c83d100a656ea6d7c0391b5d37ee02995be9b5f0f446d5c0530efd33ee01b83d119f536561b083651b1f181404582229b1718f42f34d5d87ba33ea6a6c80b0f1a01aa67dc0532b79062e0cb8d8706c20d8c1b2818b0b16169c2c6858f0b7a07540ed81dd009e0084011822304fa33ecae083bf1a9a37ac7158daf1aba38bc6ca837b0b8606dc01b85f7037e1ec49bf87af075a196427494231c2535361df836106c609f41b282231a9a366c69b8da71b1e36ac1bd85c3036200dc2fb81bf0f624dfc3d783ad0caa362a6a6c3bf06c20d8c13e81b70cae3534ae295b50d620d841b282230b8656dc2f48d351bf621aaae2c28f1aa935361478d4c9bf7170c1bd8dfaab87104c30955c1832e062c1b283630b16076c00b83989bf74dfc3d788510bf617dc21e84091bf533ee67d8ccd051e335aa91d5230bd156fe01b95bd8efe06faaddc78b00d556e62fb87aeab6f00dc7da55b59a86366c1478deaab67005c1cd55b184ba09545c355af9742094461555ad80360e72ad5ca391412094c52e55a98b2a1022ad3c77b10211dfe3bf806aa3f31dfc0df4d9f8b561ac47da4d8b89d2508c6cf4d8786c60d946bfc5d100be076a6bdc4490c3135de29091f89ae301e42fd84029ad316f499c4d65a76a18426b0c5a91a6318f43094d1d8cc209da0cbc1971a61340e0b58cd18102028a584c5f72811065e58481dd19a200dc0cb87b9037e16d46c3419799a200dc6bd8809032e35a42dd8d02832f35946b0828d1a3a0a3ca428d8a8317065c0c5839d00960472681c3db07220e3c26b84bd099e135468e8d771afe362c06f865f286614846b8841b1a0656960b59336ab471ecc9b987b5276a16bc31e86130b061792a07c3d10b86014c1d64d83878a170ca074d678cb203542524d6586c20d8c13b95430cc234741528d8a961334c4ad18d6506c60d941af8d6719a200dcad38b0915e2360c0df4d6d9ada0c02ad1d5a31b1616e469855a39a6216ecad18d69290a3472ad1c0ed1ae9360e3dc878b04a201ba6bac197031604726b6c7370e8a1b2a6b2d5a51aca56a46b3cd7b19a20f946c14d65ab4635841b0836306be34c4140828d051e0a1c6b28d1d1b16359c18086ab19a2360cad380370b5e3ed46b68b1b1af656ac3898d7f099e15bc6b483e91ae956ae1b0835f16460d540b6854b1afd56a6ad2836106ca0d7c5f98b790496))) (q (q (ReplayFast.packedGroup 6 0xff61fe908f097e42021fec3fd1fe2100625f8fe887fb10842fa807503f606fc3d887b90f6a4e043c993b50f9a100c9e3809b0c26185c21e85130a82051431a86f5091e159483543fb9e7e12fc79b43a38bea18ecae140618b1e16342d3858b0062006c00c801706fe125c6f383a30eea018479e8f251e7e06c432a83fb0f624dec9bf883705423cb41fe8f330bea1ebc2e18f3107760a3c79484011e4e4fdc9cc830304f910062c7801b06264e6413e43fd88161024289843d0942365427483bb1e610fee0fd883080c3163c2c685a70b160dfc030908f1fde19540d881fb07fa416c1e88c5707f61ec40df43fb8b864dfc3d78d9507f610f4204906487fb07ec32a83bb09d20a3c80e81bf07fa1ec483288370f96102a1fec1fb036219541bf81bf0f6220dc20084a107fa1ebc2e28ffb053609e415f90288803315c142c3e5210106de189827a80c3163c2c685a70b16485c0db80611fe23f941428fe11b8a3f8c2108c5707ca3fa2142c65507a2315c2108fe308161024289843d1b2a20443bd84a109d63fa2030d21703f606fc3d8937f050a41c403090670812112421e8d9520b901860fd81bf0f6a4ed43dc87930f624e040d8837f00ea17d421080610bae127c201428583f606fc3d993730f6a4ed43d881b106fe195414285d70c1610022ebc5f508421ebc30985d718ad100624b905307764e6413c42858caa07ec0df87b90f161ec441b937f08161024289843d094e128400684e9077637dc14283e520a906de2c685a70b1606dc3d893ab242e3fc47f28fd90caa03542008fe3081610242248513087a3f846ac85c307a2014c41c880f0755100603a85f50842315c1e88fe107720eec21e84e908024db425241b78b1a162c1bf8837103e3fc47ec8655036e03546ac84a50a2613a420583bb1fc63f8403a80530ee1207e41b858d0b4e0dfc0d881fb037e1ee43c9881f203e03546ac80610a26102c833481f8b4e07ec0df87b326e606c49c0921706fe19541479013103e403c305c5c307a21ebc62b860b0bcd207e2c583b91b8a10f480887cd80ea17d48af47cb8a2612823bac37f1cce392c7348e310caa06c42c785a7051e0a8414d8e511caa394c13c827b057e0c0c1898e4d1c9e17142fb940d16110e8e2c7858d0b4e162c018801b0032005c06787750caa1f2c1528e851c660a8c73983a310821f341488e6f04f60c0c1898b091cd90e8e1bf84a5094e13a428983bb081639dc73c85c300ea17d42108c5713320e8c9fd47cb8b1e169c40f87cb054a1954067883f0522485c2c6858b217a214441c883b101e20744c4842121761024224843d217236562e183d100a60eaa4c4d217217a162c62b83d121720ee46e2843d217601d42fa840090a3129425384e90a260eec20590b91b2a42ea41fc291218d1f2e2c582a51312077410181ef0f96436470f90a68f971954067858f0b1a169c2c582a3296e09ec0f7820310a20dfc70987cb107e129425384e90a260eec2058ea09c2738ac15f956e90a30f440298c570842384c20584090a2610f425395a710a1384e86882bf213526262c585a7054a1954067858f0b1a0dfc151829d04f209ec7098815108221cc25284a709d2144c1dd840b1d42170c1e880530756179c4c48c5707f21eb430591109d430c0c86790df220e43fc15f83130842426485689990b8a065a709c30305621f343e28e131c560afc86c90cb16120c4c8554e2b8606429c5849095062642426cac42107a2315a40fc65506fe365440f4e1f857e0762709c5c52aa1365615282a3053a09e413d8f571e923d1c15882bf06263d047a181b30b8a07bc02885f72831207e14882a51e891dd62c785a70062006c3ba8f591c92207c1468f70903f3d6414c881f1f05208e1f1863b0bcd207e0fd827905620afc7ae85c500a207146ca81be8eeb033c2c7803100360dfc40f913b1e4606c40fd829924760a348fb829f04f209ec93b82b1057e0c4c8bb91910b8a014403981c50f7e1dd240fc58f0b4e00c400d881f1d0e0a3414f8eb91dbe208c13d8e9506060c4c0f28e131d41208e14c8279057e3b2a40fc0cf0b4e00c400d8019002e0dfc90b881f036207ec0df87b10f721e743c5879300c2208c98083e518ae01bc04a80f280c301d421087710132018462b4823806207ec2d381bf0f721e2c3d8858f0b16208c1f283d125da37149664823906e033c0fd8299036200c400d801706fe125c411805100a6387c1dc83bb0892113c22884e92732458c25281db0cb252d413e91ce9c3f006c1468e2a9047387c3b8481fa42e033c2c7858d0b1644bc40f911f07ca1084889840b08123714289843d221213ac02988512b4e128a40fd217223e033c1bf8c5713320f4488483b90776112421e84e9222601d42fa84011046207c00a877b00a2129485486592162432290bc42d07c6315a858c43d04f209ec15f830321b60a54875831321624f849b5911f0892444a8afc421080138ae90b91c522be389e15f82789c3f315c04880689bef0f444284de78b1e162c00d80171bee379c99282a5225537de8468fed1cca37dc27483bb20b213ac83f4df7a0fe37dc1dd8c69079e4162709c5f7037e4f7ca044df7892e4e6414782792035379e24b8de707764e646fb9139051a09e48fa4df785220a9413c90c49bcf379c88282a525ad379e6f383cf1e42) (ReplayFast.packedGroup 6 0xd2c2518da0893b136c2d6856b0ad20e1c9ea80df0972194c33e86f71ab60a3c6d643ff82ee0ffa24dc56d0bce18d4248440380a207bca0f43ff9bea12cc7068e230842389400187350e861b2c70b84bf0d62323a1d2c56b0ada17142e183939b0251b46f0417780062014a42881d02ee373c20d803f000616b47938e0d00ea0df42b585690ada100c6458c8d190626641c9849b093a0ffc40087710f5e013c1d2877a88073c9c70684bd1c2d05de40e873d02ee16b441984031e4e133c70544039e4e100c708483389861dd20bbc41f1e4e023439e818d032615a46e585150eea152c2a68c9915aa0d4c0bb481d9e4e37c46fa8dc9098610c439e87350ad2323429d853d1922417c56948059e4e02340c681930ad234a469181731a4a14544028ae10976349a402cd231a523c9c692873d0a9a1dd2201c435007e0e4c400880b100a4e043ca93b508051dee2e093db1bc11bee33084a381ba09ea201c0750bea100c03a8cf6836f19840db43ab8ad215b49e642698ad611bc6394149a6fe20dc25284a30b0a0fe41d340799ad206340c98569290a3a82008c0550b8e0eaa002d44d0d85000e1348df91c5217d46588dd3083232847108d851c1e1454261800300f238b432a84a70022001420193a7110d01e603c8d56800710642fa883b0ef6207440384030006221a03cc1491a5632c46e98ca11c42361470784c304d237e428a8e290b6610642fa8045110e20044029381106e4ed42018d5900f236a46c9866101ba09ec1898dc10df6185a0a4ccb11ba632847108d851c1e130c1348df90a2a38a420c85f50086033c443880110164e043cf8833080603cc68b80790292364c1128dc09b0b15ac2b4838727aa36a42598d2b051a355a650ce2904d237e46588dd30832328439e87350ad215742af81451b0a345c0b5816f1a561c5c02190911e4e221c6468e0f101612743cf80f29b0b15a42af855d1c5232c46e985b304d237e42fa8075007e3612658c569196215742af90992159458e39e87350ad215742af816f0e2d32c68558e0f1c0e38b471482691bf21cf439a85691c421c5426285150dee32c2855c199031a12cc08e4e198b1e56b2703c199031a521408e426984d2383c6f2c56b0ad215b42038405004e167425c42698ad215b413493cd1a2d09a63e5808d1aae09a41174d858dea38a40a290ab29fd33d62b4855c84d3441c6958e290ad209a421a8e210f1f05b42af4269807a38a42da87cb1b2601cc650856b0ada09a40a2809b0f261ee40df8e1919ea13ac6c24269807a38a42da87cb1b2601cc2fb82690f1e1e543c9937b10f61ee41098613049e06fa3e5c5690ada022c302840c84d300f47148ca10ada09a43e58dd319ea030c703848d07d237923e5c37f0ad21f2c26184c91c4238b48afc7130ac11f2e03985f7007a16d444e880110164dec3dd87cb0425444e330827aa20f03b485650ab8ad215742af8e290e7a1cd48558dd321fe37e42108d1702de35a438b50ff8ad215b42038405003216341ce50aba15610646fc50df8e4a15ea6f2d0df1bc939b62b585691cd9437e2758e18a1a30114a638392a16310c41c950998e7a1cd40b694850e2d36166f281e328da3612650c199031a426408e856b0ada38642598ca11c1e12fc25e90b11c5942662b59099215a322c70c87350ad61d0c28684b31926383c36584bd216352146e950ad8332063408e50998332063408e90991ba642ac6fc84191c5142ae2b4856d279a345c2198e28a13315a42b6909929120fe42c684051bf1426670c856b0ad21cd43a194850d964cec652509189c2132c7168f271c1d417e1a9871aa0a706a43b086dd0a760cecad094d10e013f8e01980c11ebb47e40374f498a1e0efc2b5856d1c3233b41ee83d11b9a377c1db83b5002e162c1cd4f43897a12cc6874f4181be12e2259c56b0ad212ca793c65f285d3a860b8855e8967037c2594e6d870e4f526aac5e71aaa01a2686cd0d28da3412729c7530e0939363798141064d350e2fa85b31a8538ae0d782fd2741081e0dc82069c27017ca514df78a9619cc4548de7a89a1afa6ebc7690da51b563b286d49b170bcc1694d15aa36179a584c2011b15262615f892d04f1214602a81c2906701d420f8d14906320c414782911c9520c672882a51cdd207e18982bf04e91f363b486cb0e82191a3e5c24d037d1dd624b85350a56145420f8c8c8c17145464645d78b2e0762254c67d0c1e178a24fc60508150fee2d48cf3072b53ac0df40658092012c0188019002e16f41ca806107f613042668f19002e006401883fb099a125c032944688030d4c1184065802e006401883fb098213348978017003200c41fd84c1099a4c940fd85a7037e1ee43c58793018203c4032800b012d0ff603a842101310fee1fd8dd720fd0fee1fd8e69097e39821fdc58d0b4e162c1fd83fd093e10047f8906703f610240df843d0f621ee49bf88331b2a417422493ad20e110062c685a70b16100425484bf20bd15962ae85670a8304dc29944a9881610240fd81bf0f624dfc21e8d950a2620dc25f86550a8212a427483bb20a915060fd81bf0f624dfc21e8d95097e004482a81fb037e1ee43c993c7089241a224fd08f1fde419432a81fb2756102c20487b10f72144c21e937f106e1e2c6ca905b07761124274906f09520f8c061800d00d1)) (q (ReplayFast.packedGroup 6 0x15a42b686090b8216b4883804f215a12cc0c681991a22353c70d8e0b1b4606c4022865904d21ebc400838f08324f346f942698bde17d437b8df28333063488390ad0966013c2e085ad074a18240cc8d071a1e34047a1865901aa13ac0228d3e8333063488390ad09660e942e0839f07e20e94304837b033234e46a585e309d6196406a84bd1a75066685685ad008a191c400880b100620dc3c693730972066441d8ceb19b213ac6b341998d5642b426781990a0605ac13446478ad20e4453c81988bc7333c6a584bd113512e62d6809b1b06178c31e84b8833312f42678e0c831b0e941cf85c1215a12cc0c6934f057e0fc43a187350da616b430486471a9e386c6db804503f220cc701819927c5191e41987470e6a15ac2b68647103a1ae463a8c5f09d6380240ec7470e6a191c2b58db51b7236cc275863b18e51dee2838b588e33198471345c19b9a0e948568d410966372c27585af1b9a0e94304839f0ad6337c1f881fb006e31a42868fb48a33198434244b99ab607ec67c449b8eb252720ccc80326e633ca0c6cd7d074a06640c683cd0936526c2b585690ada013c8568d0509660eac6bc8d7309d6318463883f918b1126e24d95030749126e25c8d050936360428bcd6922c5126e25c8d050092145c6b98d89083a1cd43a1839d0b1e16f4a1786cb1b1a126c6bc84bf191d145e1d58d050973441c027449b9b1a1ac46be4443842e56021d2c3a507ff15ac2b683fe874b20bc1d283e509710e96417809b088600dc2d78b09074a21ca221c56b0ada1dea1d2c7bb09dd0e369ef93f684cf037407c409b8b8a170c417809b03f6110a04dc5c50b86026c6b7857f088600dc2e0409b8b8a170c28b89990a320f9444e857f0ad615b4a368443051e0a1c85687191b76026c24d83a5290a099c217838c8a2f06640c6812303320634a4d85c30b8a15fc8568443006e145c38c934f057e35bc2e0c5c10f7206fa2e0c5c10f16221a28bc443006e026c2e285c3009e207428c889d0afe161433786b1037e1edc433851722c60e924ccc56b0ada266253cc16b0abd22762e185c515c21c647938a79113a12f41334ae18b86171425f90ab113929e62e185c51e4e2274260804f1ad220724cccd9d28da358a44ec56b0ada35e4a368ddc910f15ac2b683b527b60efcadd482f8ad615b4671946d19a520762b5856d1a191dfe01b877e8f8f0144ade478f8f6606fa221c56b0ada110a305c4c3082e182a3bac1f500051bde2b4856d01021032134c04f0e8e1cd42b585690ada31d45658c6118e21d64095814d08c2191c1344609879a0f146e645e5836a16a4adc45618c12178a28cc5c50b8612e228bc6f70cf910fe01380f8813715ac2b685c50b861dea03cc0510f8d013e02787cb2875013e0018569009e42b428c803d100a1ee43c9843f1bfa12742af873d0e6a01d467a8717028a026c03c8516893b15a43c7443f800616bc01e88050f664dcc0fa863d0ac210fc3ba8dff093a17922b0c4210bea01d42b04805807a20ba28cc5190066333a30bcbfb04aa2dda28ccd5b215a013c00187470e6a192430b84b30ad615a46f8863d19ce030428c46178b5217d421086170f2a21ec6984617884201d42b4809b028a157a2b0c5690f721ed43c993b50136185c0a286f50ac11dd624d84b31be21ee4404877500f237223bac37f113a12f46f945738b8a01440f781c28ae315b4248451994da29e424c8a728a2f106c6ea44ef8b5e4eaa276c5af037d126e0b6856922bd00261e48008888717142e183ff9a6651b46a241938ad615b4ad983b682ef1c4c345404f811a06340c98177009e34a46918173083e34bc00187350e86349c36586b109de14f456c404f82ee0ffc02784430936107c25987350e8615a436584ed0a2e145425d8cae8a2f38542688c8e89df15a464b44ed883e15a47058515192d126e1ff8177009e110c259856b0ad2126c70e8e150976207224dc0030e7a1ac470584c50ee9110e0018dff0936110c24ec6b11be5126e39a87430d95110e6ff84b31be213140018df3096637c4221849b18da0f94673449b8ad615a41f48ddb09d632e429c8c92888737cc2b78dee887f15ac2b685c50b8635cca368dda84cf15ac2b685c50b8635aca368dc6809f0ffc0bb804f04ce3722201c5190a2e4fd2133c0031bb237343588cc50e861cd4365856b0ad215b466f803307ca099c6b5946d1b8e0fc46328c7b18ea110c22085730ae2146428b84ef09da4fd2133cdcd07ca376435885ab0b8a100a027c74302ee1cd436583ff000615b42d6803f100a42c4400880326fe4dcc027849d0d6210fc2e28ced03de014424d8f4904ce030c2468e028937000c2d683bf09360fd221fc0030ad615b46be946d07e212e46f98ced1b2a10fc70188338ada123225cc56b0ada35f4a368dde809f000c02785c50b861c62027c0031c3a0f6401f85ad100a42c44008dff10064dcc405878d0e861cd4365849d106612e42cb804f1abe33f441dc1fb19b9013e9b180030e3237b49ed804f19fa07bc6aa48339c3a15ac2b48e15103b14542838ca4900b136c2678e1c8ef73624a368de88e3315ac2b68d8d28da37b224ec49d1bfe387426784b30ad2385428a8cae897315ac2b48f40893b00fc2d6873d0e6a15a426d90b1100e219c24e8caf0a7614f433e8cb715ca194c32b86550e32) (q (ReplayFast.packedGroup 6 0x20748ac541b83ea077c748540d8d664bf26f3cde70ae9427684e940ca83307cc895540da236077c8b2509d83ea07a484e54098402079c0f990a4a7f7152c51e53f78ab65292445c88b0d7d4f86ab38a5ea7bf11c423d8b9ea7b71d642be53bd8fbe4ef29eac49709fd4ef63f482b7046a0c329d7c11505a94eb62108f16a75707cc7f65099867e4262679c47b19e54e9e36f87532a754e3ea8b8e52a7134c2c0fa911ea7031d6433a938089e3040c27853818aa6220419f941aa6fb51642bd537985e21b327a1c75916d1380e10081f31c0520ee41d8e039e861f0c89c489b9136447c7f28291217920c64188e028f870a4415290c48b8f1f0c2e353779d060a3c75a536d8ea6152c2bc536b8aa60cf46ce5365821e12da9aed0f903e63baa99dd33b040207d473d533ba23607cc78452ed8aa24bb297bc76125db525c3ff488b90d2222a93dc75d0af93d0e41d8fec910f221c7a14df7a4f637da960ce7b21e20f7488d487180a621c4677528181ca066a900d3bd0fed3dd69008f811ee610647ba52539e3e3c042108e449ebb00dc7ae52438672367291ec141027212da3c3c03709de0f44029878685a704541694d4d9a9a1ec290bc7332961368602295c49acb35943da487590ea21ec9bd87bb26f206fa428cda10f611e5e0d3850f0afa03263cb80c88b8f171c42851f9826a09e419251918fe6111a8c0c3cf258145de9798fcf08364ad28b1d07f051a479a3e9c0e51be11e3e3e9878ea2bf068419e888ea2bb399c1468eb6a29747cc146908a9df743bc78b8efb07863bb2877d0ef25020f3c95550ef878e0f6c9654831906239a41468eb882f343bc73241559096345a0a9c15302f20552888c041037d442633a8881289a1af2877c28d1d6943b6078945a9edf0a3c7b750b1873e13f284cc55311024f140aa47a38ea61e8a849d46d27a20902848c3b901660902837ce2900be18c4632506b85ba285a82fc2e317ad3f8e59882e1162138ae7158b549fc3016c0ec4f4d9e923b1c0f48e889e9308040f3914a9e8744247f0829121713d069eb82d49e4f43ec7ab841b222130e66188463187138b60a083289ae735cc88890fb082e44ca715c463169938a602f81d69c4339ac0f48e82858b016c1624e179fda18f47f74e0fa25618f48964e0b840217142b9937d0bcd380e4188e8694c7298c2318a5c9c030da46a886c29bff19d46f3857c9bf31a4c6524df79e2a46747734df39dfa3c841e28eee9be30c5413d4ddb8c7a4a626eccddb1bb137b61328ca09bbf4bf431e92fe9bbb4134417908c9bb7190c31f908a9bb341bc31e906c9ba71ccc3a086d29b9b1d3c33a86be9b9744ac0f490a09b933d3c0608e7a9b8f51bc0ec4dc1a1523f541489092910b10644424813a6ca070a3e1c7c310262032162c2c503b136de6e0863f1b6d370689b8643223936ee023811c9b6b36d46dd8e75078639da6ddc3cf07b643b26c9c1a91b2536e63f182bc9b6f18f488d4db59cfe43d41e39102902f205c2be4db3806a39d26d6c6930d7d36a61ec8f189b4f06a42878d929b434dec0da4d9da8ce46043ff4d938ec253a43ff487190e201a26c6c6310921362e39987410d9536262878d85800a15f26c1c1c71a0d112e22586189afb1e4c1fe4d798d261b0a6b9cd7321ee10748774d73883210bc8864779807201a43bc88849adf51342be4d6b8cea326a6b3c23b0c65358e6b190ef08423d2a6b1c43308323d326add2b925ee106c7e94d5981c209e26abc44b2749345668a838e9aab06e49c7419786fa065a6a2d5972a51350ea05958c9a7f17f42054d3b83e63f8a411c5a9104532963a78ca49a7310646a14b098b522c22698c1f52b4534ae23895469a53068cabc47a3866a1e8a671c4d519c5349e01e81be8dab0d8436a43a38b520e8a692c0ad29e9348e1a394d69a2f04bca624d0f8a86515267ac5bb19e934363b693a089df00dc2774d078212362a682c0451b4d33f619b958299f30d24a844881834653820dac1b511011ffe3b087fe99ef15a49ae4cf5808a0e3a0ffc01d003e51420f8d56f03e207fc7414cf388e22d1a676c0730bee084a675c3db09ae0e42671c5b707b60e4266fc521081533160b680f89973036407c4cb18d4e5502657c1ad2af532962868df699431a4c15d4c97868e324e10b8e4c991f01fc03d8244991715ecaa2844699071d74307941b2a9531ee013801b02ca028a638c1370a5d31962e483b898c301640cd4c5f88ea12042348a5895cb120423f847514b92b860fe956e906720cc80b82871fd120ce14f8289218120be26d84e121090f0657083c110660f4441743c195c20f0477283c91dd52b86572883315c220ba572c3c11dc12b8641983e324f1266688d83cb220920be417929690670f5c419489d8b8a070a44dc89b051a0a948ed489ba0e20a3c8094887910e0a3c146905c910f403c15291c4907720ec8fa82a5203520ee147828d211920ce1ee83c7258120be1f183cb24fd0f061e08f09078a3bca1e0c3d507823be240ec3dd078e4572401d4f104f5066628381988e871d0c217841924a51d0e921841d24791bde13282aa8c8f1814045855b081518268359119054a4c1a2f1c0a908e6187422345258112149420545c18e661cec38a44b98ec61b2a259c76b1c5509a60d384712afd06663ac92f0831b381c1d2837b0136) (ReplayFast.packedGroup 6 0x4d2c5135631acc2275419b8a26a1a7434c1884bd797ae58c2b34c2110451599e03f8228accb0ccc19a8ac6acc71e7c439414f867e053aaf7d5f32bdd5986198833d13a5597e14f9070acb7331cb2d8c40acbb59041288bc0acb709445d95225a4421ac4912540da43e5034980565985ba2f6ab2bc47b08e22e7c1288c2897ab2f345b78bcf1a4a2f52b2ac1a90af9593e230864a8e3f593c0d580a10e921d1caea8209004a041c02b871f0239594e24a9220aca31534921561dac3a291ab19c33517f5535e43486fc97af2f5c12e9632a3234644521549d8eb25914a4e9640a7c3291453f8a5f27c206a43b094d6ac9f267caea4c8788f611c464352ed8ec24bb25d3cc3304a22e9ab26cac504a22a92064c0c90af5314e5e1825118a536163ac86910a0e3612b25c50d1765592612989ceac7b0ebc658506b81d212da5b9c25105b22dca5ebd63d17ad288e511906b1489288e1738a22ac8f328c62f8a48ac8b2b0cb21c255153159066288255172558fe242847b186158c650b9631144158f612a8b6eac771d4c64556398cea19e45384d89834e1d642408d88ac6f24841288960ac6b235c12988c0ac6709445b8563184a62802b17c47b090a58b65d2825118615876509825314f95856b0e9614a85328dca148a52ac5758a4b11d623141958a6b14825504a2311a8c8c47914712eae283850d175609541288c409757186c3a096292a0e0e7c1d786330bfe08a41958b8b04ba1ffc5d587fb015211c48c85629971a09745dc56278a1a58965058a3d04a629b2b11ca3f04a629cab0fd33f2c3e588c2879614ac47097412a850f1709587eb0f850f14a5587e2878a372853094c503533fac3e4cfc6278251177d4cfe99f9428ac3f587c53d56218352538250fc691143d587e99f8a44ac3b097412a8b848053007401480a287db12441f6561b9d8603047bd4f9f9f3e0f447e15619a5264bfc88b85b31b41267e00b899eac2f351c13d5615973209446115613878a33bab08d211245e0f149034df18e921d1c3a082d503364a046f8560f86662fcaa17c553285d4a063a4874701c24a02b06d08522620a348f6560b868e08b2b04c75f06d1205e04395ec87cf205c1f356078eb60da2b02d1db050e447ab01d0e123420a3c930560188364902affc5c90779497e92f863d24b957f620d904ea843183ca10483f907e3fba785d5fd0c8618f478555fd9e1218fc78f55fb8cc209e2afcd5db17f60ccc56155f7851e4072700c75b1c0157a6918863d245d552e2e18b08a3d3383caa5828d23d14b2602987bd806e1ef295fd5db2bd13bd695f92c907c60f2477a52c99e2a0f2c96452bf9e0e4afc1e892fc9bbf377c321863f264557d69538f13078e4b1a877d0ef1e2d458e8b1912aabe757cc1ec83e51d9957ce92283db1db557c619f8c52abdf49a492083dd1dad47a68f3863d23d157b62ff8222abd73c1c94983dd25f90ed62e483b4abd33144561833717f51f6e3ed87f695770cb419c833b1575579e1158231068e088aaf2c1bb0455578e1738be0a5f31d6c3af8c7c8c174b6494992f90c164beaa02d4050b920fc2af0c22d064a088a60fc50f0a0e307aaefc505189130e661c846f08f230a23bcc5b30ef1543e0d083392b6a543c0a54aef86720cec57755dd988a2f6c61a86931bcd576e19c832d157157563a4873b0e8e1cccaea55c78e921cec3a387332b8d57662fe8408abaf4b3c1e392aeabab083c10482f32b8d574e03e807b033533ce67989f308c627c2ae8c017003202e2234c46913e5573e02c83b8ab9b0994a9855cb8aa22d22ae4c50516c9571ea1681daa133068c84c4de78a1a379aae2c27b05a9570e287957aab8317f49d2535787ba390a869d35721a556f61cf84feab7755dc185414f8dba151c095814ea72f14f40959396a4f7068c094927b27b20c2aaa6c2d7040950ae0dd81b9037a55328b5d16b040250aaadcc0dd2b4956d60d0833906d112ae25593feab6712ac33655ad834e11c42be4d9d8a963672921c2e72485568e2cb859d0c65053e0a794ada95a504aac6c4631a49560e33a8198ab0306141ba54478aae511aabdc74f2af555fe2bc953f10ae2154393888d10d21aec31e8e52aaf7068ca4e557982520ccc9f8556f837206f416746c1a89a1b02a4ec33f293955b69eb9398a93b154c33a949d0af1559eacf86df066e226438055518e9e19cc35f5079a0f212f4827554ba10218f483f5547a462481c2198f7aaa830bfc6e9553b89f613dc08983b8aa5f0e1c1c184f6aa53045416a9399037a0e1c33585a4aa370bb4a9781c710b9380e7018830aa2f0a8c897550985224302a0cc6e1025e14728b5d4192855372e6e581f503be45aa362c65f0d111b0636287230d815416389868683e32b840f8550385e6076aa7fc01703b553d617f8dd6a92f06a43b0854f292e0b94ad054c58ea65312858c10b216153a605c819aa94719d43ac94a2a9c3068c4ea4de78eb219e42a48de6a9af153c19d9497111d4bb60d4833925d9534633d80f109c905ee3498d7904ca3624444817b0fbe3282a62c54f0ae952de33c867516bd528e2ba949d90ae215444688690d7e1c9ca09545b886a3e529b2c4fd26ca13daa2ccc810cf231baa2acd172a0a3492a23c701287752b40a7524f87f2493aa17d51721a5367619d8d9ca85739fc0fa8f14a83f))))) (q (q (q (ReplayFast.packedGroup 6 0x3b341ea8ed293bf277c1f183dd247d277e92283d724b92606335906a92fb010472b49398b66049249ad54529e5205e29e8c8c8f9f31f41708bde8f2f1d042e4953b07691df683a84c920951c7e2dd8da08c671a4c15c414b8f4a052a30bc38307020fc2193c217026a0d1c19345f9842e0d24114451d8dba04ac2a3851c857b50ec381426991024f6418841c586761df4ada4093974e297a02ac353273d003e00786170e3e1894115822300425752007cc3b0e3e1ccca5888170c661c7c3a08a2304d2277c40b86170c521ccca58871f00aa595c2fc81a70eb218a439994b10c361d04049800f05ba2dbc5e780a7038a0af4554400f8e6652c40d387590c6a077430d8797015207140078aa91bf22b02007c7590aa6003a3cbc6290e6652c45e78df9186d024e2fc81a70eb218a431a87332962077430d8b752cb225f44c08b93187a0d6c05381c5158e024c2868c448bf318a412882e727be069c3ac86290c361d042fc95a10ff6216c3f984fd0af60e7c2a78b9f0152111a2fcc1a70eb218a45d780a9038a2a9c9768ba8838b1cec30d874103560d1ca0a8135064a14d440c95bd1915015613489df0c2e18a438f8733296207142fc9657034e1ccca58805517a60b746fc8c3e8db31d646ff40558cea069c3ac83030c52189439994b103ba1cec30d85070d2235bc2be82d705ba215c429885516de2f3c49a8939111a1f3c414886906ba029c69586bb088e218c1fb86d9041a2f545e680552b8e0504299854f1ca6008440c832b2bc117e64ef86170c521ccca58965713be09a417382510e3e185c0e281a70eb219d4ad08d6f0ff6216c5d183a18a9e15ea0e2c6290e6652c40e283a12cb257721d0c629038a09441738bbd0a0e08c41958d9284d3277c30b86290e6652c430d8741190e0e842fc9539034e1d4c1348797068e593415ec5532162322a134c9df0c2e18a439994b10742321c5328c4904d20b5c10742698e6652c430b8629190e54e45c8835d17b2040c53385f90e7609a419283472c9a220415e885694cf069c09381350f32593442f888084d32f643a981a704c62064a9887e510b609a42bd8c4b0a6a5612532c25116e60cec5dd8d930a022ed24efc9df0e3e205c39994b10c6708c41aa81ab0c6528ee3fa87e917b64ef24efc71f0e82277c511c2f31aa1277e90086170e6652c438f8a2313be2814b278733296218a451d80ad148e1d3c9fd863503ba186c11883472c422754007c00f1915277e4ef87332962288c90088170c2e1e5c19583472c9e1ffc3fd87f310b606a43ad86290c361d042bd84fd073e299450994c114cd277e39994b11446480430b89df148e28fc33a85070332224442d964f298a28e215ec7e329920af24efc73329624804511871f03524a2c118832b068e581c6c987fb0a0e216c53b888113bd4a2eb278616a403185c314871f0e6652c43a093e105ae354451151098cea35be3ac85071ade06625d5c2790b424d7a410cf8301823b2a40bc1072ba918ce3f8822a8c2f1ccca58933f0e3e1cec3ac8821034e18cc5d5861703560d4c38b871b045a58bc33785350fe215ec085810910ae58ac5eb888d05ba066230bc73329624cfc41086332212591430b8129066643b440b510984a20974aed8b7f154604a48768bb297571ccca5881a7175a2eac30b83350dbe229440bccc718811fc63a487470bfe088c40b808303351f9e1ac869305ba099439687e70fe232266508bdb82fe0c3a5d5c1a704a2097419d8b7f0dbe22945d946338e6652c445b871f2bca2eac5ed863297571cec3a38741035604d41a3956302e20c9410e80f701ea533c9af8c892ac918ce410871f0e822eac3198d51a972314e1158313046118ce3a0873329624cfc5d68c53034e1cec5eb82dd293a141cb0f9629287a4ffca9393f3103218cc2ff832897571ccca58933f10422eb462981a705ae5274283961f2c5250f45d54c5384a209741738aa32c9655ea5d6d65d04ba5902410c73329621c7c6298d512c3a100439994b1267e20845d68333025243b4b124fa981da04826a8c7332962208499f83350dbe35447d487332962208488487590c361d04acf86910d26588c5eb956d2971442636f83350eb21ccca58861b05e62f5c349959f1f5322649fd94129aa31ccca5888210dbe0cd40d488a52c49314e39994b1116e1c7caf287490e761d1c3a08c3b2c3a314c0d58135068e558c0b88325043a03dc07a935f299e066c644c057016a341cad1827898a74cfc33a87592c422eb42a9833f18a6290cabf933f18a6143451e4c538aa6589c9214c3b8e3e2f6e1a48230975b59ac4f047a9834e1ea2532c5530a9e2762452c6730a1a152ca9f4821acc228c23e2cfa92516229421a8431251d1eb619a8bf48f5302542a894908f2f1c7c118477d8ab2480233bcd511b9919c6a018f7701823b022fcca65175a094461d43a198a629fa007c37b0aa60cfc440885510d2504c36d86d90e4e4e0433a8857111a1d4cabd81992212143c2e185a919de21ac9bf87af001e0eb2049c7592b5a214c414844710ae223469586931af2218c35f85c30bf219c433b87af0f5221ac67783a107a21e5c0498095011e1df441080fd272d071623d84711911065e9eb8dd080ab17d42e185a90f5a065c3e2823700aa07125bacbdb04a22dd2b19c33b2c6559aeb2489d4acc3) (ReplayFast.packedGroup 6 0x3812004c003001233c41d285af0eea0f8c04d848500f1002600185af0eea00241df809b019a190c70240cd8e8e15c2004c77500061d1c06683ab1bea15b4711800909163812004c00907f5026e04d85e710e61eec2778cf0819b33c468981931c4a16e432b80cd1bea07cc01e81bf0f6206c42b4856d080a37942f78e0d06fe1ebc04d8002819b064c71285b91a2607cc03a837d072600f40d881bf0f621dc4066804e8327344c0f980c1032637843c38002832707cc1c9803d0ad615b4a368d81032637d43e58d91046a16020c9c1f30326373c2dd8c89187d064e03a80c1007a16f40c980990f261ee47478e22832710540c983e91c090e4e2b5856d00a2014c1c94d4d89d6503a644c3dd0005033606780cd1911195e32b8655191336947368e0c8e8f1d1c39a8648911311e4a0148138ea64e3a3f6c04901451f662dd83db1b41160603985808f3704ec07545818f3616042bf881304251e6e0df812d0f62160c9bd82128c6f16bc0fd95b6825b35340df40fd85ba099434986df0e9e19d464487d91112226437b82a91b9a1af438086ff0082134c2d480fd0fda33f4187830d025a17dc3f3863701e61e6c9da854f0c2503f633a86df0e9e099416e8c8911321bfc380869311121af42d487d90dee373415480410fc60ae465081e50b8a03f43f3863709a6154c28780f32cc6179aad6c76d0c9132263ef87e9191152be64380b727c1515e2a981a32a7d150e2a19557295e515aad1c69b09ed53061b2862f0e95392671a8e49051e38ca09fc13f298156761a694ecab231674345557f810a1022aafc10b28ed557609b81ab02e554b6a968700aa8b1b9c38d553d8ace5612a9dc1410de60c92a9cc2fd06e14fbe34d93eeaa57197c9ff54c98b7a0e5aa60c13b005d52f63738532a96f0504a5e549d8dd61bbc2d25491ab4e0ea2a2cc7650c9933460248cd0a87b031c000543b846635faa14c07b01024e0a681c69b27fd08560238d0280ef4dec03b8215025a1dc2a0dc76706e135262dd8d48a82b1ec42775409902a50163dd84eea8071d742bd52f783524bda651d647194611c462a53fb86c61a743a5449f8116127a9f0c05f27f54d0e9a181daa30b4f84152828f20193dae8c2918907a23a627a9cf53051e3daa9fdc5d107714fde35184fca7c33f7c14890b6a7bf53c413b53d982520c44a959590a77b516433d867518d926de4db89b90cf2272a4dbc67b0cea26da9cbd087209e105c832528f8c324a3c204536f8cce198c3a553658d3e1d2c33384fea5cf1db4a3d528f815e09123c7c78f04bd197632e865b0e954a2eaaf830ca4671d4c2a5867b0dbe54f42ba46998d321a5c2d252238c565652910cc0904b628aa08ac6a702291b8e34e8d8287671b9c371873909721a049b283b30dc93d163ae8f44a4071d8c38a4f45834e12142be4f259e4a0a447a244af8cfe12e2037c69b09f901b62578532800301bc000806c84a7094c58089fb04a22cc2900d65b2c4945ce2e6874aa12b52dc84a506bab3a41aa8a7d3f902e5429eb0a942884a7429c12e825313cd429e57a825513d90ed670982470c620ed2851c4c309b64c6a099c0f701ea0d94a35819b0266533a84acb5d0cf62db283acb3313fa09745b4424983720922837c33506762fe2835cc27065a301a7d6d2f52656145498d44b18cbe12c25d7cbaf256d3e3e2cb95ce975706f4082810917553dde025839897b71fe43fa87e30fd22f6c15d4f49869e53727a0c73b0e5e1922760d56d2751045608a8cb12732321c7a04e938e5e1ce43654e9182120b520c6c18d00053a3e0f98d269037014c31e85a90402170c1e8881a9d134c941e892cc9c530e0c7444e21950e2cd419b8b1499d700d46754c3d8bfe30f25d1c5bb1745355e31194c099c700e46714d278b6a349a69cc6e727ed0b4e35382d2990f17447144c758bfa355a1a5c34b2ab931a61c1936e9877185ca024be798d238842808c7485bf30ec16f8c8718650b7e16f82eb17cd321e1718bcc97c3010c69c4a77990e2f8417182eb1795172e2e5906e94cf299c53b4be197c20b7c6124c65889e3192744c5c90b49103e919840f084a10b42098f8e9cd739ac7448425085a3dca744cf770866480a735d223241a109c7c04e538eb215e2715d2a71f82106c9734e218a1a31a6636850718d1103e2078415084e4a3a207cf9b081e3eb26ffcb4108f22cda6b3c8ab28ca135c25e907a8a5302242948142975f4c6c265908c968f38ac23c8b46974f2ebc5d381fb03c645ba6a8c5cb03a934ae91782011d85321e5928b4305c22c2a625c5af1eb930fe20d8da0987b172c6b34c3b969e2c9c1708b0c968f11bc5a34c37885a104c7d341ed83da45cc89b81e31e3d07b60f68e8503ca3a4a0f6c1fb03d92f5690f8ec307c648ba5e9c3dd078e4b5a5e7c4c109a64c625dec4d909a212fc83a4baf9d1e3a040f28f1a974f44c40f790a296e75024a0d8e2083db429c0f7913683d716bc99741e183d607847418e6b03da39c20f0cb7303f207847484b7396e63b1a0f5cf49040607ac0fb90a4974716cc2d69136973f16bc2da85bb25692dd62e581d696e707947444ac78caa195c7574aa995523b6c73981e51d152aa655490e703de4252554c1e303f6453a53bcb430a0e2cf2533c50f2b9129969018ec107ba4882511d04d07ae39924efc9df1db6)) (q (ReplayFast.packedGroup 6 0x184009901b1ca2405c03990151a9a50247ec4073811e014c0198061086a406468f837b092e148424f8fd91ffa06c403985f70f0e5054a048771017e02ec03b940f01fe035c3d54013877e023c1cf8421086a5214025801323e23acc8f691e50b6200348ef80df073a163c7df4013a90a0efc047839f2912162c2d3858d0b1e35b400991e1218a3ad48f391f5007a014c27584bf0caa00ec0ee81e303ee45148cc82c509f203cc3c282a1234a05b480f8ade81e74dfc41b83a9094210f42898404807700f46d58d2680270efc047837b0842170c079801323d6430475886530caa022ca0a85e522f9004e00690c91d7250246a6400d89d6170c1bd86b1097e195401d8013001a0eb4408937f101e219c43588610ac219f2079d0bf1d5e18dc8f186b123b9023e030842d084210d407983bf011e16a41cd83e91d52403c8e091bb237e5224a42858f238a42e435881fb09de1edc3d9886726e617b43079371097e35b48de439b885a10d4210806101e6023c2d483bf23aa404c8e39489290a163c8ed8ead23a642f40fd86b11a4e1edc3d9886726e617b43079371097e35b48e840f381e60e6c0488f7720250e6e7bb900e81e73ddc80840919b8a11241cd8017003256a41dc408fa3ae0fa48e1403b8caa170c2d884eb0d62129441c883726e6220c2544015819e0dfc01d8053079e13ac04885870b0a0eb440a879f0f1a0054079808f00cd0246067803b00a613ac252907910810186210843500c2006c013839d0b1a16f404883a7054a473c66f91f0874f430c66f90ba8123018400d839d0b1a0e641df8027074e108404884a70ca7194c8f344a780c2006c1cc83a7077e0e7404883e90b7a00ec25384d909823892253c0ed204a20ea048c42d217a474c8e891d709821e72030c091074e10b47e58061077e129c85e879d23ad129e0488fcb00c20efc80584a7074e03b41f49025218a0a7c8d2883b0e2616f43455025807646a486091dd204a46fa8d4c03b0f3a42e485f805309d6503c067881520f31e7c3c680f3203f02540334061874e03b4046839729920e6403091dd217e407c8f04fcba016024425383a7084210d47e58fad2176473480fc3e50f39402e25383a7085a10d486191e5203e477ca1184e9054a402a80fd0c323aa0a9480591f109d653241f491c08123129c2108435203e3f2c1d3803b085a43048e991dd03620dfc06784cd23d653248f383e909de02448df5025836213bc1bf80cf0123014c3c387b101221dc27e5d1cb1f5a47927dfd42309d23efc7d68fcb21853efe7df90baa03f129c1d3803b085a108421a84d909823894a1184e920163eb48e390bb239e53241f491cd1f7f3efc8dd500ba3e2475486194c907d247b47e5d1c11f7f5024a074e25885a42fc8e891e329920efc1f491e1237a13bc0fd8daa894f0e9c2168421086a16742c7839d072e006471284a709b213047df83e92016102c7e591ed0a424782805d1c90cbe473a7e5c59d0812102c21e8fcb0cbe14848f84fcba17e46f4a048d949f7f47548e38cdf23a13896216842123ce474c329c3e9237e43048e58409281210f46ca44a78b1e0e7400c83970b3a194c1d3842d084210d471291d7077e0fa48f691cd2386337c204840b00a6478421e8513019e13aca4884a69c4b0e9c2c78397077e0e7400c859d0ca610b421084350f3a430c85d90bd08160fa428990b91c4a337c85f4e25819e129cad38d4c8f3b16a401d84ef03f61ee47ae879d0f160254035800d01e50e9e076842d084210d473683bf1c4a39bc7598ead1d560fa475a8ea91d62170c41885bd26ce006400d8fbf1d5e033c2758fcb0ca616742528409107210f440783a69f9710d4759829f02ee3a92712ceb31d5638949b3801b1d6213047578fbf8cbe3eb629084b69cdb0e5c1cc858d1d663aac00c806519be3aba712ceb909b23ac2711c28f05420a948054e0d9c1a0a3414f91a89c1b40fc143901e9c0b140c3614df585f2561a382c33f0cea1c120a8c129066e05426f2c76b2a71065e0cb93a89bc31634ac84dcfabe637da3c3c1fb0f0d36966d289ff04ba2cd26e6d31d0c7a4c7a6d2c25904b6291a6d0c417083a4aaa558cabb2cca2ac2676c5c52a45213e11a8572905b08d4676451f869e0dd2186c56b29ed0ade1a794ec82ff099442b88530fc61fa4187830d02fe084415b81c1048505f61fc86e1025e345c28f884f02fa20b42224d9182520c2a23fc1ad2b3905ee287875d08fe05ea421c84310a9360629c83f90a3f15eca88851e9afb1c9c1874d538eda0dc2689c47111011ea623d87a899e30d3ca0d4c898b16165c3454c3f866a03f2213c4271fa63e742128fba92c725944b1802e885710ac2148f9a884f30fc2138433261930fe95c842d2535268e4d1842708664c224d1d2b5085a4a5a486c5910b4224344d1899b1342269c4ce85dd0ce61a0c7d64393884a0e4a61bc16d0461206e8c291b9051a41423e5c4bd09aa3efa3d7d207244e132c8124415882a30dc96c84211f65105697f8fc5082a4baa124c1bb04911dd69cc935a8caf32c464382d28bdf0b9c19d8675055515c63b482f50da5108ea28864887f716d467f8d26875735f43dc43938712229c21384231f950df61be90812556132c989437da0f2135c26092a283272b4c2a98c90801300246a9409b8182206a004c009019a) (q (ReplayFast.packedGroup 6 0x3e9425e8fa6a4ef0e1c1c294b7129614d40a888ed0a82437e397947a886f26cc4b488c30152259423381a724be14d4412815512e60e041c28387012a23b469c8541130625b436b87530af621544348437086603047714437870a0e1c21b86fd09924b92412c825104e20a442c90df088905564d9896912ca497c29a88c3034e119c0be80a902aa4a2c2bd927710a54a2e3a6947aa4ef26cc4b483f91052212c2228d170e52252c9ca82172c1623b20aac8c3034e26cc4b4896508ce05f4015801f02aa028a92fc8c3034e26cc4b4896508ce05f4015801f24be028c49f897302ab51ec29c89b312d21d34397857b064e214c0aa894aa4bf0e041c287c4a44f24fc4b951ed870e143c282897b1a0625c28f2c0f10cf6511a0bec977118626cc4b4861d08e602a41c08383070a259424881a70eba47940be89830c1e153cb1d840f2532023406483c707de25820bec9b312d20e1c67b8cf912e6252c29c817ca3cb25940158381003e0e14051840ea3c71a3c348950712e126ce31889b29b03252c36e94b712e526ce1c18385016e117a4cdc8f513362676285899d136636041c08387138536062d085910d1533561c183850c52117a4e1d30f254e132499049b787060e1c6f149b587020e1c98792a7099641f24d9c7650e361cec32687650e361cec37483bf0056167c1c18385091a117c05b8cd4933b24fc2a48537133926a63148456933723d44cd854911e1266e2858381254e0e2c478493f826e54d22aac5550a7e270a493c3d124f923d647a893f026e26cc09a89530322049c4db896d119e1d840d486e1124e26a42388d811335249e1c1838508be18c4314892704aa26d24dbd4ef127e064409b89b307060e144db8459135255f44cd49b7936a24fc0c888cf07060e142488255136d26e69a49472936f4d04493493f8b42164449f868b137254d44d991e3067625b40d6899b29da15144da8de50c1e26dc99651e3927e26e4a9a89b307020e1429d926f0e86266a49fc5a10b2224fc344871c927f54d44d985a1005a478c49f82790696254c3708265070e3794681896d13620b64196869517b61ffa8f1c7630b4200b4a3494fb04f5477e2c585970845477617b9494a3a34d6caa74f27835655926b1cd631e4d472ea578244a393296c12b8c2aa38f06bc3b691c185de4e828dec331114946ee287850b188546b636f928aa35318fc1345081a1022d326ffcd0327ae51a2572cae51bfd461681e90e9054a49da7eccfd9054238327ecd1851fe20a2c7ec518585120a8c8644b87849e281a2c3c587170e093451c517d964a094457b50bfa17e27c28bcc34728e9458622895d0a2b32a2c9b58b50a28b0bbca27513d95121e8c58b4a83950a2a5461f8a82a1f72c5c61f8b4487cf143c2f083e68637180c18d8222a1a7153c2a48b5ea18b2bd46ab8b2881ff461407f50bf964e094457c50bb8a962d4285cc9051162094447f509baba653a284bc5bb1b89119623e846513e5420631a85e504ba27c283cc6a72a5141d632f868aa04b420c7f4828f202d407e53e825718a1406639893a0a02b096451e501194be143452d466d8e5e19b2807c7630da5402e3a9855321a53aceaa795d91d653ff699184d721151e7e12c825714b9109e3cf86b1084d179651c85e5164d3f2e4f0825115453efe07493989d6718641214eab843608a2736d0f52242132c7f4410f821e0e9a5d1c65f096d2e7e5cf8ba321f616a487c4e258cfe1a042d24ddb869a50426e2c0451b8936ae6d586431bb53716a6383909b574a5c31f92b48d6744ac359912e9adb12143d14d4d818a54b25fecbfd20e9347e0d58133023d2ff65fe825b04b229125feca7b04ae313a44eca6d113a2d6a56fd51915be40b426a903e95bf135c26c92489347553c30c489d84ae310244ac25b04ba2caa441c33f17f921869a3925e90832c0c12a89fc905b14342808b6490374144268904a902b205484084d5211d205626b84e1264d2046b168a5c8f7f1f2c7de84c91f8d1ede2e6869b07791eae11a85f7113a002c109479f93463f3c4d18fb7134610947cc479da09a136495b47758eea09341258a3c8eeb2e2c12b8a0a8ee301d404c46539fda0a2486246378c6e425c0f490f88c6f07d40ef91588ac315840fa81df22c1158688781e9213500ee2ce803a8a2722542b085128bcb096c618458784ae092c50445858a1a30aa2b0c24d0496290a289ca0f04ae2e3a254c043071d129e86b86b121b51016315800e875b599c11843978c5257fa032c39900ca0e5a1d3c69b09f50e6e0d393da86f71d94a3d42c582123f820bdc6a7275d03fe40d90fc81e706bca4a40d78bb605ea01dc21b232d00360068433216e16d400684331d4e00ec05fc3bf1a750006060800081771dd4a36401589820052047c2f31afd00ee0068433011e44f401d842d235e10848d68ea700a201dc05d91ab1af645e205dc1e9105a08d43e487bf1139023e01d8421086600348d6842d235e01cc8d58ea700ef00cc04d407388924f82030c49f2916101a01dc433001a46d2009c085089a101a006c00d1eee10d42108061001a39b40478fd9202e0f3c0f9803a801b023c030842d084210d41df801323aa404c8e39489290a169c2c791db23ae35b48e8800d23a5004e04780610842004c80891cd1d56472ca4291cf21761ac431b4013811e) (ReplayFast.packedGroup 6 0xe361c681be89cf0e0c1c08df689c71a742b844398b6622121f6cee71dfe106478b438b870a0e1c20b84c325c50d2eb008f8682ff0e041c39465255a05f684184cb2629053629c9454804b001445b802d004a00ac00f896302fe260c46183ed029a05f44b48cd50dfa12240c88189032a25841c5834b12d90e2e1c2838729790d2e0bf898323da14d42cc81a70aee215c422838b06960e0c1c389730abe139c0b8843901da1ce427184ff093225c2273c55f02fe0d4c4c1443982fe50fc4c1434b8a6a0e141c3866f0e0e1c4c273853301da3a820bec8c30b32069c0a6853507da05fc4c18005123e1684016843912e634941fc9455105620a44a5884d10a615ec2bb87210eb24e544bd88ed069625b413c869d02f910e6002802b0b3e0e141c394b7295505360a683ed918600ac00f80a312da0e140bf89831a7225cc1a98145011a0fb40b58005123e029c1c2817f130634e44b981a70b3210e44b48cd5032a18a4aca93c112f60b5c3928de6887314fc69283f9105620a4412884d10a610e42bd8577097a1c8428d43ed8a7e05fc4c18765000a247c4cd871b12c21ba42cc88af12961224a2a896882ff22cc0bf83ed0cf625b20bfc17f11da14d429d92269167230c2ccc461090a11c44bb86fd12d10fb63a9817f11da0fb4002891f12da166449f89731186069c12a857b12ee214c42a882910d21c04195899d12c2259469288af091225a22ccc75307da1bd41c283871186069c2bd885510d21c042cc855c82fb14040be48af870a1bf4abe89688dfb0e0c1c289a88b3352dc19a894a87db0e141c386df1b010dbe2a981a30ea6140468795110af105fe0d1875312ca15640a286f500560e0400f8385070e230c051847b0f8a15ec2b18855296e4eec8f1894a82fb54bc4b8414d87020e143e28964800b05340be83ed0dfa4b9c1b780050a6a0e141c385992a1a0d346ed93eb195e0b5c39787330ed615040bf8df5122d05fe0bf8c3f1bea240a0bfc9c712ba304c9f3833502fd22661a189b88b330094158859903ba07645b947819c4638321b7c2b1004a16641b781d916e623921b7c2f9000a4b9c47c89b311e611cc29a836f19e223f21b7c387035e4e84ab8836f0e6223ec19582dd2946141c9ff88f68dfb0fb40a6817d000a14d437e87811bb60d340d6950d06ea1dac23f889905de250a44cd3e710aa21a417789471266251436f833528251e062d0802d11d2543413d87a08dfb1d9c9f588e9035e47021f6c14d02fa0fb4a86800513661bf405489af12a212cc3c08c3f13591bf6a8680050a6a1bf43c0c19f0a6a168401684b304f61e043d08945128e24cc3a786750dbe0cdca96809512791e860d782ef021240641684781805a0e141c38127025604a44ab89330a660bbc084939a8dfb26cca868385070e0d6c37e8127025604a44ab895f12a214cc25986d70e5e257419f874f0d26504c44c88630c3a51ec4ad46fdaa1a067c4d986fd10be12cc3c080fb02061e8445784b3066e03f468989ac8f430e0c1c384f912a91e061ad878103061e843f287ef1166257c19f93f112a522ce45989cb05ba37b2459c26519f91bf61ad950d033e1e6407d8103115e12cc37e8955187e26f2457c9b7137d1bf61c1838709f115561c28387129a52dc4c743ed9e920532002c00525ce2362002c00509662372002c75d0a6a001445781a31366232c237857b10b618741c183872a1a22fc1ac83ed10ca1a4c34888bb1ba2234a1f6c385070e1b5c36f86e111c223543b3834f2b0214ca002c9b3119614d42d0802d000a22ec1ad837711ba1d6434983ed11b2187423786fd10a6218c36b8555117e0d0c8fc46fd8eb215d428386fc8aab0e141c386d70dc2150446a43ed8eda4fac9ac94730aaa23821bbc76b195d00160d6800506ee2372002c383070e374446986910a0e1d64a8d88b31366232c17491c711b211bc2ee80050ae905f60a6817d25ce0fb2467d135051a47c22aac32b117603f445f43ed8aaa26cc1c0838307d91bf64db88d28aab26cc46788d91196231423584930aaa153429b88af127e23522aac50b25f505f60a6817d069a37d4657876b27d605141a688f508fe24fc4d98381070a0e1c486849108f6155498292950d07106496d417d829a00ac00f80a302f9110619b900a886f3d4c7e6417d93660e041c287c5132e23c497389a108e654340aa894f0f46269a0aac34f046105360a6862b02f9053646189b312d2259423385a10b220e041c18385070e069c92f853502aa25cca5b894b086e05344c187530dbe15ec42a88691276110467b897b12da1a0c33986fd08324a0a8f1c09502a133de911817c9277497c29a88c3136625a44b28467034e05344c187530af6214c1c3838502aa25cca5b894b02fa567c392922312f51c961c191e2829b0e1c1c2815512e652dc4a583590ad2497c29a88c3034e26cc4b4896508ce05f405483650eca33dc37388ed0e9614cc4b68095025206140c7872512f61d64a4d814c8e4b4fec34d893b12e2140408193fd0aed10de0aa897324be14d446181a7136625a44b28467015200ac00f8385070e209421b843924ee1c943a98445130620a467b8853014625b42bb84bd1f4949de46189b312d22594233925f0a6a02a40d38825086e10e40aa897302fa00ac00f8385070e15ec42a93bb24ee260c67b80a312da)))) (q (q (ReplayFast.packedGroup 6 0x3ce17780f280db04ec03644af8d2e12ba048c3e9012122d60028233014a51aa0e2c755038922b60d1937c8193069c06448758ea650ba2c8c5b510e9111e2a78c8286b70d6caaa440389b22f3a1bac32d2cc90dc6a459092861302941b8825106110dc6b1a80a4865f46dc0068f60861309544ba4307837a06e4182c2f5065d0ad6052823321710ace17d8370850706f40dc91448493042c037417f83722dca07ecfef0506431a052c0a502fe09244778490814b05fc0528591056a11c447788d6814b22d40bf80fd037a06e40dd959727ca090445887410c361ccc39d88d7014a0644a15832929621d7446081a9117a22e418282b3060e237c16c92f70a962332183c353115a0b6497b854d11990ace1ad81bd037206ec8d0918305664532182c1bb060d03f60dd8307060a22d40bf81bd037206ecacb82410e661cec0c88189065203f4480890506ea32bc1a788e30f46245207ec17f060a565c3a0942b0e6603f4a588936800f16bc2e285e9000e0e5207ec17f2b2e06e40dd93e5060a111c4ba81bd0e7609040c8832912921d7445a8403040e09948d0913f22f60b5c1ad80a50c36069c17f897901ae1f9c07e830912fe55541a985c711d6322c2a6896a888f485cacb4403ab2e1ccc12489672962243a182c8b502fe09740dd82b511de24441828307865608a2182c0a9034e06e40dd959704821d0430d873b03220654a1589412a9a1d841ab87ff25ee1fec29a87f3088e11141cf83f709fa14c44dd89c10d2a040c20142b5849206e40dd93e513550ace182830705660ad49fa48ef837206ec9f248b582fe06e40dd93e5116923b6286936c916b05fc12488b50b22235c23889aa916b06e484e459182fe0924242846f1191092605b8631049105fe0bf8029805257920bfc17f0a6a23b42c889230a9e14e449889290eca55122c8c17f06a623c4498417f82fe246c473832b06a624c445a86df0b2224743aa81a511de1fdc43487010cf624921c0c547070123c62a7892291df164448e833b037a06e444782d705b2513c48c417f837a06ec1a3817e91db24ac2c8891d04ba22d2474c34f11cf06ec1144591837a06e42c891451231164625988e70b22246c0de892f11d2099461f82dd23260d3c49848e9925e06bc2c8891b05f230fc49888e9056e24aa474c591123624bc61f893104ca23fc47381bd0bba0d3c8d248e78b22246c199833512624fac47345939afa0aea2c8c1bd037616441a0945306420c8c0c2872f06e624c447488e7067e168c2c981b91bca0be434288ff22a643ac0f18ede91d319d417e892e91cb0bf434348e185fa4eda46ec271065123663ac8d7891ab18c4aec435186a24fb2469c9fd0a0e27da3bdc50d0ef522ae2e285af03ca17a20bed4651156359c0be48cb9836120451c48c58a4e51f2461c33b15b522fe0f7909e917736ec05148b7958e3ae432c8f10913b135425f929e8977134426784bb2549144e0d1855108f6025406442538a26094a296c5330a5a1b9c2b3489586760ce4573479f913a225480a89f48bcb17943cf9080903b507c40e83d122a922ce3b486ca915f099493d48858a9a55e2426c3dd231520ae0d782ef0ece0d141b948258d260b74aa847cb8eb215d23dfc6e9069250fa3a1cd5b1f5e4a442108f9c8e4b1b7c0d491bc8dfb1d0c92b9247082e49ba0a6c4630299185e7748ef7078a3c6a2d0c6290c91167e20286488b3306a41738d6e8b230d0c0bf458186760b9c3ff457985d64daa1c2c33728c100161c280048ae3535c42a4385936e0e1228fc7670a3d0e161c285010a0a185c4c5455585fe082a2a2c1ab286e05c2273c2ff02410e2e118822b0682088a1c3c3451bc90e164d8850b0c2e26321c1c7cb1f2612fc7ce43818dba1d54380434b8f7e3e52197c69d059d05fe09a832082ef16ec868402d85420a7c841402baad600ac94484211f2900ae20c8570804b00f42c0401f806e16d467f81be800b16641c18381004a00141c2928921de10847ca8da12bea00ac00f80a302de05ac9209049053e36d2012c617118a0e040028ee70c2e00ac00f80c701824a4c7ca80a3091a26cc490963704aa11fc4c840058c2e139c0168005004a248446286fd04aa2424a5f8990805b139c30b898509ce185c0bf88ef005a0cbc1a5894c805b00b40158381003e0e140bb434b89ce185c0bf802d06ce00ac00f88c5014653e4b1b417f82fe0d9c2738617070a34e44c78761035214e42bc885310960e1c4a68cf906950e1e68b898713660d2eb1b88c482ff00b439281dd09ce185c4c9817f070e15544c78331127e14d41a5438789ce185c4c9817f005a1c940ee854506760d2e1c08385070e438c928926324ce16ec1a5816b1b8a132c81b417f805a139c30b802b0702007c1c288ef067a05de92880a3069500b62738617130a139c30b802d11de0e041c2838b02fe38ac0bb910b08363d420bfc41708623e9a0bbc5bb09ce185c01688ef0e4a07746e2816d0b4216440bb817e871705a40b7898b071626d2016c02b003e0e140a2802d0b32028c2cf402d828a1c940ee84e70c2e168401685910056007c1c388c5014603047a88fbd0b76371426587bf178e3cda392c4e70c2e242412b88c48dfb095c12680051241167e77f841b1c85166630b84e7130915c62198fa686e31dac1b8453f8b66146e2fa84190c25) (ReplayFast.packedGroup 6 0xd8c084819a91d30bd4a8f43e78eb2069c03183e691c71e044978fdc8443088409e94d491bf07cc0fa8f2091b70c4c9eb42eb9fc60bac82f48d1889251b2464c05b00ae066a074c0e90cd6389a463c5ab26c1172e2e591cb190d230639e8157033522f616c87fe8efb1df445e907b09b6411a45ec4c3098a41423bec77d211122e6043819a91631a749bc48498dbe0cdca2b4003800624fa2e4c0030b9120fe00193de905b000c84d481780063c9a002c0030009201e00194c09007000c9b248018006200a099c00302651f1e00195d28eff000c9b7465d800619723a5c00326851d1e00193fa8e7b000c65c46d580061b5239ac00329e11abe0018c6881c7000c0714695800650b2328c00311fd193e00188fc8c9b000c9c545998006194206cc00301b115a6001874a8337000c0cd4517905a2d7228ac1290dbe54b2288c1ab28711276125824d147d053659c8b3715ee2c5c0a68b3e88232ba4208418da7464f0a069c505195103463d9937319dd033601b81e30f8d013e0f9806a80071274001400988661c7a001c64f019a00240018cdb199e336414f8ccb01ba56940278cc88007000c32780cd0012353c068804f215a368cadc8d1081a30a7c6df40038006441c2b4400380060344069818c83c3501443940d387ca07bc32681e081a303446af80d31b850ffe25e81e787b6425a069c29f0c9e36c469780dd019a002402795a51a350346068864f1b2e34f41528d2101ba0334004804f2b4a3422068c2a10d2a145c6a090ab0a2a333c67188071092202c3c68801106e4dfc1ed80390992079c6618655019a0ffc2cc80530a2212941d480670d5e034406980a908e2069c9fe857a8a2f0a8415180cd0012145c0278d008d2b42ac6a58e15054236f233bc0dd1989193e3278289050e15a606680090ad242b40278a791a01193e883864f093b127485641e7838201440f3806a893b033424e80088c9f348406680090ad2013c53c8d088b33352c27583fe803f07cc00f456d89d620320f3c1e7199e077c66941e783ce07cc699456b8a1e141c63b45378352141c3488676874b141c65b40cd8a6a1cf439a83a50e3603321d2c3a506a6033228acdbf1a9e0a8470e448b985e14ec61a40cd819a15a4245854b0a6e3262245cc910a763232208c41115b614ec56a44118a7a154c64c43a5819a15a41d2854d102d0e9656a853715a503362cc80cd082e10743a385350e7a1cd42b684111baa122c1f48e1b1bd2381c38a851521563842066c7470ada03342458410819b03343a38ce71bde000c2b5856d07e60e7ca3683a503de08245a3464d80a2014c1d245158ad615a428a84eb0a9e32ea208c411085210746f744119bfa104470445998ad215b49e690ff0b32375421a8d0a8b3310bc2188d188aab1d04aca44f18a1a512a231c90912390c2634a84f0856b20fc15295f6838b0b9c33a860f0389081e2a792f682ff2064a5b40298052239c0dc817f0c52081c2aa82b50b32193c5b984611162241c489890b0612143c1cd885511d20d341a093bb122a238c23189008b3305fc01484890c52193415ac20702fe1db415a4555840e12cc15a4309840e0ad60dc8b7305690c1e3b2864885071a442848e00840f06e410441e18efe13ba0bfc28303c205fc45841e183c20a0c18388db11ce0c2417688b9069e0d0446f8c3f1179078614182070372078445842838aaa02941848255050625022aac30711ce02941848255138a0d3c1a089c9187e2562183c4b30611035e16e80d680530c1c014847b08e22652231c19f0ab2478a183c8c90052118c46340298052239c05281b912961664128894712ce188c1a38353129225fc36f8753060e24dc61f855512f10c1e052835d037a06e40bd830712de25e42838691280e0e6a2ccc8e7014a06f40dc88c104960d1c1a988b1117a237c36f894d117205ec18388d111b619d42cc494d91ce0cac05282d904ca28ec3ff494b869a239a4a3c0a50466093485c494587863e824a1c8f9023924fe02e8c609113153c444493d82825362323d3eb165a191c5b1825d13ed191e4fb853527d62cb43b081a9169611ec2bd8853109620a42ad8b610c8e2d4c68b8d25163a33e457f46478eca191c49dc4892721191e9f58b2d0c8e24ce1288afe8c8f18a4aa7948b016e384c323845e926319fc211492fa1d60a4485a492b816a00ba494c47925d924960d388a485c30b84b03465f8e26197c91e94248bdb109438f43ab818200dc1d58e8e8bd74e94a5b457f8bda15fc2f545c98b9245ca33bc2e70cee5682491c2e525d900160028d1e92430014712491f800a477a48ec0052a6d00ee002803a92370014a4e4423800a108a09fc005027d04c60028130876700141d94699800a1a62099c0050265246600294c2922f0014a8a4911800a3512487c0051a85243600294ce92130014a054905800a5142481c005232d23fe0028d5491fb00149ee48fb800a4f2a372c0050dc90436002810c91f300149af4111800a0442017c005005d169600285a48b271fe43fa87e30fd2164a47bcf251eb123d611d822a91e7266474148f1a70e0d52477c67b0a961c0244ec73b0c9d21d60d1887487030cf41c0488583462212268c4d1113923ae1a494e491bb0cac7ec439388c20e4a46bc0451a91233662f8ca28ee704e446e46978ec2595209dc76d0ee5)) (q (ReplayFast.packedGroup 6 0x2db41348b209bdb37b4127825b142137b65df824d14f521064208b689bd324241234de7969a12144f84dd5849a096c5d24dc5aaa624426e1c5df0bb62cca6dfd2b709be4aba6dec1d10b4936ee64385d106e136c66d8829f050e406a6d8d1a5051a40ea6d1d0b71fbe0a2486e4d71a21e47341469062836b06d49b48d709b4316bc0fa878e830f061c0b84d978aae53426adc1092b8923be3a988ee936713644d943e789020f9a48ed597123900ee2c6803a8ab315646ad490f8052243a481c029120536060d193e8844302bc1104d7d808a55ca375c473292501b6375806c9af314842c6840b004e163c25b469583821a526b3c33f23c91c163a787048a870ccc2a14d5f866a48ca6adc33727b135560d5914e8b0f161c85f4c91853e0a8481549b1899e324240dcd551362206a6aad2a7255a137c82446078052181a6a8c5371695324626a8c90970b1dd45c28b2a929325248114b8593ea094457e4937926e093412b8b849a9f0a8414590c29a97259c739820121cd2e365c68d8517213526168956f021935166a282e705ca2d3a6a2cb2705d230ca6a1c22b18a6088a562d5f115892b4e2638ad325493506622833f15812466ab789189323264416c95e29a7b0b9c16e8bcc9a6708741944d2f8692088a690c0e50335347e619867518692c7658e8b5087fb0ff4a7e93c28d9b1da43664acf9d7a10cc76446d3ab121b4a555caab159d207611a881d1d1920ce419903721c60a348d14d1b9ea210848854cb98e9e19d435e4883a37630942868c1c86eb0dd44414acb9596141c5674905822213ea3c3d31d22524b1c3c38f128c0f2414303491f8eca247c324862519712aae5598ad1187e2aaa68ccd191c7e10647234d198866106c7814d1799022b3c3d18c049a2b1a447024ac7a88a2b1ca2f877c832755a40c940d38a16143c0694d13957638820c9c1930a96153456d4d1183e644c22b8c7530ae215ea687c69b201d0c3618685689a1b1da448f4875866e21d2685d28104e9063620c818c9a1318ac6a840898112101a360c317100113c63ac86790d8213c238dc73b0e35340676b926907c6496267fcedb079a3b3a67ec1c103aa1a560c5869499ef0f4473d4ce7a1ca3b640fd926c99b7336c5458549151d336e2a695ca9007200c9fb85a499b345645934cd786c2066a66ac8e712421c5a669cfed098e44c2667c05d02160ef2532ca65199e0f8c1eb920a999f3af41ea8ec69997104c7d54cc98b1651fa1e5c3e31ced0f261e483cb1d053316204840e967b362c3244b3b967a140459d4cc3a48e3b741ee9272840744ac1018e7e99770bfc1074cb99242362a4b7d3f703b525264b78949053641c265bc1af1a1932a64d694b8994727149c64c99816e0ed424a845c927313cc2b446078c0e1692361c7570d8516de2db85bb127244ea648c9b121111b3e3a087330d9d32367df93a88ddb1bb41944c838d321b2a379c6f31c5931de00183bc98d351bc0ed4c61984e317e33a8c24913b1cbc44e48b19d8251b23b5c76b1161304e01380b8979f1974344858b0d51145e3bd8516919323240e949b98e1626e25e3c9ad0ad12b9eaa78490928b2b9c4a28df696c3364c59249a1a1b226848144b539e2e4aac1ee9322967f1d8c3a34b3991fa042411c82d4963b2a2c1348b1895ff1a540ec4ae79f1a3e641e88e3a95ab0b1c2b44ad389ba1df2563c77d09c25112186c30d0d46169236cc69305ba1b6253cd1b7051a413a483d025120e5424897494587b22512531c4e11f8d28ee0d389250e4e3292503cf9f1c85272e5388a6f143a30fc51649c987e20fd4244946c938f152497b49c5832a062409149c1875e0fc24dfc1af0e7926f61b285c927a126ee48d95b2826704cc08e49b98e2215a24dbd5fd20c926d67978f3d08323cca4d9c4e109be4a9a4d8c4d709b2134c95949af935e413473283c720b126be4d783dd078a39624d7ce5707a241024d6c6a50d4216924d3d3c9134d26ae3b18233014a1b1c4038920935318042b449a788f6298a4d0c28d2335267640a92aa93371b1c3648568933320646f149979cfe44ac1ee90f4932b0f941e68e3c932703fc41883dd10752586100896093232f2c16e8c248e93020c05c47378e6e1d24324498f9d3a463c1ee9186909b3dac4c7884d1d35263e1e283c71d3d26367e193571f29262e6e99594930f1ac476b49858c32103a4c1c72f064925fe72a84d71dad14b6296855e92f70764098810d033525e6a45848e92ef06440c4817492eb4b044ba8e7507c643e24bac3d507ae3a0a4b9cb330a0e2cb24b8c16502b6066a4b7c9491fc925b6a45849090e30f4443848cb88f6232a41ec1ab107925ae8fe82a5204125a61fa93e0926b24d4930496783ea07cc76d496588be12424b1c65d0b4925862d68d1492bf0afc6bf495d853a43aa4adc69503b52566098819a92af0374017495582561b74a9649538b7a41d2372c6e50e29254647c93c0827f04fc297494f820a03aa4a6c5f519ad252e0a1819a92930a6414e911e863308ac18c8230928f16d42dc908e8ee300f43b84941a22e4c0414791d2927f12cc1294937940e28dc12589ee926b0a94819492f854a49aa39ac73504f124564f784711671242e12682571719241e81282a5051a47aa09cc13d027200ba234c48108d124061eb81f30bd923fe49a888091fb) (q (ReplayFast.packedGroup 6 0x3c840f1917495770a840fd81e51d292ac677783e3256d0a261448fe486eb2ac455d837492570cd454240b1816224aa748d09725252ace1968ab2988b4c2c94d83dd1e19276e7cb89cc88df11bc4ed4c159d220c024e1d43122511136292844c80db01b413a428b8516580a1e9c3e107a60f7c775452982f614a49cc4939853e0a848284523a866148c49c89c28cd3171409642d5aa864d543349562821b043416a4c0f8046387a4e1c77f284d134685189c2897712ec26849c3a542131495b48a7a6564abc2649316898741bc622832d181d12ee25d84c309b6229a261c4bb09864ab2333c32d18290c3608584fb0e620c32191ce4d13020c8a268c9c309a24acc25e931886470c8c1908667247930ae615825d14b50c3639c874106192f9e9aa8279020a0472294c5291301034e0698be68a5339349eb40e781ce14a27cece87227207bc8544f9793fe0cdc4f54f959302324c9eb4f939fda0a8c89c4f8d8d623d52145c28b2c09353e6a79135050e47c2655c7390e821d1418648a7898a4a721d2c3a5195510ae453842a9f03237440c817c914f229c88f82a31fc9106e20d843325e53df608480048c0318049d24f6f921a4f020aec15d0acd37ce265841908663e92596cb2d0c2532a62c585950b2e128c65445a18b42192a5d7cbaf28ba41dc264904c97a737cc5e9928307a24ada7a9d0bb169116862d0848c9aaf01442e28d569e9b351c99b46bb8eb21aea3d7c0030336020c0174205840a1eba4d6c9ad266134f669e8c329173020c45c4f3d81ba20024c6c98d1e7a39141ec8e3a9e7b0f6c1f28f98972b292460d8251172925861ee8960889b11340cd4f379a261bf2715ce6109c23c62531ca631e6d21d677380c11f2911764e689ff10ea27aa045c08b08b92d866c989ec922b2b3c71b446988d22452596d3bf071d22c659688b1086210cc91a48b19f0210bc7be452f8ace14ba41ecb15066a2cd23d7ccb7138a4fcc79e95891bae192c2308f4111621ebc715947b0eca2d8441e8e131bee2d0a715cc871bee24da5b0cd2b245e3b0c90383dd16c20caca6d8e2a9e7b32dc4e293f31e7a56246eb8f410c9622c43d78f5328f61d9441e81f114cd3cf665b89c527e63cf4ac48dd71e82192c45887af1e9a51ec3b28be7107b07040c585cf2a0e20f49ad8073297252ec4c04f4d9e7a24da458c7af07ea0fc42448c8726b618ac4e294b511611ebeac48dd7196e4cc49a987af138a4e3465b89371e7a4eca6abd41d0bcd1ebeac49331196e375c9a9864b09120efc3d78f4d2b12375c28b864b07e227149c69589196e04849f9873727fe20f406f93370b0e3dd46bd822a951b2a346ab8a809e7b3cf490583e51d793cf61ec83db1d8d37163e380a2965b483490484351ee524de49b8f6e926724cc5964a699e7a29a25acc62b1b892cee5ac8b3a9f0f2c6454587a316a13dbe8be89ee9ed71fe43f195928f5f481c91881f721aa3ccc84b87af2a8d3d5e599825116051ebe20c842f243248b49e682150a421eba750c6f30ac52d0e7508b2505ce2d0a7a9d3530cae299c17482e52bbe3a8279ec50d0a0229d26b2cd65037d3cce903871f21a93c9e3688f25a90a04822a1c19f0a8538a64f78b2504ba2d02401c10b061a200c3a0952b1c513c0e025873c961f2c3c16c8b2a9dc30f947704ef7835e245a5acc5050a162d626f3c09507f522ae4558de69d430b941748c248d1319743444e9f8c7615fa305c47b13dd080e466860a83f357ac0fc8f1507aa3b9a0fcc3e307ae4aa20fbcd2b040607e40fb4e9d9cfe0f448814e9b8ad2172435441f783ee3c52747ce130b9f4e649ad84f709f2173c7f041138cae074c64381d502264fda4b5c96b21951eb63d68c349a830cb419d8c0a912b22546a04ad195a2309c19f8abc9c7b38f48244e47851a467a71fc4c1250e10847c94e3da1ea0a348d84dbfab0a36fa4d8c9b1103538b661285dd184538ae5a28b2506622c5a712d1d7051a446a568c33b06722b42711cf3b051a3db249ad1a1051a40ca453c2a12cbd10ae49a90e08727229c1c9842b256210b47cb4e21897e13647f34e1d9c3a4c6c260908c9c3b12fc26c90769c373d841478f9c9b833f4c7b78f5691c744847f484cd225d237646e88e29187230c61a833f157d230e19c88c29a4336c4873418f8c6257fa0c3c18f030d05760b3815d03352c2e0708d2095a748e41479198958f2c2c87d8b428efb2b1c3be84df15a520be41d81f503d23702377c82f0ddd26de81390d7051a46624dac9b5136e108421990429c2b08ac70382309c2307d484b4cdf99be16747d64ddd98a60d5266bd5fb0cc203940708cd704ed252e1af836b0682252a6dfcc7106a917ee6ee85fb1b7d26a61a08d8e8bfb17f44d44e0da79229742388c84915711ec23c89fa85170a2c15090bc872b22ac2d783949c131c247494aff8e8e2bfa703c21706a93816629827a8c07180c2ff899a9007527c4014dc3ac222f1e5e3920b0786484a5e3c3cd07b247fa417c5e11b86313a377cdc3166117ee6ee882f09ba4caa1b1c363178d11767598dec880f576420484070dde266a18ed1d108b909f618e85fb04f936f610d8dbc9c034aa483f84e1264937b624f953b1b1d130e2619314908337b44204af184aa2bc26fecdfd049e096c5094dfd94fa09345e04add95ba11c44f04def9526) (ReplayFast.packedGroup 6 0x239c4a1459982b21662885c90d294d4096399873b0e2d38ee189892e8d7b1c9c35e4c838b7e320a4b1c5bd0d92180c4b143bb8b920eea68cc3db07b23a0a559d02506722aca258cd191c7503ae25880eaa20f1c448235061a55e18f495842db85ca0b6c5e845b7a0c218f4b0642b5856a47dc89d828d211d04962db8124a1f706e402f802ea17b25542b44fb58b7a21b248dd06f1f6914ce299873b12352a562a68a8689ff2a5427f40e58cc2039261ecc3d0ad14096b078abc9c8f391c86e4db1885e05da1ebc3d71d6a0f5475343d787c60f5c8da4d21876a023a5e9cdc31b6a0a6c5e946539b62194c690441b883610849464509966e14246fb4e2d9cea0f9487c48f1ab0a23c233ed0bd1c5916ae2d5867c9a234094688506f8b5e16ac2d4913a9cef41bc73b50bda17a43fc1e790fa9c5b3a248838e2d2255441e49a828f1d620f448df5103a65e0a3c8f950ffa6ee3c8287dd10525ae0a3c8e150bd879a0f9449a906f9d520a3c77e4e9da64a38b614791e69a6b314c69a8d4296171bbc71649359d3a0f941e68e768cfb1ac433e408783362c2c0434509969e14245a54289926a42f414490e099ff33fc1f283cf249541868999087051a47ba50fc693143d3f8e58f8af304aa27aa6a0c24b14891eb66a087ac8a77290429d8a469f1b3f8c9ae4ee3885e10648304e3b9dda3b8c2108e3a933332c44cc4f59838e553a626cf8d1eb1122e245854f18991cd68378734a1df152c4ff49bd937a091a45fd123117e39f2861c6a5100d3a8675083549f8f3c64758828f1cfd31a67e38f69051e3d42413d0c318d11e1e4138786a1d71d0412250e5849a2e423b9c77316b1436ea53948c9a23344478d50d18aa6154453050cb93b2153c4f250c79e1a03047dd469992421a6440350c3a9fe0e727f3c69503b512f625e8fe69f8317441f84c4d891614e4626489f893a2832413cf1301823f02381c1ab128510ee21d8703104e227a48dc5690ba6246a85fc0f5052d42ee0fa82011c951d2611c8748a17305ac7a650b79caa40ec0fd8fdc914f475492d82872231134626888a6a03f09c480f5093a7a652e4ae347ab83d21eaa13ed5610529021e043827c9bd300a46f446c18e5e1b0281fc057212534362cd8d0c807700a401d4bcf8a6a1f124abc1bd12ad25ee0dc897a92ab1cc45e745478a8e2552460c04711811b0639d86c089e314342784cd58ec633524dfc35f137d258601c896095bb5434420446f95ba12142378adc9fb748ac9074d759aea31da655d63f2321324617c941a98ef4fe41f8947d18ed039613c827701ca505a591c2f32929061e0c3947692d72424122495daaa6073c3a089188ca3095451342978382062c328429592d640fc14a895d1fb90a5614b82951fe125ae4b58c9121b60a8c7ed4a958e6232aa495c92b16460ccc54a50b5a81a489435a86b926150c8e10b8322a167069ca7049498922269c4a4503f85320a4c14d903e8c8b1d5c322492f961609d2016c92f005a545c7f450ad814601f403d864c87bf0f7c6804e219c42449c2608ff087bf0f7c1f08eda925f40dc49790e2a157298461a825d1939233e467908892cb0974b21445b92ca125222cd3070d624c0a22bc2f308b6023c22b40b588b6321c05a445788ae116402b95c6a15320ec44d83e31061407e859802e9b4b369480f8b6aa147529c122509b84ba2afa266d07d2642133498750938472074a744ce891e3140ae0e4902aa1230724488496587d22592840ce270b2e387a18bc2c3062e15a283dc47908f629f283ad02d054a4922837c36104e9410610c90409d233a4488b505fa09a0a348da504786da1dba822c9031afd3bc677883e507b64a321e2c3c51d513bc67788f01078a3b8a6fecdfd160a2dac12a89fe988b27a44f58c3f13fd2ac66228ab107aa0f5c7904bad975a5872481d48b120525e610b8978876b0ed405980b7076d404e1ba95ee9cbb411483683dd1cb9240e48193e10b16424270dc49503f1342e014894282ff425c70d410d82fe09da05cc2730219020e04180590171268e4d18d8e99c34cfc2869200926b24d414f828720252a0e5418a92847f338441f823f1a15357e89e8b44950b2a145478d5f1529410645a8240a05708ec488502384b6408a814c1a30af9409e5b685531525409610081f51d012bc65788b10a0472a8c1268a90a0431d6435f50198142250a609d3d30e7a304c07c5015a67e58ac28192008a471dfc291500fa7a2091a805d4a704813f8e10081f51ce93ce683e82a5264138a673180c11e71366e7148d9b14a6096451b4fe18072010c7254c6b983a31ac12e8a4c9fb3082417a8d7e9fa7027c050802e9f7f027c0508fbe9f9b0afc6704faf8ba2017c7d74fbf835624344a14fbd91ce07040c580a1013e06ac4a180f50ca13ebe6dd83712a053eb64b682529f4f384c9cc8d7e811f023c1044fa589ae425a7c7c32d15092dd65fc8333158102d622c8457016a2dd2706c0c11eb1366e12d82571845344e95f8d131b4a096cb184903a9164f844818f8f0481269e4d38e0c821b366c0864f9f838e08227cbc1db05ea075a74ac1c103151d2e10482f50e952bbe1fa845107e10f4e46f8e87040244e2186d3ff0e8a0c320fcc1f907a62bbc1ec83e51dc92bbe1e9929707b63c2255dcabb1d2924ae19f892a958b2bbc5624e958542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5292447ce2f044519964cc84b4898300a47df400782420bf427380070f3d07a617e825283bf08f4115400789ce04840c38353191206ac8ee82fd04a6001c6e388cc800f139c09082fd030e1994129836504660d4c1158c8900de06ac8ee8d1d0cde0efc01486ab12a6258c47a800703be427c7ea84c12141077e0ef825304660cac16b81e917ce34941578fef0fba18f43fc8b6b166227ec0d2888e97cf47a45f390c09a4b130489285a90c7a382c73e41dfa2c6448c2608fec800f35d40ef8d25000e422c2da80cd1cc934961468eb90982458c6928f689d733d9c69291e09aeb35d41469143098245026bacffb1ff23fcc31e81f517cf2c441328b1e919b553c6ba46658356174e014809f2031061e0d58029288240640c3454983564fe40ba406f80de0d86a3b8107035600a47df917880df3a8c08b836101ee00a40d580f5026a3ae43d7806f05fe0bdc40b88b5119202c41a38665064a1ce439d8e930ba6258c11883f102d623342468b7316761522332c2f705fa0bfc0d58be7269e1994365876904a53ae675182f71d713a8e751921d1d730d1c16a4ea3835603dc10e89178052245a16ac13505aa0c82708cf4703e638da6b2cecb051e3a8a626cc4d1ea1349601e81e50729312e39882c30e692bfea858896929b149c09047bda802374c57f478394aa141c52747798b6a03323b8c4330ef10e3e0f987bc831b20143588d3080230e3c8a38eb900a200448ed80c72192077c8fb85b51a4a1ef2045c3cd19dd0046008838f228e47d404587b126c615cc75c408b8f0647d2008d0c923ee16d41c7914703be022c7b8800d1a4e1ee43da8793276a00448e7894d0ee1004686491f7071e451c0ef808b1ee2349c3d8937f046a45fc6bd8619238a10f40088ee31d71022e1c79147046a45fc0c691cf044a022a0c6d1f723ea18f41c791470b8a43242da81df031a46e43c187b326e6179c46bc3bf29951e0e86484ef1d7106362da818d11ad01e62e288d70f664dcc3d893630b76077c1ee85730f0601e21c7d1f5071e18f48fb438fa3ee43248fa838f238a034475c438f871e312c6b291db07d23ae406094cb1ee1359662580c71d710e3e86491f503ea16bc8dc80451b321ee43da87b310124ed49b9851b2c26473c8e28d651c220e3c00485ed085e3dc48ed91f1089208549e68f438a4205f26b2d1f5077e0f5403991da98973ae48fa8d65219247d40fa8c4a9dc70f3c8f54e9583e616d4adf4e6d844a4112068c5af03f613bc1e880d09b5316bc06891109b3b16bc67dc1fb19f5258601c89609acb0f948f54d298a42127a692c3e123d525861ee863d0b5225842c18b2c999b349c1fd87b30b063332607c08f041d2c3e4fc8f211b523bba4fcc9f907b60f7499249f9a56e0f9495649f38e621db460a42d3a68a594a0cbc2d3190e065a25ec4bd1cd924e638185bd1271276e8128306880310040b2816b013e0284890470386a61004050871d02d6239c04f870285b70b6c5874939880223fe050839c8d7324e483a457590da15d235ac5b51ac90e0e2ca858d2a261b920b9d3971dc6412c20e904281134f34044817286970e0c1a544a7894e1ae435a913890cb508c25d48479d2a082238dc58f0b16303c71344bd8e36135c25e471ba1e613047ef452f80320284297840a8dab2064ac295488d0755b40bd4575a72635522a0c75d1e85117611583ad043a0d52184c309266510c694c9285083a4a521fbc42f0d050d46399871a861310c4a2d92aa815b0c2405689fc861327d418482d7196e0b9c4f643098a1a1d6432584611e8219e418491c713d21a4c810889110b640a43e589cd0a6a0d4487743098c961184ac489ed16c21a5c6ce832b065a0ce442989ff13d6273441487650daa33e49cf89f10c52279c4fc8d2513e502b618489f70c96118401487690c9251ec30d862913ce27cc05689f5123e43bc4ff824909660e7c4f681a92c750c2618489fd09d2192c23088d308ba27fc3b28f490c9251ec4f6862913ce1a5c4f98853105253cc4f883f707f227e469c89cd0aa2490a22ec30913fa1bd443295ad22e50c26274864b08c23d043b4864928f618a44f389f311fe27fc22e875313e227d486985010aea215c4298847105253ccac683f713f2150424b84b5061251a44f4445d88ba23fe014891e88bb27343b486490c5227cca3d89e70c9611847a089ff110223fc42a83f7277627c44fa856707f214044fc85312942049c22e89db084234a2432c62b13ce0d74399861b13fe192c8ba8865139a457c875517589d2118442d88d3298a27c2432c9fd0d221d3c43286df13d64d648b9c53713d943ae4fe89ed05ce43aa8afd4e30966471c4fe8341188943ae32584611f8b457c3fd885b110110c6218842f1f893a469cc84fb21d635fa62ec569058620fa62ad337046111ce62e8a4908e631522a4c3c11d2258642a492fa878746741ed83c2968b2cdc58b8a8913de15645a243c387863be277ed173079a0f9477e5153926a454c7414c3d858e30f256ad54f0c622b528b9d2d7079e3c82336c7310cd93ab61a6823092b715a4163895a87af0f5c75691d707ba46ba8acd06d26164376152911aa0eb41d486e445988b24bea8aac73b2975454e1e79104a28b18f4130513f907644f631e82b4a24f1a6c25c46a99c6a003475b466389e6173433186a8a243) (ReplayFast.packedGroup 6 0x14c46f95be875300d415283a887f30eb405143a98292013c4aa8e65006a013c4aa80490752009c1fc80a28753013c01a895507520fe60b782a120750ea602793390b164e741fc80350b6a255482c83cf009235a405f85f5075213a465881f3006e06fc05187b100e2008403f937b26fe401c109880d0466076c7fc43a9879e014c01a85b5017e508c83b8e1d0caa13ac1d487b1083700dc0f981be87f3013c02483f9129641fa1fcc0351ad20a94992404f817e107498e80bf083a3c6c05f841d08324abc1fc9485265600d4209930308423f242da88d7019a45bc0a492cf00a656fc0ee841b262e12fc027441b8092037c1ce858b0b1e509c6588297133e0762027c0bf083a106495783f9290a4cac32a8035006e014c1e784eb07521e1402743f9817e106420e92af08423f240249085073a16f499582a5006b02fc20e803522610ea69bf883707520fe42504035817e106401a90f8853b156c4c04035817e104c88d8e83017e10847aa8049129602fc7f684211eaa00d4882814987d2532a067cd4704f100d62108f551ad2106c01a912322720e7c33287c2806b44ac89c84d9006a033c32a883b053a435c1cf912b22a613ac0a484a50f0a20e466e880f03ba15b438d90a48837108499c8f54817f15847d5841b1e0202fc7bb9489077e169c69d910e817f15847d5841b1e02418c88785b5017e532449b40bf817e443a2b0c96b251a10bc977928d2172418c97484d7221e26a46a3899f0ac20f6c7804561a21e418c94690971ae20a640ee921b210215824d4c16f053e49524b5c049073a443c2de92f5054a4bd48318af102d20a8492a49558092252e0b58af0926f0a9497a48c1918210b466548c19a4a3eda3a2c7410e89168e1b288c087ef10941fb459f8b46167a479c36704e51d263a08c4a827b04f4699473f80ae1d22360c73f0d8106e60ec85970372162c4b581d291cf06a4859474b8e96083a426c34d129502e647380b8903b3f6410747f18b662cb23d7c1bb0f5d1a262de86888e8b1d144aa469f83ba408a11fcce5047d166e2cd8ca88b3f165c34f4555837636f2233c47d08ce318a28dcf470e3e3dca139c51b0aaa1fc48538937080a28dc5ca8307184e167c1398abd012a4264076933c8fe3232c51b459f8a3615544c88a37034e2e6c5e58df91839146e0d485551736146c2cf87f114ad167e1af90a68a37429c128851b06be2e722aac937214e14262aa94f487330b6450c42738dea317c1cc832b0b3e09cc835439987321b7c5f9834704e6167a1ccc883146e069ca9f854f183509ce9a4827104e600a42848399203d167e853859f126d1fc617395a10ff6216c4768a4c8a370944173833b14762e5a284c937039a1cc46834399814238121afc7650b410ade3f881af023a56b43138629199e471ca5f8d0916e60adca5f8be7196e0b5c25994e3238e3d241a095ad0c360d7c5898b6d16ca4e9c590435f877e18d43bd90950d0e146c96693251b5244ba15bc2b7299656b415b86250eda51ec1c5801907310adead686270c5206bc3f8811d199e2f9c8e394bf1a1212cca71835f18ee2dccad6847f06820adc684864b0eda51ec1b38635015a23cc6fb8efb135e14244d4884d195e251463a9153173e3bc4020878f08322072657c095150526a611289a9131a030425848f3856e23ca3f8d4e3196e06bc08b95ad0eda51ec1af83410fe238bc1154be78eda32bca7183412b5a042c3b6947b035e1fc48e394bf1a1218a4a71835f28fa2f9c11548c582161f1c4624e698c3208aa5f3c225008e2f9a717c04702d237126e3c16d0acd33de025948091e70d0456345cd9c8a07cc7aa43cb8e3a521437e43c991e617341e483ca8b9b33dc88044fb89f613e42e683b89aef39941ea8e568ebf35dc3af8755193935de6188751186934be15292b69a5b08c4697822a9733294c5cc824d168131ee20184cc81c739a47f88e2f2106423c6e390511a5a24040f9907100121c7c84b8f3f083205f44d89067002735dc290859d002612dc63d80e29c5f420c6e3905107b639a26e3cdc71cd1382e1f18e0a9b8f4234847863d1b8e031c8388e2f07d241740688ff09c5f38bca658f3e9b8f4234847863d1e1e146c6e38a529e1f423484785a904020efc7ae8ff09c5f4234847807720ba3c3c21684211c5e41c2787c63d0182297428dc6351cd2423c28d8f3f00660304846864b0b5201dc82e894720a20244833842107f9251e21989608abb014c1e7838e8a373fc428d9051128e419c73486350ab9251e28d9051009239a40f98947006e06fc3da93b5211e18d49e1841320e24234068905d07d20e622aed08d0c960344048905c8a3739a428d83db2105146e8478e69120241c431a894703e600dc0df87b5276a146c8338c7507121c7c84b842f211219243b28f430ab93b8e0638f5c937726ec5304eb984663e9a717c09120cd37ee0fd8dfa9c1716bc31d842d270a0fea6e3c3e521050436140801080db206408694b700d935d69628f0f07a24c42692c42125b9062e0e0818b133e015c02d897093772ea41288c348d3f1a7c4dd496f9afe25ba264c4c91fb648da264cd25245213249044d25a45613149024af19a8e03e24f4caf113d12f9e9f28c12908f2b0c4b289d490230d9402390ac8e6f56acad8881086cb0d941af88470e6e094a466d4a129ce)) (q (ReplayFast.packedGroup 6 0x1c8c08087df0fde1fcc06b88bd12b204cc0ee8093046630ccac981c12a9e30a40e187e70eae0dec61841c38c3a188412f87c10385035e132953112b2024c390872706d20ae4619837b01260704aa78c29026607741198c310bc6035c2e347df84ca0ccc094809306160c3c10887210e4e0da415c8c3303824f9461890ed18551bae1328959012608cc3f287e10fbe1fcc3f587f5061621e41878211036a1c84394948b06d230a451c86eb015230c4222862b08c25162391cca1057630cc39195b493e30af417f81329377256409989bb193e0bfc15e49bb986a068419981290eb60b9c1b487f90fea1f8c3f489bb17d2276609982f3057926ee04982652b260c2c0e0821127ca42aa4d9caad15b22ad461f8ada92b304cc17c82bc923b2f3412e8be4904b1bac61445e5838e547c10c89188b0b2b5c84d89d884d32fd455f8269186915e61b281ab12b113ae013904089070ce41968ad719f23022235c48308d6296216fd09112390af61078133812604cc15e85e51bb6543467882df11563e1a16fc1f1057b04cc2f282df02660af404982ef2a1a3d242758579187e48822bcca6104b63272275cbe504b6286a16fc133057a024c2f28f4905de54345a88b0d187e2c62099c2b70ea2024c15e86ab0e6204cc27582df1376141c5a5950726b60c0465144eb812618acaa981330eca2d4459389f1057a1aac01484eb13663df400c8a8b0242154c29385671a8a4d42275c2d7137614345a44133857a1aac0998257202213aa099c2bd0d56209418082bd0b0a1d9461a8579057a04ccabd8abe8267024c3159553005204240d581328af30b5c41244eb8eca1cbc049825714c215e44ec832709d61c948e449bb8eca2d44593872f19b20c9c58c8725169126ce04982bd16b232346a8482583ee0af428691c88ea351ec04947379a563cca275c4eb17e90af604982bd169e297c12d825719364b9c61942bd857a0bee9118092857b12cc2f2409381260adc04982bd14ba37545a682fb193a1d4439b8ad68ea31d442598c9a8ea3154c3a9833f033e19d46fa834118121b7c0948d4d0f450bee7a48092857b024c15e82fb1e922ea217dc2bd1412096c57c809305f61cdc54e42fb9ada2dec176c3411be90af60498255049e27c441289d913660cac1a0834f1456298415e82fb05da297c61f8a1a857b1d4409486df03461e8c2a9863f1f520af24d9c255049e27c46fa8092904b024c39bc34d1be9024e39b85871366003c18389bb1446293404985870c9611842a587cb10ae217c44687fd104a16045e68a5b85e6083a526c50d012726cc0494a23ab5e296a4d9c7370a12161a138c01b04e23522188d449062126a69d58e6493470c841ba496b842e35724aac64b134d229e26a84d701c51ace0ee8b9904b62e1a2facc3f15d517b615b830087ef0d940af8d8f134608e406c829687970fdc96f841726090abe4538289079635cc14391af085e47620f0d03b216e39547ee903d03c240cc1578f2d07f7382ca758d26855f078481990b7207a18ec72a83e31fba00dc4a5902d1ad2038c27687b326e60abc2bf41e1a07a18f485b8fdd207a17b481885f503c23cb421083fa83c342dc72a8fdd129640b46b4903701c60f9435881e10afd17b672a8fdd129640b404886b287ab0f540fa85ec929739547ee81f3129640da26dc4db01c5252e1b283db207a1f641ff8009085e106421290351e5a40e48188013206524de1e392c88d6703448174321842e0c840c88afe894f129c35990d491bf013c89b48c186ca01246e24079a54e45a4789912900f24c7241cc62b1b1920de00b802112850e5601b81e307ca0e52407c2091829203634990208f87081412947958666289a29fd3b50a7d1e36383870d0d291e1688f930d1e1a4c2c961863d01a11af620295ac8cef173c6dd4637815a27ea2f4c449274917362838e528b8710849e143fd8c7a03041fe44df8b3e1692201cc7b0806137c26393148adb2e4c59a824d148d158640d89b31362137499044eb84ae28aa033ce5d144639741f18d768017030c019878d0f2a019c00593c6855f1ac481b42ad855e0ab416b952489d30b6413282a6894b1c8435e44a18b860f342f443a9817e0ea425294c91df20efc2509104894b00d405f842d07520244a648f0922360efc250c5b51a750ea605f842d086a00d425284a10752012c27580912606446c15084e924b913ae01a842d094a12841d4804b220a10d496782a1249613a60b68267051e0032252d30b01224b5a250c2a5085a00d486e809122090ea6836809120b102fe05f8f54871b35e41ce80190036337a05fc0bf1e7616d41c68fd129924d9c1df801b1c8a0a647bf80cd1eb60a3438c8f6c871b02fc1528f3a817f02fc7db84291f9252147e8804b0941021604280b1081102fe7e1803501223e8472283cf00a63a5201ac0bf083210840278f99118200d42da83a91e763ddc1df83e91c8a3e840298e450b6a0e32250c28f05423db433b8f8887530a947e894c9077e0fa47228fa100a60e362e695be809f02fc20c83a9009e00d42da84a1256e42e48268041053e0a3414c9245236a482c11291890cc205bc6a391131c4e0c0c31b838c894302fc20c83a9006a1284152904c894342e402743a9817e104c0278d69075242e48ac43a99ad200d42da83a91e42532c1df83e925ae) (ReplayFast.packedGroup 6 0x1c7c41fd20d23fe16d42ae48399d7a1c7c738482d84ea386413b48259e3a44d46ce92d29007363c3de48018412094a3f3c029116a08643f3426d84da08aa3f9c1ab0052130404f80a10006055c4a147eb878637da3f3c8f903350f0e1e187e7079e0f3477547e79dc249fa3f0d47928ed1f7e015803a8f8305ac61b4547833e151a3cac79513a904fe09f87df05fa1f023efc13f0fbe262c5d947df941604fc2598cc68f830bfc5c2413f827e1f045c547c7a6720fc209fc367170a2e8409f8a9f0fbe1f1c976413f8fbe2ed43f08507176206ac9d8813f2b12023ca8347e1827e1f1c6c9833b080a0c1c5db47df941611ec5d047c7976a1f041738b8a8f830adc09fd2011766282c12d8afd1e920be46fa8bb71bb60d0454f8d6d16f900be01784ad027d1ef63e2803a8f5f10cc01d44c5951e2cac7e28b5e880713142018bbd01c50a16142908a899b0a3400844c58806133407184c520e50d961b288c480270d94009479b86ca22e23ccc3650f791dfe1b28c5c87770d941dd475f86ca2b523a8c36518791d2e1b2895a8a670d94299459986ca166239ec36521791cbe1b28f028e4f0d9471d472386ca258a390c365125d0c5e1b28316810f0d94043452386ca148a0aec36502b91bbe1b28c12889b0d9422646eb86ca1d2a370c3651e791abe1b289708d130d943d7466986ca1a2232ec3651005193e1b28e9a8c070d9430145fd86ca17f2203c365080d19361b289b88c5f0d944cd462d86ca2322310c36512f5000e1b280028b930d942e445ef86ca20fa2ecc365105917561b288008b0b0d943e3457986ca1dfa2b4c3650cb913ae1b2873c89bb0d9435744db86ca193a241c36511f511761b2864c81b30d9406c444586ca15a20cdc365033510fe1f2918086170c2c03f894c861701fc0dd80a112a206ec03f88f9035603d42d186871bc222d4037813282a3154c0d18881278a054215ec4dd09b5097e1408299203504ce1b288b9044504be00c843e81f71bec09040d781963b0c0909489240e0f74917409396161bbc592403b807625641858959007603ec61a80d7012627645e68311187e2fd207dc03b01ae2564049835319f22fd41ac837b057a30c416b875d147232ac0d381330e82186c399873b0c5e18c4316902506a2015466a8c290cde14d46178c33015235bc9f38c8b025e30b4429885f073e1e6442580fb27aa5062099c959012604cc1bd803b195630c44ec8bcd04d2097c185c9f1186509a600c802705bd097e01d895901ae024c0998a39034e0d4c014825f039208c411480a1047223e42bc425f8d2600ec4ac80d70eba024c67c8bf506b20d4c014954f1d66091c6148d390166187461786e110c6214c2bd890d0a6a25da01dc093007618ac18382bd0126035c01d825f005204b49c680b32215097e049803b28f6024c01480d70266072412f868d121a00ec16b84c11aaa14d4325846125ed097e049803b01ae25643d68f41064d04b600c84ea8077024c099895913e20af416b81dd0466276413484450ff21f743f1888d007642ac185812d123a097412f8c9b194217bc31982a90d2604040208cb9057716bc334412d92b227c40498133057a00ec855830b04d211143fc888d0fc61f744ec82d703ba08cc52f8a5d14361a4c12f8cb905760ae42f782a90baa17640808041025900ee04980d713e209a422287f90fc627641a98cf90076297c52e8a1b14562184ac9883909220704a99403b81ae0af40498cf906a625644f88269088a1fd43f487f90fc6276416b891d04ba097c64d8c090c6621e40e08c952a9e00ec2ad8d3906a24a3a134c09312b2035c196833b215633e41344445857a0b5c3ff4311868e0bee10b822884d3120c12e8a2a84bf035c049826304ca097c0dac34706410606256879a81af25640da858503021bd406b418192b206d42c282bd026642ac4ec8269123a0bec17f8c33187e06045fa42fb857a04cc17f8959036a1614855826904ba276448e8c9b187e0604604426992b206d44ec90ab057a16140998a1b05fe297c61f81811455097e12f8a2a838721549dd88530fd20c440a841b5812618ac4ec87510e621cbc0da8217296a522c9f281910312065419488190c96123411593ff118227220dac75112b21d941aa966905f60af44ec875112b21d9416b864b08c209a40da8fc5136506d606b8ada8303035c37a868712b2035c18580930dea085ca4581c3088a1d7c19f8233045602340c0854708ba269c0da445d92da024a0dad18d036a4b82222c62d11aa4e9422e430b8dea347c33a8d6b04ba297a0e1c093042e52d40c48195015e22ec11540d78126070c2fc81c312b2035c0498bf5145609741bd8c08838725644f881c301ae230c61a8c0b193e0684b0387f90fc642ac049821702664f94a4681c1038e06445f4863304c6437c194425f84ba302206bc9bb01ae256404989d914360dec48e41c385ae0af206bc959056227c40c080d705b234f20c0c19f034228e206bc95904ca0ccc094809304661bac06b8a3914be1a4c65096072b262f6c0c087fb0fea070439486e10fe61fa4aa7830b14b208440da844527ca269a06bc129066625643758265012608cc06b87fb0fea164c3f987e903020c2c43c830f042206d4393872929160ae40e093e50386097441241c3990a269c22240d784ca04a419989590dd6))) (q (q (ReplayFast.packedGroup 6 0x1cd41f4954b24211cd606593931ef6035c3a2921908421cd490883e903ee2cda3a2cec3245e3dec03bc09100ee484239ad22f00ee3b0a396c03b1eea39ac6bd81e71c222b3c0f9877083cf2f1c0f347038e0620840608f5f051e3d1a381cd651ce1013e027908a8def01147f046e1808601046d944519b065484a8f944f0e82085c12386e102350ede22883b68dd70abc5b9452b8a5631c466846af806a4ca2351d0d31ea51a5614f82a101c5182e15f8e6c88eb11d430546679cfa0f8c891410d85360432323c04907f100f69868fbb007a4c2c9c484ed0c7a1ed43ea90c70f0a451431b86078466303a24fc7770f7a1b9c24f46038dce102c3de45fd938a091a2ecc63d006916ee2b18f41297516863e8872c87f707ec1fd43e183e60f84771458b825216163d4803a8aef154401d440988121ef22b0ccc500750756363815b0cfe1a04484403f83aa2dca01cc03f00720114719455fa17626a227ac98500751316383870d088912ae2838f448917037440f402fa8da017c01743978f1a322204ec0c101390dd61a0829d93d221046fe8c3f1fc507fe0dc8b7282bf23d400741138f5a122c29c854f0ccd01763b4958900ba1b2c2b0808f87e216f43e34079856e01741f484890226057c3f981ff044a436c7a09589133e01e418386272b820e5c04787130b7e157c2558606811f1d947a095890e2a047c407808f190d01e6230805d07d2044c0af87f303fe089486d82d7011e321c5b985670326131403c8687136107fe1f4815f0fe608a46bd81ff011e085c1bd92e706ea16ec37e803a83ff044c9fc87f307d2057c1148d7b1e82267c0ff8b731f82387c64392e706f616eca5d84111346339a0ffc7f307d2057c1148d7b04223d044cf848900ba11840ff8597077a0a74973837b042e52ec2b18f3716390a762c7859d0b2e321c83c85ec83ff0adc23083e90226057c3f983ad01460a7405682291af63d04ac48d47133e0b5c244805d073e07fc2c583bd27fe13d425b85310a6a16ec2ec819d170a161416585770eb2214c42f88290ffa4314ada8a8c8b0b143416541ff83fe0c1c342429d85ae16fc4ed856703fe0af4ad684c482bf0484089c48907d2057c102946d022622e4ac54113a8da01ec03f948d041e044a0afc81102be055c00188d5022e161202ec05d008e1584244829d133e028c3db807b00fa11746eb429d8ac212243b4805d02be055c14e80031bae045ca3d85d88ac31da42d0405d80ba351c01184c080bb01742b0860309121edc45988c51912557c1de456180ba1da42fe87690c92122402e87b71166231464483bd0ed2158439d93ff17464fe4a5d46038ed201742fecc650c91017602e9477133d15862fe85e88ab7156c1ed83d91e3d156e95a83e51dd9150e68c8e2c8a0b26547d083cf1c8912d67a584b51e5d13867f484e1225d108e13985050a1e108c53a8251177512d61468f6088c73ce48944431806e25f2200c0a100990c5e39a83170ba90f2e86890ca810f0f2c218405780ae021a0bbc43302ed0e0e4b2964885973d5c12b90e485870cac13d81bd2bf2096c12c879484f70bec12941bd837a2a1c1998b14837b0ce47c7411f8cc20d2413d801b26ce19841a4827b01c2009c38982770df61c3c38481bd05861d1c0ad877f07060b2c1fb8d2d10ba047a161c661069209ec011827727ae4e6461d82c306923472161c40102b60b0c1a480fa8803118c20083f7010619843e987130e1e1c2425a93870692198413d8027004634fc1dd87eb0f8a2ffc5248c591592316c2a18c5688c74e641a493d68847307c62444018cc20d2413d801b26cd0fde1a486610106585a157c69503ad080e1f98202853b000c3db40a58466029448441658fb61bda0adc70f0e121112075c46112a9020e041820f06a64fac075835110020c1c157825281d70d4c20040838e060fdc383870d0ab60d4c01493eb04620eb4050816b02b605942b080830b1616542cb842304a626ac403846311f2556435180ea810715840b28b7307ee0d4c118816b014208a41d687030e0e1c34014860311f21abc0418cf906f6553c11e88ab09221dfc144408386a608c41fb93eb075a02842b0802911f21abc0b28b7304521c0c38682d70cde094cac485a10c9602b460a8301127611847ab81a7053a020c6b78dd10c8d180e3018cd48ac308240b2c3f706a608c40b2815b014208a41d687030e0e1c34014878d03161bac10d8239047626ac2b08483088a071c3a246eb83ae1d2c375800e87ef0fdc400c3531f7a08c21fbc35306a20c1c9f58801055f0d4c1a8830712721c0c67c82432a9e091c9a6897707ee1bec01d8491134e0aba47dcd7302e60a7c37e48d580522432464c9571a91103e207803a903751b44de46218fd60fc41394599892226120b0c1610b31158611c8620857b26c440d8561057a41f227dcfb70c7a3ee21dbc4fb076d168e08b81190b4523163b48681005224c2461c527294d22ee15f8cfc9173037c14b852683c700dc0f181be90f310d401d45ad87b216b41c8483f885e00ea39bc419007516ee1bd8566839b1a746eb408780b6073404341e78e6e3dd445895470b763dcc7a38e3703ce0ffc26a84d71ef23e0c6c38f2a8b772b3c3b880c1107e16ec004893724291dc6866843321b11cde39b851b1072030443c90cd219e4364029877090f3) (ReplayFast.packedGroup 6 0x384c3988739055e51ec6cd8bfd03e2370c6da894505020b9c04989ed01823ad214ec1d3035a083c0258047053a366c3cf8bfd0cf2314c37d8b0e853b011c629804b040a03dc1078143008e005c2cd81d703b318ac1838e1483a7050c34e946903a6076437d86cc83b3011c62941d3828606b41078d9b04a625e4a34804b0df637fc1da8bd2836f083c0258017040a343491181d6835b074c0db81ad19e2011c118804b1b8e11b20d6c0470456005c00c804b0286083c0e981b702fe06b4118846d02da007470a84f50e261c2c38886310b7e0d8a0e9c0470286012c00d85970d4a38147e082ce836f1184023822b0462083c0a1804b0036006400b81f103a606dc702866b062616fc2ce86a1035a07643b592e70a82011c00b8019009606b46788ddb04620cac115801d01da26b416281af27fe145c0c98a850472066c09388ac83b3005c00c80470096050c107801b03a638142ce81ad0d4208ac11881b70b7e19ac0f8801d03b203dc4d693ff1bba23d41bd864d17fa1e7c3de86790992134446882e7152a20920ecc047003608ac11881b70da1074e0a1946903e2074c0a193a908c2011c115820f002e0764a2781d701ee52e410b85172b1215045fe879f11ce15f41738855162a2a1c10fd3bb110907660f881d302864ea4230804704620cac1df820f0a2e146c5b041d38f42050a0d6c1d707161f0a0bfc605081d059663f8a5704aa2e720a1c1d30096011c0ec821f0412050c202830705f203dc70a83188287076402580470456074c104823109160cac10f815f173e0b5c0ee801d0036006400b80ed05f203dc08b811902fe0c6410b821b039608e41aa819b028606b4186829d0cde1c4c0ad87bd08da0c242798073077e059443a871f225639fc89689471ea105960b289c31eba1c7c77341ad8412072c0d693750fbd0c666bf8620835b32640d6429d8b7e137a0b2c9dd14da28f45168a1d03460594b04417f808e012c0ec821f045603dc0e982f919c2085c10482390462045c08c819b03ba057c24581cb02fe0a74186c3f11bc6541c0d680e707450a760e981dd03b2087c10480470096057c115823109160be467081cb02fe00ec2cc829d075e386a14ec04b008e16641d780d7092a11b4a82842682ff011c0258231002e034c9ba8a69077e0fc43de803b220e541429184b11ac603041a5817e843f076417f81d283cf152c97b41d9841e074e0e98017008e012c0f3821f061a006c118834104ea08ac108832b19e207c46ed80ed032612cc14e85410d0e553c5a38def03b22a0c62281290e060b7458341d9915a2a0a0e9c04703ce005c0e981d90b2a012c10f830d00320c64a41849486330c742b0430d840a074c47a95ac843f079c17e81e7008e055402588e5043e2dcc1e9935b29061fac9de421f8096079c023815504620d04186935b0032005c00d801d022e239410f859507163acc01d90950e85087e2df82310bda0d0413a8155045607645b9829d0436553c2d2821f077a0c361f887eb158d087e1b6830d0b3e15e40ef884c83cf012c023801d046208ac18c81e7060203dc129821704360d540ea87631905079e18c825303e2011c11582310096085c10d821f03ce4d4c34586d0843f011c115821b042e08c4025935b0bfa087c345c01d26a603dc1aa87630e12199634086988bfb19949a986cf0bf919960258047043e08aa28dc0470462012c3819505116220e4060851a8633011c0258017063208140ec935b03e234349a981e68633011c118804b003a0c0407b81170232488c310864b123e45841aa8319033513f60dc824083cf079c03b421f8e5a01da101c0730fd506b624984f4827306ec09c80dd134a045c08c80f926aa1e6c40b859d116a0e2a09cc8990271021603f808508fe149a042c21f2a1a01fc02381bb027205ac0ab935911320ddc0d6873101ba2eac0cd829701621a2417c82ef0daa021424889a709fa19949aa909d0b1e21043bd87c710da080a09cd3d304ce04e44c194708cef085c1394645933a205482784d92571136e22a80290ad2136c34540398072341473a80331e950c5e18b889a88e70d041a78aaa88db0e4c01d446b88e611ac642846d14b90c3e36f8265066a0c3a31bc3e5005510e6395864487fb1d3c4458700870b1b7ca5683848387070c6c043fb8b6a33321d1c7410cc6117a105c661023e1a2a0fbc1091ab107be2428c7c81af295463e825d1849032e4da803a80ef3b0c91795e9019648c4100820f0c6e586c39a820f019601dc91880d72292481c1f88961083210bc6439219245a02046bd80610a4219da065d231243e01dc1fa80cb21aa0fec2778f7b0f6a4ed41d19487243101de91880cb00ee487c5ea90d5006e0fec2778f7b0f7220249f19393240d01de91885a9019607bc1ee820b240e48649c980771ef600cc1fe41efa462035c8a490d503ee13bc3dc88090e8a01dc9038daf087207ba03bd23101964e4c7bd842100ee48623a2c1f724623ccc107873483df4844039921883c701e41f840d783c6035c91841e383c607bc0e0820d018e190c31b41e3a432171490f820b246216a458488730f76078c86a420b87a20f749088091240d035e0e0874503de082c06b921e841717140f78823299a0e8a06bc20b01ae1cd479947458826106490f920704161cd691780d71d86435427787b326e6)) (q (ReplayFast.packedGroup 6 0x215436d881316221f749dd86a7055a379c0a944779c2a094a236c083152111a678580c109f5119ea3193c528cd115e00b8021039e24621c1c84707063f2a218d34b16fe09445184427803a103e001826687df021c01d43df8006149a003c003000d00f601e911e83d716d40f543bd817e3f3a1ddc9dd0a7a29aa1d2ce6501823cea1d1c5c1060d0e76202830685ab336c04190d2852f000c3f0422784ba2a1a0ffc1dd03fd07b60019476830f000c2734169800635520b0c1ab000651f20acc0030241055e0018548829b08040fa8e84827305b45a390b4826b000c4084133a602445c15092588227136c1de40f781061a1a07ac05d0c9502e628392f1289a1732058c029106d02161a68055830e000e05c8ead005203d407b8133016222d40c88113035602e41a694ed06ee021414b816b1fa6000c4d38491213a04d449c805507820fbc0a640558ece015209ac687212a1a8c983413382ae02e41a6845d2b0d044e05c90bf1d5902e608980b9217e0a5c07a80f7035608ac1188159026a245a089c0b9217e03d407b8113005202c439f81088227058411840b9817204261148169045502e607a80f7035602e40ab87e681731f0404280f70356044c0b4813903da0e742c68b730266088c08b829703561e6c084810b0da202e20f6c7c1022605a4a428139810a200a089c0851b1e1f04118809f0b122334041858d0b3a378447f84a300761bf40898d4e826b1f9c3cd81090c5902e628b935300ed021609a80f7035603d47518117044e1a2414b806f010a0c041a381ed01720b54a1380830052117405883a3077e04e21d1c0d30746123477a4227868e08a20f6c02901ea03dc09a8ea308ba02c41a390bf0e7e089a09cc6870272145c55481ed15763e7437c83a5097e22fa09cc6871b96425409c43a38d0e4ef4069813885ab32c43448528810b03dc751834705de021416a4139a25e3c64993877922d902160428138859b0b3499843a196e62d1a14bc3a101ea08c414b8208874300a407a80f7041e0584058816904121cfc11543998352069c522415782b2055c11843638ec619921a5c01712b90cf623b8466816b115c05a4337823e146218ec045086109c60138270863716f436243138e82424a15dce9109f107960f282ba861b141450341bb83761c8a168cefd1d110b3e485889e83bf11841ef40b98d4202e20dbc543132d05fe4538a6282db05fc549816d164204a40ef8b6d066e1d4c0db89fc82db05b458189fd04aa2da415b82ca82db05fca86816d13f9077e0ef82cf15ba2ff2167cb21169e077c4fe817f152604a42a083330f51077e15b8b3313fa1d940bf8a9316ba15340ef833925ee1184238939116ad077e15b81df0a2e0b5c9a98ec12732195c9d483491f29077e0bf8a9316ba153415b8b3313fa068ca338855277655e459082cb0c5623aa0dbc7a9169d05fe0bf8bfd108205fc5b481b701062db4a868b210dbe0cd44fe81a7169e074e2a7942082ff06dc0418b6d122605fc23f89fd16662d3c165862b03a6081c9a995531ef9074e599833b16d906de4fe847b169d06b63a983a082ff11fc4fe81a701062db43a98b4f08f6153c2bd885f0ffa0b5cad08b3282db2ff431588eb16da2ccc549833d042e522c5ab902708e24bdc440935310aa21a45ae90950d0e23bc07880e30dae00743b9414388921232073c2990526252a030c399146d011e4f58b1504ba2c7a00ec1ad02860bdc0d6814305e605b400e81ad0286012c0238019002e08c4115821702fe03dc08481191c2a0dec3cf8061036e1cc4388870f0f7a12ec9eb80e7167106de115821b21861d7c3a881b703be37c42c79079187506de0db822a80c31b9c38580610f7906de861875f088a1d44353900f07e105b60d6814305e606b40b6814305de094a0b6c1ad008e006c00c8017046208ac0db831b02da562411584450bfe189c202838b03ae30520b6c0190036011c0d68231036e050c1b681d3041227ca00ec17f035a050c0b6801d03a70bcc025829c803b06b400e816d02860b1c023822b046205fc025862b01ee38540ad864d093d05b607b816d003a0824023823102fe06b40a18ddd1c2a05ec0e982c5ab1230520e9c047046208ac00c831b003a05fc02580170ed20eec310416d808e08c41a4801d0eca08ac00c837b2bda192200ec16d03a60074aa7849283a3075425c401d808e03dc0bf804b035a074c70a822b046205b40a1801d00360b1c0e388f502b619343de807303a2163c65888650f3d07460e88239057e085c37285550cda046407388fc853b321c31041d3835a050c0bf82f304a506de702859d1a8505fe0d682ef028505b602381ad0286012c00c823108da05b4177822b046205fc0fc867682ff05fc2368355044613d438587110ebd06b60258047041e06b40db8ddb19e207c40e9829d04620d040fc8d5e853b2b9443f846883a7074c0258205035a12520e9c1b7035a083c0a181d3190e384ca868ec083a711840f881b719e2376c0d6820f03a60d046a9849483a7012c3f58d5e836f06dc0e9864a836f06dc0e981ad041e012c6cd8253078229944ba89030536085c37d8ab0836f074c0d6820f009606dc0fc8d9a836f06dc0a193a9035a012c1028e13008e074c10781f1078227bc5a1867083a706b410781430096011c00b810903a60a749d4944f05a2) (q (ReplayFast.packedGroup 6 0x14345ee8c01187e31ba280ce2111c513662808eef1cae136477345179c02229c3ce4501914e38aa270c50109c243d2288c2bd0f3d12fe1df81430fd505360a6957488bb176c2ef816c874f00d48bb4313926a454c89542678b524e1435a41b390c2049a035cf7700d5043e0358f77016b01ac99d81b3016a0efc88b8f07290a4c0401b92ff25fa16a46ef841b0f664dcc2f3857f0b0619d435a40b5821e02d4a42810b0096000c23580f927a64e6406d896f216a144422e40b58096000c133810f0d5603e406d83a728da0c4c25f90b508ba114c05a44bf8d0e11563878668862751b400193d3031e115422e8312874f0fcc7bb410f809612fc2358003022e046407c93d30e5e145c17f810f074e0fcc59d451780060464397816d05f2192c99f851184722044115410f8ba2043c9e88f96897f0e54a4286d0872b083c0b641b3a67601ac28881b322ca14648b341b38a2e521483785c5036611ac28d86b1072a445488e837f097e195429188c72a4621bc43385ab0c1a00ea291c3950a2e0f9473d43958a2e146c35883950c96082478581268a37145ca42930d0a33192c31e8209024d145ea42930b22360a3c21391d68a2301ac288948526011446035850b0cde2502285c04b081d141600e895684c3321c3e1406b8c9636ac288929700d63e4428590f103ba08cc40287b50faa1414130406b80d6089491f90f10a22085c94b8dab0a16077494c85a904663b9401b841b0f1e1ecc9b9851703f2179a28bc36703ba160cb1986b480d701ac28883f5120514462888c0f00d514460358c8716e636ac093450b824e0804772406ba1e249e494c85b51dca00dc0f9805308361ee43c583c100d514160608ee48a0700740904501914e3f7c26c90fc89f73e6431e8f9a8387068c0e1443188622ddc328843117f50a6656689d704ba2af207ec0fd21b10a0614c8281203913e610b86f281ff03fc453890689eb191c11842a38546038c1508e4a85470a7c1518e86865f425c19744df834a06844f044db8dc23f7a268ca87049a2752264ce57051a3a9a043c9a7274a021a25dc619043f124410f44a3a7ae305224fc0ed09cd0ece23e803a85b74dcc3e44137868a04dc57183b3196a127ca8684c905b5127e0ba812714da093409f43b39e920d163cf817582ea31041a28f4919690d160ba8c41099204dc5718df506820b6e3d18c0c82eb05d409f825114d905d60ba84d10dc60eca0bac2db194e0d1465981750ff6216c28384ba868b0bfc1b38a6d068a1d8caa086d1138a15a4340890f2cb50b6e16d83c7068b32d409b8ae309923f1216dccb302ea1fec659875b10b629b409b8ae3033e13242bb857a82eb1d6c09b95b515c504de251817514da069c09b853509921d4c2bd885f0ffa000c0d58367068a32cc27391dd05b656821a2ca6d034e04dc29a84c90ea615ec103c85f0ffa160209bc13702eb0214620413794da000c01d847b026e32b429c8083196a05d497b82d7286a081c288417581060cec65a41378076000c0d581372aba05d410383451969081e1958a6d08f6094409f8367040e0b5c3cf82252a3e0ece16c8bea868b00ec1a2813702822b8c26d8c0c868b00ec24f8a6d09b630341a28c4108860eca1a2c345105624f226dca6d02520ccc3d487611e92310225dca6d09761a5a268c2e71965132653684bb88f600ea25cc2790de5128e0418cb4893f020c5714499a21a3fac5f0913282b7056c1aa434383be0d0a236d0e11da6453492e803700a301440f2446b800633da233c92d0dd90cf619e846a888b000c2a243c785fe343a1e2c349112d0ece128813e870f1234325436f868e01521a1ced324ba0f946804323a7a613ac07c80df076d078e0f183f483df07bc52a42ad855a0f1475a42ad878e0f748e1421f934e0fba0b8c34f13b5049e1568b6b043e2cc40b88b67024e2a445ad815905ae19ec82942ad824e11b210fc127010a2a420b8c127152205c40428b3082e327ec0938a91000606ac0418b6b026e087c455817116b6152c01482511602324ca2080a1163e23e4198819b25ee02cc16b8f6e843f2d6c0938a91000606ac0418b6b0656087c5988253192e2c7c36f872511de05b445187fd23ba22f4588421f86562d6c0938a9113f60d0c58f86df124a0ddc0b6412796b627ec0cf812702da0ab458f854d1152087c42a42ad824e05b45ad867901e20ab45b1850313f6067c0a285410a9a22a492180b910ae2cc416e8845162213944158497093254f45b3412786462d6c1568b630a0205140938b6b06de127c5b38373892e54f2093c32316b60ab45b185010a9a27ec0cf83871662519c19c88552776094c9f8812708850c8e5ad82ad16c614042a68b1f01e2119c2598b30855b27ec0cf8b5b0a9a0ab45b583b3064605b42a088a90cf2490c42b8855166222349dd8767035e55e458f834510560dcc58882d71b590c8e4fd819f16b615341568b6b0766340c4708b5b01e215345988467163e094c1a483228767042c5ad89fb0052142c2868b4102da4fbc47083b30ec61a6c1248b55168e2cc4222839f01521d8430d8c8a855b1d4c5ad854d021627ec0cf833f055a05b46818249092e0e7c24f850b16824fbc5aa8b470152322c440872910aa21a4477449f9b02210c6cb42ad96b619ec078833f0a9a27ec0cf8a3b1152229428682dd10ae) (ReplayFast.packedGroup 6 0x2bdc07280ed02da1d5c12a8af72a1a021458b8a8902520ccc2c240edaa1a0ddc1788cf115ca357a072c4b302ca02f403089ef04aa2bdca868f49158d02f603084b30d66096c05e950d1e920e1205ec51900c2096c05e86b281c346a422040bd9bb6275c6788a572a1a28a49a287a280c300946118165168212cc359950d1806018405e8c7f01c2376c9a287a31599038663e8c3f05de2f7a05ec34f045101860128c2300c23d2463f406194a60094611816516821acca868c03042202145668559007500961b38d9b11e6009405e81a901c2085c48188e9143201840808a57067656843fc87fb0fc61e940378249053231ac52795572a62294413184f881c302f40d48a53004a0d9c6cd88f314520cb4070890311d2286403096090ff21f8cae68249149d038605e8a2906ce08440768a1900c206a41b38265065a02f4529814b2c12295c3fa80830fd2364414c40bd804a0d9c6cd88f3034a097405e80e10386039410886e306ce366c5ef814b01de31fa0a5c26505b20cb48d695a081cb0d9c07081c304ba06940128d9b11e6240ca4588e918c62f7c05482d901ca2b340418c7f2b360792072cbdf04ca04a415440e184ba00941b38d9b11e6085c07288e9029500961b388f31b363e7c012825d034a0d9c06b82e71b360774479823317be053c0e1832d04ca30fcb038c7f0ff21fd4041803d0fc61fa414c95932b9a364407085c70422240c8ca414f804a097447980e50297040419d8c7e804b0d9c06b88f301da00940808a5714a60c4414c81c50075040622183490dd206140c8832129b6335c38b402586ce03b40128d9b070a03be01e812081db0d9c6cd88f3038e14642284025803a03b41b38d9b11e62644077810104ba1b5c39d8a1905be03740a5836701ae1a4c12e92f911e60d5cada87f90fea1f7443180250c3a28a4a8e8a4a82034be41b380d7003a03b4479899101de097450c810104c60374aa188b5042e0c9c1208299038256d4acc8632820328641b3899111e604040a5c9d7010606d41c24101a5f20d9c06b88f3034256d43fc87dd004a28a427c83c514a2053c52b40258672068401284e881df0d9c4c880d701da23cc5298bdf034a03bc08080e52c0e070c3fc8265187e1f7463f82a70106009414c40ef94a6007447980e101ba550c56688b51a4502f600e836714a6366c47980bd01ba22d416f874101de550c0728d2306720a62077c2f50bc902f61b38d9b11e602f40e38304817b0d9c52988f3020203940e18bdf04ca02f409480ee82030cac1968321180502f61b38d9b05fe2f7c16c9193017a03be0018acc817b0d9c52980e503862f7c16c80ed034a366c0a28355078e31ccae6835b0fca02f40a5402584ca04a419c82d906ce366c0ee88f30466035c97c86932c0e543c3fc87f50b261f8c3f48101057200946c840e184c609743e78bdf25f20d9c06b88f30052206419c95b501ca1fe40e1827704ea1f8c09495cd0b2e16742c7802301c2145463983b909fd03961b38d9b04ba06944798217120603bc14c80e511d22f7c1558c79028213e4221881904c631fc16c875506d21fe43f195312b4631ca155c36701de0a6412e81a511e604ac1558321069231fc3aa86dd1ace31aa155c36701de0a64095825d1b3623cc10b80e511d22f7ca8e8c630152240c0d2826305b20aa61ad81e5849231ca077c25d11e654746318347064e325c11086f1081a31e401d848f067a493a072d2f906ce035c47982171206366c12e82e72b6a1fe43fb87e310d203bca8f8bdf03ca31fc47586e906921ccc1e280e50e2d07961738675070231e427c8263133254c463940efa5f20d9c06b82e72b6a1fe444687e30fba05146cd825d04a223cc2fc8c7f1c2a19d4046854718f213e413182ab055203bc1798bdf0d2632843198cb90202079228cc2ef05e6366a28ad54f2916070410895bb0c6500f617f803c83872fcc12e8c02807b020c0b2820f03ce09cc2fc803d1022351c17982750a2a12549a281c32916089414441c3a68a563c04188110386089438983ef2b82428a28ac1e7092a020c6a3816503ce09cc2fc82f304ea020c408848da68a226a01ec16503ce035c635848d092a4d1433c803c891b08c401d8713299212541c941e782ca09cc32581e71eb212320f3c16504e618ac18392232b123d0432584611322079c193851515a2239c28c851b1f8a2b2c6c9451b9796309460f86d883cf05940f383848a33309c640856b1b25079e835899103ce309c6408c6f0a1a364a0f3c9910a3231b40f38c248a3328ec6008c3f17b91456a5a82170322065448194b2830704a40c144739b5207820f7c0d300ed0596a5f816483871254408828882cb146ca5887670e9a37d419582f90966376c1a081651eb2522c2398211070a070c63f8c8117c6301c2428519115d070e1c281a30386300c6028bc5090a146436c41c38aa61e8c0e1851903dd0e1650c8a55145230fc52b41658966059429185290f46068c2a981ef070a19d461f80ed0a2a03140798a188a3752c43b382f91bea12cc9a28ddb0682146c0b285230f4614a64eb8acd04aa2a6a291cc03145209545bc451ba68a0be46ed87670682345c3a681dd0466546c23981a30a3215f442b88530fc620a428d8a5718fe2f8c6338c070bc60b74ac995cd0b8d146e0d186d917be2f146b68a188a33))))) (q (q (q (ReplayFast.packedGroup 6 0x184c43d87bb222252140f041c5802616bc74b85f71da618ec0d8861310ee4dcc76f898712ce077c74f41b19d2e17dc00985af03623b4c214842d08263b6471c8ed1071a35a476a8edf1dae0d0c1bf86550d620a6c75d81c5155233b474541c59dbe071415f828f1d49071676f8ed300263b7474b8967038a10a42098ed91da2020415293b903c107162fb863b0b5e184c674859128763b3a0d9ccff1dad069691d828f233505c60b8876528f6020c104899f1e82296c7f341718eca51ec041899f03a2020c0e284f5036607143b2835f127633cc29a8d6902e201240418cd1133e351c99b812105ae192c03c81a502da028c03e87bf28f60234014832b0e1617b4ac482af1962356c251858f0a664bdc5438b2f12e6126a0e8cf410dd507160f1835e83870b94173816c836706cc1a883068367070c10781b2838706cc3b283a30e12020c4cf947b04120bcc7f341b38746020c4cf81c3069e07141fb81b305890716041899f0386081402493670745070e3b283a30e1251ec15741b5855a46d48d583d11d4d06ce02e88c5113a480a0d2c05d118a1f320b2c5af0b5243a2021d0e31ce600561f28013a4e6004c0d28edb002602349398015290a49a493a85b100760ea402983cf21ce03041c74015a4e606d402181e11db6004c0b2809124960e349329269002a00ea021c013036649ca009cf890386010c0098f88838749cc0dac035007506ce43c926c834b1ebc9224013a48a004c0b2d27324ba077c76d816503ba439c2da8037037e1ee43c5943d24b9059632581b312ce439a0acc06b0241010e02a8cd080270e2401d9273006a004c1df81431b9d004e01d9273085e49b401a80812772078402185b300264994265839110161eec76d841b21cd053e31a849921ed043e087906882970f946ab41018b7a0cda076cf4f1c823ecc0f980ed07b63d3c1c490970e3e0ffc26a84d71f460e4c7d88fbb1b0e3cd2076c0ed1e6a04047dd82a51e9d044e2de820a82033d3c1188f910b7a03b479a820b051a3d92076cf91290a3eec0878f8505423d3a072c0032ab9035e30b95d707ba249a067cef5087e3bcc1e68f08816f0fc400240b581020f7a047c3c107d60012035d485004a0464368402581ae0094025806b0922000c17e82ff09d602dc129406b80d6035c012846b1a06000c02582ff05fa033ca3483f326b602d42de86c70d9213ac9e9819102260ec42e48c890dde110c7048233011e11bc5a38c3906722aa205ac0d705fe033ca34802500d60fcc9ad806d071202d44558ba70ade372a035c0d700da00947da80ed0e3a11ac00182ff07123a4c11884950a56039403540ed81ae0bf4012800300da3ed4749920308d636fc17f838901ca125403540e595ca10446884025804a125406b82ff05fa094c07680e5004a035c17e80cf00da00a49a2822b1136085c2de81d50aea0d52076c025019e01249a294d31135039601280cf092a4d14144408fa67606f423640319c2a00c40ea94428063074470a4025816251f4a53803101ae0bfc067946907e64d6c012818f048d00c605880d705fe0bf406786ab07d20474082808f1b1600c206fccd101bd036e26081688063094c488883b1062221c70180311235023e06b82ff07d20bf4014800704a6036c0478e1481b70754047823081af04840ac89c50e5d033e285806d294e4774067812105fe0bf440c84030f3d033e8ee8cd680db3c9c17b80cf00da01bc416406d819e3c9c17b806d095e09dc13c8d4718a501b62b18f2705ee033c00d82ff05fa01b466884768037035c00d93670ed22cf206bc0cf1e4e0bdcafd87491165033e0148f27019e036caca80d681b71b1c36485bd098a15a46f08c890b49035e79380d701b61aac0728091092210f407640ef8b7207aa076c83b120e221c418906f1b2a4dfc4358e030941039679380d701b6033c06fd4a708b5036e02580030232045ca44846b01f2163406d8491089a14b206bc38901ae037c44d80b5816a0a2a06fc0d71e4e0bdc17f80df11560fcc9ad882e81bf035c79382ff05ee0fcc9ad83a11e4e035c1f9804b000603e406d846b023213ac229852c81af3ddc24640cf9b1616f46b480cf291253249b3800727f200642b384af0e26509405295ed045d033e39d87411e4e00a431486270c4a22cc490895326ce159400c8406817b000c08c86ee8167389483640619a6a08ac10e8d36804b0bfc0f44005804a0adc0028055007b00940f382730452085c108862b15660c1c6a58b44800b09cc0129223000a079c01e949903d900f613980250c560c1c01282730c5638541aa8c8f118652d2002c02504e6079c014803d271a4f940ca80b30422085c0308b73000a2d12030c27306f6009201ec273004a079c911803d0242037c5a185cf03dd00f613980252446079c03080bd14ee01dc01e8a6704ae1e0a01ed35b007902f6012850316b1018632584610c560c1c9118029164a3094613806117962d64aa9801d1efa046c55e94b50f462fca030c2b105c64d6c03b8c1f007b5624a834025804a02f407680e5132200f44418076807b018405e80ed01ae1d5c01280e5179628dc6cd8273007a309c6308c3f17e6085ca8e831104560a64568808d0a8e308427c88190bd6167406740ed817a366c10780bd05fe366a072c0bd1b363e7c13940bd80c2059405e89ef04aa) (ReplayFast.packedGroup 6 0x8fc1044087809e0894038803b010605bc00182b5010e00ec248948b175a4cfc2a780fe810f226c83d955b085203fa038c34d009d019e4c48fcc80a31aac2bf404f80a20d3c0b882250062013c033807105e60c641044071a91612441fa4067800a01440b8804f006220441048495078225d4033860b051a0f5a028c051009e00c4408822506aa01c43798ea1010e03d4343864b082200ec31a8b9f03ba264cb06800500f212249e6807a810f082401d8d4705e604f404340718ace0d5418a804f007600c41128d47133e01c41048e27057e119ca45808680e30d5418a8d470d820524038804f007600c40ee8811044a18d41048faf0e32389c074859d11e21df42978411029e1abc0b980d7014505260188811044a0bcc1aa81491e8256240ba881927fd05d69fc83288293351c11280310ace0d5417f82f3009e00ec16b808729160e0c5d6933f2b8627040024087934e124404383ef0b3a12e49e6410b944e2fec2f18bf6814736a415292d280f735cc0b991111b521ed493e92bd0a7e4b42038c14900e20d04051808100f6013c0188225133e0bcc0858209057625bc074948d29163a8410f414980e20d04051807b009e00c41128148829b1fac002414985e608247d78319011e52344b6413da9160c6203ecaaf15da17d455c407186aa014617c8030809f00c417c80310fda04f4119805100e2334401d81dd1022089499c8d692996169c1df807d009e038c0a6863d02ea05247f490af1fae1ac410982db0afd05260db90011c9e104c068900302923ffa0dbc5f70b2219ec308414d9cce3fbc832900910a213ba03ecd6919a200ec03e803511be050e152932e80fb351c40880310fda014409e868d04d235a499c858f0e82050c09681c700fa0d24713913d02ea03c45578ab915d6099433c801080fb351c4088031007633443f6807d00a204f434682690e7635a499c858f0ace1c542988ae9096e1abc20183450c7a44cc84382a52659050e6b486ca827b00c417f805110224cfc6b4813d175a0e0c33a80e301e2480209ec13d0062003c4cf870b0e221d2c104413d9ad2014499f8031001e0e0c3f6807b19a200ec22d94290aa203ac22c40ff8cea233a028c03101ea1af40b887ed00fa00c47a0822500f652346a3899f04120d5409e84671c4d01060be93d701fd00c601883bf0082532c3f54041807600c4020821d1022050c028804f20da024425f4051844a204401883bf1206321c0a1805107ca0f64a658e5680a339847f490051fee41fc01b823500a1050e01883bf044a01040a694cb077e240c643803b173e1b840db81f9131e06fc0a187b126c60fb40ff820b806a4c8a0ffc3dd109e455a0a6c3bf1206321c01d88d7173e1b840db81f90ab606fc0a180350f620f941ec937b26c63a643d58e8c808300c41df8811044a2dcc2af916b0b96454c1e181f303ea01249b3814d1e4100c6018822500820014408855f04160f4c0a6822f07e105365b9814d0076267c66887ed006a01ec10081f503fe0afc1488e6e845f00c402080051022157c1058b73279e380a105cd6922d63e340f184d72a0a12cc3cf4031800a08bc10582410061082e03c864a806308bc01d8041102208940938031069e1c2c1a4871104a61724a45837108ca449c180820b27324f5c44d4031824e08bc4088d47133e09cc1b5836d068200c49eb85d504ea4e6416088c1187509ce01d8811044a3694129860f056a4f3c8054241800a08946b483f503c609047d64263939a0954540424180821c4c472414b87e612240a583f0845f0fcc10583f107e601043f6807d00f633440a5856322aa117a105c22502e20d3c7d6414b8fda01f466885bb092101064088225007608bc120826319a21fb403d8d110d5e41bc105812701ea52340b684630d62038c78e91350082052c0689171190e4b4a105c63d041644cc152908684c70904117803b1022089468882bd04c62a3c4fa8b5f04e60d0458d847b0f4509ce5c290db0f3d098e0b8834f0f3d09061178d11102235a45cf8241036e44cc89880050c7a078c0934241863a06fc3dc88090482098c84292af19d64c72131c263024e078c00283e507ba4a9a131c63d20c23734675908684833c4c78d8ee91cc60f647d2422f8076336c0a6842f083a3e346688035040207d473c421d877e11d2105d32d22763c8c0f98cda806344fc0934029805200c2102c0291ded075601481d4805f00a401741ef80523df20f5c02906c507a6014865c83cf00a448241df80522482098c0290261071601484dc836b00a424141b3805223e2088c029022106c64d7828d0369060e1ac818281fb268414080fc82d71d642c240459dba004c2d481b11d9a05ac71c80450c7a39cc0fa88050f6a1ecc9da93730b863b440488ecf036633ba0d8c1c502d7004c0228e731dba07d40ef8ed9007605ac7668d9908321ee47688809097e08544bf8d7c82d7077c76c8e730c8e35a40b581b083bf3b74009863d1ce607d402281df1d9a00ec20e8ed1012202d476781b308e5077e41f8edc838b38e43d78edc808b011473941b1838a0782022c045036208c403f87ed000607846b481c5854a3b7a0d8cedd1d9a004c1ea8ed2808b004c7698e9703623b344ef80451dba18ec2fb84250fe106c676e8e971da617dc0d881c512ce077a0f2c28d03c1077e00985af0c76)) (q (ReplayFast.packedGroup 6 0x2ee50980bb06a9042600b800714220ba401482b7069228143ad95b50ff222340848b850cf2066408a82ce8213284417482b7140a1d6cada87f50fd20d24501817106562804132812a81bf005c12580df02120d041a48a46825752a46c84109800e00a400b824b0212010419582b7144e04a48768b8481bf005c1258029000e037c084c2b71489037e00b804100520adc174957b0a1a1dd2020c029002e273c12582b709a100a600b8253069a0d3c1a08dfd005201044e7824f13c1010600388410cea094c05d824f146230fc51082ef1462065c0208a72817719d45018c3f14020bbc0cb8a0d0083141c4244029800e210433a82e904b6093434f8b7f187e2dc40cf824d04b6001c420874f022a2ee42a980b8802f005c0148253024e0d341314029802e001c0b682b70082020c1a3803f005202ec4f68725170902ee15b80170082020c01f834700521b7c003816d065624945c2404195022a1c12889cc802f005c15b8040814b12243254041970a03c4003816d0cf20514195875921da14342a6944b025604a4921885700522cbc422834906e6139201fcb35160a09444ff4029962a2bcc12889ea804b24cc4fb4017800e094c1a7834106ea37f4177800702da19d47f18127032e35b44698848800f006c49f80170006005c00d80250966001c0418da5008200a401f851102ce029410c84011a150296084826d0a21010600b84b300360d1c13d4007803600940038e1b0009001e00d8007002d00a6b1983350676011c12d8a26802f12cc0128017017600a470a86c7095e075434080a5045a18bc26282190436180a014c0bb045612cc0148e0701bd00a606f801b004a12cc014834900821e7a06fc231017712cc00d82c3002e01c4259801b01ce08a201fcadf0f3d00a600e9481002e0094050802905ee4d6a014c01b0966005c01482c30d8e0094050801d025a079c01f93d3031d00fe121821702b6039a014c025014212cc00d8d8b01be00fc05d87630052090a06fcd8b1d26009405084b30036553ca45935b042e2cfc02d403f8d963a4c6c5869b103500a610b805a804b005c17b803f002e006c259806b004a01b40d5802901be0fcc044d3450111037e6c680de805300a4118403f8966006c035935b2a9e006c01f83e9091d00fe00d8b73024e376401281ab007e03c43cf408f807e049a02dcd1306aa039a00bd401011e522c10d954f0da207ac00b873100b612cc22b81ef02dd016e047954f00364d6c090815900d6053200bc799002e008c02d812103da03e2047c9c50036023c2498dd3048e053c0acc12100d60fc20a7d46d26b6017c090869b029d023e6e9801b011e04844e2806b12d2091a047c01b02b2023a073cd4b01cd05ce13a82770046175a0b7c30b1c29058e390823d0bdd047608e8a3f04b229ca08ec25704b6311a01fc2271399006e3b486491b161da432486292446006c00e80030dde0464369401b80364d9c32592230ed219243128d0d03be00fc05681630c521184259856d0c420e7c66790c5023a07b4414819d10a6064ca6f401b8ed2192491180190c4a34340ef803f015a058c325805d0716579c5c2856d150e03c42ab804d003638a201fc16f1a1a488c01f416f85ee07320b2ca130106273a0b1c64b2446118412883670b0e562409f8dd702c60b5c4e3416386720cec54080831609039e1298217008e086409380130c8618f4320804504a608cc118816521d2023420d87b10f724d8c404857322a2039c1c486470076020c16a8da50dbe10ea073d0e9248e330c67a82d524de4ee40c581e1230a039c146839723f6387c8d340c385aa2c9a005c0c3001620d4243414f803a244401388c88293058c0a78893144a052453f816f02e505d60d782f9276105ce46c82b714fa17744ff82f900ed058e53f816302df14345384163948e29fc3ad814f112628940a486932c721afa0a7ca2502920cac3fe814f0ffe291a0a7c7a7069a0d044f28a35110a29c20a4c2dd14fd04f60fd84ef29d6099a07fc93913b9027e11c890e810f1bdc18e84da80cf398c6fd9056807b00f4374817100e2020c323899f1a8e17e4114809f0412019c1928ded032203fc3a5870d010e12ea07fc2090bf20d44ae3865f2731027e01e807102e203fc13d403d80e2020c4cf8d47222600f407f809f075a08a4a7395ed044618bc2ca830103ae05ea04fc071010600f44cf82f3013d03fe03894dc813f0eb4114888f041100f603894dd013e020c40880cf007a0c0412486810cfe529c9ad8de8819f01c4323403d85fe020c04f807106ca00f40c2950101423aac33180ce807b020c6a3817100e24ffca838365030a0824114823b1746131425d948f2a4e11240fc803c81ef0a1c80640cf8a5a17a405bc3f503f20012050c7eb016d027e0418d4722261a9c408817100e2027c9a29527134d027e0bd86a702e2191c114823b098a12eca9384950511021e9c1845f075e1252038c04f0006058c2e9402f80e2013c0b7800302c6021c12982250142027ca4580cf1f5a269c012802e819f021c038804f04a60894a458083007605bc00189a70922033c304933b21a5033e07b804e810f013c041808705fe411a043c2ff010d02261f980cf000900be1f7808f011218040178eb2810f013c0418687010d028e2188bad267e30fc5eb4087809e0d1c0b1808705e6) (q (ReplayFast.packedGroup 6 0xbcc002823100a601843c395050cf9014e104881d1afe384c4af93991eee0c6c4834033841e0bfc01940359a1a488caca8d8b041216f44134033812202940548e6900fe00ec05483bd0c9602441f4839d077e0774080803524a64bcc96a80330182014c03a80690f121e441bc80968153192c048807f07d202a4107407f807602441df820f03ba02fc95a811b00e202d497984170d5e08a403f913727723ff484b411b807602440528e69074d02fe01d8091014a00d430c822b016b024405286190d7a0e741078071279a4e9405a80131c9a09ac26185fb0a422eba048c03b0272192c23095890256001410782d7006a024408d85351eee53241c6813b19a202fc27a832b0456112caca95ad11ce0b4427b8143018237ac1d24143a5ee29146c28a3e8277006c107411b827204ac01a8005041e0adc0328cd1017e0ea421a811a827300ec09580350c960014101820882573c7c00293230ab653240958f77050904ae0a1913682373c6c1e7931c815301c405483f0822b07c408a8ebd1e4a01dc7638ecb0da21ac41ca41159d9204547628e71023607c46d8411b822a046c7624115822a048410a87371d7d04561c481148237133c03b4115922a00ea084c135005610541f481091dfe4eb47214109826a00aca428109084e31a2084c20b02124b2c6ce912c8213108495d8d9d1a35040601a83bd0d5e107c97940f9803a0c8a072c525089a55fc0cd40e18d1e42c206fc0710241034e65d800681932dd405dc32d06722ada05cc759017101660ca8058815f1ba41e240ad800e2ff2007c00f002d022623c81d280b301641db40578392015a040c22b02c60182032c06505e6016c1df801b0106000caaf836101460ed424a808880cb0a5c02dc2ff000d006e00182b700361f8400d80032abe034ca538005070e18a402d826d1a421fac22f80651a5235d200dc2ff0035018e00983dd0089016e0ab8003035601c48a74041803a03e2012c637096100861d685048033005c0108217004a018c0208021004a089400b8217003200fc040954305de016a040c0170042085c4958041024e009411291850c7a004a020c021002e085c012804100c7351c88940418042005c10b8025044a18ac00c8007007e17b415f9553271a1414a53403f852a09f4017c01d0696255a012c017004a00bc09d8e14805f0084093803f0766008401f8469004b00840128127005e00fe00b8217042227344ff80e113d500be0108025002e085c02d812712560064017803f008203cc08d81af0e4d010600b8021042e0dac1b68163057e2b9a01fc017003a255c06e95430366073c17782cc805f004c022863d01823e2a012c01725ce3852010c22b002e0084a4681950312522c46081e3070d008600c80070d0e005ca45822b045200bc29389488033005c01080af025a08640dc82c9004a005c0578219291a522c00c8021004e244409688f5045202040ae821e8053111c01d4025802e02bc10c948d2916008409680272102001c1148491020204e200bc0df056e02ec00b829d16e5005e012800501be032405d8017008200fc33a8b0f000e005c06f80410d0d009601480df015a029c12880630192192c230958905ae005c052858716520b543118759034e15ec6458857073e2234a8380252b0635bc2b6866f13b5037e00b8253000e210401480851e9237f406f812704aa273419f8013268e18f49c040df84a63d246fe80850052005c127824d13c20cfc6a540c98052001c0b682cb1a8102ee00b8231015301241d681b303da191a031c0170462018c054864680c700a4031824d002e09540938d5304c21882054c01700a9018e031801703e2561c4f6406380520d9c12580ad04a500a605d864b0076018c2308029056e2814491949702c9018e0148b73017600a400b8f4100c61db423f94ed1aa656b40e8818511761894010899f2bc1018e05d864b08c2562464381a70052095c003806303fa0804a838b8c80c700a412b80bb00c602945c480a90076001c16587590c96118400b85131532020c2b6854f019202341184063800e0b2c014800500c617842878f148177001c42082530052005c0428f491bfa02ec50789cf0bba0cfc00940bb84a6005c7a48dfd2b0e0bbc16b8007108200a412d81a716e237e409b4029802e001c0b689e700520adc09384852b0e02147a482d7150237f4440833f2702154c42d863d021100a64f382530176120401440bb817600fc57a89e7034e001c0b68587040e06b205dc253002e01060b88230805311c400280a515f5005e00380170052010423f8083068e02ec125824d0ada289c5228c3f142e045400b80bb0052010423f849d002e02ec1258029008211fc003824d148a1a44041856d068e289c61f8a1705d21b7c33a832b243a141c03883fd0a6a039429d40bb8082020c014847f002e0cac00380df04ae0b2c2b682e90175037e014804108fe005c1a38083000e28145098a03142214dc61f82cf022a2802020c029002e0cac003804104ae093406f82b706922a641658b77025205aa06fc0170082093412b8029000e037c15b8b9081bf00a415b80de821319d444888a1094a504a06fc32b002e010412b856d05d2093405dca3b027d010600b80070082037c508810901760d040038a1105d2284c50281a10e9e56d43fd885b000e284450988ed1709) (ReplayFast.packedGroup 6 0x40450282e70216273c4948a088217030c0418a1281eb1434b2840c3818603d40858a0881eb068c0d480f48217030c50881011112217c3fe84790c1e4e042c080f5939e021450240c381ea02140618170814b11ec05240c381ea021408780f50dea055c0bd80c305ce042c6c9410f81ea069c00b8485021e04740d5800316461b640c4411d810a03d2087c50d027d042e0b0817281eb03d4552810b021e19d442a886910a603443a9801705da05d46fa8a9715420cac34881c6821f034400b84ab02ea2a82085c96501a103d601d81a7002e11ec04a81ad02a2215442f88690ffa03d4085817105da2e02085c60f0aa61c1207ac017025e03d42c082ed02ad038688b930102660a9408740c380f60cec0ab40b584ae09740934015802a0112057c6951f25024e0038092812f0a347584093815a025c3ae81950126030c2ee811d147a143405a87cb0076215c4298859111a20a4425887d039a285c09d8a47021604e407080ae82771434339860f08721aea085c11d0186025c0ca8a3d0a1a02d43e5824f140a21549dd8083028227544428a26816b152c2a68a4701062752057c017012e28f406185dd148204e451f8cb127320e7c24b8981016a506428e810b015e291a09cc2e91a290476061825b012d0386b1e8a3e816b0a5c4ea409781c204ec0b080e10276020c09c80b50d22038409d81370286069c04b8ca5000606ac16b949502dd038609b81390eb20654061854d028614341cd8857111a21140d382e901e219e46b784e50d7e02d424b868f27fd024e0a288cb028a069c06180ad05d2024c6c28005023a362407083e6828b291404980c305d2051452282e9146e01940cb414593aa13c40c540c381860514543808300762cd40de8b2f0dba049c4f68485034e02b430786750ae106f609389ed03b20cac12a8af5192620f20a2c1e303b205140de41e383b20cac0f4822883b3079c09389ed034e08a40f48b1503c6079c11481d903d327b4093821704aa2bd20f3c127015a079c1a38349150e2cd433a802883cf2c5409389ed034e07640f1c083166a1b7c0efc0890075076658a812713da1d742c58a8683731aac0dc41d78ab62d4a0eac3dd07ca38f20e9c83110760f9448341d18e1e16f40f441a5821a06920e7c2dd1019073634982e30bba1b0a0e3c6df2b3e18e437f402b936a0df40158df31c7d06e62f0807c8283050422141b7848a13f43a094b8836734bc82641a1825a08640dc407d88ba049a00dc01b00f9039e00d80e6823b006c08e410b8036042a051c01b0145056600d815880d7006c035419f8036137a0cec01b086104de00d8136824f006c09340478036011a0cdc01b0585066600d8382832f006c16940938036024a0cac01b1955064e00d8bac8323006c670418b80361e7a056c01b0159062600d8bd6830b006c900417b803658ba0b9c01b202905c600d933e82df006c175416b8036556a0b2c01b0edd058e00d8a3082bb006c60b415780362e3a0a7c01b1821053600d8bec8297006c53941438036290a09dc01b158504e600d8c4e825f006c5df412b803629ea08dc01b1441042600d8a7c8203006c50740f980362f2207ac01b16fd035e00d8cbc81a3006c55140bf80362dc205ec01b17dd02d600d8c468153006c24a40a580362e9204bc01b18a1024600d8cbe811f006c5f8407f8036306203dc01b178101e600d8cc080eb04d4a428003022e046403a812f003a001406984eb04625414a898aef081101d61df87eb01f207e2034c1f107290186629803e80bb24e43f6403f857e05ca01cc3f11876193a01ac01b092100ce019801b006a2b0c12b89e0806b096c12c89d48067006c0474031850e004200dc01b000e0adc00d8033002e00c40ec40338062006c7568296806300d4018805d0f9900c601982b700360a5c01a81710062064c2b38039112a2b142868679264100e69388ce7212900d601981350066006c15b80f5052e00d40f1804900620fe201ac0f5056e006ca538297006a05c400d80052b1e1fac00b8903296a089480940358c5603d400740338242000c7a64025807e09fa00dc20f0066006c01281710ace009432580332996001409a807102e200ec1c3819301ae112447d4033804a04d403881710c9600cc0ee8635077e029403c80350326191c0a58229173e00ec30c807a806b00940388054804b083c16b8061007200d4119864b08c200cc31a823104560cac01d8025014a18645e78d6325ee3682012c061004a0e1a030c20f00d2192c1f4806080d300d4911837b25ce00cc0ee86351f3e0824118822b04723854001816903565414393906f120e4cd444388311b3e01d2030c03506f64b9c00d8e14804b02843258033014a11240028025007500d601a8053981e028201aca5b00a600d420283070d7a0294118822b0c32018429a816906aa5284208406180a6018432583e92b12541c10481c1041e0b5c052822b0c3208c41958035080a19243a683070d7a1184019806900fe1ac41cc857b25ee215c5ec8db9189101fe343820f0066077431a906f00ea007405e4075a66a221c418887101a23832034c20f00a600d4325803b07d21e1ca828109120d00d6271803480a71424a5f80052b120e74107801b00d201d403f8053061a03041e5407f9e2e21e47214069a97e562403480758846303ca834069841e)))) (q (q (ReplayFast.packedGroup 6 0x540ea80a100be02dc02687b326e61e4c03d800d002225ac0988167038a06d4468803b00560cba008c08919d60c24254400180e2007c235804b00ea08242d781dd002a000414780111c9222dc7918f11100a18f406a87b10f6a1ecc11580250fae4ed49b985c31e0a363c181826f056235fc33e8cef1ced004600f85af00020a3c67d846b009601d4104802505fe303c6f181732599000600f80750022012c10480250001004600a80111c923f1c75b86a90319009611582392056046406c4001803e11ac27787b90f160054104808d0001007e03881dd00f616f4104822b003e072c11d8217013e06ec32d950502d2056a00fc1dd266a13b43d993730f6a4ed43d887d7042201ec03f82090b5e018c146801f008a00bc71880570c7a170c32c80d51cb6363c181826f056235fc0458024803f077499a84ed0f664dcc03d807f041216bc67d8097181e416c00f863d00a2541200fc5af19f63cc482d80670c7a2c2421a801e812f0efc1f28fa720a9018e014835d03ba4cd427687b5276a1ee43c982090382005404b8045005e38d43548d6100c634c42f885f3046e1adc35685a0812f01fc1048015011a077499a84ed0f721e2c000c1dd002a303c6ce80011ec502361df83d107ca3e9c8df400d802a405c80e8f2907ca18f4584800d003f160c00f407b80e201ea044c01514f212d4806809d236501ee99a84ed0f6a4ed400a807b056a038c31e828f1e5200341fd86750c2901ae00a810d15a5018600a84c880bb00540d84057802a397c1468eae808b00548ae4031802a05e2017c015012e3982013c015008a0a7c1438e50804b005472c828d1d51008e1df80a903f1008600a82a1006100560108015004607c46788ddb0031008e0108015004a008c02480172a1a00fc09682ef035e550c6854023884e08c400a836b06da0d040798080802b005401285bd0119005601280230092009c2078014804f0094011804900e2103c09040238462009408980210046005c1158c530432048401795428047008404980250712005c00380b500c2314c035954f16e61a0c075803511a60382010c099041e08240448021002a1c640118027004a0afc68e822905f60c7cae381db0c5e0174664401581de0052010c2290042046402b4015804a1a5401680450026078400a83e1054a3674002842b07d2493204cc20f00e20226012820f041201b615f8c53105901ae0128819060201ac0368403031501e61aa81ab0e41018e05380ab0131009603c802500c601d40448d4b053e157a044c0a5004a018c03a8661011201e411482fb04ee03cc0238093065a039a052c063011201e47cf82fb1a39018e03c8063014a000c06e8c54814b1a546a58013230a024631e812680c7022403c81dd1f3e08240e480632a860884282406380c60242012c08900f20eb4114821701f60092048cf81212e1ae2044c089002d0236069955881130224104895f0141018e34a806320e90226107801680f3109c03c811f0cc20484044808d066e1c6c5b981f703da0062046c007011301e408f84e70d0d01e606f80890242023403c80a103ba4f3c5b9408d83ae263458782a50abe05dc26c83dd0a2d01e603c9096811302441df8121024a022420d87b90f1607cc04680e902fa04dc00084fa811b0224066808c8123001404481b313f20f94152904880fb001c03e408f837202b2046d15b054a3fd2044ce57054a3bba03fc0d3063501ee15284cc80f305fc004864480ef097c4db406f80de0a7c723406f81ee0782020d50d0051006e0148017134a06bc28f817505da12cc042801b0346010403780a700ee01e403f8091011e04a413282dd06b501de0d1807702ba035c05e8129061e040c0c187ee80ef154c0d1867500ee053c07c82dd017101de33a8c3f1092141c0a6406f8256046c0848c3f02c5010604284b305da06bc28f801b134a37d40ba861f04aa0524020847902d606bc28f84b3134a37d40a4855329621d340ba82ed0cea287cab38a2a8083068c3d18a33145e285416e9108803726946fa801b04aa05244f189d1187e274a014c04100520cac09d8a0502ae1d74069813306a60d2454c858b023900a600b807701860acc0148077008228140ab8485011a1bd404480c3002e01bc54c849f213100a603b80c30082005c6f282ff088a2a6409f804102ae0cfc33d802880ef010400b807b140a055c5c980d3027204fc28686791e8a215c42a888d2776073c5b782f300ee08c404680831532153407881530526383a03dc0170566043a020c0d3008209740854041827e010406880f501a604ba020c041010601ea020c6f50266029405f869d002e0bcc37a808904e2054402084e6814b005c1588101014a030a080c101028a04ba080c0050dea0544068810109020b647e2415180de02220a2c6f50d5604ca052c2ff02b235fc10640898276064c08e81450112040406880a50f45022609d88e7023a02240a88d6d1531054636f833103bd022609d88e7023a1b7cb188089141105160998187002d04ee259810f821e04ce099813a828355dc6c8411d82822e0408e819c828312cc0ce413b81862f0a09cc10f02e104ce08e810b01862e4c12e807a823b030c0878085154e005c1768b830252042c3ac82f92b0e0cac3d48ba8821f1d9ca5880168217030c00b8a1302160d3c648410b9422) (ReplayFast.packedGroup 6 0x2c00180010009002e1048003000a001c00e8003041e008c2358eb9010e089401240098006019c3cb8052800f000c0028009041e001c00582092b1e022c854860b003d002e00380030012015c00280d30462002ca82807f002204da005c007041e00240018005041201b48544009800602a2003c00300460012001c00700060024259800b041e002c0038009035e27144d28123020e0074102801b0155003604b80688017002417c8007003a01d400482ef035e045c7a489bf001a2dcc093909500150036a41903f118208aa003c12100120214004800705f2005a003c00905f2001a005c0370c7a00ba003c0090082001c7a488e511ba002c00c400780120104177804f00120d3c003868706da0dac04082b5107618f47018126801700fc5b940098012002c10780068017016c004c00905ae083c01340098026002400a802902c20bcc104808302ca000c0d583bf07e602c40f6805506de529c3f9860728da01cc06d810500f2541421e8021001a0ad44188317001e002a014c2f30106000c0d580b103da01541b794a727f2130408280790456028c04e84010d0e0fa4030800d106203044e5401580260a5c0044013822a010c0288ae1041e0242004c02900120bcc10483f507e6181c02b80cf038208c4115832b006a239c009811b028604ac0b18f6b05c1004e04480c7018a00e2004c02905e60824019803b0452191c004804b0b4608a41048647001202bc10881c1002a0324009805c802b3e0468e8687106601ac00a8031099e00aa009c0bb026e004c31e802c807701c4019403189ae134c0184033805211841798209046208ac108815f00660fc4004809f008e00d401d801d004900ee19581c127f2013487d804900760172024c0a700de1c3c384815b09e61cf201dc32b026e364c97b825d0a6a0eec53484ad11e100ce014822b041208c423082f307d201241a4803308d600742458de3004a017c050806304ca00ea019c029041208c4179846107d201241a4815f0456084419581c100660174030870f0e121cf4a8981d080bb2b045e88c4317f209940a0959280930cac04f809500f601742a98077294500ce1f4820902be08ac230803300921154030d335014a236c00682b5107620c404d888680930cac1158061026e364c97b804904ba02641dd8a6914de03fc0a386e703a20232019c09f012a3f1403d4029812602b401980f5031500960128028815f0bec014401b8466006a055c1a1005100060008312802f08cc00b40a38466028a053c00109c102960008500814308cc0ce409f9c2a00a204ec7e7005102660008e16812f0004253409584660662046c0011899022e00083c8811300046e44087920600a203dc233032501de119819080e7063c014406f800212f2035c0011b45019eaa7802880c708cc0c440618466061202fc23302e50176119817080af00046db4053848e00a2028c00121ad012e11c80288093086c0144047843200a2022c001226d010e00090d8807b0004737403b8002430201cc0011c6500de000913a806b085c0144031800243da017c001227100b600090e8805700047f540278386024a00fc00100860a8c05783e5005900561f880350e1a1c1c4cf803d089e15a401c401180020044333801507c6392c2638e80802b0004669401180023f9488a84c72231003e006842d0569003647b8001801a000400a8003138a00444cf801d07f208940078016802300441184015800200340f88127002a007a008c01100020034090822b290a008c00283f107ea35ec00395050f790046000800d03e2049c00a806b0c7a0692007c001002a06da006c03b0002004416a8127000e00540078075001a54142db400f8076000400882d5000e05b40938017002a009c09a8119022e000c118822b042e086c007815505de2a0c622847d012a03b46e0843701ca1762013c0010022049c00a913e802300540f981f5002201d487f4021856a20ec31d889a803f01dc31e80fc802307cc0fa8030801b007c008863d0019003e003816d065600cc023812921da062a004c2330631000610780010012003600a8653002601d4010400980e2009c0048075000207740928d05037e1ee44048015005643fc017800d0fb2338c2198fd0801b00548da828f256d002601380710002077400a82090062417c007800d120200241d580b3077e01740398d70804f01c417c8026805f005488140278002009c03a802b08d6012c104802505fe303c6f181728057005474e402780e2000400785b5002a00c48b1800d018215741d4803a801f00548a5400d802a388a000c2f903ba00040068231026a00543c0806f004e021c00f8d9907ba00443d9863d26e604f42bf86f50d561a1a006c00d026a000400a800d03ba007c008878100fe01241048229001e40ac9fc894e803f0a1c0f24011802a469c14f901c801f009c27787b326e6005441983e5006e1e042de863d0afe04f435586f5001e1a1413585690b124d24323400d84620006038800d000200740508209004a303a006c07103ba000404384ed0f7220240068061008a00bc1ec85ad0012135c718400d841200040ee801503aa02842e8805f000a02dc026807b0456014c10d8239043240ac006828d002225ac0b381b511a2032a008c04d002a1ef49ba840b02220602006c2390b5e021c27687b91012)) (q (ReplayFast.packedGroup 2 0x260018005000e06e4069845d002e023c020815d00fa2dcc10081f1007e0bbc01e82650179000600180050002002c1188135003e00060018007001a008c000846b1d1e2dcc093801700ae0164004400d8016000c003801703a60004a5393cf010e236c004400b81a60032003c00b0462001c09a820e8017) (q (ReplayFast.packedGroup 1 0x2b40138009000a0004028830100ca0b1c0cd819f0506052c9ff807f0045002e0038127012602b406980270012000c002804500a218fc032819b1b4d) (ReplayFast.packedGroup 0 0x101a6000c7a486868007001c049800b04b2034c0018b73016a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32122 : (runProg 6 (evenMask 217) (s32122,get4 s32122 0) p32122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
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
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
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
  intro h24 h26 h48 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,Z7074,(R u1 Z3 1)⟩,⟨(R u24 Z989 24),(R Z4800 u72 72),Z7644,(R u24 Z989 24)⟩,⟨Z1894,(R Z5665 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6632,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3830,(R (R Z7165 u108 108) u118 118),(R u65 Z227 65)⟩,⟨(R u26 Z1290 26),Z5058,(R Z7739 u118 118),(R u26 Z1290 26)⟩,⟨(R u48 Z2048 48),Z5788,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3002,(R (R Z6760 u68 68) u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z529 15),Z4206,(R Z7258 u82 82),(R u15 Z529 15)⟩,⟨(R Z1442 u90 90),Z5219,(R Z7826 u108 108),(R Z1442 u90 90)⟩,⟨(R u48 Z2243 48),(R Z6036 u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3200,(R (R Z6860 u68 68) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z735 15),Z4551,(R Z7429 u108 108),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5452,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2510 49),Z6280,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3327,(R Z6980 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3668,Z7107,(R u65 Z24 65)⟩,⟨Z1063,(R Z4835 u72 72),(R Z7670 u116 116),Z1063⟩,⟨Z1934,Z5712,Z1934,Z1934⟩,⟨(R u63 Z2823 63),(R Z6692 u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u86 Z290 86),Z3878,(R (R Z7183 u82 82) u108 108),(R u86 Z290 86)⟩,⟨(R u26 Z1306 26),Z5096,(R Z7756 u116 116),(R u26 Z1306 26)⟩,⟨Z2104,(R Z5817 u106 106),Z2104,Z2104⟩,⟨(R u127 Z3057 127),(R Z6792 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),Z4332,(R (R Z7278 u82 82) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1494,Z5256,(R Z7845 u108 108),Z1494⟩,⟨Z2326,Z6128,Z2326,Z2326⟩,⟨(R u63 Z3232 63),(R (R Z6882 u68 68) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4612 u102 102),Z7581,(R u15 Z761 15)⟩,⟨Z1772,(R (R Z5474 u102 102) u106 106),Z1772,Z1772⟩,⟨(R u113 Z2537 113),Z6428,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z7006 u116 116),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7128,(R u1 Z43 1)⟩,⟨(R Z1176 u88 88),(R Z4854 u72 72),(R Z7692 u108 108),(R Z1176 u88 88)⟩,⟨Z1989,(R Z5735 u106 106),Z1989,Z1989⟩,⟨(R u24 Z2877 24),(R Z6724 u68 68),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4006 u72 72),(R (R Z7222 u82 82) u108 108),(R u24 Z365 24)⟩,⟨Z1370,(R Z5141 u106 106),(R Z7779 u116 116),Z1370⟩,⟨Z2140,Z5872,Z2140,Z2140⟩,⟨Z3095,(R Z6822 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z660 79),Z4458,Z7326,(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),Z5274,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2354,(R Z6196 u82 82),Z2354,Z2354⟩,⟨(R u127 Z3257 127),(R Z6901 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z917,Z4698,Z7601,Z917⟩,⟨Z1819,Z5507,Z1819,Z1819⟩,⟨Z2594,(R Z6524 u116 116),Z2594,Z2594⟩,⟨Z3501,(R Z7027 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z148,Z3765,Z7148,Z148⟩,⟨(R u24 (R Z1205 u22 22) 24),(R (R Z4875 u72 72) u102 102),Z7717,(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2030,Z5762,Z2030,Z2030⟩,⟨(R u113 Z2947 113),(R (R Z6743 u68 68) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4048 u72 72),(R Z7241 u82 82),(R u65 Z446 65)⟩,⟨Z1401,(R Z5173 u106 106),Z7802,Z1401⟩,⟨Z2156,(R Z5994 u68 68),Z2156,Z2156⟩,⟨(R u63 Z3140 63),(R Z6839 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z709,Z4516,(R Z7374 u116 116),Z709⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5298,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6242,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z6961,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z972,(R Z4765 u72 72),(R Z7620 u116 116),Z972⟩,⟨Z1836,Z5615,Z1836,Z1836⟩,⟨Z2667,Z6588,Z2667,Z2667⟩,⟨Z3574,(R Z7044 u82 82),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3639,(R Z7080 u118 118),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R Z4804 u72 72) u102 102),Z7648,(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨(R Z1920 u102 102),(R Z5677 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2755,(R Z6648 u118 118),Z2755,Z2755⟩⟩,⟨⟨(R u65 Z238 65),Z3858,Z7169,(R u65 Z238 65)⟩,⟨(R u26 Z1294 26),Z5063,(R Z7743 u108 108),(R u26 Z1294 26)⟩,⟨Z2062,(R Z5795 u102 102),Z2062,Z2062⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6767 u68 68),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4216,(R Z7264 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1467,Z5236,(R (R Z7830 u116 116) u118 118),Z1467⟩,⟨Z2250,Z6060,Z2250,Z2250⟩,⟨Z3210,(R (R Z6866 u68 68) u116 116),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z744 79),(R Z4561 u106 106),(R Z7450 u116 116),(R u79 Z744 79)⟩,⟨Z1712,Z5456,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6288 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3353,(R Z6989 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7116 u118 118),(R u65 Z29 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4839 u72 72),Z7674,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z1938,(R Z5717 u102 102),Z1938,Z1938⟩,⟨(R u127 Z2840 127),(R (R Z6704 u116 116) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3885,(R Z7187 u82 82),(R u15 Z309 15)⟩,⟨(R u26 Z1310 26),Z5116,(R (R Z7760 u108 108) u116 116),(R u26 Z1310 26)⟩,⟨Z2109,(R Z5841 u106 106),Z2109,Z2109⟩,⟨Z3068,(R Z6809 u68 68),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z621 15),Z4350,(R (R Z7283 u82 82) u108 108),(R u15 Z621 15)⟩,⟨Z1499,Z5260,(R (R Z7849 u116 116) u118 118),Z1499⟩,⟨Z2339,Z6156,Z2339,Z2339⟩,⟨(R u63 Z3238 63),Z6888,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z4624 u106 106),Z7587,(R u48 (R u15 Z768 15) 48)⟩,⟨Z1787,(R Z5480 u102 102),Z1787,Z1787⟩,⟨(R u49 Z2542 49),(R Z6440 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,Z7012,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3729,(R Z7132 u108 108),(R u65 Z68 65)⟩,⟨Z1181,(R (R Z4859 u72 72) u102 102),Z7696,Z1181⟩,⟨Z2004,Z5741,Z2004,Z2004⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6730 u68 68),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z375,(R Z4018 u72 72),(R Z7226 u82 82),Z375⟩,⟨Z1381,(R Z5148 u102 102),(R (R Z7788 u108 108) u116 116),Z1381⟩,⟨Z2144,(R Z5956 u68 68),Z2144,Z2144⟩,⟨Z3110,(R (R Z6827 u68 68) u118 118),Z3110,Z3110⟩⟩,⟨⟨Z690,Z4470,(R Z7338 u108 108),Z690⟩,⟨(R u86 Z1535 86),(R (R Z5278 u102 102) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u48 Z2359 48),(R Z6210 u82 82),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3261 127),(R Z6906 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z949,Z4726,Z7606,Z949⟩,⟨Z1824,Z5595,Z1824,Z1824⟩,⟨(R u113 Z2632 113),Z6540,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,(R Z7031 u116 116),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z164,Z3774,(R Z7153 u108 108),Z164⟩,⟨(R u26 Z1242 26),(R (R Z4883 u72 72) u106 106),(R (R Z7724 u108 108) u116 116),(R u26 Z1242 26)⟩,⟨(R u48 Z2035 48),(R Z5768 u106 106),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2956 113),(R Z6747 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4140,(R (R Z7246 u82 82) u118 118),(R u65 Z452 65)⟩,⟨(R u26 Z1409 26),Z5186,(R (R Z7809 u108 108) u116 116),(R u26 Z1409 26)⟩,⟨Z2189,(R Z6006 u68 68),Z2189,Z2189⟩,⟨(R u127 Z3154 127),(R Z6844 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z714,Z4524,(R Z7388 u108 108),Z714⟩,⟨Z1629,Z5310,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6254,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3295 127),(R Z6966 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u24 Z977 24),(R Z4771 u72 72),(R (R Z7625 u108 108) u118 118),(R u24 Z977 24)⟩,⟨Z1845,(R Z5624 u102 102),Z1845,Z1845⟩,⟨Z2671,(R Z6596 u118 118),Z2671,Z2671⟩,⟨Z3589,(R (R Z7048 u82 82) u108 108),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,Z7099,(R u1 Z12 1)⟩,⟨Z1023,(R Z4811 u72 72),(R Z7655 u108 108),Z1023⟩,⟨Z1926,Z5695,Z1926,Z1926⟩,⟨(R Z2775 u22 22),(R Z6668 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z251,Z3863,(R Z7173 u82 82),Z251⟩,⟨(R u26 Z1298 26),Z5070,Z7747,(R u26 Z1298 26)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z5801 u102 102) u106 106),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R u63 Z3024 63),(R (R Z6776 u68 68) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4242,(R (R Z7270 u82 82) u118 118),(R u79 Z555 79)⟩,⟨Z1471,Z5244,(R (R Z7834 u108 108) u116 116),Z1471⟩,⟨(R Z2266 u12 12),(R Z6084 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3219,(R Z6873 u68 68),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z748 79),Z4580,(R Z7488 u118 118),(R u79 Z748 79)⟩,⟨Z1736,Z5462,Z1736,Z1736⟩,⟨(R u113 Z2528 113),Z6336,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3375,Z6994,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7120,Z35⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4846 u72 72),(R (R Z7680 u108 108) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z1942,(R Z5722 u102 102),Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R Z6713 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3982 u72 72),(R Z7201 u82 82),(R u79 Z341 79)⟩,⟨Z1341,Z5127,(R Z7764 u118 118),Z1341⟩,⟨(R Z2130 u106 106),(R Z5846 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3085,(R (R Z6813 u68 68) u108 108),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z645 79),Z4366,(R (R Z7287 u82 82) u116 116),(R u79 Z645 79)⟩,⟨Z1504,Z5265,Z1504,Z1504⟩,⟨Z2345,(R Z6170 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3249 127),Z6892,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4652 u106 106),(R Z7592 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1797,(R Z5488 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,Z7016,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7136,(R u1 Z91 1)⟩,⟨(R u24 Z1190 24),(R Z4863 u72 72),(R Z7707 u108 108),(R u24 Z1190 24)⟩,⟨Z2010,Z5751,Z2010,Z2010⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z6735 u68 68),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4026 u72 72),(R Z7230 u82 82),(R u1 Z421 1)⟩,⟨Z1390,Z5156,(R Z7792 u118 118),Z1390⟩,⟨Z2148,(R Z5966 u68 68),Z2148,Z2148⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6831 u68 68),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z695,Z4484,(R Z7351 u118 118),Z695⟩,⟨Z1542,(R Z5284 u102 102),Z1542,Z1542⟩,⟨(R u48 Z2363 48),(R Z6218 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u63 Z3266 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z961,(R Z4755 u72 72),Z7612,Z961⟩,⟨Z1828,(R Z5601 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2636 113),(R Z6558 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3543,(R Z7035 u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z194,Z3799,Z7157,Z194⟩,⟨Z1273,(R (R Z4888 u72 72) u106 106),Z7729,Z1273⟩,⟨(R u48 Z2039 48),Z5774,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u26 Z2969 26),(R (R Z6752 u68 68) u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4156 u102 102),(R Z7250 u82 82),(R u26 Z478 26)⟩,⟨Z1427,Z5209,(R Z7813 u118 118),Z1427⟩,⟨(R Z2212 u47 47),(R Z6016 u68 68),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3165 127),(R Z6848 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z718,Z4532,Z7394,Z718⟩,⟨(R Z1654 u88 88),Z5440,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u48 Z2466 48),Z6262,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3317,Z6970,Z3317,Z3317⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4775 u72 72) u102 102),Z7629,(R u24 Z981 24)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5651,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u49 Z2701 49),Z6608,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3596,(R Z7052 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,Z7103,(R u65 Z20 65)⟩,⟨(R u86 Z1052 86),(R Z4828 u72 72),(R Z7662 u108 108),(R u86 Z1052 86)⟩,⟨Z1930,Z5706,Z1930,Z1930⟩,⟨(R Z2779 u22 22),(R (R Z6680 u108 108) u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R Z270 u22 22),Z3873,(R Z7179 u82 82),(R Z270 u22 22)⟩,⟨(R u26 Z1302 26),Z5091,(R Z7752 u118 118),(R u26 Z1302 26)⟩,⟨Z2084,(R Z5810 u102 102),Z2084,Z2084⟩,⟨(R u127 Z3049 127),(R Z6783 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4318,(R Z7274 u82 82),(R u76 Z603 76)⟩,⟨Z1481,(R Z5249 u102 102),Z7839,Z1481⟩,⟨Z2304,(R Z6096 u118 118),Z2304,Z2304⟩,⟨Z3226,(R (R Z6877 u68 68) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4593 u102 102) u106 106),(R Z7575 u116 116),(R u79 Z753 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5470,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2532 113),Z6410,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3403,(R Z6998 u116 116),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,Z7124,(R u1 Z39 1)⟩,⟨Z1167,(R (R Z4850 u72 72) u102 102),(R Z7686 u116 116),Z1167⟩,⟨Z1946,Z5729,Z1946,Z1946⟩,⟨(R u24 Z2863 24),(R Z6720 u68 68),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R Z349 u72 72),(R Z3998 u72 72),(R Z7218 u82 82),(R Z349 u72 72)⟩,⟨Z1363,Z5135,(R Z7768 u118 118),Z1363⟩,⟨Z2135,Z5855,Z2135,Z2135⟩,⟨Z3091,(R Z6817 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u79 Z656 79),Z4427,(R (R Z7291 u82 82) u116 116),(R u79 Z656 79)⟩,⟨(R u26 Z1512 26),Z5269,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u48 Z2350 48),(R Z6184 u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3253 127),Z6897,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4672 u106 106),Z7596,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1814,Z5496,Z1814,Z1814⟩,⟨(R u49 Z2550 49),(R Z6488 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7020 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R Z7142 u116 116),(R u65 Z127 65)⟩,⟨(R u24 Z1200 24),(R (R Z4868 u72 72) u102 102),(R Z7713 u108 108),(R u24 Z1200 24)⟩,⟨Z2025,(R Z5755 u102 102),Z2025,Z2025⟩,⟨(R u49 Z2932 49),(R Z6739 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4040 u72 72),(R (R Z7236 u82 82) u118 118),(R u65 Z434 65)⟩,⟨(R u26 Z1395 26),(R Z5163 u102 102),(R Z7798 u108 108),(R u26 Z1395 26)⟩,⟨Z2152,(R Z5980 u68 68),Z2152,Z2152⟩,⟨(R u63 Z3125 63),(R Z6835 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z703,Z4502,(R Z7359 u116 116),Z703⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5292 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2368,(R (R Z6226 u82 82) u118 118),Z2368,Z2368⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z6916 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z967,(R (R Z4759 u72 72) u102 102),(R Z7616 u118 118),Z967⟩,⟨Z1832,Z5606,Z1832,Z1832⟩,⟨Z2658,Z6568,Z2658,Z2658⟩,⟨Z3563,(R Z7040 u82 82),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3813,(R Z7161 u118 118),(R u1 Z213 1)⟩,⟨(R Z1285 u90 90),(R Z4895 u72 72),Z7734,(R Z1285 u90 90)⟩,⟨(R u48 Z2044 48),Z5780,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u26 Z2981 26),(R (R Z6756 u68 68) u82 82),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4180,(R (R Z7254 u82 82) u116 116),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1437 76),(R Z5213 u102 102),(R Z7818 u108 108),(R u76 Z1437 76)⟩,⟨(R Z2237 u108 108),(R (R Z6024 u68 68) u118 118),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3195,(R (R Z6853 u68 68) u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z726 15),Z4546,Z7413,(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5444,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6272,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨Z985,(R Z4779 u72 72),(R Z7638 u108 108),Z985⟩,⟨Z1873,(R Z5656 u106 106),Z1873,Z1873⟩,⟨(R u49 Z2717 49),(R Z6620 u116 116),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3616,(R Z7065 u116 116),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,Z7075,(R u1 Z4 1)⟩,⟨Z990,(R Z4801 u72 72),Z7645,Z990⟩,⟨Z1896,Z5669,Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z6636 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R Z7166 u108 108),(R u65 Z232 65)⟩,⟨(R u26 Z1291 26),Z5060,Z7740,(R u26 Z1291 26)⟩,⟨Z2049,(R (R Z5789 u102 102) u106 106),Z2049,Z2049⟩,⟨(R Z3012 u106 106),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4208,(R (R Z7260 u82 82) u108 108),(R u15 Z531 15)⟩,⟨Z1447,Z5220,(R Z7827 u116 116),Z1447⟩,⟨Z2245,Z6038,Z2245,Z2245⟩,⟨Z3201,(R (R Z6861 u68 68) u118 118),Z3201,Z3201⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4552,Z7437,(R (R u15 Z741 15) u47 47)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5453,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z6282 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,Z6981,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,Z7111,(R u65 Z25 65)⟩,⟨Z1075,(R Z4836 u72 72),(R Z7671 u118 118),Z1075⟩,⟨Z1935,Z5714,Z1935,Z1935⟩,⟨(R u63 Z2826 63),(R Z6696 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3879,(R Z7184 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1307 26),Z5099,(R Z7757 u118 118),(R u26 Z1307 26)⟩,⟨Z2105,Z5835,Z2105,Z2105⟩,⟨(R u127 Z3061 127),(R Z6806 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4334 u102 102),(R (R Z7280 u82 82) u116 116),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1495,Z5257,(R (R (R Z7846 u108 108) u116 116) u118 118),Z1495⟩,⟨Z2327,Z6140,Z2327,Z2327⟩,⟨(R u63 Z3233 63),(R (R Z6883 u68 68) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4616 u102 102),(R Z7583 u108 108),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1774,(R Z5475 u102 102),Z1774,Z1774⟩,⟨(R u113 Z2538 113),(R Z6432 u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7009,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7129,(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),(R Z4856 u72 72),Z7693,(R Z1177 u88 88)⟩,⟨Z1990,(R Z5736 u106 106),Z1990,Z1990⟩,⟨(R u24 Z2878 24),(R (R Z6726 u68 68) u108 108),(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z366,(R Z4008 u72 72),(R Z7223 u82 82),Z366⟩,⟨Z1371,Z5145,Z7781,Z1371⟩,⟨Z2141,(R Z5886 u82 82),Z2141,Z2141⟩,⟨Z3096,(R (R Z6824 u68 68) u108 108),Z3096,Z3096⟩⟩,⟨⟨Z669,Z4460,(R Z7327 u108 108),Z669⟩,⟨Z1529,Z5275,Z1529,Z1529⟩,⟨Z2355,(R Z6198 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3258 127),(R Z6902 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z940,Z4708,(R Z7602 u116 116),Z940⟩,⟨Z1820,Z5508,Z1820,Z1820⟩,⟨(R u49 Z2597 49),Z6532,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R (R Z7028 u108 108) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3767,(R Z7149 u116 116),Z160⟩,⟨Z1235,(R Z4880 u72 72),(R Z7718 u108 108),Z1235⟩,⟨(R u48 Z2032 48),Z5765,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2952 113),(R Z6744 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4122,(R (R Z7243 u82 82) u108 108),(R u65 Z447 65)⟩,⟨Z1403,(R Z5175 u106 106),(R Z7803 u108 108),Z1403⟩,⟨Z2158,(R Z5996 u68 68),Z2158,Z2158⟩,⟨(R u127 Z3151 127),(R Z6840 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z711,(R Z4518 u102 102),Z7376,Z711⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5300,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2398 u102 102) u112 112),Z6244,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3291 127),Z6962,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z973,(R Z4766 u72 72),Z7622,Z973⟩,⟨Z1837,Z5616,Z1837,Z1837⟩,⟨Z2668,(R Z6590 u116 116),Z2668,Z2668⟩,⟨Z3575,(R Z7045 u82 82),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,Z7096,(R u1 Z8 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R Z4806 u72 72) u106 106),(R Z7649 u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨(R Z1922 u102 102),(R Z5679 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2756,(R Z6656 u108 108),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z239 65),Z3859,(R (R Z7170 u116 116) u118 118),(R u65 Z239 65)⟩,⟨(R u26 Z1295 26),(R Z5064 u102 102),Z7744,(R u26 Z1295 26)⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5796 u102 102) u106 106),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6768 u68 68),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4218 u102 102),(R (R Z7267 u82 82) u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1468,Z5237,(R Z7831 u116 116),Z1468⟩,⟨(R u48 Z2253 48),Z6064,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3213,(R (R Z6867 u68 68) u118 118),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z745 79),(R Z4564 u106 106),(R Z7458 u116 116),(R u79 Z745 79)⟩,⟨Z1723,(R Z5457 u106 106),Z1723,Z1723⟩,⟨(R u113 Z2525 113),Z6290,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3357,(R Z6990 u118 118),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3682,Z7117,(R u65 Z30 65)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z4840 u72 72) u102 102),Z7677,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z1939,(R (R Z5718 u102 102) u106 106),Z1939,Z1939⟩,⟨(R u127 Z2841 127),(R Z6706 u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z314 15),Z3886,(R Z7190 u82 82),(R u15 Z314 15)⟩,⟨(R u26 Z1311 26),Z5117,(R (R Z7761 u108 108) u118 118),(R u26 Z1311 26)⟩,⟨Z2121,(R Z5842 u106 106),Z2121,Z2121⟩,⟨Z3071,(R Z6810 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u15 Z622 15),Z4358,(R (R (R Z7284 u82 82) u108 108) u116 116),(R u15 Z622 15)⟩,⟨Z1500,(R Z5261 u106 106),(R Z7850 u116 116),Z1500⟩,⟨Z2342,(R Z6160 u116 116),Z2342,Z2342⟩,⟨(R u63 Z3241 63),Z6889,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4638,Z7588,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1788,Z5485,Z1788,Z1788⟩,⟨(R u49 Z2543 49),(R Z6442 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,(R Z7013 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7133,(R u65 Z70 65)⟩,⟨(R u24 Z1187 24),(R Z4860 u72 72),(R Z7702 u116 116),(R u24 Z1187 24)⟩,⟨Z2006,Z5745,Z2006,Z2006⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R Z6731 u68 68) u82 82),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z406,(R Z4020 u72 72),(R Z7227 u82 82),Z406⟩,⟨Z1382,Z5151,(R (R Z7789 u108 108) u118 118),Z1382⟩,⟨Z2145,(R Z5960 u68 68),Z2145,Z2145⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6828 u68 68),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z692,Z4472,(R Z7340 u116 116),Z692⟩,⟨Z1536,(R Z5279 u102 102),Z1536,Z1536⟩,⟨(R u48 Z2360 48),(R Z6212 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3263 127),(R Z6907 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z950,Z4732,(R Z7607 u108 108),Z950⟩,⟨Z1825,Z5598,Z1825,Z1825⟩,⟨(R u113 Z2633 113),Z6548,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3524,(R Z7032 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3793,Z7154,(R Z165 u12 12)⟩,⟨Z1251,(R (R Z4884 u72 72) u106 106),(R Z7726 u108 108),Z1251⟩,⟨Z2036,(R Z5771 u106 106),Z2036,Z2036⟩,⟨(R u113 Z2958 113),(R (R Z6748 u68 68) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z455,Z4146,(R Z7247 u82 82),Z455⟩,⟨Z1412,Z5190,(R (R Z7810 u108 108) u118 118),Z1412⟩,⟨Z2191,(R Z6008 u68 68),Z2191,Z2191⟩,⟨(R u127 Z3162 127),(R (R Z6845 u68 68) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z715,(R Z4526 u106 106),(R (R Z7389 u108 108) u116 116),Z715⟩,⟨Z1644,Z5311,Z1644,Z1644⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6256,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3297 127),Z6967,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z978,(R Z4772 u72 72),(R Z7626 u108 108),Z978⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5635 u106 106),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2672,Z6598,Z2672,Z2672⟩,⟨Z3591,(R Z7049 u82 82),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z7100,(R u1 Z15 1)⟩,⟨(R Z1046 u22 22),(R Z4812 u72 72),(R Z7657 u116 116),(R Z1046 u22 22)⟩,⟨Z1927,Z5700,Z1927,Z1927⟩,⟨(R Z2776 u22 22),Z6670,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z258,Z3864,(R Z7175 u82 82),Z258⟩,⟨(R u26 Z1299 26),Z5071,(R Z7749 u108 108),(R u26 Z1299 26)⟩,⟨(R (R Z2081 u72 72) u112 112),(R Z5805 u102 102),(R (R Z2081 u72 72) u112 112),(R (R Z2081 u72 72) u112 112)⟩,⟨(R u63 Z3025 63),(R (R Z6777 u68 68) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4246,(R Z7271 u82 82),(R u79 Z556 79)⟩,⟨Z1478,Z5245,(R (R Z7835 u108 108) u118 118),Z1478⟩,⟨Z2295,Z6088,Z2295,Z2295⟩,⟨Z3222,(R (R Z6874 u68 68) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z750 79),Z4588,Z7567,(R u79 Z750 79)⟩,⟨Z1737,Z5463,Z1737,Z1737⟩,⟨(R u113 Z2529 113),(R Z6340 u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,Z6995,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,Z7121,(R u1 Z36 1)⟩,⟨Z1129,(R Z4847 u72 72),(R Z7681 u108 108),Z1129⟩,⟨Z1943,(R Z5723 u102 102),Z1943,Z1943⟩,⟨Z2855,(R (R Z6714 u68 68) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z343 79),(R Z3984 u72 72),(R Z7215 u82 82),(R u79 Z343 79)⟩,⟨Z1355,Z5128,Z7765,Z1355⟩,⟨(R Z2131 u106 106),(R Z5850 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3086,(R Z6814 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u79 Z646 79),Z4424,(R (R Z7288 u82 82) u118 118),(R u79 Z646 79)⟩,⟨(R u26 Z1506 26),Z5266,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2347,(R Z6172 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3250 127),Z6893,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4656 u106 106),Z7593,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1799,(R Z5491 u106 106),Z1799,Z1799⟩,⟨(R u49 Z2547 49),Z6468,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R Z7017 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7137,(R u1 Z92 1)⟩,⟨(R u24 Z1191 24),(R Z4865 u72 72),Z7708,(R u24 Z1191 24)⟩,⟨Z2016,Z5752,Z2016,Z2016⟩,⟨Z2912,(R Z6736 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z424 1),(R Z4028 u72 72),(R Z7231 u82 82),(R u1 Z424 1)⟩,⟨Z1392,(R (R Z5158 u102 102) u106 106),Z7793,Z1392⟩,⟨Z2149,(R Z5968 u68 68),Z2149,Z2149⟩,⟨(R (R Z3122 u108 108) u116 116),(R Z6832 u68 68),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z696,(R Z4488 u106 106),Z7352,Z696⟩,⟨(R u86 Z1546 86),Z5286,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u48 Z2364 48),(R Z6220 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z6913 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z964,(R Z4756 u72 72),(R Z7613 u108 108),Z964⟩,⟨Z1829,Z5602,Z1829,Z1829⟩,⟨(R Z2645 u116 116),(R Z6560 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3546,(R Z7036 u118 118),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3800,(R Z7158 u108 108),(R u1 Z200 1)⟩,⟨Z1274,(R Z4891 u72 72),(R (R Z7730 u116 116) u118 118),Z1274⟩,⟨Z2040,Z5776,Z2040,Z2040⟩,⟨Z2977,(R (R Z6753 u68 68) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R Z481 u12 12),Z4160,(R Z7251 u82 82),(R Z481 u12 12)⟩,⟨(R u76 Z1428 76),Z5210,(R (R Z7815 u116 116) u118 118),(R u76 Z1428 76)⟩,⟨Z2229,(R (R Z6018 u68 68) u116 116),Z2229,Z2229⟩,⟨(R u127 Z3166 127),(R Z6849 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z719,Z4536,(R (R Z7395 u116 116) u118 118),Z719⟩,⟨Z1655,Z5441,Z1655,Z1655⟩,⟨(R u48 Z2467 48),Z6264,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3318,Z6972,Z3318,Z3318⟩⟩,⟨⟨(R u24 Z982 24),(R Z4776 u72 72),(R (R Z7630 u116 116) u118 118),(R u24 Z982 24)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),Z5653,(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R u49 Z2705 49),(R Z6612 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,Z7055,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7104 u116 116),(R u65 Z21 65)⟩,⟨(R u86 Z1053 86),(R (R Z4829 u72 72) u102 102),(R Z7664 u116 116),(R u86 Z1053 86)⟩,⟨Z1931,(R Z5708 u102 102),Z1931,Z1931⟩,⟨Z2806,(R (R Z6684 u108 108) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R Z272 u22 22),Z3874,(R Z7180 u82 82),(R Z272 u22 22)⟩,⟨(R u26 Z1303 26),Z5092,Z7753,(R u26 Z1303 26)⟩,⟨Z2095,(R Z5814 u102 102),Z2095,Z2095⟩,⟨(R u127 Z3050 127),(R Z6784 u68 68),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),Z4322,(R (R Z7275 u82 82) u116 116),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1482,(R Z5251 u106 106),(R Z7841 u116 116),Z1482⟩,⟨(R Z2316 u47 47),Z6100,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R Z3227 u118 118),(R (R Z6878 u68 68) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4596 u102 102) u106 106),(R Z7576 u118 118),(R u79 Z757 79)⟩,⟨(R Z1761 u102 102),Z5471,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2533 113),Z6414,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3415,(R Z6999 u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7125 u116 116),(R u1 Z40 1)⟩,⟨Z1168,(R Z4851 u72 72),(R Z7687 u118 118),Z1168⟩,⟨Z1950,Z5730,Z1950,Z1950⟩,⟨Z2871,(R Z6721 u68 68),Z2871,Z2871⟩⟩,⟨⟨Z354,(R Z4000 u72 72),(R Z7219 u82 82),Z354⟩,⟨Z1364,Z5137,(R Z7771 u108 108),Z1364⟩,⟨Z2137,Z5856,Z2137,Z2137⟩,⟨Z3092,(R Z6818 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z657 79),Z4428,(R (R Z7292 u82 82) u118 118),(R u79 Z657 79)⟩,⟨(R u26 Z1513 26),(R Z5270 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u48 Z2351 48),(R Z6186 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3254 127),(R Z6898 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4682,Z7597,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1815,Z5497,Z1815,Z1815⟩,⟨(R u49 Z2551 49),Z6500,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,Z7021,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R Z7143 u118 118),(R u65 Z128 65)⟩,⟨(R u24 Z1201 24),(R (R (R Z4869 u72 72) u102 102) u106 106),Z7714,(R u24 Z1201 24)⟩,⟨Z2027,(R Z5756 u102 102),Z2027,Z2027⟩,⟨(R u113 Z2940 113),(R Z6740 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4042 u72 72),(R Z7237 u82 82),(R u65 Z437 65)⟩,⟨(R u26 Z1396 26),(R Z5164 u102 102),Z7799,(R u26 Z1396 26)⟩,⟨Z2153,(R Z5988 u68 68),Z2153,Z2153⟩,⟨(R u63 Z3126 63),(R (R Z6836 u68 68) u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z706,Z4504,Z7361,Z706⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5295 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,(R (R Z6228 u82 82) u118 118),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z6929 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z969,(R Z4760 u72 72),Z7617,Z969⟩,⟨Z1833,Z5607,Z1833,Z1833⟩,⟨Z2664,Z6572,Z2664,Z2664⟩,⟨Z3564,(R Z7041 u82 82),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3817,Z7162,(R u65 Z221 65)⟩,⟨(R Z1286 u90 90),(R Z4901 u72 72),(R Z7736 u108 108),(R Z1286 u90 90)⟩,⟨(R u48 Z2045 48),Z5781,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u26 Z2984 26),(R (R Z6757 u68 68) u82 82),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z512,Z4184,(R (R Z7255 u82 82) u118 118),Z512⟩,⟨Z1438,Z5214,(R Z7823 u108 108),Z1438⟩,⟨(R Z2238 u108 108),(R Z6026 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3197,(R (R Z6854 u68 68) u118 118),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z727 15),Z4548,Z7416,(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5445 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R Z2478 u47 47) 48),(R Z6274 u108 108),(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3324,(R Z6977 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z986,(R Z4781 u72 72),(R Z7641 u118 118),Z986⟩,⟨Z1874,Z5660,Z1874,Z1874⟩,⟨(R u49 Z2719 49),(R Z6622 u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R Z7066 u118 118),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7077 u108 108),(R u1 Z5 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R Z4802 u72 72),Z7646,(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1918 u102 102),Z5670,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2745 113),Z6640,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3847,(R Z7167 u116 116),(R u65 Z233 65)⟩,⟨(R u26 Z1292 26),Z5061,Z7741,(R u26 Z1292 26)⟩,⟨(R u48 Z2050 48),(R Z5793 u102 102),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3013 u90 90),(R (R (R Z6762 u68 68) u82 82) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4210,(R (R Z7262 u82 82) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1464,Z5221,(R Z7828 u118 118),Z1464⟩,⟨(R u48 Z2247 48),Z6040,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3203,(R Z6862 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z742 79),(R Z4556 u102 102),Z7444,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5454,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R Z6284 u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3351,Z6985,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,(R Z7113 u108 108),(R u65 Z27 65)⟩,⟨(R u86 Z1110 86),(R Z4837 u72 72),Z7672,(R u86 Z1110 86)⟩,⟨Z1936,Z5715,Z1936,Z1936⟩,⟨(R u127 Z2834 127),Z6700,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z300,Z3880,(R (R Z7185 u82 82) u116 116),Z300⟩,⟨(R u26 Z1308 26),Z5100,Z7758,(R u26 Z1308 26)⟩,⟨Z2107,(R Z5838 u106 106),Z2107,Z2107⟩,⟨(R u127 Z3062 127),(R Z6807 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4342 u106 106),(R (R Z7281 u82 82) u118 118),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1496,Z5258,(R (R Z7847 u108 108) u116 116),Z1496⟩,⟨Z2330,Z6148,Z2330,Z2330⟩,⟨(R u63 Z3234 63),(R Z6884 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4619 u102 102),(R Z7585 u116 116),(R u15 Z766 15)⟩,⟨Z1783,(R Z5478 u102 102),Z1783,Z1783⟩,⟨(R u113 Z2540 113),Z6436,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,Z7010,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,Z7130,(R u1 Z45 1)⟩,⟨(R Z1179 u88 88),(R Z4857 u72 72),(R Z7694 u116 116),(R Z1179 u88 88)⟩,⟨(R Z2001 u47 47),(R Z5737 u106 106),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2880,(R (R Z6728 u68 68) u116 116),Z2880,Z2880⟩⟩,⟨⟨(R u24 Z369 24),(R Z4012 u72 72),(R (R Z7224 u82 82) u116 116),(R u24 Z369 24)⟩,⟨Z1375,Z5146,(R Z7782 u108 108),Z1375⟩,⟨Z2142,Z5914,Z2142,Z2142⟩,⟨Z3097,(R Z6825 u68 68),Z3097,Z3097⟩⟩,⟨⟨Z671,Z4464,(R Z7329 u116 116),Z671⟩,⟨Z1530,Z5276,Z1530,Z1530⟩,⟨Z2356,(R Z6200 u82 82),Z2356,Z2356⟩,⟨(R u127 Z3259 127),(R Z6904 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z941,Z4722,Z7604,Z941⟩,⟨Z1821,Z5588,Z1821,Z1821⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z7029 u108 108) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3769,(R Z7150 u118 118),(R Z162 u12 12)⟩,⟨(R u26 Z1236 26),(R Z4881 u72 72),(R Z7720 u116 116),(R u26 Z1236 26)⟩,⟨Z2033,Z5766,Z2033,Z2033⟩,⟨(R u113 Z2953 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4124,(R Z7244 u82 82),(R u65 Z449 65)⟩,⟨(R u26 Z1405 26),(R Z5176 u106 106),(R Z7806 u118 118),(R u26 Z1405 26)⟩,⟨Z2159,(R Z5998 u68 68),Z2159,Z2159⟩,⟨(R u127 Z3152 127),(R Z6841 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z712,(R Z4520 u102 102),(R Z7380 u116 116),Z712⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5301,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2399 u102 102) u106 106),Z6246,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),Z6964,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z974,(R Z4767 u72 72),(R Z7623 u108 108),Z974⟩,⟨Z1838,(R Z5622 u102 102),Z1838,Z1838⟩,⟨Z2669,(R Z6592 u116 116),Z2669,Z2669⟩,⟨Z3578,(R Z7046 u82 82),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z7097,(R u1 Z9 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z4807 u72 72),(R Z7650 u118 118),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z1923,(R Z5690 u106 106),Z1923,Z1923⟩,⟨Z2761,Z6660,Z2761,Z2761⟩⟩,⟨⟨Z247,Z3860,(R Z7171 u116 116),Z247⟩,⟨(R u26 Z1296 26),Z5065,(R Z7745 u116 116),(R u26 Z1296 26)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R Z5797 u102 102) u106 106),(R (R (R Z2078 u72 72) u102 102) u112 112),(R (R (R Z2078 u72 72) u102 102) u112 112)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6769 u68 68),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4220 u102 102),(R Z7268 u82 82),(R u79 Z550 79)⟩,⟨Z1469,(R Z5238 u102 102),(R Z7832 u118 118),Z1469⟩,⟨(R u48 Z2254 48),Z6068,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3215,(R Z6868 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z746 79),Z4568,Z7473,(R u79 Z746 79)⟩,⟨Z1733,Z5458,Z1733,Z1733⟩,⟨(R u113 Z2526 113),Z6292,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3359,Z6992,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7118,(R u65 Z32 65)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z4842 u72 72) u106 106),(R Z7678 u108 108),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z1940,(R Z5719 u102 102),Z1940,Z1940⟩,⟨(R u127 Z2847 127),(R Z6708 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3978 u72 72),(R Z7193 u82 82),(R u15 Z320 15)⟩,⟨(R u26 Z1313 26),(R Z5118 u102 102),(R Z7762 u108 108),(R u26 Z1313 26)⟩,⟨Z2122,(R Z5844 u106 106),Z2122,Z2122⟩,⟨Z3079,(R Z6811 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u15 Z630 15),Z4360,(R (R (R Z7285 u82 82) u108 108) u118 118),(R u15 Z630 15)⟩,⟨(R u26 Z1501 26),Z5262,(R Z7851 u118 118),(R u26 Z1501 26)⟩,⟨Z2343,Z6166,Z2343,Z2343⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6890,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4644,Z7589,(R u79 Z787 79)⟩,⟨Z1789,Z5486,Z1789,Z1789⟩,⟨(R u49 Z2544 49),(R Z6444 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z7014 u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3735,(R Z7134 u116 116),(R (R Z87 u68 68) u82 82)⟩,⟨(R u24 Z1188 24),(R (R Z4861 u72 72) u106 106),Z7704,(R u24 Z1188 24)⟩,⟨Z2007,Z5746,Z2007,Z2007⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6732 u68 68),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4022 u72 72) u106 106),(R Z7228 u82 82),(R u1 Z414 1)⟩,⟨Z1388,Z5154,(R Z7790 u108 108),Z1388⟩,⟨Z2146,(R (R Z5962 u68 68) u82 82),Z2146,Z2146⟩,⟨(R Z3119 u116 116),(R Z6829 u68 68),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z693,Z4476,Z7346,Z693⟩,⟨(R u86 Z1540 86),(R Z5282 u102 102),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u48 Z2361 48),(R (R Z6214 u82 82) u108 108),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3264,(R Z6909 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z951,(R Z4751 u72 72),(R Z7609 u116 116),Z951⟩,⟨Z1826,(R Z5599 u102 102),Z1826,Z1826⟩,⟨(R u113 Z2634 113),(R Z6552 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3525,Z7033,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3794,(R Z7155 u116 116),(R Z166 u12 12)⟩,⟨Z1254,(R (R Z4886 u72 72) u106 106),(R Z7727 u116 116),Z1254⟩,⟨Z2037,(R Z5772 u106 106),Z2037,Z2037⟩,⟨Z2961,(R (R Z6749 u68 68) u82 82),Z2961,Z2961⟩⟩,⟨⟨Z459,Z4148,(R Z7248 u82 82),Z459⟩,⟨Z1425,Z5191,(R Z7811 u108 108),Z1425⟩,⟨Z2197,(R (R Z6012 u68 68) u108 108),Z2197,Z2197⟩,⟨(R u127 Z3163 127),(R (R Z6846 u68 68) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z716,(R Z4528 u106 106),(R Z7391 u108 108),Z716⟩,⟨Z1645,Z5312,Z1645,Z1645⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6258,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z6968 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z979,(R Z4773 u72 72),(R Z7627 u116 116),Z979⟩,⟨(R (R Z1866 u68 68) u108 108),Z5640,(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2673,Z6600,Z2673,Z2673⟩,⟨Z3593,(R (R Z7050 u82 82) u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7101,(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R Z4826 u72 72),(R Z7658 u118 118),(R Z1048 u22 22)⟩,⟨Z1928,Z5701,Z1928,Z1928⟩,⟨(R Z2777 u22 22),Z6672,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z262,Z3866,(R Z7177 u82 82),Z262⟩,⟨(R u26 Z1300 26),Z5072,Z7750,(R u26 Z1300 26)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u112 112),(R Z5808 u102 102),(R (R (R Z2082 u72 72) u102 102) u112 112),(R (R (R Z2082 u72 72) u102 102) u112 112)⟩,⟨(R u63 Z3037 63),(R Z6778 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4250,(R Z7272 u82 82),(R u79 Z557 79)⟩,⟨Z1479,Z5247,(R Z7836 u108 108),Z1479⟩,⟨Z2300,(R Z6090 u116 116),Z2300,Z2300⟩,⟨(R Z3224 u118 118),(R (R (R Z6875 u68 68) u108 108) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4590 u102 102),Z7569,(R u79 Z751 79)⟩,⟨Z1754,(R Z5464 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2530 113),Z6346,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z6996 u108 108),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3696,Z7122,(R u1 Z37 1)⟩,⟨(R u24 Z1130 24),(R Z4848 u72 72),(R Z7683 u118 118),(R u24 Z1130 24)⟩,⟨Z1944,(R Z5724 u102 102),Z1944,Z1944⟩,⟨Z2859,(R Z6718 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z344 79),(R Z3990 u72 72),(R Z7216 u82 82),(R u79 Z344 79)⟩,⟨Z1356,(R Z5129 u102 102),(R (R Z7766 u116 116) u118 118),Z1356⟩,⟨(R Z2133 u106 106),(R Z5851 u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3087,(R (R Z6815 u68 68) u116 116),Z3087,Z3087⟩⟩,⟨⟨(R u79 Z647 79),Z4425,(R Z7289 u82 82),(R u79 Z647 79)⟩,⟨(R u26 Z1507 26),Z5267,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2348,(R Z6174 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3251 127),Z6894,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4664 u106 106),(R Z7594 u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1812,(R Z5492 u106 106),Z1812,Z1812⟩,⟨(R u49 Z2548 49),Z6472,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,Z7018,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7140 u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1192 24),(R Z4866 u72 72),(R Z7709 u116 116),(R u24 Z1192 24)⟩,⟨Z2022,(R Z5753 u102 102),Z2022,Z2022⟩,⟨(R u49 Z2920 49),(R Z6737 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4032 u72 72),(R (R Z7233 u82 82) u108 108),(R u1 Z426 1)⟩,⟨Z1393,(R Z5160 u102 102),(R (R Z7794 u116 116) u118 118),Z1393⟩,⟨Z2150,(R Z5970 u68 68),Z2150,Z2150⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6833 u68 68),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z697,Z4492,Z7353,Z697⟩,⟨(R Z1549 u90 90),Z5289,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2365,(R (R Z6222 u82 82) u116 116),Z2365,Z2365⟩,⟨(R u63 Z3268 63),(R (R Z6914 u82 82) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z965,(R Z4757 u72 72),Z7614,Z965⟩,⟨Z1830,Z5603,Z1830,Z1830⟩,⟨Z2652,(R Z6564 u118 118),Z2652,Z2652⟩,⟨Z3547,(R Z7037 u82 82),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3810,Z7159,(R u1 Z201 1)⟩,⟨(R Z1282 u90 90),(R Z4892 u72 72),(R Z7731 u116 116),(R Z1282 u90 90)⟩,⟨(R u48 Z2041 48),Z5777,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u26 Z2978 26),(R (R Z6754 u68 68) u82 82),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4164 u106 106),(R (R Z7252 u82 82) u108 108),(R u76 Z486 76)⟩,⟨Z1429,Z5211,(R Z7816 u116 116),Z1429⟩,⟨Z2230,(R (R Z6020 u68 68) u116 116),Z2230,Z2230⟩,⟨Z3177,(R (R Z6851 u68 68) u108 108),Z3177,Z3177⟩⟩,⟨⟨Z720,Z4542,(R Z7396 u116 116),Z720⟩,⟨(R Z1656 u88 88),Z5442,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u48 (R Z2475 u47 47) 48),Z6266,(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3319,Z6974,Z3319,Z3319⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z4777 u72 72) u106 106),(R Z7631 u116 116),(R u24 Z983 24)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R Z5654 u102 102),(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨(R u49 Z2706 49),Z6616,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,Z7058,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R Z7105 u118 118),(R u65 Z22 65)⟩,⟨(R u86 Z1057 86),(R (R Z4831 u72 72) u106 106),(R Z7665 u118 118),(R u86 Z1057 86)⟩,⟨Z1932,(R Z5710 u106 106),Z1932,Z1932⟩,⟨(R u63 Z2814 63),(R Z6688 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z273 u22 22),Z3875,(R Z7181 u82 82),(R Z273 u22 22)⟩,⟨(R u26 Z1304 26),(R Z5093 u102 102),(R Z7754 u108 108),(R u26 Z1304 26)⟩,⟨Z2096,(R Z5815 u102 102),Z2096,Z2096⟩,⟨(R u127 Z3051 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),Z4326,(R (R Z7276 u82 82) u118 118),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1490,Z5252,(R (R Z7843 u108 108) u116 116),Z1490⟩,⟨(R Z2318 u47 47),Z6106,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3228 u118 118),(R Z6880 u68 68),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z758,(R Z4604 u102 102),Z7577,Z758⟩,⟨(R (R Z1763 u102 102) u106 106),Z5472,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2534 113),Z6416,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,Z7000,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R Z7126 u118 118),(R u1 Z41 1)⟩,⟨Z1171,(R (R Z4852 u72 72) u106 106),Z7689,Z1171⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R u24 Z2872 24),(R Z6722 u68 68),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4002 u72 72),(R Z7220 u82 82),(R u24 Z356 24)⟩,⟨Z1366,Z5138,Z7772,Z1366⟩,⟨Z2138,Z5860,Z2138,Z2138⟩,⟨Z3093,(R Z6819 u68 68),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z658 79),(R Z4436 u102 102),Z7322,(R u79 Z658 79)⟩,⟨Z1516,Z5271,Z1516,Z1516⟩,⟨(R u48 Z2352 48),(R Z6192 u82 82),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3255 127),(R Z6899 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4688,Z7599,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1817,Z5498,Z1817,Z1817⟩,⟨(R u113 Z2575 113),Z6512,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R Z7022 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,Z7144,(R u65 Z129 65)⟩,⟨(R u24 Z1202 24),(R (R Z4873 u72 72) u102 102),(R Z7715 u116 116),(R u24 Z1202 24)⟩,⟨Z2028,(R Z5758 u102 102),Z2028,Z2028⟩,⟨(R u113 Z2943 113),(R Z6741 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4044 u72 72),(R Z7238 u82 82),(R u65 Z440 65)⟩,⟨(R u26 Z1398 26),Z5169,(R Z7800 u116 116),(R u26 Z1398 26)⟩,⟨Z2154,(R Z5990 u68 68),Z2154,Z2154⟩,⟨(R u63 Z3127 63),(R (R Z6837 u68 68) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z707,Z4508,(R Z7367 u116 116),Z707⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5296 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6230 u82 82),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6931,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z970,(R (R Z4761 u72 72) u106 106),(R Z7618 u108 108),Z970⟩,⟨Z1834,(R Z5610 u106 106),Z1834,Z1834⟩,⟨Z2665,Z6580,Z2665,Z2665⟩,⟨Z3566,(R Z7042 u82 82),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3823,(R Z7163 u108 108),(R u65 Z225 65)⟩,⟨Z1287,(R Z4902 u72 72),Z7737,Z1287⟩,⟨Z2046,Z5786,Z2046,Z2046⟩,⟨Z2986,(R (R Z6758 u68 68) u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z524 15),Z4188,(R Z7256 u82 82),(R u15 Z524 15)⟩,⟨(R u76 Z1439 76),(R Z5215 u106 106),(R (R Z7824 u108 108) u116 116),(R u76 Z1439 76)⟩,⟨(R Z2240 u108 108),(R Z6028 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3198,(R Z6855 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z728 15),Z4549,(R Z7418 u108 108),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5447 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 (R Z2479 u47 47) 48),(R Z6276 u108 108),(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u24 Z987 24),(R Z4782 u72 72),Z7642,(R u24 Z987 24)⟩,⟨Z1879,Z5662,Z1879,Z1879⟩,⟨(R u113 Z2738 113),(R Z6624 u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3619,Z7069,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3637,(R Z7079 u116 116),(R u1 Z6 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R Z4803 u72 72),(R Z7647 u108 108),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R Z1919 u102 102),Z5671,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2750 u118 118),(R Z6644 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R Z7168 u118 118),(R u65 Z237 65)⟩,⟨(R u26 Z1293 26),Z5062,Z7742,(R u26 Z1293 26)⟩,⟨Z2053,(R Z5794 u102 102),Z2053,Z2053⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6763 u68 68) u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4214,(R (R Z7263 u82 82) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1465,Z5235,Z7829,Z1465⟩,⟨(R u48 Z2248 48),Z6052,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3209,(R (R Z6864 u68 68) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z743 79),Z4560,(R Z7448 u108 108),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5455 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2522 49),(R Z6286 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3352,(R Z6987 u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7115 u116 116),(R u65 Z28 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4838 u72 72),(R Z7673 u108 108),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z1937,Z5716,Z1937,Z1937⟩,⟨(R u127 Z2837 127),(R (R Z6702 u116 116) u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3881,(R (R Z7186 u82 82) u118 118),(R u15 Z308 15)⟩,⟨(R u26 Z1309 26),Z5101,(R Z7759 u108 108),(R u26 Z1309 26)⟩,⟨Z2108,(R Z5840 u106 106),Z2108,Z2108⟩,⟨(R u127 Z3063 127),(R Z6808 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z618,(R Z4344 u106 106),(R Z7282 u82 82),Z618⟩,⟨Z1497,(R Z5259 u102 102),(R (R Z7848 u108 108) u118 118),Z1497⟩,⟨Z2338,(R Z6152 u108 108),Z2338,Z2338⟩,⟨(R u63 Z3237 63),Z6886,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z4620 u102 102),(R Z7586 u118 118),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1786,(R Z5479 u102 102),Z1786,Z1786⟩,⟨Z2541,(R Z6438 u116 116),Z2541,Z2541⟩,⟨Z3458,(R Z7011 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7131,(R u65 Z66 65)⟩,⟨(R Z1180 u88 88),(R Z4858 u72 72),(R Z7695 u118 118),(R Z1180 u88 88)⟩,⟨(R Z2002 u47 47),Z5740,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z2906 u116 116) u118 118),(R (R Z6729 u68 68) u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4014 u72 72) u102 102),(R (R Z7225 u82 82) u118 118),(R u24 Z372 24)⟩,⟨Z1376,Z5147,(R Z7787 u108 108),Z1376⟩,⟨Z2143,(R Z5954 u68 68),Z2143,Z2143⟩,⟨Z3101,(R (R Z6826 u68 68) u116 116),Z3101,Z3101⟩⟩,⟨⟨Z689,Z4468,Z7331,Z689⟩,⟨(R u86 Z1534 86),(R Z5277 u102 102),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2358,(R Z6202 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3260 127),(R Z6905 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z948,Z4724,Z7605,Z948⟩,⟨Z1822,(R Z5589 u102 102),Z1822,Z1822⟩,⟨(R u49 Z2610 49),Z6536,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7030 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3773,Z7151,(R Z163 u12 12)⟩,⟨(R u26 Z1239 26),(R Z4882 u72 72),(R Z7723 u108 108),(R u26 Z1239 26)⟩,⟨Z2034,Z5767,Z2034,Z2034⟩,⟨(R u113 Z2955 113),(R (R Z6746 u68 68) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4130,(R (R Z7245 u82 82) u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1407 26),(R Z5177 u106 106),(R Z7808 u108 108),(R u26 Z1407 26)⟩,⟨Z2162,(R Z6000 u68 68),Z2162,Z2162⟩,⟨(R u127 Z3153 127),(R (R Z6843 u68 68) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z713,Z4522,(R Z7381 u118 118),Z713⟩,⟨Z1606,Z5304,Z1606,Z1606⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6250,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3294 127),Z6965,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u24 Z976 24),(R Z4769 u72 72),(R (R Z7624 u108 108) u116 116),(R u24 Z976 24)⟩,⟨Z1843,(R Z5623 u102 102),Z1843,Z1843⟩,⟨Z2670,(R Z6594 u118 118),Z2670,Z2670⟩,⟨Z3579,(R Z7047 u82 82),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3644,Z7098,(R u1 Z10 1)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z4810 u72 72),Z7651,(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1925,(R Z5692 u106 106),Z1925,Z1925⟩,⟨Z2767,(R Z6664 u116 116),Z2767,Z2767⟩⟩,⟨⟨Z249,Z3861,(R Z7172 u118 118),Z249⟩,⟨(R u26 Z1297 26),(R Z5066 u106 106),(R Z7746 u118 118),(R u26 Z1297 26)⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5800 u102 102) u106 106),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z3018,(R Z6775 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z551 79),Z4222,(R (R Z7269 u82 82) u116 116),(R u79 Z551 79)⟩,⟨Z1470,(R Z5240 u106 106),(R Z7833 u108 108),Z1470⟩,⟨(R u48 Z2259 48),Z6080,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3216,(R (R Z6869 u68 68) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z747 79),Z4572,(R (R Z7480 u108 108) u116 116),(R u79 Z747 79)⟩,⟨Z1735,Z5461,Z1735,Z1735⟩,⟨(R u113 Z2527 113),Z6298,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3372,Z6993,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3686,Z7119,(R u65 Z34 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4843 u72 72),(R (R Z7679 u108 108) u116 116),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z1941,(R Z5720 u102 102),Z1941,Z1941⟩,⟨(R u127 Z2850 127),(R Z6710 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3980 u72 72),(R Z7194 u82 82),(R u79 Z340 79)⟩,⟨(R u26 Z1314 26),Z5124,(R Z7763 u116 116),(R u26 Z1314 26)⟩,⟨Z2128,(R Z5845 u106 106),Z2128,Z2128⟩,⟨Z3083,(R Z6812 u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z634 15),Z4362,(R (R Z7286 u82 82) u108 108),(R u15 Z634 15)⟩,⟨Z1503,Z5263,(R (R Z7852 u116 116) u118 118),Z1503⟩,⟨Z2344,Z6168,Z2344,Z2344⟩,⟨(R u127 Z3248 127),Z6891,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4648,Z7590,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1796,Z5487,Z1796,Z1796⟩,⟨(R u49 Z2545 49),Z6446,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,Z7015,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R Z7135 u118 118),Z88⟩,⟨(R u24 Z1189 24),(R Z4862 u72 72),Z7705,(R u24 Z1189 24)⟩,⟨Z2009,Z5750,Z2009,Z2009⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z6733 u68 68),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4024 u72 72) u106 106),(R Z7229 u82 82),(R u1 Z415 1)⟩,⟨Z1389,Z5155,(R Z7791 u116 116),Z1389⟩,⟨Z2147,(R (R Z5964 u68 68) u82 82),Z2147,Z2147⟩,⟨(R Z3120 u108 108),(R Z6830 u68 68),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z694,(R Z4480 u102 102),(R Z7350 u116 116),Z694⟩,⟨(R u86 Z1541 86),(R Z5283 u102 102),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u48 Z2362 48),(R (R Z6216 u82 82) u108 108),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u63 Z3265 63),(R Z6910 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z960,(R Z4753 u72 72),Z7611,Z960⟩,⟨Z1827,Z5600,Z1827,Z1827⟩,⟨(R u113 Z2635 113),Z6556,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R (R Z7034 u116 116) u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3797,(R Z7156 u118 118),(R Z167 u12 12)⟩,⟨Z1261,(R (R Z4887 u72 72) u106 106),(R Z7728 u118 118),Z1261⟩,⟨(R u48 Z2038 48),(R Z5773 u106 106),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R (R Z6751 u68 68) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u26 Z476 26),Z4152,(R Z7249 u82 82),(R u26 Z476 26)⟩,⟨(R u76 Z1426 76),Z5192,(R Z7812 u116 116),(R u76 Z1426 76)⟩,⟨Z2198,(R Z6014 u68 68),Z2198,Z2198⟩,⟨(R u127 Z3164 127),(R Z6847 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z717,Z4530,(R Z7392 u116 116),Z717⟩,⟨(R Z1653 u88 88),Z5432,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u48 Z2465 48),Z6260,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨(R Z3316 u112 112),(R Z6969 u118 118),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z980,(R Z4774 u72 72),(R Z7628 u118 118),Z980⟩,⟨(R (R Z1867 u68 68) u116 116),Z5650,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨Z2700,Z6604,Z2700,Z2700⟩,⟨Z3595,(R (R Z7051 u82 82) u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R Z7102 u108 108),(R u65 Z19 65)⟩,⟨(R u86 Z1051 86),(R Z4827 u72 72),Z7659,(R u86 Z1051 86)⟩,⟨Z1929,Z5705,Z1929,Z1929⟩,⟨(R Z2778 u22 22),(R Z6676 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R Z268 u22 22),Z3868,(R Z7178 u82 82),(R Z268 u22 22)⟩,⟨(R u26 Z1301 26),Z5090,(R Z7751 u116 116),(R u26 Z1301 26)⟩,⟨Z2083,(R Z5809 u102 102),Z2083,Z2083⟩,⟨(R u127 Z3045 127),(R Z6782 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z594 76),Z4252,(R (R Z7273 u82 82) u108 108),(R u76 Z594 76)⟩,⟨Z1480,Z5248,(R Z7837 u116 116),Z1480⟩,⟨Z2303,(R Z6092 u116 116),Z2303,Z2303⟩,⟨(R Z3225 u118 118),(R (R (R Z6876 u68 68) u108 108) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4592 u102 102),(R Z7573 u108 108),(R u79 Z752 79)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5466 u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2531 113),Z6408,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z6997,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R Z7123 u108 108),(R u1 Z38 1)⟩,⟨Z1155,(R Z4849 u72 72),Z7684,Z1155⟩,⟨Z1945,(R Z5725 u106 106),Z1945,Z1945⟩,⟨Z2860,(R Z6719 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u79 Z346 79),(R Z3992 u72 72),(R Z7217 u82 82),(R u79 Z346 79)⟩,⟨Z1362,(R Z5131 u106 106),(R Z7767 u116 116),Z1362⟩,⟨(R Z2134 u106 106),(R Z5852 u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3088,(R (R Z6816 u68 68) u118 118),Z3088,Z3088⟩⟩,⟨⟨(R u79 Z648 79),Z4426,(R (R (R Z7290 u82 82) u116 116) u118 118),(R u79 Z648 79)⟩,⟨Z1510,(R Z5268 u102 102),Z1510,Z1510⟩,⟨(R u48 Z2349 48),(R Z6182 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3252 127),(R Z6896 u108 108),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4668 u106 106),(R Z7595 u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1813,(R Z5493 u106 106),Z1813,Z1813⟩,⟨(R u49 Z2549 49),(R Z6476 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R Z7019 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,Z7141,(R u65 Z126 65)⟩,⟨(R u24 Z1199 24),(R Z4867 u72 72),(R Z7710 u118 118),(R u24 Z1199 24)⟩,⟨Z2024,(R (R Z5754 u102 102) u106 106),Z2024,Z2024⟩,⟨(R u49 Z2921 49),(R Z6738 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z429,(R Z4038 u72 72),(R (R Z7235 u82 82) u116 116),Z429⟩,⟨Z1394,(R Z5162 u102 102),(R Z7795 u116 116),Z1394⟩,⟨Z2151,(R Z5978 u68 68),Z2151,Z2151⟩,⟨Z3124,(R (R Z6834 u68 68) u108 108),Z3124,Z3124⟩⟩,⟨⟨Z702,Z4496,(R Z7357 u108 108),Z702⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5290,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2367,(R (R Z6224 u82 82) u116 116),Z2367,Z2367⟩,⟨(R u63 Z3269 63),(R (R Z6915 u82 82) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z966,(R Z4758 u72 72),(R Z7615 u116 116),Z966⟩,⟨Z1831,Z5605,Z1831,Z1831⟩,⟨Z2653,Z6566,Z2653,Z2653⟩,⟨Z3553,(R Z7038 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3811,(R Z7160 u116 116),(R u1 Z211 1)⟩,⟨(R Z1283 u90 90),(R Z4893 u72 72),(R Z7732 u118 118),(R Z1283 u90 90)⟩,⟨Z2043,Z5778,Z2043,Z2043⟩,⟨(R u26 Z2980 26),(R (R Z6755 u68 68) u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u76 Z496 76),Z4168,(R Z7253 u82 82),(R u76 Z496 76)⟩,⟨(R u76 Z1430 76),Z5212,(R Z7817 u118 118),(R u76 Z1430 76)⟩,⟨(R Z2236 u108 108),(R (R Z6022 u68 68) u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3194,(R Z6852 u68 68),Z3194,Z3194⟩⟩,⟨⟨Z721,Z4544,(R Z7397 u118 118),Z721⟩,⟨(R Z1657 u88 88),Z5443,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u48 (R Z2476 u47 47) 48),Z6270,(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3320,Z6975,Z3320,Z3320⟩⟩,⟨⟨Z984,(R Z4778 u72 72),(R Z7632 u118 118),Z984⟩,⟨Z1871,Z5655,Z1871,Z1871⟩,⟨(R u49 Z2707 49),(R Z6618 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R Z7063 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,Z7106,(R u65 Z23 65)⟩,⟨(R u86 Z1058 86),(R Z4832 u72 72),(R Z7668 u108 108),(R u86 Z1058 86)⟩,⟨Z1933,Z5711,Z1933,Z1933⟩,⟨(R u63 Z2815 63),(R Z6690 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z281 86),Z3877,(R Z7182 u82 82),(R u86 Z281 86)⟩,⟨(R u26 Z1305 26),(R Z5095 u106 106),Z7755,(R u26 Z1305 26)⟩,⟨Z2102,(R Z5816 u102 102),Z2102,Z2102⟩,⟨(R u127 Z3056 127),(R (R Z6790 u68 68) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4328,(R Z7277 u82 82),(R (R u76 Z614 76) u108 108)⟩,⟨Z1491,Z5255,(R (R Z7844 u108 108) u118 118),Z1491⟩,⟨(R Z2319 u47 47),Z6117,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3229 u118 118),(R (R (R Z6881 u68 68) u116 116) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4611 u102 102),Z7578,(R u15 Z760 15)⟩,⟨Z1765,(R Z5473 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2535 113),Z6426,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z7004 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7127,(R u1 Z42 1)⟩,⟨Z1174,(R Z4853 u72 72),Z7690,Z1174⟩,⟨Z1978,(R Z5732 u106 106),Z1978,Z1978⟩,⟨(R u24 Z2875 24),(R Z6723 u68 68),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z364,(R Z4004 u72 72),(R Z7221 u82 82),Z364⟩,⟨Z1369,(R Z5139 u102 102),(R Z7777 u108 108),Z1369⟩,⟨Z2139,Z5861,Z2139,Z2139⟩,⟨Z3094,(R Z6821 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z659 79),(R Z4444 u106 106),Z7325,(R u79 Z659 79)⟩,⟨(R u26 Z1519 26),Z5272,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2353,(R Z6194 u82 82),Z2353,Z2353⟩,⟨(R u127 Z3256 127),Z6900,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z887 u22 22),Z4692,(R Z7600 u108 108),(R Z887 u22 22)⟩,⟨Z1818,Z5506,Z1818,Z1818⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6516 u108 108),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3500,Z7026,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R Z7147 u108 108),(R u65 Z130 65)⟩,⟨(R u24 (R Z1204 u22 22) 24),(R (R Z4874 u72 72) u102 102),(R Z7716 u118 118),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2029,(R Z5759 u102 102),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R Z6742 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4046 u72 72),(R Z7239 u82 82),(R u65 Z441 65)⟩,⟨Z1399,(R Z5172 u106 106),(R Z7801 u118 118),Z1399⟩,⟨Z2155,(R Z5992 u68 68),Z2155,Z2155⟩,⟨(R u63 Z3128 63),(R Z6838 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z708,Z4512,Z7369,Z708⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5297 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6232 u82 82),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3273 63),Z6959,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u24 Z971 24),(R Z4762 u72 72),Z7619,(R u24 Z971 24)⟩,⟨Z1835,Z5614,Z1835,Z1835⟩,⟨Z2666,(R Z6584 u108 108),Z2666,Z2666⟩,⟨Z3572,(R Z7043 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3829,(R (R Z7164 u108 108) u116 116),(R u65 Z226 65)⟩,⟨(R u26 Z1289 26),(R Z4903 u72 72),(R Z7738 u116 116),(R u26 Z1289 26)⟩,⟨(R u48 Z2047 48),Z5787,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2992,(R (R (R Z6759 u68 68) u82 82) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),Z4194,(R Z7257 u82 82),(R u15 Z525 15)⟩,⟨(R u76 Z1440 76),Z5216,(R (R Z7825 u108 108) u118 118),(R u76 Z1440 76)⟩,⟨Z2241,(R Z6034 u82 82),Z2241,Z2241⟩,⟨Z3199,(R (R Z6858 u68 68) u108 108),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z731 15),Z4550,Z7422,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5451,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2509 49),Z6278,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3326,(R Z6979 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u24 Z988 24),(R Z4783 u72 72),Z7643,(R u24 Z988 24)⟩,⟨Z1885,(R Z5663 u102 102),Z1885,Z1885⟩,⟨(R u113 Z2739 113),Z6628,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,Z7073,Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32122 ok32122)
