import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s28357 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162467) (lf 97861904072754) (lf 90117)) (node (lf 4362346525) (lf 7084333436405832597532) (lf 4362346525) (lf 4362346525)) (node (lf 120959836651660) (lf 1004418174752014344) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040714415) (lf 1062972122370768988) (lf 16040714415) (lf 16040714415))) (node (node (lf 1006739467) (lf 927831143905607708) (lf 134155183292476) (lf 1006739467)) (node (lf 11745419407) (lf 113261912113206) (lf 11745419407) (lf 11745419407)) (node (lf 53332287348761) (lf 1004423673115541524) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599003) (lf 1044909887320457224) (lf 16980599003) (lf 16980599003))) (node (node (lf 1543675923) (lf 1008885487810838544) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 864790092555223092) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827035) (lf 1004410480452206634) (lf 1827035) (lf 1827035)) (node (lf 17249050849) (lf 990873288056274964) (lf 17249050849) (lf 17249050849))) (node (node (lf 6107144219) (lf 927827290380009496) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 117655797940296) (lf 516155) (lf 516155)) (node (lf 66528037642341) (lf 107764957970500) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359023) (lf 129749620326436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335443) (lf 3441009) (lf 882806686598266936) (lf 1335443)) (node (lf 319523) (lf 8855274910680699322396) (lf 319523) (lf 319523)) (node (lf 53331750412305) (lf 1004393985764278284) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 7969624018563054534664) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 14362001443) (lf 1098997069488259140) (lf 15944059559947)) (node (lf 63225878437907) (lf 117660629778496) (lf 63225878437907) (lf 63225878437907)) (node (lf 1835225) (lf 12818284580) (lf 1835225) (lf 1835225)) (node (lf 14020088513050138345532) (lf 1098993766926794760) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1220629) (lf 98965710602256) (lf 1220629) (lf 1220629)) (node (lf 66524816023577) (lf 837769594302578742) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 882810542271004722) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 8117396136133673811988) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 819754091852234776) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 9298239990318203011150) (lf 614467) (lf 614467)) (node (lf 8255283307) (lf 134155385471044) (lf 8255283307) (lf 8255283307)) (node (lf 3350935) (lf 972892974139195428) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1044936275599687736) (lf 13221601413)) (node (lf 127005875364007) (lf 8265069172313467502620) (lf 127005875364007) (lf 127005875364007)) (node (lf 133055538446547) (lf 1044940126306500620) (lf 133055538446547) (lf 133055538446547)) (node (lf 1135041812513980596) (lf 1044909887320260616) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1286285) (lf 1080963977066709046) (lf 1062970465587003472) (lf 1286285)) (node (lf 33538930286643) (lf 13825409102) (lf 33538930286643) (lf 33538930286643)) (node (lf 9224371956933029675162) (lf 127556167467044) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056863) (lf 747674509326467084) (lf 1056863) (lf 1056863))) (node (node (lf 1237015) (lf 7600869285471334072336) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 7600923351756606799930) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 134155385323570) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 909808493958610964) (lf 3277077) (lf 3277077))) (node (node (lf 720662262378037388) (lf 105561169854488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 44535120437257) (lf 1135030259722158176) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 118753631862864) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 91264834306086) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1122313) (lf 10939924496) (lf 972885277557686332) (lf 1122313)) (node (lf 15772115115) (lf 113261375242286) (lf 15772115115) (lf 15772115115)) (node (lf 1761367) (lf 1004403881905946644) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 1098976174740488200) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 1008926174237950042) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098979476296319124) (lf 7084387489496965791790) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 139103322218715) (lf 945860936248999974) (lf 139103322218715) (lf 139103322218715)) (node (lf 2023647) (lf 972854491232206860) (lf 2023647) (lf 2023647))) (node (node (lf 18143619751945) (lf 1008885487811231760) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738222026781) (lf 8265069192104676802624) (lf 35738222026781) (lf 35738222026781)) (node (lf 7986815079) (lf 14965932092) (lf 7986815079) (lf 7986815079)) (node (lf 3522847) (lf 972870983906312228) (lf 3522847) (lf 3522847))) (node (node (lf 1319063) (lf 119854821228568) (lf 1319063) (lf 1319063)) (node (lf 15772278987) (lf 666607518017028104) (lf 15772278987) (lf 15772278987)) (node (lf 16980484325) (lf 1062972121699680338) (lf 16980484325) (lf 16980484325)) (node (lf 3359063) (lf 7969822195638356869162) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3178857) (lf 882803388868755506) (lf 155655)) (node (lf 6509830169) (lf 810733699665920028) (lf 6509830169) (lf 6509830169)) (node (lf 129757137633420) (lf 1004423672310235144) (lf 129757137633420) (lf 129757137633420)) (node (lf 62129856946257) (lf 1062977062656868447) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2885804043) (lf 11678277678) (lf 7748542345840383574084) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 12214796342) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510288921) (lf 1062972117538930708) (lf 6510288921) (lf 6510288921)) (node (lf 16846250203) (lf 7969876220142187741192) (lf 16846250203) (lf 16846250203))) (node (node (lf 5570224147) (lf 85771570872336) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 1080962874132201524) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106389051217826615441096736) (lf 972882534281707562) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 17248821441) (lf 1098969578475929620) (lf 17248821441) (lf 17248821441))) (node (node (lf 6107389979) (lf 12080021528) (lf 6107389979) (lf 6107389979)) (node (lf 1564859) (lf 1135026961187029064) (lf 1564859) (lf 1564859)) (node (lf 13282160193960349040712) (lf 945863680263340100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 972885277557686308) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1044936275599523896) (lf 1409359877)) (node (lf 1400995) (lf 7600923335263932383260) (lf 1400995) (lf 1400995)) (node (lf 62127843385361) (lf 860288693293219852) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577896691) (lf 6789068426640514777096) (lf 16577896691) (lf 16577896691))) (node (node (lf 1206973497100812292) (lf 15033720928) (lf 972888576092667978) (lf 1206973497100812292)) (node (lf 92487031319405306755432466) (lf 12885884992) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 104576584825608357357895706) (lf 111057050353700) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067180253) (lf 8560280116893024223240) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1677893637) (lf 9664266256) (lf 1677893637) (lf 1677893637)) (node (lf 106115288719541) (lf 8043645207327418089526) (lf 106115288719541) (lf 106115288719541)) (node (lf 942187) (lf 97862910869554) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 882786895388966932) (lf 3293449) (lf 3293449))) (node (node (lf 51129237020685) (lf 1080962874132037656) (lf 51129237020685) (lf 51129237020685)) (node (lf 15302434948) (lf 981902374564741206) (lf 15302434948) (lf 15302434948)) (node (lf 8255266859) (lf 972888583004946506) (lf 8255266859) (lf 8255266859)) (node (lf 3473729) (lf 134154914824228) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1098993770148020280) (lf 1006706695)) (node (lf 1035927981061849222) (lf 8265105201110486532124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089990970954113170) (lf 134153237528588) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 138554908639412) (lf 6789167505832317108232) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 5301739535) (lf 1008908582051905594) (lf 134156257165392) (lf 5301739535)) (node (lf 33538661834773) (lf 131955757547606) (lf 33538661834773) (lf 33538661834773)) (node (lf 6510321755) (lf 16376127524) (lf 6510321755) (lf 6510321755)) (node (lf 974943) (lf 828739301277106188) (lf 974943) (lf 974943))) (node (node (lf 5838675991) (lf 819734305072136208) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 8043744288718243676218) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7315693637) (lf 101161445752888) (lf 7315693637) (lf 7315693637)) (node (lf 3424537) (lf 1062930883168305172) (lf 3424537) (lf 3424537))) (node (node (lf 990878240020267148) (lf 123151745351704) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333810761) (lf 105014501302310) (lf 57730333810761) (lf 57730333810761)) (node (lf 1639371844329750628) (lf 127556167467088) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3490127) (lf 882796791798988838) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 111056043720764) (lf 40133852274697)) (node (lf 15906201741) (lf 100067638165556) (lf 15906201741) (lf 15906201741)) (node (lf 135804250415315) (lf 882810540257738772) (lf 135804250415315) (lf 135804250415315)) (node (lf 13872528070710259286072) (lf 828737103596027912) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 44531361882121) (lf 119857707155546) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 6863008549512073887796) (lf 1499191) (lf 1499191)) (node (lf 139103053766813) (lf 990896932522786854) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445859000902036996286) (lf 134149814485004) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 48932092846101) (lf 8265069165716397735952) (lf 48932092846101) (lf 48932092846101)) (node (lf 68723570860061) (lf 8043744292016778559552) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 120959097602108) (lf 16040927463) (lf 16040927463)) (node (lf 3260709) (lf 972875381952888868) (lf 3260709) (lf 3260709))) (node (node (lf 1269911) (lf 95667980976156) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212746) (lf 1004393985495842824) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1957999) (lf 990910678095855704) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 1062942977796046890) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1098989371698790450) (lf 1106053)) (node (lf 10805813393) (lf 9297969746852769595420) (lf 10805813393) (lf 10805813393)) (node (lf 16040714443) (lf 1062972116733624328) (lf 16040714443) (lf 16040714443)) (node (lf 13577380161132323242088) (lf 134156257165407) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10403029131) (lf 12214362166) (lf 990899676335702084) (lf 10403029131)) (node (lf 16174817455) (lf 117660227125306) (lf 16174817455) (lf 16174817455)) (node (lf 66526963769417) (lf 105014500835364) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072701) (lf 909801896888844296) (lf 2072701) (lf 2072701))) (node (node (lf 10403094675) (lf 7084252365015470014480) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813337) (lf 8043744285419708792884) (lf 31339772813337) (lf 31339772813337)) (node (lf 141302345474265) (lf 1044940128319766570) (lf 141302345474265) (lf 141302345474265)) (node (lf 3219847) (lf 1098971777499217940) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 589848) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601592) (lf 1135039055815114824) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 131957033582820) (lf 990899676537126980) (lf 131957033582820) (lf 131957033582820)) (node (lf 3359031) (lf 111056043720740) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 7969876246530466807864) (lf 2483134469)) (node (lf 1315106069256880132) (lf 864776898415689756) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12396716465226540187664) (lf 909832137485139980) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16577880275) (lf 8117233999950018412552) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940491) (lf 983075) (lf 1044950569250865232) (lf 9731940491)) (node (lf 133603213615283) (lf 14630469704) (lf 133603213615283) (lf 133603213615283)) (node (lf 121510733439131) (lf 6375997476) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104664527069) (lf 6789068428839538032652) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 99516339626131) (lf 123154966773776) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416630964) (lf 963870381587365942) (lf 12416630964) (lf 12416630964)) (node (lf 1990885) (lf 1004421476105519154) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 972858889278554132) (lf 3244301) (lf 3244301))) (node (node (lf 85837127537679366701088780) (lf 100060390408216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15503908999) (lf 9298167937122211463254) (lf 15503908999) (lf 15503908999)) (node (lf 15906726091) (lf 1044946171204460618) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 801731997163995174) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10134560903) (lf 3473791) (lf 1098997068682952760) (lf 10134560903)) (node (lf 10994520702000933650442) (lf 8855446047466539712540) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241804357) (lf 122605478903828) (lf 6241804357) (lf 6241804357)) (node (lf 8121147479) (lf 7969759126551875895304) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 963875884313002048) (lf 1098999269853724760) (lf 9731956875)) (node (lf 31339638464533) (lf 14630715482) (lf 31339638464533) (lf 31339638464533)) (node (lf 6241869853) (lf 860285396503117862) (lf 6241869853) (lf 6241869853)) (node (lf 2105583) (lf 8117396131735627300876) (lf 2105583) (lf 2105583))) (node (node (lf 14429642899) (lf 864770298124697616) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 1135009369001230394) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443580645) (lf 1044940129259290680) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1098997066267033620) (lf 3391773) (lf 3391773))) (node (node (lf 778273) (lf 1080977167783411736) (lf 778273) (lf 778273)) (node (lf 99135754527527676485861384) (lf 107764958093380) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104396091627) (lf 16376389712) (lf 139104396091627) (lf 139104396091627)) (node (lf 3260753) (lf 1044926379995037734) (lf 3260753) (lf 3260753)))) (node (node (node (lf 9740205143287027277828) (lf 123156241842200) (lf 120952453726268) (lf 9740205143287027277828)) (node (lf 25841409253391) (lf 113261777895476) (lf 25841409253391) (lf 25841409253391)) (node (lf 14430134423) (lf 1004413777510744084) (lf 14430134423) (lf 14430134423)) (node (lf 2056315) (lf 8707691939896383438856) (lf 2056315) (lf 2056315))) (node (node (lf 10035389081661512712200) (lf 1135030262339436640) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 30239992635415) (lf 819754096281436212) (lf 30239992635415) (lf 30239992635415)) (node (lf 16980353181) (lf 1062972118746890278) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 8707908114877520871436) (lf 8658067521) (lf 8658067521))) (node (node (lf 84628054252200188107210772) (lf 981863891657768976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 68723570810909) (lf 9298239982621621616704) (lf 68723570810909) (lf 68723570810909)) (node (lf 1958119) (lf 129757338239036) (lf 1958119) (lf 1958119)) (node (lf 3211559) (lf 101160438923300) (lf 3211559) (lf 3211559))) (node (node (lf 1237135) (lf 105563585773596) (lf 1237135) (lf 1237135)) (node (lf 15906611403) (lf 882810539452432392) (lf 15906611403) (lf 15906611403)) (node (lf 7449927727) (lf 1062968266563772504) (lf 7449927727) (lf 7449927727)) (node (lf 3318163) (lf 909820588586516522) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 1098997068280299570) (lf 1138823)) (node (lf 15101075617) (lf 819740902141902876) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412361) (lf 1004384090159480844) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194345) (lf 6789032397843495747592) (lf 16175194345) (lf 16175194345))) (node (node (lf 11476885643) (lf 12886237248) (lf 7969939303522319876164) (lf 11476885643)) (node (lf 131954281660560) (lf 12483231802) (lf 131954281660560) (lf 131954281660560)) (node (lf 15034163414) (lf 105015306240036) (lf 15034163414) (lf 15034163414)) (node (lf 14020102025499227553884) (lf 990866690986868744) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14161207443) (lf 8264843985735028801552) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136281) (lf 9298167918430513791028) (lf 66524279136281) (lf 66524279136281)) (node (lf 9445746397716005191840) (lf 134153237774378) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3285391) (lf 828743699323617300) (lf 3285391) (lf 3285391))) (node (node (lf 12550627467) (lf 15033171992) (lf 12550627467) (lf 12550627467)) (node (lf 12953526433) (lf 9298140911126400680014) (lf 12953526433) (lf 12953526433)) (node (lf 16108036326) (lf 1062957271447494724) (lf 16108036326) (lf 16108036326)) (node (lf 3359035) (lf 120952453726244) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 7969903268128231079992) (lf 9463472261)) (node (lf 30239724199943) (lf 1008892084880998428) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107619411) (lf 972882532268441612) (lf 6107619411) (lf 6107619411)) (node (lf 16309182643) (lf 74770817515528) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537279629) (lf 1008905283517022260) (lf 1044953867785797712) (lf 10537279629)) (node (lf 8929043885775664726162) (lf 16912449608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 120410684874907) (lf 118760074313764) (lf 120410684874907) (lf 120410684874907)) (node (lf 1139548161054703836) (lf 1098959682334261260) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 98966516703378) (lf 6641611572038928285712) (lf 98966516703378) (lf 98966516703378)) (node (lf 33539064487979) (lf 8855419040162426601526) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892515) (lf 1044932977064927282) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 134150351192084) (lf 3440913) (lf 3440913))) (node (node (lf 121506572230805) (lf 927847081589604376) (lf 121506572230805) (lf 121506572230805)) (node (lf 15436791942) (lf 1080983765390327898) (lf 15436791942) (lf 15436791942)) (node (lf 16846250187) (lf 134153976143946) (lf 16846250187) (lf 16846250187)) (node (lf 3342661) (lf 7969822193439333613606) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1171591) (lf 89620667195420) (lf 1099008063799394360) (lf 1171591)) (node (lf 12550791339) (lf 1134992876326813724) (lf 12550791339) (lf 12550791339)) (node (lf 6241853461) (lf 1004396185324437524) (lf 6241853461) (lf 6241853461)) (node (lf 16577880279) (lf 7231925392399170682888) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 1135012670153392192) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 138553498501216) (lf 134702322573461) (lf 134702322573461)) (node (lf 68725987057693) (lf 1004410480183771174) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 882782498147827724) (lf 2056431) (lf 2056431))) (node (node (lf 13745439023113) (lf 9298023783451228373008) (lf 13745439023113) (lf 13745439023113)) (node (lf 1126004372998078618) (lf 1080969471201968192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16443547845) (lf 107758515421244) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 91263491948580) (lf 3359007) (lf 3359007))) (node (node (lf 188431) (lf 1008923970718318616) (lf 188431) (lf 188431)) (node (lf 12175328513094792527882) (lf 129755190755423) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 1044950569250971730) (lf 16175177957) (lf 16175177957)) (node (lf 3277139) (lf 801734196187250730) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9195012228) (lf 10469531676) (lf 1044950569250865212) (lf 9195012228)) (node (lf 11142328850567594852366) (lf 138550545711156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5973401673) (lf 1004418175557320724) (lf 5973401673) (lf 5973401673)) (node (lf 8255332411) (lf 74772159889416) (lf 8255332411) (lf 8255332411))) (node (node (lf 10805715085) (lf 810727101253746704) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957927) (lf 864790089333997620) (lf 101717107957927) (lf 101717107957927)) (node (lf 778331) (lf 105014769451050) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 882786895388770324) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269787) (lf 9298239956233342550032) (lf 1269787) (lf 1269787)) (node (lf 11658900734477227950108) (lf 113257751363656) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1892519) (lf 909834889686761540) (lf 1892519) (lf 1892519)) (node (lf 3162411) (lf 107756703416356) (lf 3162411) (lf 3162411))) (node (node (lf 1826959) (lf 123155772080156) (lf 1826959) (lf 1826959)) (node (lf 14832672909) (lf 105012487913480) (lf 14832672909) (lf 14832672909)) (node (lf 16175194287) (lf 134155385634904) (lf 16175194287) (lf 16175194287)) (node (lf 3473761) (lf 828760191998033970) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3228003) (lf 1062947375842558002) (lf 155653)) (node (lf 6509830173) (lf 6715425576528734748700) (lf 6509830173) (lf 6509830173)) (node (lf 129755929673868) (lf 972852292678778888) (lf 129755929673868) (lf 129755929673868)) (node (lf 8855513644349823500462) (lf 134155184103516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1812045835) (lf 981874339434151964) (lf 1062977062656868412) (lf 1812045835)) (node (lf 16040452263) (lf 119858981978166) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 1044916484390510612) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 1062924286098374664) (lf 16980598971) (lf 16980598971))) (node (node (lf 1812111379) (lf 1080943082922508304) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 927840484519903284) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 909832139498405930) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 134150350995476) (lf 17249050817) (lf 17249050817))) (node (node (lf 3959644179) (lf 1008892084880637976) (lf 3959644179) (lf 3959644179)) (node (lf 516151) (lf 1008926169741606984) (lf 516151) (lf 516151)) (node (lf 66527500738633) (lf 107758515519556) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457327) (lf 16375054372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 729663413244969092) (lf 3457393) (lf 101160438956088) (lf 729663413244969092)) (node (lf 352291) (lf 837755300651417628) (lf 352291) (lf 352291)) (node (lf 62127843434513) (lf 860280996711710732) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986896947) (lf 8117197971152999383048) (lf 7986896947) (lf 7986896947))) (node (node (lf 15944059559941) (lf 14362632278) (lf 1098999268511547460) (lf 15944059559941)) (node (lf 92484965266054652776169490) (lf 119859653066816) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1794139) (lf 14965768228) (lf 1794139) (lf 1794139)) (node (lf 14020102025498287898684) (lf 8560262102494514708488) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 29138736029715) (lf 100065222246416) (lf 29138736029715) (lf 29138736029715)) (node (lf 11511308769138242404404) (lf 9297996782744185028662) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 942181) (lf 882803389875388466) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 8560117993903508357140) (lf 3178761) (lf 3178761))) (node (node (lf 51129237069837) (lf 864790088797028376) (lf 51129237069837) (lf 51129237069837)) (node (lf 680003) (lf 1135020364117508174) (lf 680003) (lf 680003)) (node (lf 7315742795) (lf 111057050402890) (lf 7315742795) (lf 7315742795)) (node (lf 3375425) (lf 990907372917112868) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 1062950674377605176) (lf 13221666949)) (node (lf 819750800901554310) (lf 8855364982673246896156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119861130453138) (lf 1044912086343999500) (lf 119861130453138) (lf 119861130453138)) (node (lf 138554908754100) (lf 134149545689096) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1171471) (lf 864793393975787578) (lf 134155183292496) (lf 1171471)) (node (lf 31339638579237) (lf 138552290541646) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 127550328922148) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007735) (lf 7231889365801174908940) (lf 1007735) (lf 1007735))) (node (node (lf 1677910035) (lf 8855247882485865283600) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 8855301948771138011194) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 122607895019576) (lf 7315726437) (lf 7315726437)) (node (lf 3293461) (lf 972858889278717972) (lf 3293461) (lf 3293461))) (node (node (lf 8117288054694580748428) (lf 113254932742168) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745221) (lf 1135039055815180400) (lf 57730333745221) (lf 57730333745221)) (node (lf 68727060930667) (lf 122610042732624) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293515) (lf 1044926379994873894) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271623) (lf 837759150552727568) (lf 990899676335603772) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 123156980039726) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 103367511432038939215151126) (lf 105013293056020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66527500640313) (lf 828737102253850632) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1187857) (lf 1080983764853276707) (lf 1187857) (lf 1187857)) (node (lf 1098979476296319124) (lf 837765196256067630) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 123709890977949) (lf 1004418176765280294) (lf 123709890977949) (lf 123709890977949)) (node (lf 2023615) (lf 990868890010124300) (lf 2023615) (lf 2023615))) (node (node (lf 31338296188949) (lf 1080943082922901520) (lf 31338296188949) (lf 31338296188949)) (node (lf 68723839311931) (lf 8855365002464456196160) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047274535) (lf 115461539381308) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 828760191729549348) (lf 3178789) (lf 3178789))) (node (node (lf 1319055) (lf 1080987063388209176) (lf 1319055) (lf 1319055)) (node (lf 13893197963) (lf 1004384089891045384) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 134154513014866) (lf 16980484325) (lf 16980484325)) (node (lf 3408215) (lf 909820588183748650) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 155659) (lf 3211625) (lf 7969876243231931924530) (lf 155659)) (node (lf 4362346513) (lf 8043591149838238384156) (lf 4362346513) (lf 4362346513)) (node (lf 1695823) (lf 1044940126038065160) (lf 1695823) (lf 1695823)) (node (lf 70926084186217) (lf 134155988697183) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885902347) (lf 12080930868) (lf 7969903274725300846660) (lf 2885902347)) (node (lf 1581231) (lf 138550679928886) (lf 1581231) (lf 1581231)) (node (lf 8120901705) (lf 134153237594132) (lf 8120901705) (lf 8120901705)) (node (lf 16846250171) (lf 8560172030501967134728) (lf 16846250171) (lf 16846250171))) (node (node (lf 3422773267) (lf 6641530507245635469328) (lf 3422773267) (lf 3422773267)) (node (lf 9076653868811560468630) (lf 1135006070465953844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106390194929471084095537184) (lf 972870984376451114) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1157563658807279808) (lf 6789167512429386874900) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85232590957988797898440714) (lf 12214255640) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564855) (lf 1080987063388209224) (lf 1564855) (lf 1564855)) (node (lf 13282196222757368004680) (lf 972885278027612228) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227955) (lf 990899676335603748) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 1062950674377441336) (lf 2483101701)) (node (lf 1466531) (lf 8043645193033766928412) (lf 1466531) (lf 1466531)) (node (lf 62128917192721) (lf 105012756185100) (lf 62128917192721) (lf 62128917192721)) (node (lf 16846332147) (lf 666607515668217864) (lf 16846332147) (lf 16846332147))) (node (node (lf 1206980094371930122) (lf 16107044899) (lf 1044946171204337738) (lf 1206980094371930122)) (node (lf 102816619602099) (lf 138551351017536) (lf 102816619602099) (lf 102816619602099)) (node (lf 104576584825607806998102042) (lf 122609103093796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719085) (lf 8707908112678497615880) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3556974613) (lf 113259361976336) (lf 3556974613) (lf 3556974613)) (node (lf 105565532897460) (lf 8265006136212335362102) (lf 105565532897460) (lf 105565532897460)) (node (lf 106994141370981130044981282) (lf 945860937054306354) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 909808493555843092) (lf 3326217) (lf 3326217))) (node (node (lf 51131384569877) (lf 98964099989528) (lf 51131384569877) (lf 51131384569877)) (node (lf 15503909071) (lf 9298140915524447191126) (lf 15503909071) (lf 15503909071)) (node (lf 7181262891) (lf 972888576562495562) (lf 7181262891) (lf 7181262891)) (node (lf 3506497) (lf 134155183292452) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1543577607) (lf 3383707) (lf 8117540271112959230008) (lf 1543577607)) (node (lf 1400875) (lf 8265123215508996046876) (lf 1400875) (lf 1400875)) (node (lf 6241853523) (lf 134149814607884) (lf 6241853523) (lf 6241853523)) (node (lf 2023543) (lf 765686707470549000) (lf 2023543) (lf 2023543))) (node (node (lf 3154239499) (lf 1080966176089964602) (lf 1098997070427783250) (lf 3154239499)) (node (lf 29140480991253) (lf 138552827412566) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725987057755) (lf 16375341092) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 7231952416195958210572) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 3691175955) (lf 7084387473004291375120) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124557991190806554) (lf 8265105217603160948794) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315693605) (lf 945860937456959544) (lf 7315693605) (lf 7315693605)) (node (lf 3490073) (lf 134150351355924) (lf 3490073) (lf 3490073))) (node (node (lf 990879889489035404) (lf 131948912115736) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933703852041) (lf 105014769737770) (lf 48933703852041) (lf 48933703852041)) (node (lf 1639378441600868458) (lf 127550328922192) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178833) (lf 7969876236634862157862) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9739988966106397196292) (lf 1080943082922860560) (lf 1044946171204288572) (lf 9739988966106397196292)) (node (lf 1941645) (lf 102266661453876) (lf 1941645) (lf 1941645)) (node (lf 16577667287) (lf 882786897200971796) (lf 16577667287) (lf 16577667287)) (node (lf 13872496543862660726840) (lf 7969822176946659196936) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10035172900632860393480) (lf 119854821228611) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 7084369478396991160372) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980386013) (lf 1004423674323501094) (lf 16980386013) (lf 16980386013)) (node (lf 8658067577) (lf 1098993767195230220) (lf 8658067577) (lf 8658067577))) (node (node (lf 48932092846089) (lf 8855364976076177129488) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738221977629) (lf 8855446067257749012544) (lf 35738221977629) (lf 35738221977629)) (node (lf 16577798375) (lf 120952655151164) (lf 16577798375) (lf 16577798375)) (node (lf 3309861) (lf 134152364376100) (lf 3309861) (lf 3309861))) (node (node (lf 1269903) (lf 98966515908636) (lf 1269903) (lf 1269903)) (node (lf 14832722117) (lf 1004400582565707784) (lf 14832722117) (lf 14832722117)) (node (lf 7584211023) (lf 1044953867785855064) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 882798990822244394) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1044932977064804402) (lf 1138821)) (node (lf 12953329821) (lf 6863008536317934354460) (lf 12953329821) (lf 12953329821)) (node (lf 13893197967) (lf 134149546172424) (lf 13893197967) (lf 13893197967)) (node (lf 13577380161132323242064) (lf 134156258107500) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476770955) (lf 12482723875) (lf 1044942872669454404) (lf 11476770955)) (node (lf 1581201) (lf 119859250413626) (lf 1581201) (lf 1581201)) (node (lf 53332287234073) (lf 122606686879780) (lf 53332287234073) (lf 53332287234073)) (node (lf 68727732019261) (lf 7969903241739952013320) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 12013707411) (lf 702640711539064848) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136309) (lf 8855419039062914973748) (lf 66524279136309) (lf 66524279136309)) (node (lf 123709890961569) (lf 1044928579018416170) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227907) (lf 6789203541226405904404) (lf 3227907) (lf 3227907))) (node (node (lf 14698127515) (lf 13825064984) (lf 14698127515) (lf 14698127515)) (node (lf 96718788228421268288241696) (lf 8265123242996786741326) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 131957033582820) (lf 1004423676336767044) (lf 131957033582820) (lf 131957033582820)) (node (lf 3424567) (lf 972888576092618788) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 8560172056890246201400) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 9298023790048298139676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12396716473473078771728) (lf 76971183169548) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577880243) (lf 8559955857719852957704) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537246859) (lf 1335416) (lf 1062964968028782672) (lf 10537246859)) (node (lf 133603213631667) (lf 15033172040) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 14965932068) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153060609606975724) (lf 666609714691473420) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 99516339626117) (lf 131951059927056) (lf 99516339626117) (lf 99516339626117)) (node (lf 12886417590) (lf 981884780365283382) (lf 12886417590) (lf 12886417590)) (node (lf 1876131) (lf 990896933328093234) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 990873288056471572) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 981884780365135896) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15436792014) (lf 8855446081551400173658) (lf 15436792014) (lf 15436792014)) (node (lf 15906726059) (lf 1062960575552520266) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 1098976176753754150) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 8560280143281303289912) (lf 11208302727)) (node (lf 10994736881380318601250) (lf 1008892086491807772) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 6241804309) (lf 860278798225293332) (lf 6241804309) (lf 6241804309)) (node (lf 8121147447) (lf 8560054936911655288840) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 1008911880586788928) (lf 1099005866923589720) (lf 9731956871)) (node (lf 33538661720085) (lf 138553095848026) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718605853) (lf 860288695038050342) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 76971183144972) (lf 2105567) (lf 2105567))) (node (node (lf 12282159239) (lf 8043645186436697161744) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 927847081589669952) (lf 138001260044443) (lf 138001260044443)) (node (lf 15638241477) (lf 1062954527768805432) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 1098999265290321940) (lf 3473693) (lf 3473693))) (node (node (lf 221207) (lf 113257751363608) (lf 221207) (lf 221207)) (node (lf 1663051) (lf 115461539487826) (lf 1663051) (lf 1663051)) (node (lf 16980484331) (lf 972892981051457618) (lf 16980484331) (lf 16980484331)) (node (lf 3342673) (lf 1062940778772955174) (lf 3342673) (lf 3342673)))) (node (node (node (lf 79174032212100) (lf 131952334995480) (lf 127550328799292) (lf 79174032212100)) (node (lf 61026049810471) (lf 123157382692916) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 81370236452884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389615731) (lf 1098979473275420680) (lf 8389615731) (lf 8389615731))) (node (node (lf 9731956877) (lf 131952335061104) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258023) (lf 9297978767246163886132) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135030266232520860) (lf 134153237741606) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 801722100888141844) (lf 8658034801) (lf 8658034801))) (node (node (lf 84628054252196339615170568) (lf 9298140877041540218896) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11658630518499585720348) (lf 1135012667536113728) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 16040911015) (lf 16376127548) (lf 16040911015) (lf 16040911015)) (node (lf 3227943) (lf 972878680487821348) (lf 3227943) (lf 3227943))) (node (node (lf 1564823) (lf 10469572636) (lf 1564823) (lf 1564823)) (node (lf 14832722061) (lf 882780300131205128) (lf 14832722061) (lf 14832722061)) (node (lf 16175194347) (lf 1062972122102333528) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 972870983906623530) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1098999267303587890) (lf 1204359)) (node (lf 1008911880453062800) (lf 7084387479601361141788) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62127843434569) (lf 105012755988492) (lf 62127843434569) (lf 62127843434569)) (node (lf 16175177961) (lf 630578718649188360) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 589859) (lf 1098993770953326660) (lf 13624500363)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (node (lf 15034163414) (lf 122607492284452) (lf 15034163414) (lf 15034163414)) (node (lf 14020102025499227553852) (lf 1044909887320621064) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12013756563) (lf 8855139796094808195088) (lf 12013756563) (lf 12013756563)) (node (lf 35737953542169) (lf 9298239976024551850036) (lf 35737953542169) (lf 35737953542169)) (node (lf 1153045214564941984) (lf 1004403883919212594) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293443) (lf 7231952420594004721684) (lf 3293443) (lf 3293443))) (node (node (lf 14698111115) (lf 16107044888) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 8855446074954330406990) (lf 17248559289) (lf 17248559289)) (node (lf 16108036324) (lf 1062972120760156228) (lf 16108036324) (lf 16108036324)) (node (lf 3522875) (lf 127550328799268) (lf 3522875) (lf 3522875)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 945857082321141816) (lf 10000343173)) (node (lf 56628540203047) (lf 1080949679992668188) (lf 56628540203047) (lf 56628540203047)) (node (lf 7718264915) (lf 1004421473555382284) (lf 7718264915) (lf 7718264915)) (node (lf 139104664576181) (lf 882780298319003656) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537279629) (lf 1080962877555081268) (lf 1062968266563715152) (lf 10537279629)) (node (lf 8929061900174174208146) (lf 117661569302606) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 122610042732580) (lf 138003407790235) (lf 138003407790235)) (node (lf 1153060609204256988) (lf 76971182948364) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 98966046916740) (lf 6715425569931664982032) (lf 98966046916740) (lf 98966046916740)) (node (lf 67624059232307) (lf 981884782378696758) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990891) (lf 1062954527366152242) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 882786896194338836) (lf 3457297) (lf 3457297))) (node (node (lf 88521223348365) (lf 981890277923356696) (lf 88521223348365) (lf 88521223348365)) (node (lf 126458200178822) (lf 9298239996915272777818) (lf 126458200178822) (lf 126458200178822)) (node (lf 16846250155) (lf 134153975357514) (lf 16846250155) (lf 16846250155)) (node (lf 3539273) (lf 8707691956389057855526) (lf 3539273) (lf 3539273)))) (node (node (node (lf 11208417415) (lf 1335363) (lf 909834881834975292) (lf 11208417415)) (node (lf 11745452171) (lf 98967723868206) (lf 11745452171) (lf 11745452171)) (node (lf 5973254165) (lf 860285395295158292) (lf 5973254165) (lf 5973254165)) (node (lf 16577880247) (lf 801715505831755784) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 119857706909768) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 16107110512) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369885) (lf 909832139229970470) (lf 8389369885) (lf 8389369885)) (node (lf 2056415) (lf 1098986070613721100) (lf 2056415) (lf 2056415))) (node (node (lf 31337759301653) (lf 927820693310603280) (lf 31337759301653) (lf 31337759301653)) (node (lf 1126004372998013082) (lf 105561169920064) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1099008067021611204) (lf 122608700391484) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3440927) (lf 91264834125860) (lf 3440927) (lf 3440927))) (node (node (lf 778263) (lf 117655797940248) (lf 778263) (lf 778263)) (node (lf 12175328519691862294538) (lf 16376127583) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16980517101) (lf 1044957723190165586) (lf 16980517101) (lf 16980517101)) (node (lf 3293523) (lf 1098976177022189610) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9664798854) (lf 837759151358033948) (lf 1044953867785797692) (lf 9664798854)) (node (lf 11142328850567594819598) (lf 102266795671606) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8120901719) (lf 972882532805312532) (lf 8120901719) (lf 8120901719)) (node (lf 8255135803) (lf 945830694041911304) (lf 8255135803) (lf 8255135803))) (node (node (lf 10805715081) (lf 819734300642705424) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 7600923348458071916596) (lf 101717107957911) (lf 101717107957911)) (node (lf 778327) (lf 122606955495466) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 81369229459476) (lf 8657969217) (lf 8657969217))) (node (node (lf 1946378259) (lf 10469212184) (lf 1946378259) (lf 1946378259)) (node (lf 11658900736126696718364) (lf 1135020364117164104) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1908841) (lf 909834883244310596) (lf 1908841) (lf 1908841)) (node (lf 3195179) (lf 5369200676) (lf 3195179) (lf 3195179))) (node (node (lf 8191210140627507527822) (lf 131951865233436) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906414733) (lf 74773166686216) (lf 15906414733) (lf 15906414733)) (node (lf 16040943823) (lf 1044956066809110620) (lf 16040943823) (lf 16040943823)) (node (lf 3490145) (lf 828760193340211250) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3309923) (lf 134152364458034) (lf 548869)) (node (lf 2214797329) (lf 6862999529118679597084) (lf 2214797329) (lf 2214797329)) (node (lf 129757137682572) (lf 1004421473286946824) (lf 129757137682572) (lf 129757137682572)) (node (lf 1974385) (lf 134155183317084) (lf 1974385) (lf 1974385))) (node (node (lf 2885787659) (lf 1008895937198424092) (lf 134155988697148) (lf 2885787659)) (node (lf 96218744414351) (lf 123157516910646) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510288969) (lf 1062954525352886292) (lf 6510288969) (lf 6510288969)) (node (lf 16846315739) (lf 134149545885704) (lf 16846315739) (lf 16846315739))) (node (node (lf 3422724115) (lf 79172890460176) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 981883680853655604) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 105014769614890) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 6789149498030877360148) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959644171) (lf 1080949679992307736) (lf 3959644171) (lf 3959644171)) (node (lf 516143) (lf 1080983764853276744) (lf 516143) (lf 516143)) (node (lf 66528037642313) (lf 122608700489796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 107757508788260) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3482023) (lf 972878680487854136) (lf 1089541)) (node (lf 417827) (lf 9297996768450533867548) (lf 417827) (lf 417827)) (node (lf 62128917192777) (lf 860285394758287372) (lf 62128917192777) (lf 62128917192777)) (node (lf 8255332403) (lf 8559919828922833928200) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 14362001475) (lf 1099005865581412420) (lf 9887580933094851559428)) (node (lf 92487031319406406334308386) (lf 123158187999296) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 51133398278219) (lf 107764957872164) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245805) (lf 8707836055084459556872) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 29139004497941) (lf 102264245534736) (lf 29139004497941) (lf 29139004497941)) (node (lf 11511308765289750364184) (lf 864791188845625398) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 876647) (lf 1004410480989077554) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 8707691946493453205524) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 98960878764056) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 8265123247394833252438) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 122609103142986) (lf 7315742763) (lf 7315742763)) (node (lf 3408193) (lf 134154512121892) (lf 3408193) (lf 3408193)))) (node (node (node (lf 882786900221427845) (lf 3506557) (lf 134152767275064) (lf 882786900221427845)) (node (lf 1035927981531652258) (lf 927827293198991388) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 133055269986450) (lf 1062954524816015372) (lf 133055269986450) (lf 133055269986450)) (node (lf 134706416615604) (lf 7969741112153366380552) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1140973579) (lf 927843788759089210) (lf 1062977062656868432) (lf 1140973579)) (node (lf 31339638579221) (lf 119861129461846) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956382669815962) (lf 129755190755364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 801717704855011340) (lf 1007711) (lf 1007711))) (node (node (lf 1677910023) (lf 9297969740255699828752) (lf 1677910023) (lf 1677910023)) (node (lf 67623924883483) (lf 864793391090106426) (lf 67623924883483) (lf 67623924883483)) (node (lf 7047258181) (lf 882810542673657912) (lf 7047258181) (lf 7047258181)) (node (lf 3375385) (lf 990873288056635412) (lf 3375385) (lf 3375385))) (node (node (lf 990879889489084564) (lf 117653516124184) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166948361) (lf 105012756471820) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930661) (lf 120952655151184) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342667) (lf 1062940778772791334) (lf 3342667) (lf 3342667)))) (node (node (node (lf 40133315338247) (lf 864780748316999696) (lf 1044942872669356092) (lf 40133315338247)) (node (lf 1400973) (lf 131953073193006) (lf 1400973) (lf 1400973)) (node (lf 12618104422856315822102) (lf 81370236289044) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 13872528070710259417176) (lf 7231952413996934955016) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 9346855575561) (lf 1080983764853276739) (lf 9346855575561) (lf 9346855575561)) (node (lf 134152566751380) (lf 9298023799943902789678) (lf 134152566751380) (lf 134152566751380)) (node (lf 16980353243) (lf 972882534013272102) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 1044912086343876620) (lf 1958111) (lf 1958111))) (node (node (lf 31337759285257) (lf 79172890853392) (lf 31337759285257) (lf 31337759285257)) (node (lf 33539064504349) (lf 927847084408291392) (lf 33539064504349) (lf 33539064504349)) (node (lf 7449927719) (lf 118760074313788) (lf 7449927719) (lf 7449927719)) (node (lf 3195173) (lf 97860561813540) (lf 3195173) (lf 3195173))) (node (node (lf 1564833) (lf 123153356161048) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 122604673597448) (lf 129207314800843) (lf 129207314800843)) (node (lf 1941733) (lf 134154512228434) (lf 1941733) (lf 1941733)) (node (lf 3424599) (lf 93463857561642) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548875) (lf 3309929) (lf 8560172053591711318066) (lf 548875)) (node (lf 6509830161) (lf 8264952078723155656732) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 1044909887320743944) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 134155989672040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5033517067) (lf 12214255651) (lf 945863679390908484) (lf 5033517067)) (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (node (lf 5973286937) (lf 134150351478804) (lf 5973286937) (lf 5973286937)) (node (lf 16846119099) (lf 8707745983091911983112) (lf 16846119099) (lf 16846119099))) (node (node (lf 5570453523) (lf 6715317483540607893520) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 8265069185507607035956) (lf 1515577) (lf 1515577)) (node (lf 106390194929471084095471648) (lf 990896932791222314) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3162371) (lf 765693304540315668) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 12482723864) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 123153356161096) (lf 1564847) (lf 1564847)) (node (lf 13282196226605860044872) (lf 1004421477313478724) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277107) (lf 1044942872669356068) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 134152767111224) (lf 4630585349)) (node (lf 1315079680977813508) (lf 8265006121918684200988) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12396716473473078771784) (lf 882810539720867852) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16443662547) (lf 7231790284410349322248) (lf 16443662547) (lf 16443662547))) (node (node (lf 1206980094170578948) (lf 16107462768) (lf 1062960569982255178) (lf 1206980094170578948)) (node (lf 100617462112403) (lf 13825065032) (lf 100617462112403) (lf 100617462112403)) (node (lf 121510733439179) (lf 5369225252) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 1099005861554880520) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 3557007381) (lf 117657408552976) (lf 3557007381) (lf 3557007381)) (node (lf 105565532897460) (lf 864791192066850870) (lf 105565532897460) (lf 105565532897460)) (node (lf 1892581) (lf 972882534818578482) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 81369229656084) (lf 3178765) (lf 3178765))) (node (node (lf 51131384569869) (lf 837769590141796376) (lf 51131384569869) (lf 51131384569869)) (node (lf 14430101639) (lf 8855446079352376918102) (lf 14430101639) (lf 14430101639)) (node (lf 16040960235) (lf 1004421477716131914) (lf 16040960235) (lf 16040960235)) (node (lf 3522881) (lf 134155988697124) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2617319431) (lf 3408255) (lf 8560262128882793775160) (lf 2617319431)) (node (lf 32438747488267) (lf 8855419025868775440412) (lf 32438747488267) (lf 32438747488267)) (node (lf 5973368901) (lf 134155385012236) (lf 5973368901) (lf 5973368901)) (node (lf 8121147507) (lf 7231889363602151653384) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239495) (lf 102265521111098) (lf 1098999269451071570) (lf 3154239495)) (node (lf 33538930286629) (lf 123159932829786) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332555816989) (lf 16376389668) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 828739302619283468) (lf 2105595) (lf 2105595))) (node (node (lf 5838921751) (lf 8043618164838932889616) (lf 5838921751) (lf 5838921751)) (node (lf 102816351084699) (lf 981886981401952314) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 972882535221231672) (lf 6778560549) (lf 6778560549)) (node (lf 3277083) (lf 1098993767732101140) (lf 3277083) (lf 3277083))) (node (node (lf 270359) (lf 8053653528) (lf 270359) (lf 270359)) (node (lf 57729796874249) (lf 105015306608690) (lf 57729796874249) (lf 57729796874249)) (node (lf 1639378441399517284) (lf 129749620613200) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211601) (lf 1098986072358551590) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9740205138888510980100) (lf 1335320) (lf 115454224498748) (lf 9740205138888510980100)) (node (lf 15839084684) (lf 105565196386356) (lf 15839084684) (lf 15839084684)) (node (lf 14564384919) (lf 1004410478975811604) (lf 14564384919) (lf 14564384919)) (node (lf 113643749955258445145505848) (lf 8117396129536604045320) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10035389081661512728588) (lf 1080987066810892384) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424767508531) (lf 819754093060210740) (lf 65424767508531) (lf 65424767508531)) (node (lf 15101304989) (lf 1044940128051331110) (lf 15101304989) (lf 15101304989)) (node (lf 8658067569) (lf 1098997065730162700) (lf 8658067569) (lf 8658067569))) (node (node (lf 84626873552489231146975240) (lf 8265123208911926280208) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311925) (lf 1008911877701107776) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908967) (lf 127556167467068) (lf 1908967) (lf 1908967)) (node (lf 3326245) (lf 101159096746020) (lf 3326245) (lf 3326245))) (node (node (lf 1564827) (lf 100066027552796) (lf 1564827) (lf 1564827)) (node (lf 15906463941) (lf 860288693024784392) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 1044957723592818776) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 7969876238833885413418) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1062947375842721842) (lf 1204357)) (node (lf 15100813469) (lf 7084369465202851627036) (lf 15100813469) (lf 15100813469)) (node (lf 16040714383) (lf 134155384979464) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323209296) (lf 5460866824533992112136) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 13624254603) (lf 12483584058) (lf 1062957271447371844) (lf 13624254603)) (node (lf 1974465) (lf 123157785346106) (lf 1974465) (lf 1974465)) (node (lf 66526963769369) (lf 105014769303588) (lf 66526963769369) (lf 66526963769369)) (node (lf 70926889492541) (lf 8560199052099731406856) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14161191059) (lf 7600761199080276983824) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558553) (lf 9298140896832749518900) (lf 35737953558553) (lf 35737953558553)) (node (lf 1153045214564942040) (lf 1062954526829281322) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3252619) (lf 801722102901522452) (lf 3252619) (lf 3252619))) (node (node (lf 12550627475) (lf 14362001432) (lf 12550627475) (lf 12550627475)) (node (lf 11806492703664705601568) (lf 8855419053356566134862) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 131957033582820) (lf 1044942872669577284) (lf 131957033582820) (lf 131957033582820)) (node (lf 3473719) (lf 115454224498724) (lf 3473719) (lf 3473719)))) (node (node (node (lf 2483200005) (lf 3506553) (lf 8707746009480191049784) (lf 2483200005)) (node (lf 10773348927598900822020) (lf 927827290380369948) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12396716473473078722576) (lf 76972189941772) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16846315731) (lf 1098959682065825800) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155211) (lf 983107) (lf 134154512121936) (lf 1155211)) (node (lf 6863008549520194945170) (lf 16107044936) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 138003542139035) (lf 115461539381284) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975708) (lf 666609716033650700) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 810733704834072708) (lf 9664659472) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12886417588) (lf 100063611781174) (lf 12886417588) (lf 12886417588)) (node (lf 1925351) (lf 1004423675128807474) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 1044916484390223892) (lf 3326221) (lf 3326221))) (node (node (lf 85837127663781805736280076) (lf 100063611633688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14362984582) (lf 1008926171352268890) (lf 14362984582) (lf 14362984582)) (node (lf 16040943819) (lf 1062960569982378058) (lf 16040943819) (lf 16040943819)) (node (lf 3227973) (lf 828753594928267302) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3539327) (lf 1098999267706241080) (lf 1122439)) (node (lf 10994736874783047434250) (lf 9298167905236374257692) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5570600981) (lf 1004393986301149204) (lf 5570600981) (lf 5570600981)) (node (lf 7986896951) (lf 6789203534629336137736) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892722831) (lf 1080969474624847936) (lf 1099008065946878040) (lf 13892722831)) (node (lf 101716973740181) (lf 131956428636256) (lf 101716973740181) (lf 101716973740181)) (node (lf 8389402717) (lf 105014501015590) (lf 8389402717) (lf 8389402717)) (node (lf 2105535) (lf 990868890009960460) (lf 2105535) (lf 2105535))) (node (node (lf 14429642887) (lf 8855301925681393827856) (lf 14429642887) (lf 14429642887)) (node (lf 855786745484361882) (lf 981890277923422272) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16443613413) (lf 1062972119954849848) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 1099005862360186900) (lf 3490077) (lf 3490077))) (node (node (lf 221199) (lf 1135020364117164056) (lf 221199) (lf 221199)) (node (lf 12175328519692063694914) (lf 120959097626716) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16980484331) (lf 972892974609006674) (lf 16980484331) (lf 16980484331)) (node (lf 3162451) (lf 134151559315494) (lf 3162451) (lf 3162451)))) (node (node (node (lf 79174032212100) (lf 10469269532) (lf 129749620490300) (lf 79174032212100)) (node (lf 61026049810447) (lf 131953475846196) (lf 61026049810447) (lf 61026049810447)) (node (lf 1777753) (lf 122605479264276) (lf 1777753) (lf 1777753)) (node (lf 8389615707) (lf 882780298319200264) (lf 8389615707) (lf 8389615707))) (node (node (lf 9731956873) (lf 702640708586242064) (lf 9731956873) (lf 9731956873)) (node (lf 65424633258007) (lf 837768491569725492) (lf 65424633258007) (lf 65424633258007)) (node (lf 1826911) (lf 134155385225254) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 828743699055018004) (lf 8658034785) (lf 8658034785))) (node (node (lf 84628054252200188107210760) (lf 8855446040869469945872) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11658900736126696767540) (lf 1008919572671742024) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 2023655) (lf 16375341116) (lf 2023655) (lf 2023655)) (node (lf 3309863) (lf 1044936275599491108) (lf 3309863) (lf 3309863))) (node (node (lf 1826967) (lf 113260167282716) (lf 1826967) (lf 1826967)) (node (lf 15906463885) (lf 909801897895477256) (lf 15906463885) (lf 15906463885)) (node (lf 16175194343) (lf 134154915668056) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 990885382684540970) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1099005864373452850) (lf 1335431)) (node (lf 1335331) (lf 837755297430192156) (lf 1335331) (lf 1335331)) (node (lf 44535523123217) (lf 122604942032908) (lf 44535523123217) (lf 44535523123217)) (node (lf 17248952553) (lf 7231754255613330292744) (lf 17248952553) (lf 17248952553))) (node (node (lf 7453250302387237781643) (lf 1335368) (lf 8560262135479863541828) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 12885491776) (lf 32439284441139) (lf 32439284441139)) (node (lf 1777878) (lf 105015708942372) (lf 1777878) (lf 1777878)) (node (lf 14020102025499227422780) (lf 1062924286098538504) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14161240211) (lf 9297861653864642740240) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023605) (lf 7084387493895012302902) (lf 66524816023605) (lf 66524816023605)) (node (lf 1153045214564909216) (lf 105015306321970) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3318163) (lf 7453313349478921994260) (lf 3318163) (lf 3318163))) (node (node (lf 14698373275) (lf 983064) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 9298167932724164952142) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925227) (lf 134153573490756) (lf 1925227) (lf 1925227)) (node (lf 3244349) (lf 129749620490276) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 972878680488017976) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1134992876326420508) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 63228026183699) (lf 990896930777956364) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104664461493) (lf 74772159692808) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187981) (lf 864791194952532022) (lf 134154914824272) (lf 1187981)) (node (lf 8929061901273685835922) (lf 119860592590926) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 1044912086343516172) (lf 1056891) (lf 1056891))) (node (node (lf 810733704834072708) (lf 7084360451406527102992) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064422427) (lf 1008906380142968886) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990819) (lf 1062972119552196658) (lf 1990819) (lf 1990819)) (node (lf 3490065) (lf 8560172037099036901396) (lf 3490065) (lf 3490065))) (node (node (lf 121506840682645) (lf 1008911876090232856) (lf 121506840682645) (lf 121506840682645)) (node (lf 48933703852101) (lf 1080987063925211232) (lf 48933703852101) (lf 48933703852101)) (node (lf 15772246187) (lf 115455096930384) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 882796790993616934) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1237127) (lf 105564055560256) (lf 107757508788284) (lf 1237127)) (node (lf 15772016811) (lf 105564793733166) (lf 15772016811) (lf 15772016811)) (node (lf 6241689621) (lf 828743699524943892) (lf 6241689621) (lf 6241689621)) (node (lf 16577781975) (lf 7969795155348894924808) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 123156241842248) (lf 13892706439) (lf 13892706439)) (node (lf 101167217918100) (lf 138554572243056) (lf 101167217918100) (lf 101167217918100)) (node (lf 12839492374438441861148) (lf 1004413778718703654) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 909804095912099852) (lf 2056383) (lf 2056383))) (node (node (lf 48929945346069) (lf 963849490866438160) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227823600260169882) (lf 1135012667535720512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 111063492804668) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 93462515236900) (lf 3473695) (lf 3473695))) (node (node (lf 86441664369572614215221262) (lf 1008926169741606936) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233317385788735498) (lf 860264503768612872) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16980517101) (lf 1062964973599031378) (lf 16980517101) (lf 16980517101)) (node (lf 3342675) (lf 7231952432688632627242) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9664798852) (lf 864780749122306076) (lf 134154914824252) (lf 9664798852)) (node (lf 11745452199) (lf 105565330604086) (lf 11745452199) (lf 11745452199)) (node (lf 5973401625) (lf 972858889748545556) (lf 5973401625) (lf 5973401625)) (node (lf 16980599027) (lf 972852292208787464) (lf 16980599027) (lf 16980599027))) (node (node (lf 720655664502898824) (lf 864770297587499024) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135802102669491) (lf 8265006135112823734324) (lf 135802102669491) (lf 135802102669491)) (node (lf 778319) (lf 882810541734133802) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 945837291111481364) (lf 8657838145) (lf 8657838145))) (node (node (lf 1946378251) (lf 864776894657298456) (lf 1946378251) (lf 1946378251)) (node (lf 1564735) (lf 981902372551442504) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 1004413780731969604) (lf 62129454243913) (lf 62129454243913)) (node (lf 3244331) (lf 118753161871396) (lf 3244331) (lf 3244331))) (node (node (lf 2214830105) (lf 10469965852) (lf 2214830105) (lf 2214830105)) (node (lf 15906611341) (lf 122604673957896) (lf 15906611341) (lf 15906611341)) (node (lf 16040911055) (lf 1062970471157170268) (lf 16040911055) (lf 16040911055)) (node (lf 3514795) (lf 1098979476093993010) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 7453367409167124955186) (lf 90119)) (node (lf 4362346521) (lf 7084360458003596869660) (lf 4362346521) (lf 4362346521)) (node (lf 1062970471896088716) (lf 990866691188293640) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129856946281) (lf 134155385667676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5033271307) (lf 1134996726765027356) (lf 909834882237677636) (lf 5033271307)) (node (lf 131403384971431) (lf 131953610063926) (lf 131403384971431) (lf 131403384971431)) (node (lf 8120967257) (lf 1062930883168428052) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 882780299124572168) (lf 16846315707) (lf 16846315707))) (node (node (lf 5570207763) (lf 1134986279256260624) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 1008905279020531764) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 945860936517435434) (lf 1843297) (lf 1843297)) (node (lf 17248952513) (lf 747678906030800916) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107127819) (lf 11677319192) (lf 6107127819) (lf 6107127819)) (node (lf 1581247) (lf 119854821228616) (lf 1581247) (lf 1581247)) (node (lf 13282196226605860044900) (lf 945863686705791044) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 945863679390810148) (lf 3522863) (lf 3522863)))) (node (node (node (lf 872488965) (lf 3506545) (lf 990893079265771576) (lf 872488965)) (node (lf 1368227) (lf 864776895194464284) (lf 1368227) (lf 1368227)) (node (lf 53331750363153) (lf 1004400582834143244) (lf 53331750363153) (lf 53331750363153)) (node (lf 7718199347) (lf 666607514057605128) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 14631067738) (lf 1099008064604700740) (lf 9887580933094851559428)) (node (lf 92487031301390908245950482) (lf 131954281152576) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 104576584825608357357961242) (lf 122608700391460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245789) (lf 1098997065461727240) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1946361877) (lf 105562780467216) (lf 1946361877) (lf 1946361877)) (node (lf 11511308769138242387992) (lf 7600923349557583544374) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 942183) (lf 105015306485810) (lf 942183) (lf 942183)) (node (lf 3227913) (lf 1098979474080727060) (lf 3227913) (lf 3227913))) (node (node (lf 33537050976269) (lf 1008905279020367896) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953940559313576148996) (lf 8855419057754612645974) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960491) (lf 945866978798223434) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 990910671452045348) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3539325) (lf 8560235107285029503032) (lf 1105927)) (node (lf 1035923583015338118) (lf 8043744272225569259548) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 133055538421906) (lf 1062926485121916940) (lf 133055538421906) (lf 133055538421906)) (node (lf 1135041812513980596) (lf 8560036922513145774088) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3154255887) (lf 981886984287633466) (lf 134155988697168) (lf 3154255887)) (node (lf 33538661834789) (lf 123159664394326) (lf 33538661834789) (lf 33538661834789)) (node (lf 1810525) (lf 129757338239012) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 1098976175008923660) (lf 974959) (lf 974959))) (node (node (lf 3691192343) (lf 7084369458605781860368) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 1135009369000837178) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047258149) (lf 105015709139000) (lf 7047258149) (lf 7047258149)) (node (lf 3408153) (lf 1044916484390387732) (lf 3408153) (lf 3408153))) (node (node (lf 990879889489084556) (lf 119852807815192) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259970569) (lf 105013293342740) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408036) (lf 122610311200848) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359055) (lf 134151559151654) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13745036271621) (lf 1008895936393117712) (lf 134153572483132) (lf 13745036271621)) (node (lf 1941675) (lf 11677925422) (lf 1941675) (lf 1941675)) (node (lf 14564384979) (lf 122605479100436) (lf 14564384979) (lf 14564384979)) (node (lf 13872528070710259417144) (lf 7453313342881852227592) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 44531361898509) (lf 119854821228579) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152768102548) (lf 981880384332185646) (lf 134152768102548) (lf 134152768102548)) (node (lf 14832853149) (lf 1004421475300212774) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 1062926485121794060) (lf 1958079) (lf 1958079))) (node (node (lf 48929945329673) (lf 1134986279256653840) (lf 48929945329673) (lf 48929945329673)) (node (lf 68723570860085) (lf 9298086860234290741312) (lf 68723570860085) (lf 68723570860085)) (node (lf 7986798631) (lf 122610042732604) (lf 7986798631) (lf 7986798631)) (node (lf 3227941) (lf 97861903990820) (lf 3227941) (lf 3227941))) (node (node (lf 1826977) (lf 131949449314328) (lf 1826977) (lf 1826977)) (node (lf 129206509461643) (lf 860278797419986952) (lf 129206509461643) (lf 129206509461643)) (node (lf 2072813) (lf 134155385585746) (lf 2072813) (lf 2072813)) (node (lf 3490135) (lf 1044928579018129450) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 1098986073163857970) (lf 77978150488493595035746308)) (node (lf 6510092321) (lf 8855247889082935050268) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879407095822) (lf 1062924286098661384) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 70926084153425) (lf 134156257845356) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 9597722763) (lf 12215148598) (lf 972885277557784644) (lf 9597722763)) (node (lf 1974447) (lf 12482838586) (lf 1974447) (lf 1974447)) (node (lf 8120901657) (lf 134155385077780) (lf 8120901657) (lf 8120901657)) (node (lf 9298289549712696230074) (lf 1098986070345285640) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10134659219) (lf 6862891436130552741904) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 8855364995867386429492) (lf 35737953558581) (lf 35737953558581)) (node (lf 106390194929471083827036192) (lf 1004423674591936554) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195139) (lf 765693305882492948) (lf 3195139) (lf 3195139))) (node (node (lf 10537361547) (lf 12885426200) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 1135030259721961544) (lf 1581121) (lf 1581121)) (node (lf 13282196226605860028488) (lf 990899682979577924) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3326259) (lf 134153572483108) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 882806687403638840) (lf 1409392645)) (node (lf 1315106070263537698) (lf 8855301932278463594524) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12396644407632502259728) (lf 882782499154460684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16443662515) (lf 666607517010395144) (lf 16443662515) (lf 16443662515))) (node (node (lf 1206980094371930116) (lf 16107044931) (lf 134153975234634) (lf 1206980094371930116)) (node (lf 133602945179827) (lf 14362001480) (lf 133602945179827) (lf 133602945179827)) (node (lf 138003542139091) (lf 12818448420) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 666609713080860684) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 83417800140907063963435012) (lf 119856431841296) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105565532897460) (lf 9298023804341949300790) (lf 105565532897460) (lf 105565532897460)) (node (lf 1925349) (lf 972875382422962226) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 945837291111677972) (lf 3195149) (lf 3195149))) (node (node (lf 85835946946058649289785356) (lf 864791188308672536) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 15503843463) (lf 1008923972329013334) (lf 15503843463) (lf 15503843463)) (node (lf 16846266603) (lf 1004423676739420234) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 134156257165348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 8707836081472738623544) (lf 9597689991)) (node (lf 58827831894059) (lf 9298140883638609985564) (lf 58827831894059) (lf 58827831894059)) (node (lf 5973368853) (lf 105013292859412) (lf 5973368853) (lf 5973368853)) (node (lf 8121147495) (lf 765686708812726280) (lf 8121147495) (lf 8121147495))) (node (node (lf 5301985295) (lf 1135009371618508858) (lf 1099005866520936530) (lf 5301985295)) (node (lf 33538930286613) (lf 131956025983066) (lf 33538930286613) (lf 33538930286613)) (node (lf 8389369947) (lf 860280998456541222) (lf 8389369947) (lf 8389369947)) (node (lf 2105591) (lf 7969822179145682452492) (lf 2105591) (lf 2105591))) (node (node (lf 12282159251) (lf 9297996761853464100880) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 9298239979323086733370) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906709733) (lf 1004421476508172344) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 8117540251321749930004) (lf 3375389) (lf 3375389))) (node (node (lf 270351) (lf 981897974504865816) (lf 270351) (lf 270351)) (node (lf 57730333745161) (lf 105015709261880) (lf 57730333745161) (lf 57730333745161)) (node (lf 1639378441600868452) (lf 16375341136) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3244369) (lf 972868784883367974) (lf 3244369) (lf 3244369)))) (node (node (node (lf 9740205143286557491204) (lf 105564055535640) (lf 118753162035260) (lf 9740205143286557491204)) (node (lf 1433647) (lf 12080185396) (lf 1433647) (lf 1433647)) (node (lf 16577650899) (lf 909832138022010900) (lf 16577650899) (lf 16577650899)) (node (lf 13872528070709319761976) (lf 8560117987306438590472) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 10035389081661512728584) (lf 123156242038880) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772698647) (lf 8264961099116549947444) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218653) (lf 1062954526560845862) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067553) (lf 8560280119092047478796) (lf 8658067553) (lf 8658067553))) (node (node (lf 84628054144109948558278664) (lf 8855419019271705673744) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311901) (lf 1080969471739166784) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638257831) (lf 129755190755388) (lf 15638257831) (lf 15638257831)) (node (lf 3162407) (lf 882806686598234148) (lf 3162407) (lf 3162407))) (node (node (lf 1826971) (lf 102265050841116) (lf 1826971) (lf 1826971)) (node (lf 13624713357) (lf 122604673794056) (lf 13624713357) (lf 13624713357)) (node (lf 7449960495) (lf 1062968272133914712) (lf 7449960495) (lf 7449960495)) (node (lf 3277149) (lf 8560172049193664806954) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1335429) (lf 3260781) (lf 134152364621874) (lf 1335429)) (node (lf 15100813457) (lf 8043600157037493141532) (lf 15100813457) (lf 15100813457)) (node (lf 1071978770998050958) (lf 860268902083624972) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 132507192107241) (lf 630578717038575624) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 12482797626) (lf 134153572581444) (lf 11476787339)) (node (lf 1974417) (lf 131953878499386) (lf 1974417) (lf 1974417)) (node (lf 66526426767385) (lf 122606955348004) (lf 66526426767385) (lf 66526426767385)) (node (lf 68726792364093) (lf 972852292208951304) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12013723795) (lf 8043483056850111528976) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023607) (lf 8855446060660679245876) (lf 66524816023607) (lf 66524816023607)) (node (lf 1013431976714764448) (lf 1062972119015325738) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3260675) (lf 1098976175545794580) (lf 3260675) (lf 3260675))) (node (node (lf 14698111123) (lf 14630469656) (lf 14698111123) (lf 14698111123)) (node (lf 11806492703664705568800) (lf 981897976518230094) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638249700) (lf 1062957277017636932) (lf 15638249700) (lf 15638249700)) (node (lf 3277113) (lf 118753162035236) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 1098986073566511160) (lf 4630814725)) (node (lf 1368103) (lf 981870486714122268) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 945860934504169484) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 828737101985251336) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731940485) (lf 16912769148) (lf 990910671452045392) (lf 9731940485)) (node (lf 8929061901273753084066) (lf 983112) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003407855819) (lf 122609640030244) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606910172) (lf 7969660049559096819724) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85771907383428) (lf 138548129792016) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 8043744286519220420662) (lf 1531963) (lf 1531963)) (node (lf 1990887) (lf 1044940128856637490) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 1062930883168141332) (lf 3375377) (lf 3375377))) (node (node (lf 86322065875085) (lf 105557948629016) (lf 86322065875085) (lf 86322065875085)) (node (lf 15436726406) (lf 9298167939321234718810) (lf 15436726406) (lf 15436726406)) (node (lf 16040943787) (lf 1062972121162809418) (lf 16040943787) (lf 16040943787)) (node (lf 3293509) (lf 7231952430489609371686) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208351879) (lf 89619861889040) (lf 1099005864776106040) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 9298239962830412316700) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 6241853509) (lf 860280997248581652) (lf 6241853509) (lf 6241853509)) (node (lf 7986798647) (lf 801715504489578504) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222795) (lf 105564055994432) (lf 1099005867192025180) (lf 11745222795)) (node (lf 134702591025331) (lf 15033368672) (lf 134702591025331) (lf 134702591025331)) (node (lf 6510321693) (lf 882810541465698342) (lf 6510321693) (lf 6510321693)) (node (lf 2056439) (lf 1044912086343712780) (lf 2056439) (lf 2056439))) (node (node (lf 14429905047) (lf 864770301345923088) (lf 14429905047) (lf 14429905047)) (node (lf 1126004372998078634) (lf 1008911876090298432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906676933) (lf 107764957872188) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 1099008061383475220) (lf 3522845) (lf 3522845))) (node (node (lf 778267) (lf 981902372551442456) (lf 778267) (lf 778267)) (node (lf 12175256455500754599946) (lf 127556167467103) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1941739) (lf 1004423677276291154) (lf 1941739) (lf 1941739)) (node (lf 3227987) (lf 1098993768940060710) (lf 3227987) (lf 3227987)))) (node (node (node (lf 79174032212100) (lf 10940022812) (lf 16375218236) (lf 79174032212100)) (node (lf 11142328850567594852390) (lf 12080578612) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 6510288983) (lf 945860935041040404) (lf 6510288983) (lf 6510288983)) (node (lf 8389615675) (lf 909801896486076424) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731940489) (lf 9663873040) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 9297996781644673400884) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 794719) (lf 860285396771553322) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 81367887282196) (lf 8658034753) (lf 8658034753))) (node (node (lf 84628054252200188107194376) (lf 9298167898639304491024) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11658900736126696767516) (lf 1080977167783411784) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16577781927) (lf 16376389692) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 134152767078436) (lf 3326247) (lf 3326247))) (node (node (lf 1564815) (lf 119857237147676) (lf 1564815) (lf 1564815)) (node (lf 15906611397) (lf 1004413776705437704) (lf 15906611397) (lf 15906611397)) (node (lf 16175194319) (lf 134154914881624) (lf 16175194319) (lf 16175194319)) (node (lf 3440993) (lf 1044928579018293290) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1204363) (lf 3375473) (lf 1099008063396741170) (lf 1204363)) (node (lf 303139) (lf 8043618171436002656284) (lf 303139) (lf 303139)) (node (lf 62128917192783) (lf 860278797688422412) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153054011731837160) (lf 630578719991365640) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1155085) (lf 589891) (lf 8707836088069808390212) (lf 1155085)) (node (lf 63225878470707) (lf 113262583201856) (lf 63225878470707) (lf 63225878470707)) (node (lf 15034163414) (lf 122607894986788) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672121417788) (lf 134149546049544) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14161436819) (lf 95667175669776) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 8855274924974350483510) (lf 66524279119897) (lf 66524279119897)) (node (lf 843877) (lf 122607492366386) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 828743700665794580) (lf 3326211) (lf 3326211))) (node (node (lf 8043618171440365453450) (lf 16912449560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 565315) (lf 1080977168320561230) (lf 565315) (lf 565315)) (node (lf 7449976939) (lf 134153572704324) (lf 7449976939) (lf 7449976939)) (node (lf 3277117) (lf 16375218212) (lf 3277117) (lf 3277117)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 990893079265935416) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 8043708243428550230044) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020456222074355730) (lf 1004423672578670604) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754148) (lf 972852292208590856) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1155205) (lf 1008906383028650038) (lf 1044956066809086032) (lf 1155205)) (node (lf 1482805) (lf 123159127523406) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 122610311200804) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 1062926485121433612) (lf 1056887) (lf 1056887))) (node (node (lf 98966516703364) (lf 810727102596153360) (lf 98966516703364) (lf 98966516703364)) (node (lf 67624059232299) (lf 864793387868880954) (lf 67624059232299) (lf 67624059232299)) (node (lf 1089999768121016482) (lf 134153237839922) (lf 1089999768121016482) (lf 1089999768121016482)) (node (lf 3522833) (lf 1098986071150592020) (lf 3522833) (lf 3522833))) (node (node (lf 121506572181645) (lf 1080969471201902616) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874309) (lf 9298240000213807661152) (lf 57729796874309) (lf 57729796874309)) (node (lf 9224444023324234301610) (lf 118760074313808) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 909818389160493094) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1368199) (lf 734172510832263184) (lf 945863679390810172) (lf 1368199)) (node (lf 12550758539) (lf 11677532206) (lf 12550758539) (lf 12550758539)) (node (lf 1531274456746983444) (lf 860288693830090772) (lf 1531274456746983444) (lf 1531274456746983444)) (node (lf 16577781943) (lf 8560090965708674318344) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 1008923975214694486) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102578) (lf 16912449656) (lf 134152768102578) (lf 134152768102578)) (node (lf 15101305051) (lf 105014501179430) (lf 15101305051) (lf 15101305051)) (node (lf 2023663) (lf 945832893065330700) (lf 2023663) (lf 2023663))) (node (node (lf 31337759301641) (lf 981863889644355600) (lf 31337759301641) (lf 31337759301641)) (node (lf 35738222026805) (lf 8043708263219759530048) (lf 35738222026805) (lf 35738222026805)) (node (lf 7449944167) (lf 6375997500) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 93463857414180) (lf 3490079) (lf 3490079))) (node (node (lf 1319067) (lf 1080983764853276696) (lf 1319067) (lf 1319067)) (node (lf 14698537163) (lf 1004379691844468744) (lf 14698537163) (lf 14698537163)) (node (lf 1974509) (lf 1062964968028889170) (lf 1974509) (lf 1974509)) (node (lf 3391829) (lf 828755795293700138) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138699) (lf 864776894858919964) (lf 1044956066809086012) (lf 1138699)) (node (lf 16040452267) (lf 12214403126) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 990896931314827284) (lf 66526963769431) (lf 66526963769431)) (node (lf 16980599019) (lf 990866690986704904) (lf 16980599019) (lf 16980599019))) (node (node (lf 1204243) (lf 79169669234704) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 8855301945472603127860) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843423) (lf 882798991828877354) (lf 1843423) (lf 1843423)) (node (lf 17249050865) (lf 972858889278357524) (lf 17249050865) (lf 17249050865))) (node (node (lf 3959660571) (lf 85766739034136) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1008923970718318664) (lf 532543) (lf 532543)) (node (lf 66527500755017) (lf 107757508788287) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309867) (lf 127550328635428) (lf 3309867) (lf 3309867))) (node (node (lf 2214830097) (lf 138548935098396) (lf 2214830097) (lf 2214830097)) (node (lf 129757137682628) (lf 945830694914506760) (lf 129757137682628) (lf 129757137682628)) (node (lf 16040911023) (lf 1062970465587028060) (lf 16040911023) (lf 16040911023)) (node (lf 3539297) (lf 882803388063383602) (lf 3539297) (lf 3539297)))))))
set_option maxRecDepth 524288 in
private def p28357 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc0e1c58302860f0e2c18342bd84560af215bc22b056d0aee11582ba84c708a4131451989fe14628ddc5f71369131628084c48983140426044bf8a0212fa261c5010985145e27f85168a2b13fc28a451b89fe146a88ec5032239072e11581caa2570e2c89551b982e246de3fb874990661d228dac60d1ee1091e2bc8246a36714dc32047e78ffa1f9a3c9c8330f2546c612c8354a35f06440e040db80be15e41dd40d781b6035c01151ad89ee1bf428551a98dfa122426b81272336443c8d451ab953a264418a8a7ea35308041b091a782fe06ca0cdc19b01a207ea3f1c6f509f63e1c21c87e90fd6212c42087f30fc645cc0e68462a32b153c2cb47578f5e1d5a7c5c20f23293e1e0c4867b0872129a77ec68306ad3be677e8f871df2114c7c5450f89ee143a8d2c03d0751468e2b78596a343123c243847b13b117ce2fa85f30a7d467e3fb8831906620c28cdc4f70406135c2854e319c62263c18b898a9c630c8418c8a7c9c4b02e40e44e239d0238940d38e329c2b466c71181ab035a3852711ce31034e388a8cec56f0b25466e7158e1b035239fa8cccf3f2142113c84d51979ea6428c22a90cca32318e48cb4fd7a32226727e6c6ff0bba1aca784cf091fae11547e65197823e11128cac4f70dfa142c8a78394a32716f429f435987120d628c8caa9062a2a2286dd0ed21b610e45d7518f822a111a8c6c03b026e462e00d8072996f32dc65f51898a0613fc24d4cb7996e112c65d51878a02140c22051858aee15cc37442a7844a0a9a7d1c11508893c0634183589dfb3e8c77e84511e013e8e22e84551f45452e37f914a873b1c0c1ce480d901a1ca63f88728a30700ec03c51818ada0eda390c0c704f5159e2b3862305e614ac11f8721100d0d6e1c4835aa2ff0e24341835a960306440e349ab93562bc6111808504ad1476382851c93571de439649a1935e26844d18aeb06422bc24d1c31506322c024d0c9af1356268418b89a2a2fb1bb434e517b871218ac3178356a2f3088c04682568f6f1fc43db47438fe21d0a8bbc61d0c321ba24e0c579138145d636e86d90dae090418581f1051145ce243850a90070e1c384821907391e06384851a8efb1c0c35b473b8856083437c84f70bda0e1406383370fe61fe442588250eb21e04424873b104645c413d80ed01de184c30a824b0ac6013404280270b4a150c12b877f0efa1fc4415871b10061dcc007852b047e052c32a81dd0d9605e4338835aa2e317b41c280c704f145be3788392a2db13dc37c842b0a1945ae1cf8549074d45a60429128a2cf141428183baa2c71c248b15165811a09523c4c8390f11458e27f82190a39458606a80fca2bf3e3c2a590a68893047c22442f787060bda8aec7250f6545361bf914c850700b41d34247844e017c1418246a2b71e8c8acc84b0f01455e0f281f701f9443e3fa875190821d423e3d10f0f8d19f633f867d0a7d16d62da8602a2ab089c12349c1844e27028a9c3870739105e28280df082d454627b820f229a14348a7c7ab0ff71ff43fd514d841e0e5a8a5c5f30dd1072e31c811f057107260e481df039544de29591370b9908ce2a38232a293065401151478462451603691438eca1c9641d8724a2831a0c374513f8b1214942e4513da25a1d9a89dc7e110961d12894c02701d202a240ad12920a11c563da860d0e2a20542e4513984d63b3a89bc81110722002117c21f045d08d610f8031046944d630691338b461722898c5a50b9144be3da912d90562052894d1291ee6156481880370a8208c238ec7b70e3a1dac11851298ed61c743db8f730ab240c401b839f0a820e9c2ac90310aa244a2895c66102ae0c1a894d03d224f0efc82651258ec608c2891c21f0469448625684468f7b1ef441c87b0a23f06fc09b511d8cc2055c239511b84060774285875910961fca88cc7690e8320743a051178f7a20e43965115835202ba889c66d027f1d2c3fe883482731a04260407d827e005409c407b80fa004403d45cf89fe14722e5c5cf0a42172a3ecc5a30b991dbe2928588821f044408781fa8d77162c3ec876e882f180420b46b98d721b3435d50eb84560b6487547778a0a105a390c7210eed444636586151092443e425881ea21b20e43de480b822604ea3ecc83910111de641c87788e331c643ec47118e22202a3c6c7190f19442e013802d1db144263e0882b0fad441e2e687bd107220423b8c83b0ee1441601580271d75440e089813c8f871c743e1477b8ee220ec3bd51018de619a287fc8390edd43f63c590fb90561df287cc115027943de3fc90f5904a1cea879c15102aa008a878c153029e008a877c0c701dd270602f8248936b14041ef8416872b0dfc1ca464985aa044c15c46438c9214c432149af936a270418f8313135d27064da8b2d062227024dac31d061e0c6c4da50ed891211de243847713b543ae089862f057143a60f081e9038d439e0f181eb038d438e1e490648463087c11850e1a1c2439c87150dda1ba43a416082cd1ecd43a680082c31ef5439e7c182c32009438687082c1059a3daa872c6d50d9a06441ac50e3a05a43867bb82c71ff9437e814860d205543767fd8f71058e408a86dd0db090e11ec5d250db976a11dc5d44eaf807e04f270bce1721b6009c0158eaea1b7385c71380311c29385e014802f006a385a86cc20f0725) (q (ReplayFast.packedGroup 6 0x45f294cc20706da1bc418d8392a52f0e240c881faa49301a4924529589aa12247c55293857e4a048705291808604ea8ecc20f23b112a633d84a8a4231394908528f83223c02946c30f1291166e10591710df645643d183968b331664296859aa1df43dc076475b8eb603b2240c4f709020524877850e82db1d343a4816c8c831554320528b809a08fa944c06902e94a1e09281fd03654a1633a869ea50700ec03a528182260ad2901d2030a1549fe1ef927d8d9a1b44261927b83d61dda93cc757036947fe0bf867723fe06d293bc7490e9949d63ab869ca4e7060c1a3527180661ebc937c0a924db1cd43dc526b84ae013438d877ea4d31c443d952678dba1ada932c21524392c060608b00a4c701548c15261807604ea345c68b04c20d6a027c03b009e008a92fc04f00e549763a487a7072d47c634091f0a483080c24481272482466a92dc19309c6071a92cc52f0a76191292bc7e50fed49562a88644a4a713ac28d5251824e06c2927c21509da4872926c395036a492e3aa87aaa43f032407644ef8e0213ba0c7c17f243d06360c6818f0045487e1b4921ea493051c0ba47bb8326071a39fc73f0f75491e3168fa28eb743d43ad5245846e0c22921c50f248346dc0bb523f8ada14fa91ec6cf0dae1ada91dc735103519fe06085e71602071c35b818f0cfe48e6131826ca46f196437452358c661ba2919c58b24631c443b2522f8f561fec28747c38f861d72916c05500e948ae2dd8262a4531a0427086b6a44f1c343b19122a3f30dbc8fc5225818e03b2911c4d90dde1432910c4eb0d6d487e33b8348a43b1c1428d521b8ab20ea290cc6f1242f0e5434f9215903a1e92909c06901dd4846340920f832647c28eac20f23a947368e68612a2cb1be48b2916c881b0f4c206520d8e0213ac8e7520b8eda1ee2078c069092603c487b850ea413456439b5207a1e20c22902c68d098902de0938170816302dc0588022a4071fd440e869ca40310ac8ea51ff8d3e1d5e3ab88468ea706d43a980ec8953062425451fd80a645528fdc56f22a947e637883948e8f1d1c0b751f78af20ee28fac1eb01f947ce0c084d30cea12a28f8c3df098547be2a591eda37e47ae89e85cca3af080c8eb51e987be105a8f3c21509da146a8f2c3df23c7067434684c2a3c3049c0d951df8402477637d8394a3b7138c28d51cb8e7a1eaa277c4ef2395476637e8394a3af45b488781b4a3ab1bf41ca914f0a19474e2a88596a3a3208c30a48298f5a20a28e7c2170a351d1e3a88746a39b470c28751cb842a146a8e4c74b0f55471e21c84a6a38b14348e1c7fb104d3f5e7eb80eea3630a4c03d51738ada165a3a9d0f50ea545be33a84a6a2cb1a7c40e87f4a2a345b48a5d0f701dd451e05d81c2a23708542e751158812100c1ef84f2a1df1c7c3f9404f809e01440fd50db8a9e164a86cc1dd10093f5e39f88289f0f17dc30f4855819203ba3cdc79b0ffd214e08f863905751cee1c4873a874f150c1d3485189ee446a3f1c6510fc5213e8d090da8acf08842b3484d8056451a425c6f522e521060179114907f0dfc8a8483b871246c20cdc501033520e627c8f86906719fc8a54721870a1c82415ce311fad1e0627f8780904b0dfc8b74283873e0a0a3fec5ab22c908ce10f823285470894151422d843e08b21cbc37f072d09e61c2827884a7088c12942578446095a12ac22304a90f761d083dc8fe3082c877450d89ee143211fc221047d08f6110823c84f70e1413d43d987420f6213bc38504ed094611182508553089415442a5844a0a923f6c37f21b10e4e1bf839287230dfc1c847af873e0e9a21fc3a3087d12a627c84a8881b13f420647598f5e1d623d6c7af0f591e6e3d7879a8f0f1ebc3c3473f8f5e1cfa0eec7fd03b91d563fe87548f931ff43e447a18ffa1fb239ec7fd0e791d2e3fe874a801f1e84007476d8f421db239ac7a10e691cae3d0872a8f1f1e843c7471b8fe21c6a399c7f10e651f6e3f887da904720944114783904a1e0a3f2c8330fc92076420883e8fd721043f547df90821f7a3b0c84b0ec11c7e425871e8fd3212c3f447e190961f823ccc84b0f311e464258790831720740c547ef903a1fba3cfc81d0f3d1e5e40e87968f9f20ac3e747c190561f023cec82b0f391cc641587308f9b20ec3e6452b907214aa386c8390e191f5641c87d48d972144365484990aa1b2a403c84d0d95201642986ca9003213c365476190921b2a295c8010a551d7e403852a8ebb201429541dd8ebe07723adc75d03b91d663b081dc8e9b1d6c0ee471f8eb207720c5c74d0315003e38f800e8e371c6c00747178e2e003a389c713001d1c3e387800e8e1b1c3400751c18cee1a721a5c38106950d1e1c0834686930e041a444ab89f212aa253c4f9094d118e27d846288cb13ec232440f89fa103a1ebc3a107ad0f6e1d083da87ab0e841ea450b89ee142a284c4f70a1146b610791ac9dfb0e2477e41398a0204e228ec4ff0a390e761c3839ca32708a48c94f0187123c028b6c20d22d9453637e914ca2f316ac8bc44498c7211228dfc54b046946f62a983a885130e3414444bd8a0212f2324c22b0c910c161c5830486130e2c184430b87160c2a1aec38906b90d5e1c4835686ab0e241aa4249844e0922122c22704890ad611582b4857308ac15c4243844e090a239c50308e5) (ReplayFast.packedGroup 6 0x463c29891a49347157c66b8cd119d233cc67783fb07da307c66d808713461dac39980ad035a33524d1c55f19ae155c64889a3057e0e341c391230a8e33b430d8299234a455a679c55f19ae32444d182bf19e6307c1f78cdb19ca4bb62a59123227a1f62672ccd119ca33a2679d2e51922152c6688ce913460afc8df8767225a1734672c69719a9337e02a807899a7172440d876d045d334666f8c9113460afc2af8cd707ee0fac1fc8cef19b6307c2a592e5006246fc0438ae18ec61dac3b3910d0e6644b41ec80a9084617222afccdf04ee314c64889a3057e153401b91230ed61edc3d783c124c62f9a19dc0870ed61ccc056427784ee33ca191c60d0b9109de9808c91006a268c15f86dd0daa07940f6855f04ee33a422e8cd706461dac3a1812f0352135c2688c1f07de130c28d89dc84ef157c9808c91006a09dc4d182bf06461d8c3b587890e8604bc570833b05ae3354668836106de0aa42918621261e18fa570cae10a5a15442ac855519da335c677845519c2334c1e38ccf17cd334e191876b0f6e324401a916a999f119c43fc05507710cee09089a310fe0cea5e4c08d0b560f6a43fc3230ed61ccc1fc91a510fe307a570d30113460afc2af8c91006a0c8c3b58743025e339422d8cd707f24c1243fcbe707d6336c66f80872251182e04380ac8abf4bfc09089a319a605945f38af30677335c22a8ce125fa0b72191cc9113460afc962427799aa0c8c090838903ca07b41c3860b19a24bb460f81c1034e286c19c8ccf04ce182c6688387064604840f281ed25da07041c48c1f034e286c19c833b0716285414f8c9115c233b42a389a3057e00d489187690f3e0dec43f838d14021d8c10f8bc906fa33bc97286950a56157c2b08276a5db182c97d8cd08c174bf4670860b064604840f281ed070e307c0e081a713e1182e191845508a6335c1fc8ce88647314c97f838b070e334c718838d070e182c1918a5c8c170e241c38a8c8647268c67982d919a2334c15f8c9115c233b42a3822f0ed21e5c19182ed19aa0cec19c8ccf1346324415f8ae119da151c1178767225a2f241be826719de4b942e4860b25d92b8698193091922152c677854d19ae2b8498683f719d14c36648854b19de153466b81a907f6307a984cc912606153466b8ae102424c3498481e503da4c460e083f903894c266798ae1070e28cc98486d503ca0e1c67484d50a3628b2986cc912606152c2f38ceea6073244570803513460afc89187690f3e33cc9869303261e0dec66a530f9922268c15f803522461d9c8968cd5035633a43588cef25ca1732986c69126072b84679930d19ae154464889a3057e00d4891876b0e660e241c6863f075214ec009804104c6307c98192e7199d4c362a8845519c24c2e316863ea613154437381f70c7e18b4670845519ae0ea41f5930780221ddc8c05303983e4c0c5705305983e4c0e0d38cd4a603041c0828ce125fa334297fc38b070e0cca97ec38907164bc608f863905792b866298ae119a2268c16c8cf2a47f010c8de4ae199aa32444d182bf17920e241be838b071a0e1c91f8cef0a964bf460f8031237e1d8c3b38779225a4b942e692e10b921a4c34a8ccf0c0a33cc14c82db01c6334c9788b1d15c20bb497652e58b4a4b9466752fd99aa4bee1c4838704ca333c19c8a8ca5ef44b42e3523f84ce48fa97ad2f3045948fe66a854f1922268c15f8389070e333c19c88c325ea4bdc1fd8cd70a9a00dc89187630ef21e248bc825719b6002c2d882a90c4248fa97cc0010006095c87e82a8a5ef16ac1fa8cdaa5eb333c64889a3057e0e341c38c1f0062021430d829901c64bd4578852122464bce979876aa5eb021464880310efe4bce39980a8a5e332444d182bf0a9646fc972876b0ece1ccc89680af06d21732977d1bf0ece44b42a585c8a5db17b413bc2770f0e2122975c62f056d2bde1b08af6a5d348ec05652e7810a02b2972c389071a16742d182630136336a971c6910c8d4b8619c92df8b4a2bc296ec7310ecd4b6e0df8eae94231ac43214a078c5a1ac43234a05940e28141b18a10a5b3119c7d152cd88ce4b2e2b683b895e715648d249a393464b2c66849a399220e2c1c392cd134633541c5838715d60e2457486dd0daa0ce41b18361199e2bcc501826709e21ada4d1c38b070e0cac4d152cf8eda448a4d1d2cf070e268c66952d78aa6469296ac62d231d4b4e87b92aa9347268c4c452d187160e1c19552cfa59633441c5838719224b36161832b19a54b2e1c4838b056e18bc67952c980a6090a954c5ed0c252dde24192a895eb0e0433b876092c7258c57c836315e9258e1b3836d167d256e4b1895b16ea108c4b0495b8856107c4ad496392c62ddc2108b8aa46b18dc91a52c78cee1a7a962c03504594b0e38291cea58307a426252bf817608440e352bd80de4aee8a19122a4071bbc9015243841201a4213924281a303440698022a4a71c0492951cba3960e5a95cc17f0cee0d1a95bc4eb256d1e0610c8780a56f1c0495ac5e70d6d4ace32f830aa5631bbc265850ca55f085c2e752ad8dfa4aaa90fc20d0842487a955c20d084e143a954c1490ca2118a953c76d0ebd47fe1b491fea54b109420c8a42a547107c51d52a1a0fe3b5c0d48f34a53f121c24289cca53b161456f411d8ca219a208cc11d023207ea94dc675099e))) (q (q (ReplayFast.packedGroup 6 0x2f640ee81fd031512ae0b3806e834b041413b837d06721694129825705520dd41bc82a30b8e09cc138808b0c46189437d81a505e24362049c0370a9a024c15f82dd05ca448c3b587670f6e44b42558c5b163e115422e8d2b1a6618b450c8b2d0c7d28662a88d370f5e0efc69344ab806e153415f91230ece44b43b4879f0ec61e243bc876d143212ac1328c5689570ce4255825304a214a44a6c00b055112ae19c839f04d632142d284ab04ae002c15144ab84ee08ec17982f104e209cc19c8bc704420df42d282570ebe022c31284ab0b8e0dd41bc86fb04024362255c33916420dcc378827704760bcc178827104e60ce48bc8c6f178e08841c4837d0b4a1a5c34982570ebe31fc402808b0c4e1e840ee8c770956082c2568a1f01722532590c389070e352a0c5c3390f3e0dcc10386f1072e1eac3d181dd0ec2042c04586750315286601b854d057e448c3b287110ece44b43b4879f0ed61d0c3b187890ef20c3413b838906fa041422e845b163e0ce4151917905520bc417985290a4e1884129825704e2022c50c8b210c7e154454d869517b2049c1b98207072e1e9c3d58749106207740ba866917ae0f1c2c54bd9857e0e241c38d4b025d28665ec8a190c7d2f662aa8dfd07e636ca50cc30d057e1a441bc81a514322f543588bd8963f00dc2a682bf22461d9c896876b0f6e099422e84550a9a341c686862d163e18fc34886b11a2a17342d18c8a963f153401b85511a2234143d74093963e316c69f845508ba34cc169854d006e448c3b3912d0126190c596c6910d6234ec2d9c5a50b99024e69f8d2b0c5a33dc2d980931a761674297864716431a442e64b1f858e2c7c590845508ba16cc2a68037192a313c8918767225a2cb22d9c5b31a32341c6868a078aaa281a627ce0f1bba34543168c4f01252cb62d18b2c992b325466d809324b236e264acd0d19170fcc6814c4f8a5e1912596c5cd0d2209943218d189643153401b8c570b66024c642859d0a5e14ec8918767225a17349718c8a963f0b1c1c48a6a963b1eb441b4a6b867229aa3c5cc5f194a1e2c6798c9d163a313c16d8cc8963b115422d8cb51972119c24e4aeb8dee2ba633488370f5a0e5a50cc27706fa0bc40ee87ab07120e1c5468a99135b1bdc1cb478b98361e2c64c827705d60c341c4838b070e328457482dd135a32d45908b2d08a20d8465e81bf14312ba6160827705d60e241c58ae90672099464a49ad994232641c4838b05ba0b7c5908b1f067216cc64a478b993233bc1358c9904ee0bac186838907160e1c676878b0642268458e89ad165e332458f8cb5194211441b48cbd037e28524d6ccc519321a4465082df06722c7c64a8cb515d6189c08688110f120a9a3c5cced04d6326413b82eb1992331458f8cb50c4e043422882a7197a1e2c0df912d135a32845098339192a024c591c52f0a7618fa509c38907160e1c58e8b2306de284a4d6c38907161a446508aeb192a0ce44d64aeb8a92024c2ce85cc94070e241c5838715d22bac1b08a02963f331436e86d503da04543168447163e32f42618cdb192a1adc1c4838b19421a5c19c8b22963f18b408a8447198a0e2437386d5071632842728caf0c7e14bc2a880931982187c64a860d06722c7a676cc9904ee0bac18683890716313c22a8cb5199218b465082dd15d2191419c852f0126325262fd2fd18be329465a911f19920b64676511f87120e2c15b862f1991363e87f823c99db11546274c5fa5fa0a6c62f85410a9a152c6c38ced1b3a365c16c862f18d2114c9728d8e9bc714dc29885969a970dbc5464c5f9922447c6f18c5f25fa4bfc22a8d4a98bf317c6458389071618bc16b82b6a23f378c14d8c2d18d24cac88f80e305364cac01a827719da367416b8d4522461dac394932d01ee2fc2996c04d02ca01aa88fc26b1b2e355c01a92fd1b0e0a6c1c4838b22461d8c3b587670ef21d0c8968ced1b3a18bc16b82bd1a8a005400d911f0356363c1f98d79265a4cbe1328cfca65b16942e6836922f1447e083812f02ca01d45f84de3871643ac6f18d9c9c070a5c2ca4de3871643ac624838b022643ac97e8de281270e241c680929bc700fc6f18451223e380a682c3bf1a094cae15f8ceca65300e407b80748b670e241c685b301254c9e1c6838705314c9625283daa6470f1c3d75321a27a172298fc06d101a162298ec0bd053130c66118cdb18614c6e396910d07b14c661c6838722ae187c14c531780220ea23bfc77f0e664b9a98ad14325894c4e3168444a5db1a5c976530f810a021c67e8cdb1af14c363c9874c8b0f0f1c141455f8e22161a13bc55f04ed4c26086870ca60b0ccc16e530382260af2980c149023a4bee09f8170a5d71554972c6b10c7d48ce2568440a20f00d40b292bc865f0e2c1c389a1065e3512679d2d1193933be1608ca099db0e241c58d9d25d63482049c09304c533a604280a899cb1c743d74ce18eda08c266dc389071a335e2de809b04c53356918858899a316942954c9187160e1c4154c538b560f6260fc547246608ca5f3d143046123ee47d831711f91f6e3ed876a93471c6c3b5455f87160e342bc824484ef157c66b8c91134600c460f83fb19de152c9728ce5220e157c66b8c91134600c460f83fb19de4b940f68cd10dba0fbc2618cdb00562f9c0008ce904ee314c1ed84a519c2) (ReplayFast.packedGroup 6 0x33145fb4cdd8eca1c4466e854315c6369269dc7b90f6a1cd4678d12d015a1734650c1a1194130062b1804d04792ff62a184ff0a062fdc6008bfd010e168c306913510222064886873316420f6c597842108722eb2670c031004e33145f24c11982200c46634c11909e30443dc876d1a66331a608ccc5182236dc670884f198e151c8928cf1010e0e8410f85470e1a03fc09d80432646366a68ec62705d60a9a68bc5451a19338604383a118b6378442782bf19c20b546638d3d043e00c4679810d0ec61dac3868733008e33c4608803b00e6038c0544cf18a06141402680db19e1338615f8c5b1bc2213c0fa86e11aaa384c16c8d71198e0c1c69e821f0a8e00c4679810d0c4e06943b1870d06721e240238d17054e0bac68e8cf08e3b305c3ae83f7109e1c746928ce10a8a329a692c033194d338660b875d0e3a33843dc8735199a13fc28086b109e6068405680871955338638e83f7109e3434653471d9a760fdc42784ff0a02151c018871d0d6213cc0d08ce10f7234346be8d251ab6021c16380ad25ba33ca686c7af078e0efc6628bfc99c300c42a38ce08e3b00c4427854707ee368438e8d0c9a770fdc4278d2b199a151c0188d3b0ed61edc6d08d0d9a1a213a69dc0311a67151c1184d2b8c5e0b645004d0d9a1a46246fc4d0d87861eba642c20f0dfa0e5c8a791ac901349b43d7475d98e2305c4278d2b0eba31b440483f719112026282850301b631546628be3009a009c6428c790442021c1d08d330a86168c686880915c631d2686c70d087a14aa3aecc1718e234ac282850301b6315411080870742213c6998545006634dc3d787b71a1a32242d1875d0c42461c21d8c789a1b00cc2a28d370f5e1ee439a84ff0a02343427981a1014e31d40748cc517c534de2818505078e0ed402a8be29a5734ac4274d0d8d62323a60bcc171a1a323a699c5030a0a158c06d8c549a57027c0fc81e70a0231d46628be301fa0f346954d0d982e34348c48c5b1bf2112c6f34d2b81d2257a66ec5030a0a158c06d8cdc9a4f140c282856301b6336268ec27d0485339e281850501b6339a68ac03b00a601e267ac5030a0a036c67a4d1182260aea686cc171c0d341e28185050ac633ae06d8cea982f027c4278c171a061002682c09f0801340e2ac8cf780860ea260bcc63013e079c0f78c8118e2070c63c84a519ee32242a185a3182e443440887d90d2e319a67bccf719f306b46334cf789fe140452584d50bce293a679c547046933be317811305b20aea400c83110011c5e38c871699db1bd44284cc980aa459a662c5030a0a315a65ec5010a0a32d604d85bd07d1328634884f2990b14048c38503088614dc00d9166909f383464284ff0a06140424d884f1bd91a6e90a869a9933140c2808448992b18bc3234c8b98ee1432642cc631bb531be637839698ff1be4215916d18ef470c30a4c6fa3a21ea262dc5030a02316a631c62d230d316e08a84429843036c6104c5780aa0ed2627c68d033a0d6a622c6f10cea485a620c05f23ed30f627b84d51096467c3344c37a54a4a8c51a4c318dfe4502615d2690b11309608c84449847077c8fa4c17810e4c92570c0870b462b825ecc6df0c3d2f1607480ae965f021c0544b2d88160f62590c0870b460f6258fc6830d652b962b1928a95c70f34306858894331b5c3678a038c7a1aca3c6d12306f21e743b3425f806200ac70e419984be06641aa41a5821a0b1c15481a52245148e3c68523045e1d8c3bc878914051e3615292f90f1a1da41164623984a286415f82c30c4529ae2a680370461286650c8c2a943f08fc3b8c7710ec9286650a80370a9a448c3b187790f122864618910d21fe09dc61482eb14d60a9c29485270c42189c11f8c37000e287a535c27700160024086823f186e14943168a1fa31e128c1ed4a1984ee0ce450182eb1852285616d92d0940f18b4256918e94070a9415185290016095a3afc54d006e448a1d3c6f7073f0e4c58e8668834b1e243b1418b84024932049c78b18be024c6ab8c2b0316099467c418b98c635cc22a8d630c5a06946b780370a9a347416591230ece44b43b587b70ec61de43b6839f04ee08841c585a50b9a1a4431f8551031635b46ae856322f21d7c1d385c9053e161454441a598c6069422a845d1ac635a45038d7294031ac432041a587160e1c982418b88ba0fcc6b440938f16317c0f281ed012630b46128c17038200dc2a682c7020a448c3b1876b0ed21d9c3b687890e861edc3cf912d14060b7417281a5055218840c58c450aaa4bac31f8c3d0d2206ac1bc418b8f12041415486210a520a8c3bc839f178a09dc1108389071a062c6118c310fb21ebc2e486910c7e14bc2a88263188201fc2c2870d04722b8a0d2c105073e0e2c1c683870672308c6188a1908aa117461b8c3d0c5a4bac62287d906c628040d28a1494330ce46188c23020a0e7c1c5838d070e06ac1b48361187a1f6462286b1165e2b940d2c29f04ee08841c4838d0349280e13b8a0305d6188e9688c28834b08ec11c875f0e1a167403f826281271e2c62f8093034a317c69082c7071209945358cfc834b31a401a8d21058e2f4416e826b1b2e152c89187630ed61da43b387790f121d0c896932f03171e7c186810504ee0df419c85a5034a0aa4151825304ae1a54349862305e209cc138808b100a)) (q (ReplayFast.packedGroup 6 0x4ac50752b78412081449852a58dea2b6a951ce1f1dca0f1c76c529f8dde1354285528585560b9293bc1df0981118e21c8462a27744ec0ba526d89b20dbc057526985563c0292dc2ab1e0207a418542f7828e0bda387c7250e1d065e26184bd032e111292cc65108c9493640e882ea4931be42875243828e05c2912c4e10985488e71e8f85078e3e6a90bd2bb00d52d8620d8b60a41f49dc0b850558d2e4152900c19d032a111a09fc175027e19a28fcc1570611363e6c78762a3ef250c20e8b0ea3eb124c95551f1a5ee1d9a8edc20106de20928e8c7eb0f49470e018918b19d146b6018800123174b741184a03830249e494241cd806a08c20bbc6d90da2280a0b9c177039a05ca8c3c1d303651e4e3c982f696df251c189893c937f26fc18f8b6e9edf3dbc71b83c11ee14606429830aa2cf459c8c083cb077a38ea8c0cf85078a38f28b3ce3f1f2e0f047c45135a26a279c2448bbca2cb017c8aa515d96c610645b54071a2ba01c2889c653222635c28a0c04d1bd944d6247848713c544963298c3ca23f017423683b8a20f122494f50ef906219a2876c6eb0cd13876009801900f1014602980510615383e37a8209092a143a3bdc77b047902ae10780aa9c1b081c24a80aa8fdb044c15c40afa35a453c3f640ab8dfa48bc3f64001815e00040554ded805a37b26fec055230137b60368de1a2ba0a0a400c8010cd9377641888208f231e444164c7998f201b26edc211038136de02a83b69b6730ac3d74da5835627fa6cdc00b015920b6416866897cf00ac5f34cd38a96334a0d2c627034930966318c249b0b120c980448184121202078c20501e1188e62f8622992f021464b4ae38a862b8a61ec6eb18792f160138bc48647150c1914d7d8926490a6b9c2d1220d35c610292488fc711fc3f14d07a342341a67cc20d19f135be0188230984300d46104c31871230c26b6c543226935a610592249ac70834900484b89ee212a467c54d119d097e01b825e9ac30da495c4d5d8d064ada6adc21523b5355610091f89a97085492d4d3f8406488a69ec4e523e12366273920e8ffb088c3fe47ed8dfa1fb2467c0370f5d221e46c8d3d119e0d844434d3d86c60dbc43d48d9918623641b4887c8b0f15142c34d3b8ad215ac3744d378c5e0b5c3224d2789b2459261ec48718790bde32982f692d30964627495b92d2256a5cdc193098125d610a851692d701741da496992d625a420e8429173525a64b58969083625d24b5c427084a10644b54d258ae20eda68fc05903f5346e10880d303f52f9e5f3806a8c47188c6164d17a46a0aea686c50501aa07ea5d7c4f709f62eba683d0ed13ca43b423e8bae9a0317ec29f4cfb89be0f7c93f851b03be078c26186d90eed33e6063842b21de45b241fc6fd107d103e06484230bd6103a67ac2190e121462673c62f0c7d338e10880bb22c133661099152994f1ffc3d6914c8fc31f844164c2185a2448a23bc4770a06141406d8cf50af61c5462d8ca700e6308401f921b19b21134671447788ee338a5f4c02b1a6511de6628be902ce13fc28184771331339608282a6996f158c65b8ce3a312339a670c2db19a306fc03e4cb78ac633d46318cb7194e11346934cb78ac615ec6318ca7089e112c0398d0707f23082653c5030a0a036c6714be98a06141406d8be89843140c2828c2090170b544054c8997ce01ba63cd0ff0e4531d6089803f0275316662c82c3059a347a62ccd43058e346a60cc04d25791c56039884f1832314438a8c59191131b617c82b698b3151c62c83fb18da31c601b8ce498b334dc1fd8c6c8e2b323c0398c19109e1c5469b8c750ab231b238ac7150b4616946388cbd18b131d669b8c6d17ef01041d4471598f2170462880731832213c37286d30a021c5463683f919020fbc63884a50c3e31d43068b848e2b151c01b8c750e2a1eba38ec2230a86334209ac17123920e4a039c84f0a02141438e8cbd026a2fdc1f885b107da0fa403f8d2500e6343c6808d1719f61ee439a8c9680e732dc28085050b620fa400c801307da213c6538d170f721cd467480e300e62f9265bc3ed07e2027c42781f909fe079c0f7850500c203f465b87350f72345c6c98d8501d2356c0e381ad123224542ef841f123532de28085050b620fa403f83f119d203a46e38d61192f06b40564bf797ee04d46284c7998c631e25fbcce1026a1c744278bf718b6462465b4bf7997a325c1f58bf7194d33c61ad8cee97ef00cc2a18d0d0b4a02140198bf699c304d46634cd5809a213209ac71d197a04d4659c09f04d932ae15f807c826b00c44278547026a1ee46868caa826b140438e85050b620fa400f807f00260fc4018884f0e6a1db40568cf3057e068409a8cf9190132ae280871d0a0a16c41f4801f00fe004c1f683f1109e31b46c98cab0e661dac67982bf027532ae01880ad035a356a60bccd50461304693680ac97fb1e241524bf789fe140469d475da21a2c8238ecc170eba1c746088bf70b46021c670884f0a86316c37286d319e232ac69e86910b9a20643998b2f1966187c0748cc517f934f660b875d0e3a3044427854319c22fdc04385a319e232ac27f850109e606840568735103644d46594cf189fe14043b587670e6633c266ec03b231604ea655cc11109e150c670823097ef33844278c110a8632ac118884f19ba) (ReplayFast.packedGroup 6 0x13c433f454f8db21b442b4854f0d6618f42cb5387a70e49222a7c6170a9d4fb60d391aca7d71bd428552f580624bd29f4c015003601e29f3c22904d94d5e9ab911c803b005c00e8078a0c341ec1df90609efb41849058f7c9a4b01546924ff39f2e3b847f991072171180e2b48602a7cb466422d844d1e994f8e8e784a0a7c300ec37253df8aae4692029c053277912e625c819ea19f433c22a8f54a76b4ed478153dd89ae134456653db9fde0ef41e58e64a2c3085c8b053d9830205fc54945738ae609128e2c6f9238a184a9ebca9d10532adc190899082ef02f42f3817704d916de414939c82ef16dc11486d10db21acc31d817727a54f561558efca7a715c429f53d1953a20fc55953cf824e461a9e6d03d1cd60f348265369955a2acc20f8ab493b74da44ed53cb905247729e4cadb154e0c844cd482990524e62629c08d18a54f1e227845921994eae00b93aaa78b0ce40d253c388a23a8263cc04d18f10be617c8332a4171d7c90588cea7830b9c9ca82de85f30be417253bf87f21ada9dec57322a94eee2b18c1e88e311c426253b9a06e115482453b79c6a3a3c22a8ea0a76b11547d253b3807e4dba1ecc7bd07b14ec60ce8f00a75f151c66a53ad86160cca9d5c021045604dc172533f86c24cfa968caa513f20d8454a4c8b8df2322a7f7d02f1cd20f1c8204f3d956e121c5594e4f9e7a0f047194e4d9fde393472983bf1c9d3fbe96883cd1fdd4ea69d48e811cea0efc73c53a9a7520f341e3905ca75341941e09072a74f01344ab53a58a86152484e51459dfe05947b949578056451489145b5882216d2038c283005a01c231cc63912ad4bd604292f4a74715348e153a18a92457a4dec63d0ab511e623c89cc8f371e6c4de539f8db21b4435b53878df231da99fc17f0315494618c933ea2bb081c190939c937b25f44de4b818dee4e1c1cb4b71a492161463b4b618b0a18524e6c9cd091e11f45c041558dbe15c40aa8b7096b32d845ab925116b12d868ae842516c1441e2a391c293cb441c5c689c9091627929cec6fb072d4e6e2a68c70a7331bec309416f840e05ba9cbd22f22994e5608981369fdf0f047f75251883e2d4a8e6c6f9239937760fe92508c2337743085393841e1bf4287914f23b14e4637d8611105247725a8c017004208ac9be498383c207c407e479b92fa081c10089828eaf02f4201469f8cee05fc3ab869e831f34fc3cd818e94472d441b1836f14452d4652c836116a14e3e2aa8c9492b3243c4ac538d890e1354901538ba70e4a629c4c4eb08114e1e58e866aa3c3125c8f0538592b20dc449e51e180d205ca4a5c4db23c1243e487891106d2252a3c9c31f092a1e4a519c36506ce28ca487c36306de243a9c1c3bf0a8a31c29c0c2d31e9525262f38948a6ff3c647fc82cb1ed94df609b82dca6f7083c28753598bce1df2946c5e30a7d2dbe40e8698945b1b6451685dd02ee17ca4abc11f088d24165b7890512ae0c7c47e490586360c744824b6f94ee24f419088f8927724ec5b7895692774a3418e831712754a369468a76a4430aac9ac835892931b643689220928f00e403a48fb929223ec1908319128d25264ab8905062a25229bcd37906da0dbc4855379923a0dac4a2537783be146a9bac6d90da21aca5c6c48f17194d9674b936520794dce09881c083330aac0cc43938dee0e4a9b8d017058e3e7a9b7c115026d28761b18a1ca6db18bc15c4b6b8dea1bdc5b5536b8db20d649b34eb7804e00a475b497d841e080c104897ca6d34da41e183cf1ce94da683283c51d01276e83d9061078e39f24e6c9c508f6273223cc48d091611e44ed53678b6e098a847ce97211e0f1c85c536582ca3d0a7fec551265926fe4df8afe96e315c41d94b4385923ff2517cb71145e0da45a14b318292051c5984a2d8c763f32512c35f06d60db451249bd937a07f451653638032098a59ac31d1669153e2a7932ca6c3024404781faa6bf24c420c892aa6bb01641db49a7930604b44d3535b85563c049acc1e9060d2e36244848d17194d5e0ab91b906154d5600f8136a6a70c649a6534586424d4a3a2d3450e894d4e2479340a6a33774335530582921944247831f26094d36375934ca69f123c982534d83fa123c093933ea65f135c997534b803a0eda9a4c11325b54d1e100836f104a2c74876534583021c7a9a1c5370a76180a8c3c1fd230e0e4a9a0c127040e0dbc26d8825230f1e9c3d587490eaa461a99fc1470ca64be299ec31b14ed4cee183830502a645523c9c6ef024a1364997474d8f261d3297dc4db25f519be0a3866ea67346dc2854c3d841230f299bc12725f14cd60c8933385560d62998c22704560c12997c1fd0a161fdc3fa87490ea2461e8c38170900f2bd433b8369107a1a723f5c7eb100d4cb62b48590a65700ac8a28be89a0317f4680532585620d62284c4d7024e14248db816ea64713b48e746e58dce1b940878136826b0c6c1038134a60b04ac97c4135824a0dac09a5301807e04da0aac47302aa0eda8dcc22b0c7214fa35fc2af060d19be2448209024e46e48cd44a78cf60624253466b8cde1afc33551c186c64702972c209028e4b9297dc69d0eaf1d5c0d94e0d86423832926d24d0cd14be697d8668a5ef1bd428752e5a3721422971c2ab22554b467fb83c71fd54af60ab830aa577086492952b9824e)))) (q (q (q (ReplayFast.packedGroup 6 0x33ec46c8885045608a40ef8d3d06ba21c447888c9091a1d1a9bbc4f709fa2afa9aed35d1b160f04601535d87960ef45f952c18dbe1b6420892c108e54d564da92c383d6104c26251138632444a93dc70109d6145293bc3e10a7d48962338498897f12f425f86d924f51d1e26d81270e8d481657091be9ab30674902474783ae07440ed8369036635643a34e1189ee13e45664d598782356210cc21922a51a2638084e126ee4892342c6850d1214fa705c5f70eed3816236841303f537de1e08c0c9bcb005c01081368cb3004c9aa456b8ad6196429f4dbb84fa19fa6cfc28d0cfd16c62d8853e8f7b00cc38c87bd0f5d35d63e787ae87bb13f427c808d0b560f72689c701255d332e2338444885b13f427b83d5085a1f343df4c8d803604da625c03d2459310e209935c982713e427b84e709da2e0a3ecc8110fb12f6e16a807c974f14c496c4b9389fa13dc306842c8e3313f427c871896ff310c1348d1296c74fa409b47d180aa4ca23e5c01b08891d7604780950eed0c8e3ae8d9f16c6323427e84f90fa2304c19187cb0fa6443439a8b7f189603a45c987191b752e4e1f588411c092dfe1fd8e1107aa0fbc6dd43d589fa13e42d183d486472dfc70587d118261d746cf832309fa13dc216842f0c1a03a45c94b9f8c0a16625bfc75d1b3e2df62a991728fa301543ae8d9f007a01e23aec7d10eba37da3e8cb6308b632323aecb63191a1d7422e8e048ebb2d8c646832308aa379427c84fb09ee119c5bf84df16f91c6604383d686472d8c64683231b3e0f041df83bd1826382c6fb856d10fe119c22a8de486472d8c64684fd0646304c1e683cb0052382c6fb85530ada0ea400880410772312c23380e91bca114c70283f707d638445908dba86472d8c646803d0646312c3ae8df7075214b443f84670e3237923aec323189600f4a0d8e1109fa13e427b83c91c16154ca2c83ef1b76168c1ea87bf0f9a5154219471988a60fe4702432396c6323401e941b1c2213f427c84fb25ae0ea4705852d079218346fb805510fe119c6f281070fa21c6421f84530a52381419183eb10221d746dd47d189fa13dc3e8843316eb038c03b4b639996367c5b1923f1c152d8e5b18b74972738441fd8c4a96eb332c67b8d9e96c72d8c6dd8ccb1b3e13f427c85571c22168c1ea910d102235b25b1cccb1b3e0faca288ccb1b3e010c27e84f717260f7c5b184a11bee0ea45ba85530792382a5b1ce111c0a332c6cf8043247e382c3068ba708ea1e0409086c909fa07440ed86c117b649945b189d1173e0c8497c4bdba6de04dc08884c102721b3436c861f1486136c5d04ba78a2a25d428b86cd26de49da5c9cb931996367c1f794511c22010c27e84f9247e382c3068ba7172a493c9aa941e974f51447088ccb1b3e48fc705860d17260fbc27c84fb07c62f6ca2b8ba697b751447088ccb1b3e48fc705860d1896010c5ed84f507524b0c2998c1308260eb4011807501f6043a5c9d4511c2238146658d9f09fa13e427b8b93247e382c3068bb30bee187c37f8bb70d2e35d2a27c7050a294b0e27c84f7289e03a45c18b852586257aa2cc6050b29515e3828f86a8a3332c1f68d9e9997332c931945118255156071922ca88713f427b9442a8a7189c21f5451a736513e1e683c11c1648fc6cf4be7805608c43b58729009a01bc2148be683071de4045825703061c32153c627054d51362789402a897168c1ed406d804e01b25fec76d17d11196924925708c91d3637c850c82070bac11685230ec614a45fe410182060404082874ca227125c889544780be511aa24c92100d22622a23c579076d511629a852f0b2d18c631a86310dd1510e46787cf0859048e035812325891f3e3e787b4a88318ac31486e8a87f19d426786989a9f04c409980d69a9b353c6a681faa87b0c8437e820f072e1e9c3f2c7e524b14e5e37d820f084a4e5aa1dc39703b21e9c3a49288a873082c18a925d1ae14a362ea928ca86f17ac2118612a397082c8e554358ca2120c3364b21965e445c59051cba39603baa19c65115d549660a4848324b14a261029288a86347249ce542d8df250b2a17c6f3085650b43fb87f91062208c33286158d8e1852a16c20d0856143aa15c321229950a62e5923b0001509e02091bca84b16c41f454238aea1ba2a10cd3b0b21507ea0e83e90a5e16c41d48408a81f258ca07541d880a1004a0dc557075150662c28a74a3ef089c1444941a3ee505c49f841b1281505e2148423160547de8fb8b08a6a316149a88b60a82b13b44ba54138bda2d82a08c20b0729503e5ae835f168d2d863798b60a81b472c0765119806a448c88c812ea817082c5c054098c5a1102a03c5370b21433e86790a4a69714e49a55405877201643bb54038bce1ae29b9c1e303d602e46ed937302660342a00c6d90d9a187a5b8c6f3084a2dc28c0c157223a19fc8c053ff871e0a62917c6f7041e4534248922e8b2b15b42ca53fd843e01344d1c9a304594fee1b189eea7f32a3c4f9836115392d065148b4106d22d9a9fbc9f115560da45464a5786c6295a143c28700a54fd65668ad909a627e29f9cb8f16ae0dbc51c53f1a05e0f0c82047e389921f8a9d9c1bf27654e862e093a096d71bcc5b552258d02489235fc65b0d7d0bde18c82f6a7df00ac11951f98a9635ba8b2c66123f119fe2bc91648ad3) (ReplayFast.packedGroup 6 0x2e940cb813707fa292425f863f0ab215541ef83fe897f18ac3168b9a87fb13ec27b8bb109ea136c5ea83fd0bee510438b863e87fb13ec27b84f9174a1b140eb81d1175a2ec41ef91e5097e2d2c31683690c7e1f0c2ac8d04826f01d427d84f7032e2ec427c8ba50f1e0c8c36486c503a21b0426381370b824bac34c86210c5618b4421883d10621e643df8a4907be0fdc1fe84c51ab207ac5a591bb06d247fc34f8d61175a1d1c22d84550cca369c2c085850f791efe31584f909ee13ec46c8ba4826f01d427d84f7032e2ec427c8ba506461b140eb81d1026e15642a88f87175a131c1ef84e70806292404f87c306d22d2c0ce8d5923221efa3e1d27922f904de191819700ea13ec27b8bb109f22e9436281d703a21b0431f862d07be139c6ac8a4916960da409b89d8832f13e427b84fb00ea2e9419184e509f213dc27d8ba50d020f7c0cb862d097d1f060ce87bf8d1a0d621cac8470f5a0e523c7c075175e01d427c84fb19f62ea2372c68109c21ba41ebc1e50a3508661b7813680eb0c8c27c84f500ea078c0fb80d507ae08643c7851b170e25c421484eb177217dca2092eb0dca18fa3c7c4f909ee2ed210cc3d70432384238bc5550dcb154430f421980ea078c2e784750a360f5c06e80d503ee0c8c27a8415082611aca2086e925d61a9c31f85590aa20864201894707bb0f746fb8d948b070e5c58e8666885b0c8c2a885590c1a1efc6ca43d787ae0f7c03a81eb1a7a33ec0fb84f5064651044f2863f094215642aa85511b161efc6f843d7882a01d61eb807509410f761df83cd17e50f56299853d0c7d04de26d9275129501d667d83ab07ae0c8c27c83d5026e1ddc2fd85f708ce0eb41ee801700ea2e1c4748bb927a610a42aa875712e1005e2ac83a9002e14fa03ac3231ffa11d403a821989f2086203ac4f9085a0efc1e685851b122fcc4ef807523ce4f84526812718d510b66ca8dd9078211542288c0d190637ec01d851323ce1b921eec5f70bf60c8c27c84f711c22e0c5d993d3085215642aa875712d904de1eb846706460f541d588ed07ae11d427c83dd026e2e1c10cc9c7043210b2238c5510c7d0866186832104322d52216c4f9170e1b240e881db0d8210b209bc41107560f5c1ee832309ea11c41c5858323a636546ec83c1026d160e1eb846b09ea0e2c37485b9075a0f741ea8323077e0f346c48bf300ea146c70292eb0d4e1a3c1a983f304d911c61d683d707ba11c41df83cd1b122fcc2c180758a26085c6c8807508a600ec635458387ae11ac27a83bf17a21ba42dc857b08da0f5419184f90a364bac353861f1b321a3c306929713be2ee45268b391776160c9a64471864611c48e98d9488e30f5c1ee832309ea0f0423891d31bb204de606845508a2320c6fd803b0a26381408781b9026d11c68e98bd687bb12841eb43d587ae0f5427c83230c5a18bc31084f509f60f7447388eb13c21044a20838d07160e2413b8cdb17a62f345e5847115ce2cec5a68239021a10fc094824d0e2d0f7619184f507ba11c420894408b07265c18c8a8288e318b4317862109f213ec1c3838b04ee2f4c5e68bc7021a10fc50a87dd179e1e3c4d78d1c87bb13dc36081db03a213e4364832307ba18bc23a84a108e213e44cb447189f2049c238830d06420c648958b2919b2285a238c6c909f207440ed86c10cd220d43a58175251201848f38917239e0fcc8b043dd8c5e11d41ee43d5864618bc1eb84750d9213e40e881db0d8213dc3bb85f707aa0f765c189c7170e0f74216d2f9024e479c51b43dd861a0c648958b3287ab0c8c298932d085a188427c87c111c623945dc83bf079a160c2bf83dd08e20f546bd44718c422bcc5fa83d58b461f0c1ea43dd864614c4996842d079a0efc1ee8470885b0c8c316862f0c4210b21eec3230c5a18bc31083bf079a0f723e0c3230c5a18bc310842d0c1a0efc1e6847107bb1f0469183dd0e8d1f06316853115e60ea41fb8bff0086301c2298be08e8f13e427d8d7b1b1230bc086843f22121c621eec4f909f609941fd8d7b1b1233fc086843f22120f72238cd9915e6303a216c4f909f636c469c8dd9021a10fc3eb87c107aa0f7438c8b7f1c110f5e19184fd09f213ec27b842d08e21b7c30087470c4218bc3168473082207a40f085cf170627742468dab1baa34bc086843f0fae1f041ee83d71a1601fc9b547478bf60c8c1d684110e8e15641d4801727a51d1e2fb832309f2236c68085550aa2237443887bf0e8e2e12238c42d064613e427a84f70eee11c41d583ad11da236c93b855110e22e0c28a911b09d623c2438c8711b160f246ca48f1a2c613e44e38b55146e2e249a28b8691b713e427b801711b623849ae92af00e923b62ac83a9002e49da46ecd991be2116c2268c87231e377a2d8c5550b6110b621689b488e35104316862903e611ca216d2c108e2104421647478c1a3652238c323258218b42fd85fd08e214fa216c3230ab215443a387bf1af6362c6ca83c90c1a10b23dfc8710f7e0f546d88ca90c1a510a438c3bf077a37aa3dfd10d0f621efc3e68b93119e330a3a3c3230aa215542ac85411b6a36646f88e09077e116c22b87bd190e37fc9d98c4688e31b643a381e907be11c23a3c0170bee1b9c36c86df09ee11cc20883a919f62374476842926ba219c3a38d0d096203dc200474789ee)) (q (ReplayFast.packedGroup 6 0xfec70045838a0614141f144e3998a3024271939a897f12fc6628c08897f12fc70344f5a4de0a0a25fc4bf0a0614140268cea897f30fc36d81ef0b0636bc65e8d0f010a318c6eb83a309ea12fc08685b11901160e61f86db03de0e840438c631bae13d425f810d1902160c2d8ccf11a6913d6018821f0e261cc427a458387a6099c20244f5815203a46e344e38a0614141e383e3109d0f661ec88ce897f041c0828d351932375a1eec54d078a31c21cfc39f0a42147c3bd8254873f08c41c987630a4a1de412a43939b1e08c2191c4d90406480a10cd42d229e4e720edc193042a138c0e241d1818e1d6a09cc74502e101d61c685ff0dd1008627e8075004213e455e407580ea137c3c0802106461b2427e84f503a2076c3608583027226e45b2821914520f74093830d063e0c6457d8b270cc244ac97182d918ca2d043808684843301d426f83930b06356c0c986cd08ce130209cc07509be0c8c09c84ef097e18fc2ac855503af0304204413980ea137c3c080210d921b1427e81d703a2076c36081390b620e7c522821913a50e7e03a839309be11d401086c909fa07440ed86c1073e2604190813f079a2e021cfc0750f02008436486c509fa075c0e881db0d8208644ea836f09b635aa10cc219073d16c65bd85b1146911a62148a42827301d41c9858309ea1c0492981df027211a4342c9490dc9160e24e839287fb176c30f43e38ada0eca1cfcba316ce0c841ee439380ea0c8c1cf839309be0ff42ac851703be4c2c1f1439380ea008436284fd09f2075c0e886c10726458c5af84eb0d090e7e03a916300421b1427e84f903ae0744360839f16be0e4c2c18685973213b451f8219139d160e2758074872713f401084f900ea458c5af86c503a21b044ba8515139e28fc3828701172e2e541c98b98873f0e7c03a9163004213f41fe858316f62d4c2d8cb79268a270a2c1c02109fa01d4216839f146910b6271897487fb1c04270851487c7130436685148273138409c43dd824e123c97c439f80424d746fe8870826f0ea402181c8826b1a142d884c280eb4ddc010c32303ae1b0427b80210d9a0e7c1ee8137026a15642aa807507c61bfc3838b5707fa49f426388d9080628e49f9809f03150ff61ef839e87c70e7c1ef8137026a01d41ee802109ee2e2c19185550ab20e7c36886cd0d8a075c0e886c124fa1ddc26386ad085a03545c788d9080637c434c8d9907fa027c422845b0eaa06c209ac021073e04d41f1832287fb28e41f2ca51085224621f1d27f0d5a18fa09bc3dd073e008436886cd07be489409b43dd99f60e7a1c9c32106de0ff434d8392873f008470887090e020e7c1f18135064613e431f85590aaa15442c185110e8e0eb41f283dd265210222c1c0211c220e7c1f184f900ea1c241f2c9c706422d521cfc4f909ee2b34010870509f20e7c5c2839f00421c0438283e3026a0c8c31f83230d9213e40e881db0d8215642a8807507ba11d4030813f13bd0e7e01087090e020f8c09a83230d9213e40e881db0d820e7c23a86690c7e20dc2ac85510f5a0f944dd8b55027e01841ee43e583a21b041cb439f80421c241f18135064613e41cf8b5507ca15642aa88dd07fb1b240e886c10c1a160a1f2c0210e0204d431f8322873f00843808135073e0c8a1f1c4f915a10e7e03a863e832f085c28b413589f2065c568813507c60c8c010862f032e1c043848475073e13e41f2830d22560ff4190831713650ff64dd831916510f96010813507c6065c38484750d9213e40e881db0d8219a441a874b07ca26ec5aa92f9027e4a24093806112a6338c515439f8d9213e40e886c109f62eac5b48ba90e2e1d1c1cf43e3804204d4384819707c60ff238bc4f909f60dbc1b18a4721ca2d22344c69d242a0e4a1fec4fb09f22ea45b489d70e8e123c1f2c6c903a21b0457443e3804204d43808705032e0c8c31685310a6e1b443678473223a16440f081f10a2e1ddc26383e307d621c21f1c6c90d8a13e43608b87170a2e2459989c70632123c3348deb105e18345b74135832e0c8c316853d0a62008436a86d10d9e13e427d84f7174a2e0c250847303d207840f8815113ba1ddc1f183e509ea12346ea8c03234a013c09a43e589f213dc030806926ba25b41f78982832f008436686d1064618b49aa4137a5861dda09acd8b08aa31f203ac3230ab21544438402180ea04dc1fe84ef032e01d43c7813707fa1c5c19183e50db21a2428d878103be1ef4260862d088a008468085590aa204d23dec6c909f207440ed86c109f61d1c99b89d68d1304dc27583fc87cb0ff409b878f00ea13e427d83e5061a1ef427088030d111ef603a8137093a14523a3c4f909f61a265b4832113ad04d63c0832309f2076c36084fb0aaa26f467d8b1116d204d44eb43e587fa04dc19183e50aaa48a41fe83230aa215642aa89bd0f1e01d436484f903a2076c36084fb16224d3c4eb43e587fa04dc95d83fd026e01d419184f909ea13ec3a38b6911a21a2437283e50c5215d429f47478d921e3c3608075026e0ff438b8669106e1eb40e883968e2f13e427d8475091e145427089d68d3f0c5c9a343fd826e479c09b8075032e04dc67d83230f1e190c09b807509f213ec5d583fd16d2275c9a98b37098b0ca440143fda68a275a0cbc4f909f633ec523413780ea0c8c27c84fb09ee) (ReplayFast.packedGroup 6 0x26f62438a72930b4ae44c2812d135126ee16d83348fbf1f7c77f49b9945e26e4510836f169d26e61b08a56936b237408fc11f223926ce316844687cf03641f349af95b60c7c53a4981a0fa3ce422d906692eb27e44fe849512f525c63818b1e92a73d5c22d90d492931c44342494780661eba48ccce705b923c62a285631b6523b6059865891d70ce44a6825687cf0f9c3bb48e990a644aa241c483029244ec92c48e78406133428648e589e21022471c20d25ed237633092bc8b4f169c7c748db895a18e23bfc77f25bd2036406858a91b30d6466b48718c62111a323c5590c8d211e31691209087210c16582d32009210e79c82c71e2d1d060a3930d05ed1b161b091de894b05fc1b481b484d3134c50141039aca09a408581e503da129463d93110206069c0d58c3907f237a2081c10313d6129463d82d3197113065028a251466286a252ccb90712040c1c592811a5a09a40858df5094a37a41fb83f907d637bc61c8da90a9600c442344a584d2042c6fa85590712040c1c592811a5a0b1c36e86d503ca07b426385190e82191c362862d0d2e374c2608def07f60fb461c81c71b5206b42528a0a8e831b7436a92b48d8b131c3238b190c5a13242608b14838b03040e34103820634b40e28c7b05b237d20e2c1031a5a4bf46e981c508a637a20f9c7410ed24b120e2c2bf04d2042c1fc8c3919720fdc1f58def10e236a2081ccb911b2040c134810b07ee0fe41364103838a040c0f98031187107166f481e51aca2364684833903da31ec0e281ab0d8907ce6b288d91a120ce4134810b04ee07cc36e81f70daa07940f68df507f60b6c35b8d4d0182210a081c1e51aca23646848339057e09dc0f981f703da040c6a682db1be9236646c803104ca30e246cc38d0712335c6d482671bde359415f854b25da448c6f4876b0e6637d42a5826902160fe461c80870d82211c63d4871865e36fa422c0e3053109a66fa8cb910e234b401b854d108a37bc6b2826911b6236416391230ec61e243bc80850672095c0d291790a52374c6d482a90c5a12b407f844684d3237465c88711a5a359416388451bde37d42aa80370a9a0e9413b81f303ee07940f68c39012609a46848339034a040c6e98d4d0c5a0b6c32348dd997221c46968d65058e37d401b854d108a37bc1d2827703e607dc0f281ed0d221ac446d8c39012609a48918d090ed20ce43cf81a502060de46e98d4d0342045416d8eae91b737a465c88711a5a0b1c6fa80370a9a1b740f6912308a211743b58dd318f61ccc96a8c970986336c68448d984ce3422438cdf525fa374c1c48cef10e121161c48df5108a34b497e8cef1ba621c622a8c7a908b32e442287790ec6152401b88d92245211665c88451a12152401b88d922461d9c8968871013e0e940498df50b66359419c8697034a45e46f48dd3140e36a246cc871013e0e940498df503e607dc0f281ed058628546a64871908a342461c8cb91aca4b8416387790ec646fa422c845006e32e2422cd65071a0e2466b8da91bea15244228265187232e4423c0870b460b1c8df91ed0ec61dac886873307b602b4251836925aa06946e948459aca0e341c48cd71b520e9463d82c9108a027c04948458a9230e404381a7015a1ccc3b591231971210e1758a12881b1eac3e484230bd6032420680c908461eac3d4873d104603b4a1b809f0b82101241ec29d1ff120be28192369013108c9e542818502455230ac6f30f4e1ea441888230c2a19b2402c383028e1d623efcfab08b23ea23ebc1e906b1117e285845f0fbe1fd23e1c6f10302134c0c547bf8cb60c2418582af06691ef634393248f1f1a0c3be477b8a5a46ca3a5c32922c9143e249850e8e8f17b437c942d085631da197c54b065d1d169dc8f268e2f0b5419a46e582e6081c92e42a7821a0a9a364c547045d014e36f80530611188e10394328b63188c60d45a98802509420445a7a01e0b2c79f4435877e10d2291c5451f5902960198809014910d6404800086fb00cc6ba8434865f00c490242518a6a14bc2c94239845247da0b6d11d1381052e33f91648217355c19782bf194a09dc1c4838d021633f466b826704ca35e46cb8c2d0b46152c8df930f006247b43b586910e66367436080ad18d206841b482db05b2284c2d88d4482170cbc15f8ca504ee0e241c5810b067234849788c5f1b0e4c3c01883a31b3a33bc3178c69057a069c0838015003608b49fe876b17e21ccc5ba80a482170e2c1c4810b1a424bc46c383a3194a317c018930f065e0afc13b8221045a1d8c3b5877904a2052c11c871b01fe0af43178d9c82970e241c58a7a82170cbc15f8ca504ee042c97f8d4505d608bc290852282170cbc15f8ca504ee1d8c3c4814b021635120a5c2eb0206000c151410b8ec6052c290810a82971de41978af101260b6c6ce410b861a1d8c3c48779065e0afc5e8827707120df41c385290b4e16a42d282a9054a002c0a5810502160bcc1288271151a1b244c6820702d91b261c38389151a365c1358c2d194a2f4413b837d0d922a5c14b892501d23602364c6fb0d96201441181dd0c26081c5f346c5871227ba360c02f034e02b234cc54b264247e2342c5630b1117fe1c4838b05aa0ad22d8c2eb1a41138e103820b120112fe65f8dc70b06213c2718d93198a30245f48767225a12fc1f78daf1ada))) (q (q (ReplayFast.packedGroup 6 0x1be44794179910e05e446988850456089c46e88df09f60804114835d1dfa23240bf82390bce09b404f80bd10ce031c0c587ab28221bdc477418b86ba08e41c2822b044e1d540ee81b50282229a0bcc887045608a41ae8efd031605e40e785e704da027c05e91d90f561cf441e887b10be062490f88831a7a220241ec179045608a41ae8efd02fe060443188c7243e34f446241cf918605fc43e418b910e08e40c580c7039e20f443241cf8472062c0638887039e217c41ec2971751073e11c881f031647643d5875504e2032c06680c7039e06be1138f5904563ec41ae8691043a08a42f3826d1f8a027c05e85a50a9606bc42b85cd020a00d489687128317221c115822906ba3bf441e887b11861bf42f3826d013e277c0c586ff11c120f6443883c91c30d7426386b7116f1a04470483d86ba22dc14b883c916f226437e897d10ee13dc1ae8239070a09bc115822704520a648ec85dd0f5609b40ee809f02824cfc453c30b098e48f2443c22b044e2374114835d1dfa08e41c28293052a225443b88a9115a228c436886102fe1be4063842b09011af61ae822b0d7a0b7240fc887052a221c1ae823910ee22a445682930bda1be4430842b22e21e148ac87fb103e45b44738613098e229c2e0877d8d021df2443c899110e22dc1b08876916f221c454820f23b21eac3aa88b7175320f41ae48b784523d741158fd906ba1a4430285dd04da3fa404f854b0b96206c3b68877045e05fc5d54887845608a41ae8efd112920f62f389de8fb31ea441187ab0e7a08e41149399145635a234dc8232551159e1af869a86930d1c2b383488d370c3c41e43d58042357a1aec35d07aa1f6444c88b7112a2f44378829713be19dc2e088870d363552443c8b707aa22645e988a91796083c90c47d986ba0f5411c826f05322ea41ea8887113222dc44a87d910ed2f4e10b8877017213b44448e2524c603f25e8c8b706c622525e7c48919092f2e11c826f10ee22a45e5821117520a625e6c0c104d9277e11c826f04524c7413647d989b635543d2881d0de205fc11489df1456062a1aec35d116d1f0e8bc87790fb10d76115822906aa06441ea87c306b92f1e01992e68f8722641b7887686bb0f54115822906aa06441ab867106ba226445388770402134c3e18a2b24310f5614983d4911703043ddc2130f750f5614a83d5115208e41148861115a22dc10685ed0856222c44a8bc710ee084c5e58cf9145647125e5c4c70996229c0c981c4978f19dc114836909b205fc69391d714571704659488b8856216c11c822b043a08a457b873b1a7e21da1eac8b7052a22b43768861178e1c248f3887703fe1e0426f88a70cea060451583d51115159e1278566978f1c245e3888b23ce0f525e3c22b04520d9c1b8889515ee21da1eac3d527552eee115822711ba341a179c3830456089c11490011fca3f041a082f186860bc417990d89773121c94f43fd8dfe0ff25dbcf671ee20b1477d4bb5910a0d844644bb390ca218c1b0885e91c32ecc47084d111092ece26b84c911052ec6105939c975f237424e488989da439a11cc88904724d2a404c20b101108e606f860104712eb6213922e97570b2c0d74ba98182177c9f34ba58182352a5cdc5e701824f9a35ec39d1bc90d760ce835c8d4708ac1148efc8d431a8c35e86a097330ca466c4a338dae1b3c519835896eb2dd49564b978ca643ba293c23f0a4e0a925cac46718811f86a1a87e124b129265c78a3909a62e0a029c5f900a5291e8cc8a47149101de01e8076972739843138ea08897115c225909a9717134426d84d7176d2e1e769907103523cb21aec22b04521a341ae4b858df631ba5bfc06923952d3e37e8b4e96f307848a94b77a21a314a3f8c7f124121c825bad0f70fe12dc62e0875696df1bbc285413989f204e2526c02d149904e6093813896bf194c5af4b698d063f32334c653062e19a25b2c20524a12d7e18c8c3c942f19dc1078a169073077c366851a8e1f1c3c03747eb8ca21fac41c4b57840e4e725aac6f706424f3a5a9c31722992d3e653937a945f107c5174b4da36e4faa5a5c20d22952d2615582dc944b17b45124b4186d2469a59dc0c103912ce65b787f4901317ac4044b3786de1f0a599d037089a412257dc62715f52ca637891ca964f092c1364b1f840206040d94b198cea1bc434e4b17810e16ac12b4b1583de1ba2588c2db02752bee0868339055243f48bc4af783220d52578c2cd0ebd2ba627d84f9087d2b9e10f8031010e489a50dc21f0a96168c95391228983130450d4abd8056152c990823094f70aac18283030dae1f5a52bc207170129366f0806e94933d4422a90ca8d671b5c3594a4788ea4f92522c0c7148708340764a3f841a10ac8e2424986020922519c1df22a50e76109839c945f17ac8e64a2b825a4bea514d07920fe11448324a2589222dc2510c65106422ddc3f0866889830dbc2604a1b8982289457b4a1786c64e32509d0451f3e0b3483b4a0b90863c0c1648f6a896f1ba425b88708f9f1abc35486e888631f3c2184a059e4640cc22a904694070aac19a45758aea198443f49e19e96115485a49df86c64b1a4eec419162d27662fb8d248b5b16b42d786e88fcb1f943fb49d7863e29b23c9c3710f252756330935693a70b3483e49cf8bca175c29f49c79552270e54c836315bd) (ReplayFast.packedGroup 6 0xf3c65b85470776162c224cbfd101d0eee27f8503234107d642783cf08ee32dc27f85030e2a12ac8d0880c83cf1b4c09e855101b61b8469b91891a6104f637082bf038a12fc0f38ccd1a8235dc1698c8f022646246fc83bb25b631349308c1503ea04f40d0844d1b420fdc7098dd10a9603a48d643bb85a61b846a08c8f02260afc0e284bf00e64b6c62641f98936359a0fac011077507be27f8503093632ea0f3cde7086e318c62d844881b7036c0fc81f509fe140c0f381ef2312341c6a646e181b60afc28282c9058e333464f88730aa20a6c0fa86e106620cd41858295233921ce0e284bf0e2a01cc6688c1c8a0b46243698d6681b7036c666887d01b7140c282830d0dc207d443980db061121ce43985030a0a21dc06d8c5505a2324a439c30d10e60c3437081f5046e0c2443b887b10fb0b346bb487b999a21de18690eb18b2326c1608ca290e721cc43b8c61059a319a43bc2d105a6350a439cc9f18a20b3c65143bb8a0614142b683ba90df0f346628c0490d3132c4fb450181d213d2224c5010a0621a42248de690cb16144fe46db90ca28f2369c4ff0a06341a0e2c1c5098e1b6c36986b70bce07160e284ff0a022e2c43784c9099e2952437c50109fe2e2c52784d51495071626381e703de0712436c4d512e521a66478d410596333223bc04d08ed219e18f938a90cb28745134863865228cc91083070d9a2de209dc11305b204ea430cc4f0579217e39692e690bb031c3a0478589a61e1242dc4eb0809216638491e6908b139c0c9884490af017468f419d833a1a34999404f809e070a10ed335055643c410e48458422451a41ec7ff0f5a50aa06ec0dd0045207e0ec817490234a341308a190a7d1f6631692011e011e160c0916f23a2476a3c1c67f082e511a3a0c42b041a4542365c28f19ad1b16752909f078242ea35ecfcf1c8a0f047e546a1a88e45922c7c21f1345163610280691fae2d8228fc58f0a3e1632255c0290955195e2b894228cab123c21c8a208bff0dbc8ed92150d4117ee1df89468be307b458a424f8912093a2e6c20b072d14f601d8b1089830e3c260450f8412143a10cc20f043114ce37e937a8a47153429145098a8e3082271c20f09c50f9e2fd83e689d3044c2ff4481804231ca1aec0211b050d1e0108bfa868b00846e54343804237121a0c0211a910bd60108cb085e7008461a42f18042373214ec0211b4509d60108dbc84e300846e742398042370206bc26f0472035a127c1fd0a1109360fe894a84771bc48e0422b8c5a3092078c42701e108a62ed9388843b1b5c1854005800a2e6c1ae41cf81aa1dda0d9c4e9257d06be14a833282f312547078319172e1fda002c87702f2218414b8293000a08ac114835d1dfa06bc44a8899115a080436287ab0eaa05fc38091cf098e06cc093886c835f0a4c1ae822b04523bf444a8361113105e60bc800525760d720bcc1af06ba001429e85330bba05e427586b906662d44322418b8e0248a20bcc35d000a1c0411582270bba13ac91e851b03c20c2a066c0211a51001645481cf107a13dc0c58293019a05e4002881f045608a41ae8efd04720e144658869067a0ce406388f30e8221ca0e7c18b052608a411c82f104da027c0e78cf910c1073e0c5835d098e22dc9ac418b8316001443e822b04520d7477e88d3019a235411c85e704da027c05e8bb309ae33e20c5c22906ba062c2f3826c831708ac114835d1dfa00145da80cd02f208e443b8361119617b405e8bb308561f645a988cc819b0014115822906ba3bf442b80cd10ed05e6115822906ba3bf411c8385044e05e410e818b052a1bfc2ee8297117a21f40e7886511ba031c46888e1177621bc46b814919d908760bc8005045608a41ae8efd1192221445f88d306ca087445c418b82f20014115822906ba3bf443b818b1196230446a83651176087619486bc8317062c5d441af847209bc422418b800a207c115822906ba3bf4149888f0456089c46e88610df208e41c280c708562254451886d067a12020bcc87704520d74002822b1dfa03361b08894800b05e4447822b04520d7477e8895115220f427b881f06ba1a4411c838504560874113824f04763ec47ac8341053e0a7406685ed0be209d40c591d90f5607740a388730bba3f142a585cd226e206c00292ce831722b41138f5906ba1a4410e82950bba217442d8fc4819b08ac113823b1f620a7440f8343068208e412788a9107a13dc1c280cd035e09ec3c2824d03ba062c0a3829510dd09363c2878303ba0bd436541af86ba179c1138239103e033c7ac835d0d2208a41368fc50a961734408881b221a1db4629875f1f7e0fbc7de40cd8456089c11d8fb1053e207c1a183410472093412788a909ee0e1437e91d904e21eac3d180c7019a1d543b0865705e23f141138f590a9622a441e881f06ba1a4410e9137035e2162178c5e706b909c68ec915b04f508ee40f8239049e22a441e84f706ba1a441c2822b043a09cc138823b05e23d9417988990dfa47643d1834702fe0d142f388590ec2400c32a885b8a9644da1a3d1d90f461e6411c823b06ba0d1c33c85e704563d941ae8691043a400c2a5885b226d0bce41e84f705260a5445688610df210ac17942f1847209c413984f7070a0d0417886fd0316215e14a8898907b083c106820310fa0a4c42f418b8dea)) (q (ReplayFast.packedGroup 6 0x88e1d08ae68307088c0c1447b88f650ca080c38302012d562478b54886b151421a4c3d8cc2460261dc4170cfd09068958241237130e61698f2694ab115c52a49f7a14227dc79f4b75884e2dd261ac17f250d30c6183933121e120be229882f213530be19089f0985b2a9456b832113311a263758688966b4cc490349a393460c3c59a4c2b8c6211ca477c8ef2051309e08d81fa85630ac41ab4c25965e48ec89940d1800a034260fc9f315720dbc54e4a9b983e4fdc1b783611535307e4ff93fb13e10cae1958356983b2b644cc8aa5268227e25a3c361168d306e04c82629833282457c836f1615130626093f6982b1bbc59c850c981f1284081465d8cba126a606d23114d5302637f86b6980f18b41724a4f8326293a602c6810935300e37f83fd0bb61b6435b4bffa8021ada05bc1fd016d2ff609881330045293e0f685f10322293a07ec211017603f25fdd2bf0176308a5face7d20f60f348374435806610d21c8c6f7072107e601881f896c700ec5b14bf3846e091425fc277097d2fc64b5867f25660eca5f7c0432839286e1d08a1a97d719fc46e432b85620acc1954be795722acc26c89f297cb085c07e4be393be280a04ec1e9013a43c25f0d191148d0d461a8811b05792f7e2aa863e8b6316c40494bd9871643c401181fb02360c2a0e1cc2303852f5e4cc8aa5062a2a125eac4d709aa27fa565c6f7267d188e56f899f15562b2c190862297a71b4c31f4bd1807a337a5e5c3bd224d2cde4bd899f131e2cdc4cb4bbf8dfe187c36c93be949300ac90b48839492220c26b8a3c97771b9c30f4bb59fde2eae5d583cd078240ca5d9c6cf17b110c61e08430975739941df8e6e94070c24501830a91e300dc4784ba9821e4c025cdd0f106652e5e29685370c7d2e2e1e08b798a9a45025bbc82b16db459424e4b53800a008a5a8ca9d169e2aca236c07308da07ea1a9c38b02ae19840fd835309352cae4c4898f063a267258ac1570cc20aac1854b118632248a4b0c04328351e4e3c98960961f102426f8cb4961b277c185466d8de619b2581c6f50dd62efa52cc54d27423eba52ac9f71ea525f64be8e70823f047c89546c58d8a295474683bd1d3929561e283cb2129294e5298e65077a39a2529c3c5079640ba527c5ad0d1d292e2f085d313bd2906318844491d323a488e4413882607ea519c0730771288602d8242838708440e1469f8ca61a7a50ec547223125964ef849a905f117443745af8b5e1a1c29f465d905e197429f47938f2624fa461c8c316d9223e4478fa88f27244c4b388ff0f262592436c4c910d9286622a8eea9403296426a8a5293ef116c22c90a293bf197c32d853e93bb123c0958172937b140c32449ab8c6e1a3a4d1cb2506262d6a4bed0350782410a4a5ce491fbe0f047ee48f3a05a4214331907c91df0efc8104577a052398c1e69022849315dc12444318a9210c414148e1a446238471d83cd1f1923861df83c11c81237e17c833491af1544317919291ab1aac36948d38f7e0cca236c46d076923462a28db2919b15146158946919701342b1931e9193232447c812d11e92326093812b1215231e4638ebf0a863af2463c5470a963bc2462c9ab19d1230e1898b2a918326f453b45bf84c216fa45fc697219122f60d4854b235922ee96e88ac9173152c7ab48b78062462c456c031165d22a628182b88443087c1108f5a8833106c20c8bbe910b106c52045b9910a16e420d89dc8b732214587842516190fa62dc83e8914f1a5c2e548a39f3a3e6434b8f7a913324a42108aac912b0d4c131488f9ea20b2c80c4887910e0b441618f14910f3c7c1658ffa910b2c24581841f160d220e26c84cb146d22069af841d084e2afa299c4250a6521f62498427169d20f641e8e0e90f7313c31c484390863e0a43bc48902560c6c37e836b265d218e155886290e71c04275851890e31bac361866681af035c144405b80b6015c0fd4501805a1402437cf531e9a114479f40b7891e02da42bc09903f50c8e33b83690645213e427885702d6059c77a48579c6e05a4713484fa28a38fa419d4070c7d08be2a5822e80e701cc42b480f80e6497a32bc0730cad013e039804e8b5b01cc2d644b780e612da406c07310e11f3e03987ce80eb01cc03a471580e6345a374c07328411b8603993608c6301cc31846d380e651022c5c0731a35160e0398d3a8a7b01cc8bb450580e630c2281c07324690466039811889ff01cc41944bf80e64612087c073021d126e03986e883f701cc0fd4477891e4942054c07310ae0eda001c00b000602a21ddc60d226107e69798cf2838b2ddc3b14073a3121b4c0fc8d8d1b8632ec0e284bf077630ec03983eb1b5901ce03981c5097e0cbc1fb8df2877707e46c681c507f212fa0fcc1f9197601cc90541f98b06213c4378dc283eb189c15441ef8a62164a0f3c02b183d04f60158c1881b715b48ca407381b61b8415f81c5097e04f40f781e703ea1414169871500e614f4089807d037e309a0fac0db027a07bc3708c9b199214b469b41ef827a1b8415f81c5097e07bc5f78be517d60b4c3178be302264b6c5ef925500e507be0f381f50dc20afc0e284bf03de07e40398715231234c49a48c3a83f313fc28182d303f107d60f3884f027a1b8415f81c5097e0eec64d88730c5e048450081f50a86331a1ddc1e7109e) (ReplayFast.packedGroup 6 0x252c87081cb0e89252e537897d1ede252c2d28cd2997f15b48e94cbd954a0db456c4cbb8756126265cd05520b12ce63778b3916dd32de49b892706c6249264fc34f193d31ee034898e97db042c6a38bed0782482c64e4c19a2ca1262488c5a5190502ae49380ab126122669bc9385122105de0bb8c188893249c484836f126d07964f2829503ca4f5c4159165093e165c30d8b7283cb177c0f289e50c0a128422441e58c3612840f24881910222624e1d393149e0c844e14c2ba25e1eba599c0050dfe31ea534cf6d205240844788fb494a7083410188f490d3136443445978b2e1afe147867e8b2f07943028597052a0a3c41593d7029611e45b9459788924f6c64d4449a09a39ac8278fb92062158c9d283c70b1211247b943b9949e263a0f2c5970e0a18642e7911b03ca1afc03e83b9008649ec53493c087730a3c14a8a531056052c30284790771294e2cb87050c32173c0f2927b14d2145426f8a530c622cca529ca530b2e1c142e781e10c32079493d8a690a2a137c35f80050ad614ec8c78b33966641422b5c56d0a7e15ac61546bf96fa1afa641c54b2642448a35fc28f0cfe0a542cb8cb7051e20ac0a587050b9e07841818be10b2e0a5465b89d710561c142e781e10d7e320a318c631088132de8b98a53902a294c64d4a698da611c250fc2df26060b9a189c31314d11af602f8b348b2f0a5414786050b2e48fc4f283b9a2e614b440a882b27ae275c174814b0d8a459c15f83b90cfe334c02386bd045e149450f459796fa165a520c5a51579165e30c861d052a0a3c4f28103196220ac0a5856d0772165c00d85511482291a658c81522e50f8ea0283e298b7316c8124ca98a9644c2653d1f104613296818939b1ee5288e810939b1ed909265118248994739a40b38f1e901324a454e8aad10122ad264fc5bb0d1d326e4c8848f156d3236246848b1339321e9a98ab687d3511c1f444b98972414244cc899156531ce2b68a3298df3dcc905903097d7160c29f4bbd89662b6a4b5c9df06110fa68b283b312d60fa2300c16512f5037e30080de96e7423c5b98ea3077e3a225b9c3cd0782427252aca5513212d1607489288fcb1f9470740df81be0a22595c8f7126a0c844934a5594fe0c6455b43e98cbe0c2204ac09507d128f60088c8c946315b486d47c7a86e1f1c2074291852219fa189ca31133a0c4c4c54a31863e31ba501cd01039d0c461888a6e93a726744ddc58513351f7e2f691cc8b7b31cc55b431193220c4453f44b993a63ea2259cad7085624d2258d39d072e2dac5de424994622d141b48b7283db06648a4835482ef28f45ae8371144d007600e838b0665014652a89f6803b07b4579833503da0b5c199807b051a03dc70e8177003a09b425985350cbe2e5c13180510e02496c3418248803b01ec146801d0aaa12e42aa84b0896747f446e887e82ef0cd40f682d713760ccc03d828d01ee0074259826d0fbe18f40bb84090eae1ab435385bd12c91f7e204875719ae1f041ef8c6709e512ce0f683350666007403d8555096612e60bb8a02896707b42aa807b06660cd416b828d09632fac31f853710fd07b69f48e1d003a07b401d8055004507b619a82e5066a0ccc18682fd05f64a1403d828d01ee38740f6803d234a506c297923883db01ec942828d01ee38740f6826d19ae4d9c13181cf0a6a36da0f6c07b01ea03ec0fd82af250a4fa470e84b903da065ca0a819f096212cc88e8b2a83db179c4f2826700f60a5c2cc80f727d2387400e870b0b5a0afc14b80e3139e3fcc0f6819f193610043ef83df190e0ef264dc4b50cad07b62f293d303d912e603d80f501f607ec07b93e91c3a326c0e48401097220ba64dc4a10a22137c250807b01ea03ec0fd93e91c3a479c0cf4c9995722a741b18a8e947b0db41b58a3c9927335c1364c8f95720dbc4f943bda0c20ef48714c879fe6321c5ac496392c6503c5854c87910a0dbc20c8ba1272e2e7221cc4390f092e2626484d51711320e93d8470961f2c3c2014c8195363202501c5d51405320677c920b20c63ca4229905e98fb4ed47c74c7b8bba28b430f4c77807606f40dc880e941711647a548439416210a613d00b2132422c57d8fec854f3ffc153905e9463288c5184a038d561a944b247d785561f5c5014a6994ee29a418c898890df045c613482fa32e20bc4374c7394de0c7c4c84c7194ee50645374c6f86222a22602c703180931ae9a186d298d3248453a842b14e5319e10891ae98cb05cc10493389657315c43f85fd039d275e59589d718c70c8499e49d793ae2aa2628cc51154d25961c5896498c341c477181a71e891f3e15593b0850f05dc3e7424984920a1c24d4c5b8d2e06b4a144c5995722a3c559832313e512b625694089837064460d47c199ae1f0465a41ef8a6e07ba62ac45121952a064c98a81062a2a7a61bc3631529293e4c68363133d07b610881c9038207b43e78a4e94a3151c8d64885986e28e44428a50967f0dbc59f486590ca27ea628c58515510d661558359189b1b5c5014c478d7e273a3efc7df241627da61fc3bf119914061e085008777150c1dd46558dee195223bc6eb08ed11ee103847a93bb0c7c4ee4b038852504a573c54b0b6519a637b866890c318bc43042b18d0e0ac231bc6f316050d4631b8350897f08dc25f413983fa04e227ac02d09e9))))) (q (q (q (ReplayFast.packedGroup 6 0xafc199911d08f22a6c7be425f991a2dca123c0750aaa34dc50c82670726190c9858b970c7e0afc86d917b048e0a4c1cd832904be1284205878123ce0fc415393a911c239340e28af90bc610a456d8add13362a1c9a989fa838b2f6c0e2875e848f01d413383930bae286413585551a6e190c9858b9705b6436c31f917b0a2218a43158005223e091c9d645118e1614440e482bf0baa2a6c9d445e395fa24222eac1c91901148e3298aea872701d43588393066a1e04250442d85260cd21c9c6ab0d4a1ac42aa8d37000a18ec94684bf0942146c3c081e125660cca12fc387051631aa0f6c5ed0bd62982081c10b02060f141e18c0a837b1974239409da6e241da03ac09d00ea0cc204ec42d037a01d450c826704be166423c8b73037a0e4c8b1826700ea06f412f84790b32286413581ed034202720f6c3930526099c03a81bd04be11e450c826b00fa07b43c98ea71dda03a485e41ed83da0e4c149826700ea06f412f839b098e00142f185d50d5225942f48843161231c449f8c7f160d10d61e48e8a813b027485e41bd80ea10d41458334837306f40dc81fa886b1274174807503da286413584a10bce13b42cc807d1c2e148c470867f08ce10d2291cab914de27cc1b8897c886b148c118876321fe4edc8678ae51e1110b6145839380ea0cd212fcc3d0c6a4472116c4ed00f901d60f68a1904ce01d4149822d06521664263830d10f604848b189e516e62acc4948ab514fe264421592e4845b01d424e846705160ca433f81ed0b320a4c15f8a1904ce09ac2e08baf05aa0e4c9d488e11c9a097c291822d0ec61de43c4910d07e210b421a8b5d083a106c499443597b60f041df85ab172623ac72f442da18e2bbc5ed83c70b56396c5c988ea872716642e085e70726048438b42878de61844336409da1a63a9c8508eed01d210d203ac59917da1dc40f68a19000a099c1358333071601d4143842d17fe04cc34d809c885b0b944c08a47250a18e421689e516e63262143c3330b320afc143847913ca237488e84df0c710a1e5b98c0280eb0e2c00282670bc6175435486af13be0a1c14c80df00ea27541d9487b85ca21ec5234c03983e3df25ffc1bd03721a6c0fd4bdb97b60efc1e08e9497b742ac1e38e90975f0b941c9887b17b51dc650c826b17da2ebc70b8599057e0ccc24e82e908ce4edc63e8f09219e2b94291877122452fb60f683f10f052f6e9db90cf079a0f1c84b4baf85aa1e565d78332848f27041238964813b0fc404e469ba6e6353c14c4393857e385c172829b10f64edc38a8c7d1e12433c026822d0a464eec2b1884d07261d8c3b2813d01d243fc388928b0b120bdc379869b0f292d76629905b200e4f148444b5b8ac60e4a592d0f106152c3e0d38eee8a47148c2a390a4944f259c5c8842316f526de4db8a2716b64d4c592497d9f064e6c83341ed97da1e040f64717957229fc4c88ab712fa24a20f6c26b03da072438b826b03da07245f68215038e43a40028215066a0ccc099818d0a361b3c02f830a961745d414c4853a2c2037c14c41ed97da1e040f64839a53a2b72153ca7f157227cc643899083db099c5ed81ed10720a9c429844b8896301a153cc0305560a9a41cc83910a62ffa41cc2d518060ab41578ccb105d07b60f6833488872c2c26d8a08854f0a9c54d8c36854f2a6c84041ed97b6099c0f6844308960a9c61b4443980e4204153c635153507b65ed8bed1432099c0f68b5d05ca0afc199859905d2110c153858786ae20e41aa42a799862a6c5148b0f17d21d8c3b587890f6e161c1534b5d86662fb424e88dd19f6511a5a3cb4716b907b61998c4f05ca28f45ed800504ce110c840859921ae2a6c19b81ed004a3eac2a3901b034a4332221c11508ce110a627cbdb2102099c6278a9a97b72fb438086b50d02315431c8bdb105d330e9e18e8e98ab2fb438086b50bc6001433e8267066645d48e782988897112c62a90a085130a2414c4c37a0fa115c8334c2b95b230dc5524635989e18e431a4c07a1a2428c22690cc8c6b0d5c1aa86352401300e16a887b105d2ffe03e882e90a7214c31c4bed943212842cc89e51d4e3ea485090d3167b0f1c9cd4853989e214a371c6e321012c3e7bc84511f4920269fc880883a30e140e84afd926e0da44924afb9f423d847c98afb1ed12be67f58aefa012421c57d908c95db4b9c05680871fc529a60198eba8dc73eac163901a8cbb1b5c36f86e30cb9287e194801c943346c400e487b90f64bc2421cbe11085268e31c8c07088d25f61028476929741dc9c08f9e918730ac2e448578dfe2ffa38aceb914323b6a18bc4db13f10c3e1878a7715fa0c5c57745979e720b1480240a980e607ec05480d900450c3e461830f063a2cf2235ca9d156e29fc55c869f13e5104e26b8c84845f268c1174097812e215a117ca7715da0c5c57c41e58b9644f411741958b4647ba05fc1130e2901162ef80bf008a07943828f8707d20a5441540bf808a079414a8bb5249e18145348c1f09d6300a022c61b052a01144158b6d0b2d01162cb849d017e0794927846b00fa01142cb84090a26100c002826d161e336c04d86cb075a43cc0118195082511ae0f280bf0b2e12741148de308e20afc5f6916504da0b7c50f834f08d614f205fc597052a2ddc2cb849d22ca09940f28605249e02fc65f93c100fa) (q (ReplayFast.packedGroup 6 0x16ce07489b08abf177c03a4407a3f21a643b285250abd0ec604290fb0e6244b496f80ad06d216ca1d7c3af1d5a3a3c1e18ea6875f0ebc1e283c721a50ebe85283cf21410e761ce837106de29b21cec9eb06da27c212ec62d25b1096e06085e70d662392059cb431e4d01ce039839d13ad01ce2788b3b0bce0014099813109e2289c12d80b3037606dc039802284b7179c27886b905b248f4874830704da4a3c31e863b026204cc1ce86b31056096c1468cd7080d096e35985e704da0e7400284ef17220a6412d825d004614fc1d883af248e22044364b918bce4e7c2ee861695fb097c9eb46b381822bf4681944c89c7138c1cb428984ca0a22356c6cf0d6517762ee8551289917762ee85948d4f1ab435386d317d5199e37b8666942b0e2c50a8bf3008917762ee86ff000a13c45c8944c960301345804b918d6e15442b6867c91ab0a5419a46178dfe187a19dc54b194d075691d8bc6836b00c419d8d6e81cf075407381b48ba31bfc2a886a50ba2185c46a8bea970f18341df88c28a67124c2994b7b88522d1a5b9c181238d2d7614b807a969b18545d84b47840a01a424b86f7064250ec8e54b3f967e1be49524b3f95aa1bcc56b4b31892a08245a68170961704e45584b098b4a095a583c293003920ce2a88832917722ec8fc41198232211a580c02b19112bf627881c895f7077c2614af980aa4a0a180c30104892bbe37a817895db2a9c6428ad495d7128475142498cfe09220e3c5ed26a1034610881c7026204cc0684a7193be396c80983c7201129862f693ca938b3f3c7cb93a71d2d16d62ab80748ae315c42da49b18c1a232a281c503193e126a0a6cb31138a05344d849558ac608fa068c0d1037122562a591eb23f117c64aa89fc8b7713448294099813217c42dd889490cb21944f94a5994b2457a02fc22700be008a2d7c0050b5d297614b859894a70cdc6774a3b8ab234da08dc62f0235289e36a92669417390c1638e6094034b2c12f49df93be397c1df8e5893bf0f341e0900c910f221c5db46158b0a185217cc2f9256e26624edc20503a122a67738f49034e41d236dc6db115127564908a71084229ca0a7c14f0615038604780e093a31b5c618431797aa0c5c56c4917899e245a4dcc563187d26de65e8a7293030ccc02246638cc6284c53b48099012251a48cc91905cd25f614789798cfe01124bbcf351dee3c347158eb30a8e18da4b6c5e70c85256602193c090234a4c368405188ea01420d9c193036511ee190847a8487015c12140dd8a0e03723a9c387180902e605c8c6686931b0c1a4468783fe1d4a195c68706551636214858c8d471a8c40841358aaa04d2120c24122c9255656884cd15ad1fb636887ed21c1253e4348780920f241c9f5492f922a06b40d58eb08f271e4c63049159e32409c0d48ec8921f13b40e4416b95ae2a1418c899882d305a40b58e2e920f0824529411b85720adc08d917e91eb14dc32d933a91e719fc3a5486da07e40ec228902e90a73ddc9cd90368da3214c3688f83059e3c0a429d02d18723dda32ec6cf0cb920260198c108cc742f433190448f0b261c533832114b9198e33190c68ee3096468845af8b5e0d6a368c2d1059a3ce22cbc597205911a64798a7685f34adc529410380ea09ac08182b187da0fdc5f78b3a82070cd42e0807504d6099c43683f7120e1b4424e8a190b320be408182b106664a14429892f10110e4e2c08cd48563179c00283930562273c1d592850f0a11a470a83cd0ee210a420e806913a11dc647a81271ea911a6234891508361dc23c2c785144e0dbc4db4393872626e42148959121e253c1b0891c820709ac4838a191c2e166403a83f707da099c0818ed31cf23dec8398b8715da4b745f441038bce040c54d46d18a2e14540f186d1066a0be4144490792c201d243dc87b17e923f676a80e91cfd23d648388fd06de23d2497d085079a3a1243dc3c907963a02436c0750aae0ea41f683f700860a6420b895b094242f450590c290d30fdc03a4469883a11a23c2c9131476108c51a4437886e1e123f1c7e3108700bc01a8eba8fc73bec0188eb48f2718d45c34285926224bc3f1892484870a141214771923625541b789788e2f135422f461190da1842374cee31f324bd47fa413f8ca6051c09f46db87120ad2357c701239d1aa6015806a8d370aac6268356849323745f8415582aa09241df83c11d5919b61a780be8c7f3cec7a383c71c5d18de07491c28c6b06ac0d68eb48c531a9435586e88c2325dc267896c8bd3280426b84db1781119632884648bc708542768b008bab2b645558adf107a267a288ca9b13f227fc8f18868886b119c8c8441183d6078c0e041038666001413382b105560d5c08189ce87271b6c5a38b3f066e0da436d42499d1e0f34852424797222e3c20f8b7a838b24a455a842b156506f621384251265037631b86ef0df22f0a06cc0d901b905568639097078e3a7a081cb0b066501d603a85551432099c1358d37048e179c321930b172e18fc2eb82bf05b6436c8bd810322c627945b9839307e2072462c41038aaa18fc8bd8b9721b6190c16d82bf261634dc12481bd13b6040c8b38e4d16e62f4c0aa84110816071457c83cb086906f600285d507e20e4c4f285cf08f207840de43939efa2bec9058c2684931c2ca0a839313b62dcc24582488727) (ReplayFast.packedGroup 6 0xf1c4ef8e5a925f0fac834491d85d20cca007c0a100c6003a41cc8391571245648a81ab03523b5a48acb0f20fd23fe4a393c708a6432a471ced9034e417231fc9f700a2117486844838c7e393c31f83cd0905230e19c87c291170f0414142ff923a13444b9423f85fe2882014c23f1df600a471e484f8bda09ea33ec3cd272116b629f867d0b5a1ada274c4e9137908961d182248bb31524899459189a22dca2aec4d50ab90a0636f859080af015c1404073861a01ca2dac5d90b691f964e18b4e8a23131c288462388f2188a258d14d09611f862a488c287c715b41f144e789ce222a32ec4eb2805183e05d8ce317a210222dfc7f322b21ffc1c2875904f6050492243e187c216fa2aec20909122dba1cec39d155629e41b589fe8a7324bc48a8ed1034e3c8220cc65d093d091e1238419174210945ce451d87f601d2241ce33077e38b2232c995132e267c4bd8439131d08fe01580351c5d05e64e488ff0856272a0a6c3ab08f214e418689b10bfa1ddc0f183ab0ada15e40e784170aba14740a681791d2e08fc232899d133248bc14a898e88cb01a4498892d0fca24d211fc99112522abc55b8ab324b2495c4714179861a05e44c88aaf156e2acca1e8295153905e60bc823f090611941e680690fc21bd4498448391ee109c4cc4465a56e120a11fc935084e2b5a0bcc92d084e2b1a0a6c30d05322cfc0a681bd177a07144cc8ac715aa16143f0414d9d2e42e47e78f431f2e41bc0268be90a8e0b4c3b18c7121fe0ca411f8179138a26440a68aaf156e2acc55a820508c905e659f89d300d224d40bc89308a7326c42fe877703c607c41d5856d0af2073c20b85390a6a14b4205896b0c1e1474683903d21724d944158a55133a0a544dd460f9686183c4e683cb079239ba307cb4315c6213c735904d2072183c5f48ecf0ec609948868c531fc12d0e415829522c606f40b54ae3932223dc9e6842910560a544cd4a5994b23e6c2a28f8494b3151c2a69092942b109c9698a42936317f40e7807a8a3b14748b18298837b06f40e24947a78e4342408c4a3289513d61e3854509e901de7a58f0300ee3cfc50a939a8e5f314c88b872e80ef204403b8598902320445e88e349023251c7ab881104ce3c42408cf551e062fa43b5873310223ae47a580e90e5d251e7aa88111d723c0c5f487650e223d2c45cc3cd1361204645c8f5510223d2a45cc26b04ca3d5c7888a411e0501de52c8f5700ee38d414b8605128e3ae40138f03117208c43b587670e6644b47a58bc501d206842e58691052a112479c4947928e29647ab85a500ee38d43028abd1e05296652c826b1d71296603b8e35052e186c7aa860f1e9501de02a8076949b00e49164077852e293403b8f3e949b3d2c50a939b1e0528561e083bf1c6a21b47aa49b18a8e18343b78698928f099478848118c1a0fec7ab478b81d20f2c42646dd85b6128403e84ef0c8508961129308871730bc4fe428985120e341c3931c8513251c5be826b051218141c4838b070e027c0858c5f0f16296497f881105be1d7c4d087671aa644b436e49478daa09ac5dd46dda26644c46dc8cdb1a310a2605e86dd04ee08dc37381f70daa0e1c144826b0c3d1b7636e86d5071a21b491f8a150b311aee65c902c8cf31bb437d83748c531aec57242a18cf20a8493945d18aaa174431448f5a266021c97447eb84ca0d6a3c8c3eb1f4d1cc6163920a8e5f00c467446dba36a3dd236bc03125e647e233dc127025627aa2c4c3810b110abe15788f484ab001c023825504de4552307c3cd16890c0636b86cf097e0c022c8c6cf05fa1b6a2c4c67b09f21faa1edc09f164d02b68df876b0e661d8c88680310b46021c1ed91ef015a128c65042f78ab22fda0f3c5510b21029e2cc91a3008900967b587311f66405c053901d004a39841e6804d03ce3b1c074932a83cf3dac80b80a7203a1cc47d98563004a39841358be9203e1d943888ae2827b0f3402685471ae6158c9f7813d03ce1d8c3b2816721fe1c44945858905ee194c3078790804b1cbc053901d202e00941df8c4b201d00964a380250e5e48b24a3c7311f66029c80e85631ed6151c80b8947203e183460b4947928e09ac76349479ed6029c80e87311f66158c2a38c17202e029c80e860d203e286487080a7203a3dac2a382330ed61edc4a393df201d1cbe4d8872f201d26c67b59017014e4e0c80e472fa02e029c80e872f079a2f4473045758aea0c12397cbd11ed6038c3988fb3014e40749d78e608e4b03a45c540a78e4a39847b59017014e403c1e0939a814f48fc0534725814e297457c412394ba48b2053c0a710da3982053cf17202e1cc47d98f6b009a26c43988fb3009a3dac78b90170e5e4044053901b07f21c92053cf170e5e40441d087311f6601347b58035202e087ca138ec701d2021c0d48123014d1cbe7b5901707da0fbc39749b1a01e0f042a68a4d0256482a392cec701d21c92397c3eb1d8e407c80d80e911791c961d08035043e021c45681238e5a1cbc399870d0e4a1dac09147318cfe1cc480e828f0b311cc63988a271cc226c416f90e114dd1cc67b58a271cc200ac33f827d1fb609bc147828d05162fa40818763203e1de42d28253200a1cc455383630675289e33f828d00f526c61e6901691cb1ccc89444f59bda001c27a486d94ba01ea398c60d202d))) (q (q (ReplayFast.packedGroup 6 0x120412e827087530e3427b838d0752116c11c43a989fa09c41d48275071a18b41d284672466100a27ec3a904ea0e3426e84f788ba0d0a26ec2710aaa1ac498543a988aa0e36179827109fa0d746818559071a120457983a909ba005411c89bd04ea114c38c834289bb0d1c1e78344871b0d74179838d04e20fb468183eb09020d0c17881a90b321814138855909f213dc3bf84dd08a61b4a3bfc2710ab21fbc40b84530b961b4e13a869126150e3600286d304e20bc430d838c8da70bcc14ec6d3053917161698cf289fb170c179835d0902171438c8343035213f427c84f7146a28e467d8a368e330fac1fb829d05e21b4e38c87c50eda47e417a45c5982607222e1c2711a060d722a7c627021a2ba2293c6d323190bae17582c30a4d11c6a228de3000a11c42a892550a9e1a9a1a4c5ed018e170c2e284f719f21d048b680270fe645643cc9171109e1dfc973804d15ea1cb40c183488f17458c88d870505311dc6732939b1c6d07061328c1b03811d36105940c82eb01a410287f70ff21d2487a817503b20712322c365186917862f08bf70c8a1d3427587010bce48f4002865d0c7617842d6818b07de14541368cb507570eac24e435f8a7227ac4f789f106be4dfa3a6c5e710b51d2e2a591eb0461191627585e70cba1c042f08645273e162a28cc56f161a23740f0849d0a311c9647f80768bc3178427585590d7119265548b4f15ad08fe0f486488127024c11f45ad812616b2353c0930d4d034604980d08233024c08c46e181262ea2281c0930a0506e604981b8817f024c05f456b812615aa318c0930c6102a604980a88da7024c63b46a5812631ca336c09310dd11b6049846c8caf024c519405b8126016a324c093101d18a60498656809f024c02744b7812612da310c0931019180e04986e08b17024c36945838126162a29ec0930b0513fe049853c8337024c0cd44e9812613fa087c093021d126e049849a83f7024c0fd44a5924e2a7420e8a9e885b378c238441585b2440a06ecab315722ad421684a5125206f410680dd151e1354274874c81bb180c55984a5125208340de842d156e2ae406e8415013e2ee455b8ab30fea20743f991590cee24a410681bd156a13dc310917d182a0d9c3038a6f15ea19443298aaf14fe1d2c11b828b0e42297a310c4c709961eec5584603894a06f4494842d156a2ae455980dd10ca2f9c69f87f5103a13a4547867706d21a72274c89f11360a2c39d8a5e894b0a4c216cab715722acc54e842d13ca4f5c9368865094a06445a78093042222749b48c850176338c26393e91c3a013a252ca9d1572285c547442d953a2acc0de8ab7107a264220acab715722acc20a8a9d06c638344c8441595662ae420a8865156a0a2c52f84e71562132c67c82931251105626c82031a7e443c252434d88ba01da04bc093012e098a0e2c205242506f60e281bd126210a456a416982d24d92140c6bb14f109fe19a804484a3314454e41fd83fa490a0f7c09305aa044c140862109d20bec216827f0c5207bc1288d11069e0d3424d81fb082a180a314c0930c3219b429e442d85aa10b430e839b03de1dc414c44e985aa13a41cd832c8c430e6419a427f8126096413f80be89d31924274861903dd17462a38b5a897f4a648e489dc8457024c233822a844f1554113862f271e14fc35286ab097d16c622d807688c30b4c01a878c846b0b1c11a43d78b623cd43148f29284e16c479a86291e523acc1eb92d71c550f5e77b83d71e6e47e43b5873307ae3cdc79691691e1a3bdc89480070a9600c45708f2b01d2000c5e287630faa18a479485b11e6a154c3c58f310ada464c31093170b623cd43148f2925964b342308f2f087e13441f58f328b633cb477b85d11c562fa42e883d71e6e38ac77b83cd0c1a152c3b38765225a1c4489886850b611b9e45c923123f11b5630688f08c5318a471585d18ba201ea314cef727360f0479645d19dee17447948a5d1e5a4e0c79a45d1852e17442cc8f348ba317445e88e2a8ba30f5c79b8f2d0c1a150c07183cd017a3acc1468027119619fc78345b19e0e36ec78643d781b60f5c135826712ee3cb21ebc3d717a23ca21ebcf2d01b63cd477b854704d63acc1338f0d010a0efc93880e300f50e3604985d110650b0616682c1059e3bca1c4c5f707c50e1e1029431251107de2b1862883ab25ec096898881271b54373809303aa0e1c0fb83f707f24c620fbc093234a14b40fb86e7070e0fac3bb8db6870f0e1c4f28c0e870f1b541eb4277974e33da0eac1d504ee455c1c3809307d6024c2a986e703ee4c1c1d44387a64e0e341c481d50c360a26649840484ef4b5c04941d5a84e024a085c54903aa44c2049c9c50512024c6e489c50512024c0858b3d195d024e13b85b1012509de08582770e4a03a427a8cc085130a244e2810b04ee324413589c300ea18141c38c0b17ba26e45fc4387821627141448c91070e270e1358c9d1aa230a401b8d330ed61edc6a385fb8a8a17ea144c289139216c64e185b085132724049c093051231224e4ccb3013e0e341c489ca938b27141c4838d1392186c13689cb99ae100a1c3c387003927261c6838714ba0a624e2c09f13870a2404949bd88ce4c4a3d7c8cf0f5e15147ba49bb879e12aa400c3830ca620024cac297133525ce23f93ea928f0e944ef9013074a) (ReplayFast.packedGroup 6 0x477407881c5034e07640b746d38d3a161459f8ad713ca4aac3fc90f508521af20b9c4290d3a161440186bd0e721d24186869d00d232346b88173151204ac1948c708d7b0714063828b14cd1a764cd899d0b0a264233dc99b126601a455a4673a89229ba336cd5506de492c126464d83220aac41d4647a84e011231fc73b22d918de4df8c6313520c744f3462da32a09b2305c2010416242a300c953214d17ee30c8022806f17ec01b80311db117ee5348f848be7156431783428b8747ec9de861e8b7f082c1ca449f9a0e127c1dd45b38aee2f4447741758926109c0ba91f4872b1bc41ca8b188b3b1bac926869c8b2b3b4c7bd9073220e3f922c7c6d105ce31a2203c54b080d162e48c8642865b0a5419642c587ae4dfc16882c51ec9159e5378a9d14fe159c547444588ce4b3400d8de3088915168e98b970bc212820b4d36502d2328a0fcc1f925ea3f9a28fc4a113ca0eea1e4c3bb27e22f2c1e490328a03190c03b42cf859e01da1ddc3bb1cd6409428f8079007a14047b983bb1cd600f401d8c6f05a600ca28fc3bb00aa39aa280d031207a32c45e543bb8a3e4134030850100c20eec652451f8a8a413c2bd8061207a4f347b9802b0dce2fa4767876b0ece1edc896916b1ada147c8184545a27240f407482671ee6441c7f04539804e150c1e685b2819b193433986eb019a20b2280c5010b31147e1f790388a03147c2808ece8a3f40f430d904f0a3e40e473580270c0a03a4612854b1ee5147e81e861b209e39ac074860507d6316c82543bb87762df49e643bb9cd640c44be83ba8a0320545fb43bb902a0f1c2ca904c86fb170459340b18162260a18ac1670ee103c637e80f083e700d498a806e814300bc0f9812f0142163a17fcafb2439079e04e880b142506d617382e50cda0bec15e41a3806a0b4c976413d9f8e3a147c1813d2109045617f84db122d02960d4860080db152c0da40498f0e0452019cf1f00663c6c024855900ed01260198f1b00922fdc7584049809238a40198bd11e3501260368f251dea012478e80331e3603a404f854f0ed61ccc00083eb0a7101260368f251dea012479180e9004e152c5cf8c2480db0124791861b0ada079c03b404980923c943738ef480933bd42a3863704ce3c2a019c0331e4a162c714826704d63c2c0528eb0806715240198e2907820a0c3dc876d062a3bd2019c0330c1a0122019c06d1e1600cc1328eb080db3bd401b854d00663ac41358f250b4a24445c386d1197e3c8a019c06d1c5200cc78580a59dea01c6042854d0a0100ce0368e2901d20f040198f231dea2de44678f050f723c642b787350e6222b4789807711ae3c72036c033009321b4791403380660e941df85fb0f6a44b4024858b1e4a0eec2df8f0b0fc235b42e580770b3a3c74348809b04fa4b248fe826316921dea024cc5d1c520efc2a280e906fa17ec3d987110f721cac28f806d00e2001c024804b092a2cc410480a503460a722dfcf1b1e0a3bd41df86d48b17162c9ef8f1a8b1709ac75882671e16021477a803110da3c8c2a38f190b1620243d7920b0a721ec41b283f10ef245e478e458b90da3c8c1df8f1e8a9f152c18a44dd857e190c03e8076825b1374096897e8a4303a42a58d6f109a1dac00388e489fb267c1908aaa88c705242314187830e077227dc6f7092e1b9227cca6d190a29ca27bc9fb13ea24244fc820d145d04b6093812d13491376093812b1411120654f8ac1132611ec55d4415808618bc20a82d909e2191a226c0190d7910fe5378ab906da2a720eac67b03a90f5637a8a1487530ca461e438d8f223e22187c19f03f508be117893b084e0c3a1aec087036a182c290931a868f18e43ec4345a1ee50b21a1c0050be50d060839118804300842df42f580422002179c02113b5074601081d08587008486c429d8042483a13ac021222109c6010880482030084080425d8042201a11cc0210eb5077601081dc8377008438f41b780421d6208ac02110910336010876080a301444fb863f069a3d3a047c96315ee05da011c5510b1614fa010c021197e09c2010c11506ba0084011845104e9008e0118239022a0d74138825d08ba1202010c345011e008c11c811506ba0f1c17a80cd0682008413881b704ea119c12e9191110e482a0dbc45509020bcc161875f0fb6153a066c0cd06ba045614e82f704e10336047802304720bd41a283c7022a120422a827508ce464406682cb241504560118239053a09c412e8ce104ea11441a1408f822a0d1a011c02308b6023a08ac05526520a72047c35d00460a741fc84590685008e24085c3071a008c2404059842a4dba011c29d007e008c0db81bb26dd008e14e8005022a00fc0478059004506de14e803f075206dc9b743a9853a09c43168fa3000a00fc0fd88ed21e50e362268274862b00ac11842f3853a09c4066834305b24d22178c31516fd0a761c682710752120414e80cd022618bc16c82f524aa0d149cd83c724c20d1a14ec2f3087e0bc427b827107aa03fc0868275108e0a721eac2f3087e0bc427b8271075212041ea838d0a920bd411a8763053a1f5426e8a0704e9137627c84fb28a510fe26e843f04e9137626e84f6887f0ea427b83d504e2120469580cd071a13e427d810d0c4e10fc3ee876d14220b6c1a08af105e913de1a1838d08a209d422b82390752)) (q (ReplayFast.packedGroup 6 0x1cfc1e8420388fa118a0fbc1e1047d074e2158a44812707a404940b3859e02ca0c7c011089905ce2f0822882df0b6c03e825b0c850576431869a81fb218c1ac40f188522d32073c5510d4d03460688dda81ab0afc3f640b98b623bb202dc9d710560aac181404f80f60a4c14b8a1910da013c93186d105ce31c44eb9056809f2864931804f00b615542c5405b8d621abc03d404f80b6013c5ae91b10e15016e513805b000a18ac4e79263009e286403d80fb01ea18ac24c86411976459416e835108d9016e0278b5d15e628645138555000a175c133826b1c3a01ec9f4841905260a3424d8c1900b6498c16e862f10c20af468085a9017213ca02dcaf308ea498c9f4936d13420d5c2b385710802131c57684f921ba0b1421289b6809f1ac435593e300f5008e0118ad7009e1c244ce805b14ee200c194829305160c34544893514ce0e0c0a380c723ce458c4fe84750f0204e426f8ad080b7267402d812b09ba008c56b8859009d016e027802325762b5a027c02315ae013c02d80d50b322adc90685e100f64ea206ac02315ae013c27789fd15520d84126404f80b6008c56b816f009e178c4e3404f80462b5c02d816f09da008c56b805b15b6166455b804f20e603c449a80bb17f6498c487404f80b62b6c554802315ae22cc55b8429083624d45608217241a33ec06a899d15be05bc56880fd040e02ec2768e1d27d2013c30781910b82271c2678c4480b7008c11b8ad68047008c283805b0bd22b7c4fe80e7153205740b98adb031e0a4c49a418f8cee05fc1b491d71a4e10ac04f85c1164e063a0b9c29502bb016c0118aa902de008c283805b0bd22b7c0ae89fc81cf008c283805b0bd22b7c4fe80e7155205bc0aec395091a2b42073c0e714ce008c283805b0bd222d44588293126a18fc14a8ada81cf016c011828b051e05ba02dc02313fa141c02d8adb01ce057425981731552074c4b482590be220fc8ea836b14ee4f5441541d382e6016c0ae829882e7057449a80e70d06016c56d88b511620a2c533873b22da131c9ac415d933a0a4c554805b15b6008c4fe82030a0e039c0ae84b10f561fec2998ab682bb0a4c18689d7105604269ad93d50cbe196c35140e7804627f426b8a9900b62b6c073893522da1ffc3d6810915520d848ec4109804627f410184d71532016c56d80e7126a45b43fc882321ea1fcc8ac87ff0a0e12cc0bf8b3f133a27941458a67018e1d1c42792a90e820714138854303ed039e54c802313fa0a4c4ce91a91551016e14b86ff004627f428388b3133a0a5455489e5235221dc54c8a7716d21a0c516863d00b620ac9ea826112c9016e37e919b0ffe1eb428384e28047068445a88b104b62b7c37780e700462b6c02d8293051624d4533820d070a031c2f684e715a2132c9588cf90e82322c51f87f30e76009c2a1834922b21fa454c9171109e06242538085076201340dd81090e25016e073825b15be2aa402d8a7706da13548ea405b8046016c14c893515522b6c073825b15be13546b1883f138e1934415405b9552039c12d8507116608444ce8173061a275c4158b8d0fca02e40c88a7b0332016c5fe40e784b62b7c28381d309662b6c14a8aa909aa039c0ae41d3852e2b6c2128ab68363084c381828b0ad105ce4f286488047141c14a8aa90bbe030401184c709aa10243598ade8047008c073815d15bd008e011817282e31fdc3fa87490ea205c40e981b082bb057411bd24f046d057656b92951339039e0118adf071e2b5c1b6836f138e29dc4fe80e702662794642830d10560aac0cc89d12669039e1c789e5190a0c345a4882a80472b5c37e837f052e24d4106838715a2039c206850d107e1fe43ff90f500462b04064885500e627f40c081b702be2672011c5db0dfe3e1c0ae85db0dfe3e1c2fb88b306c22a643418b690a7a0f84011440d852e103449a40e78bb61bfc56b8297126a47548ec8f8b08421eac5608f8701ce05762ee89fc81cf1d5414b893515ae0dfc1068181163e039c0ee815d13390e5614b8935041a0dbc1ca448d95ae0a5c49a838715be0dbc8ea840d884e2ada1c3c5db09ca1a04604423793fa08dc26d84d115be0e1c568423793fa26740938705046e05fc0c08a9915a2137c28a878108ea2aa41c38adf09ba4d0453b819d105508de4fe899d046e2b4426f8781155219b456f83878bb6062a11bc9fd133a049c14b893503fe08dc56f85db0bc213ac11483ff013e0f4c0d8874f0fd212a4126cd5d153108de4fe899d049a05ce14a8aa882df05bc56f89fd070e05bc56f8aa913fa35543d58755133a2b7c55489fd06de08043788173032e049c26d847509ba2d048c38b1f046e29da1c3c99d15b62aa410086f1126a35541c3824d15a10e1e26f8cfb081a2b02126c1810cd908de4158a99033a2b420b9c4df15a20604126416f95be2aa44fe836f15ae17a44f28f8a81e31614078817318a21a742778839091a1bec071807b085201a4a1c8a8902de0c34631838714f6193411b8a670bda1fc21c3c4ef138e39e20b7c42900d22ca40ec838681e310a42c280f113ca2cfc56b92ab0ff243d435e869c81e303c44f28b3f0b0a2b5c95587ff0f5a1a74102806918a221f48ee8b7518c601cc41587850c9a271a078c9e5167e161456b92ab0ffe1eb43fc90f50fee1d24214869d040a01a443286d318a2) (ReplayFast.packedGroup 6 0x14742ef8869026e05040e489610abd05062ef8141027a157c23a800f0b82155c1f68cf70f2613dc48489f9082e08343ef89e8826f177c09e85c1001e062c0c485c1027a177c0a0800f0bce157c1fd83f70aae05d409b818713fe242437687c682eb062c09e892b157e177c00786f9061a05d44c9418b8abe0fec1f683f70bbe04f420584170316177c0a080db001e042c0c881938b0a008a0c8cee51f3642fc74d90ab220a06b41ae418b801e1704559892914be179c2f68ab9147e132c14c8be709ce2ac20c4cab312522ab437c87c682e30e6410d4149a7524e6a0a0c13d0bbe06f209ec30d0b82038c14b8267027a0a4c00e851d00ea0fb41fb85e718464afc2cc814902822a6c0b884a110f505c654e8ab913e62f9c2ff414184ce0a4c2f3814106562f7a0a4c59902910506149801d052e01d41fb851d18464afc2f383ed027a099c0a0838702e1061e67b879282e30a4c00e80e3184605262ca839d15360afc1aa86e905aa18d42884141852604f400e829700ea0fdc28e8c23257e179c1f685b50b821664149879b003a308c14b8cf70292130c33886d9039e05045ac8885048e0f5c48a8e1524320f345f34149800a308c14b800f029242041ce814115361ef4501414997ce10949fa414196b222141b78246827b0504149801d052e147414685b504ce038c5f2920d239e175c2cc8335066607ac0f880d30d9a0afc95f835b000a052454d8b0d0b2a0a6c16b82d5027a0f5a0a4c293052e01d48aa8b9712c2237a0a0c29710d104fe3488500827318742fd4129955a24a42118ab4821739e483983cf17e9040633f89c11882090488e40eb85ae190a057d167050500860a3829c801f0644010899b14ea04ac00786910c8601dc66e80af0cf63a12057c0af001e008453a837106ce27ec2f18a96815f003c0108a75133604ac0c88933040a2b5489a855d0dde1fdc38b87491062008c4d790ed13ba19ac6be864f00ce2342010c00f133604e44fd80eb00422a1c011848f0ca62d7c094831915aa2b3c08586750b390086075800f02022b5489a84d500422a9c9e480ae8043218c0108a96820303ac09c89fb098a040454b810b2792003c2628aa7032224cc4cd8205104a1e9440e823a8217003c2678ba5159d0406262813913f6064408540eb827227ec007819101d62a9c1b18a970202042e3268298820303ac0118a87001e2a9c37881911266266c102848f0cf604fa075c00f032224cc4cd82050046123c0808a97070205240108a87028e0c6432990ed106a0a2c1f081dc8043052400786770702266c09c89fb0046123c3758191126608145cc8329098a1b3c1458ad514ca157426a8b39018e1fdc3f987f9004220c43cc81bb21ea1b1c0a090ed060e056c0af829b08be03ac085834a829304e44fd818909ce2b3a094c00f032224cc4cd820508ee0c64892812103b62b52080c99b027227ec011848f001e1bac1c782bf032224cc10288af11560cdc145886306e62994543879d070a031c23b81470632194c8928101027e048409490ed15aa018c0ed88350e26061c5674139801e266c0a4813915aa44d41918a9710c62a1c9a980228293266c0078191154e052454b866d03022b3c4b482988293003c4cd8401154d003e4cd8191001e2a9c56e818b13f64f24011848f0dee049c33d86e4801f266c56e818b13f6049c0c88933040a04e456a913509ae05c40ef819300462cfc425800f0fee1d240fe8a8724d22a5c1c0817f0516299406388510292052c564419395ba062c03e899b13f6049c01189af001e00ca0b8cadd0e06454c011800f861a2b740c589fb02722b5426b91351336049c0c88933040a22bc45586f510962cc49208171028e050c03380e9150e003c2f38329103601f42e58f48831706c4277913515aa01cc0c88aa715da2d3c264895b24222b3a09cc19112660a2c53280c7070a200c1868023032629d42628a871336051c247935302722b7456785e70315064e15f899b257629d409281a109b906460c88293154d06464ca8207071e06cc56a80230dee08fc2778add081a2a1c0c88a75066a12fc98280611592338c3504191881a2a1c0d98ad5004608fc10b8995000a064c54b933503220aac36686d90d1a0d54567865515924dcc1a94193881a2a1c0d98ad5004608fc2778add132a123c1c793c9042e081c002867706c60e9c3448651099e2b245678157108a064c0cd8236881b008c4ca848f071e4f241038522847f06cc56a8023071e483411f41b383660e3c9e441b3881a135426b84c9036510365e78994880305fc33643e1818e29920d9cadd13f606cc56743dba3f22fa486243d1a2b20f6c13c43b585ce26821d9c4670f964b321cac395084e10a44f14395920610944804387852e28c21bfc3b3076a14dc3e5436b82264a421acc2090a16443c322413f863204fa0fec31903f902ce059859686a30c7c0114349968e2662181cd5523a247ca167c29705260b3c263913527922bb2167c293098e109454e8f3d27ae3212101c98f1546080c55042bd8e4249ac13c424f8856093c0ec874084071644361820284c30b2c72b424d90560ccc1dd423f852e265455389fb268a2b7211bc58317f9047623f811d233e25ca036d0c9215e3e7c0368ee881af17e406b42299f6a40a4731902b0a72408a109c44b12c21c92108c069038a)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc77d845508b63e544de8f9681df297414b800f273603bc0c98f4681df0e9452e80f701ea03ec52c810301c6115422d80ef04ce1d5c204811927da3b7a081c0e31da63dec1eb91ad116e11543c99069023241b2077c0f714ba038c136804f1fe503b674f8cbf1d3638f414b939b0326003a067c67f1fa5033611883db118d032e00e9160815b01f40958032814301d4173408b8a060b92041c479077502069e0807c80ff150c3b7833a80bf017c83b406d87d642b2035c10d03e9009600180431a0633dca0d85410a62079c03f806b00be0fe41f590c900be3e7c77490af00da00c405681a106d2137c8c790b5034a4e54012406b8006340c02181e70102340c021941b07f20fac03540819a06010ca0d90c90086506c68186b903ce3e7c0f28605247e340c41c90c680ff340c83b406ba1923ba485781951f3d017e45f90c280930fbc3c140478a863e72006c2fd0665002e00991bc8007017c84a8163212601247f58f8504ca417476c91f90ec61dac87f8733000609bc13e806b1f92158c11e8007008e460c120400380be42547c280491fd6099476c91f90ed21e7c3b5873320ba058c52c8d7f0806335c19b80030d2a01fc79d88e305a61b040008373000e002c006808101060e3c10580a1048e07740dd87ab0e6e032c1cb407f80923fac82e805f0006425c34882650806335c19b8409006e058c52c8f85140e42340d2808b2011000e0248feb04ca017c2018cd7066e000c06681a111c63cec65580491fd6099402f840319ae42547c28ed923f20cdc00180e30ed21e7c82e807f27fe0dd2001c05f212a3e140248feb04ca3b6444a852923f21dac39987630f1241740b1909314a2000c0d088e31e76033c80482c70551033e03e82d9212d0336071805f212a3e140248feb04ca3b648fc87690f3e417403f93ff06ed032e07781c51ae5022e16c864280d7058c024806b1fd502261c887a7106219a203fcf8502c6424c5ae8e8700923fac14a8be90ec643fc6dd8fc9008a2474572406b84de09f4081405f8092099c7f54049a0ba425c02490951f0a017c76c806b00ea40bc1668cbf21261b243b18779162e421c01b876b0e660fc464b909080d7017c76c80851f0a012484a8075205e0b3465f90930d921dac399833706724024677824080bf0124135909480930124743837d00d603045b14049a0ba3e14067802b0a9603b481782310ec61de404585a504a617b412b807f000e1da43cf878921fe01ac0668ed91afe0b3433c80492012044c0448f850056152c118876321fe00fc065895500be3f22044c2e921d6425a024c2cd04ae0224005800704a623ac15182eb05da1894024827a81db01ac07682db212d03b603580cd1db24174060803f1f0a00ac06785a50a96425c65f909317d21d8c3bc90ff04a609bc33f8fc915ca0ba48759009034a43e484640cd9f0a033c96f87790ec62fa4065c1632125022e5208f8480d7033c2d28f850a963cec01a815b1d0e033481782d10272448c3b1876b0ed21d9c3bc87430e521e5c89692df04ae094c003800b0196022c6b9806b025e07fc0e880ed0e6e1cf48ac88270b922c0c42782ef0649033679d81632126056c7438f8517d21dac39480cf0b4a1d8c3bc8257000e26ec129826f0116003496f8767225a0c342a58d7f20ba0b4c01181f30afe071c33f871d0b8e3f2413980cc83e707cc426815905e5058e65f909682b73cec0678f85006a152c82e82d322461d8c3bc92df0fa23b62067d09705360cdc7c2854b197e33bc31790931e7600d4067902f05ae31b415d82b71f92005400d82e904621d8c87f8ae500f23a1a067cf8505360cdc6778f3b197e424c2848767225a4174067836915cd033e7c2854b05063b6414d905d067a0cfc19b8cef1e7632fc84985090ece44b43b1910d0ef20b4401a85a51afe320c57386ed0c0e1a5c84883f3210e0e843fe8bc918a6128c0678639211a0d0421d816302b61c742b082c28537402419c905c8507092c515424782b60564817801d1d0d09063608f3a847f249c63d8a9c847730b421293d6846f267c1b68988841316c47c742058b4e16c444742018402003a0bac07d02e9080652d89210e8e29ca0fec0c70b9a1d341e887a283e3261c3a388f68257269c093812b141906d63338b1d135906b610582011235029e2a2886d0aa2474c2cc80a7085a11c414a81f082733a1c0b28f3a81cf294c72a40bf8d7e02fc0d68619000a511414a81b50272039c0f8c551288a001437f833506660b5c28c84a0836b02fc32e84a0835b06b45ae8646817f18640fe8b5d035a186c356861b0dfe1ae41fc80451bc60a5c282849b0d02177414a8333066a02fc2758170817f15b41fc8045036a07ac0f88657061611cc4da80bf134506d637082e5036a0ab4301830e83fb5114002856d0271076e4eb849e8367144c0b841ad96fa186c204840308e215b45b486cb0c59066e19a8032832308242499386817f0b5405f410b90f6042a0c5c3fb056106267bd8e791f8241cc015804d0ba1061e09383d6827b119c1bf41378b6242f2081d0931f92300474340758bce177c09b810300ea0fb409e8a3b129e1e0c3ca413d820615542ef807526160fdc09b8cf5066a0ccc16b911d0a2a145c36781e118820c2a081c5df026e04f44a7810282eb075403b414197c60cca09bca190bbe) (ReplayFast.packedGroup 6 0xe945ae939b04be1b740aa40cf9292033a04ec94b03de0272062cd9b2231011e2a3804681333e746108f4880ff177c1364009871625ea003cee901fe01342ef8007052e15ec03f805500120f0c4ec8ee10c3e4a0c3828eb508aa489476f400980123b3402686051d76001c53587650e2215343428ec105224f5a03fc009009a001c1d2897c801301342bd8ebb000e15341d280091432387c9518b010d7e3b02026c5991dca002434e4037805201ea004c023000e0e9475d80370a9a0134766831f22461dac3db88cf000e008c1d2848f1dc2002495180a71dd1002600380231d7615341d28037009a3b3418f91230ed61edc2478ee11dd2498c004404d9d76001c1d28a191dd232fc951939a8013029c772812f000f3ba465f8ebb1dca001c75d80251d6a0b4c7694007809a3b9c76c80251d6a210c0048ee104661d8c3b5844f08b244343948af324363b7c7718e1f002a0fac1e784ab13663b740038810809b009475a80091dc23b641fb84591dc500260128ebb1db23ad47748af31c3e029c7728559243600544de8edf020e00247668d371d8a0b2c03f804d08a63b0477183eb0f05002675a8ee91db2486c00a89bd1dbe041c0048ee7014e3b9475d8af31c3e0b44284845300fe1d8c7718007009a44341f58ec11dba511c2d18b2c80133ad477480a71dca3aec2a38ed915e6387c03a8ecd05a20594004911907ee1e4a03fced9108608cc3b287110ece44b43b4879f0ed61ca43b185470ab2026476680751a6e3b9c762813d00de255c093816102b2031476f930b1da61a44230807f06f60ce42cd85d1172a3b02062c789186601ac1128185018a08e209ec5591a6e3b1403a8ee70a8e210c90d8015137a3b7c22986271dc60fac76e91330afa286a04cced9108608cc3b3912d0ed21e5c3b18547043e05946b98a1d1492486c00a89bd1dbe0e8c229870d1dc603140be83eb07ee3b7477385a30d0e44cc3a5858506de0c9a004c8430012041c04c8edf027a050c2338ee08287387c07f8233228626ea09ecaf31db103fe65f8ee4813303fc08393131dbd024e049809903f504e69db80e90e2904be46783c3077e3b8475a849d08aa119c76f40178bce005a095c39502f10286094841b085224aa00bc3ed00ea258409580a112b6175c2c7862f002e32ec0a640a18aae25840958ce712c202842ab8961025632542ab91a512c20fdc03a86d1027904ae2ef83f702560fec03a812f05c604340e4814318d204e20a1d3df07f607240958075025e0b8c0868139027b1e041fd81c907da17044a08417027a050c4a1893d1216226449c860b1c2a17b433e4143839217042148b1b15fe283c0d68cfb0de20dbc70a8b1301d209a209ec1c9127e05dc22188fc82570fec1f68075025e0b8c086855704ce00a409e85b9082e073c2fe829307ee1b6436f802903920d5c2608e0313ae4cec095413d87ee01d4149826707f604bc17181c90b0e275c1af41398f2627aa097c07505ba25b2095c5b30acd043603a896102070b14160803305a60b247b140ef922625444b3830312bd03b61d28024819b050c0a2871a814b3a3c2d88ea6807b08247d44029852e16640148003007a02f407180a5078e4e6c00184f51d75029605290c5017a00a47cd8ee514b200f4885800300c20a344c18c2301c64e6c53591ad116e470c36b825f0ed606848558ff7000e367c3948cd70d5241cc19b81271e8e01f43de80fd25b242c486381a521d629c2052c029000600f403080bd051a0a4c4c18c230b82099c2f380cd078e0292066c297001e264454e8a5f040e298464780d1087d029605e802914b2038c7728f9b23863fda014c03d017a038c05280ed07ee0e940128f9b1dca018401480cd0ed61ccc59783eb215503b605280bd007a038c07680ef17d21dac39983f707d63b9c45690ac81df0fdc7ce40ed8a8602941d28025017a038c0768efb1d6a22dc1f58f4081db150c01e80bd052e003c07180ed1d76367c760819319a903b605284c7007a018405e829301da32b4077899102ca059c0ac93d117ca13b426f80c3161627ca077c543014a00f40308297074a003c012802901c615f41e78f971b3e08847ad83eb009a3e441d08b210b46021c597840b0e5a04f4886852b0e1a3e5421e944a81db150c0718a51116e069c49740a5817a0e94052802500ea03bc01e8061017a03b2077c0ef218902961d28025007a018405e81c302063b948208f47014a42fa081c03d017a01841d280ed804a070c14b879310c900f605e80ed004a038c01e8e2f1c3e040c71e8a51034e39e2081c297007a166474d403d81da000c01e941b14ba03b4001802501c6040c7738f9d218a3d245288547035222dc03690c082072974076800301c6040c1f5810d1dca3e6c45d90aa821b03b40018025007a04341498a1902563dc2086c0ed0006009401e810d05262864766812b93ae486c173410d81da0094001854302060fac07188b714a23d040d3906882072974076802501c603bc0818ee3021a3e62081c0ed000600f4081921b1f3d040e076802514ba03bc07181031d6a04363c98a50820703b40128a5d01de0a5c00780250fc634cc3b5873301c621041498a191d9a064c9eb40ef81c63b947cd90bf117a3d1a076c0ed143203bc02a8079007604dc24e90450076367c1499165076903be076926327d2)) (q (ReplayFast.packedGroup 6 0x41942048047013101867bf802d1f86419407180611d024ea45bc4061a0ca153407180f71dae100c8e182671fcd00b6071802d20d601840388e8101ee3b5c2018f7f04ce1cbc7f34071a0e600b4835806120ca0f045b8908304ce3f9c2d5808d07b23dfa030c40b288d00b6832907300c23b5c016908304ce0fc47f3907f013a3a040388f7e813b345422e83d6805b018483285c1005a10247408d1501ea03ec04cc3d7210a046422a907880c303dc1fa8e81210600b6832854920e6222c3dc873500c200b46dd907f1fce0fcc8b48ed6805b511c2e084c7081203cc07c80bb07fe4ea483990651d0200b48b587b30f9a038c20583df08ae10bc83d850711061ae41158a28810f09947f3405f80ea2f447bf8e81004e40a41f6906b20e6021c07482671fce07e42d588c505a2043419b83d719de421202cc2df08d1011e8418ed720e63dfc8fc876b0f6e152c023805920ca222c7408b0715f101668398bd11d02148408586dd2109011e8398ed71efe420c8fc876b0e66011c5e880431d022f140d08d030101011e76b90731efe47e43b587b70a96419444592631d0100de2ef8bb2800f177c7c34003944e166401b8003001e01ec14980070016065c26f800d8c72291a005c9e504760eea003c0f7009e1d5c24e9165004638c420488db0e89000e17080b318e215d418990568003016400385df00060274000828f052a011ca1382e504da003427f834f001648aa023c295051e00041868003013a01644a580070bbe4b5c02382970c0a248452d8a6d107e29cc32e924f14f20e7474f86f11ef641d40fe85ef15790006001805f08ea02741d2805900020a5c147894b05ce24845378a5b018e08444c4405f813a001c96b805902d2252c17389888007001c65f8003000e016409b844513c101660038059197e03b400180eb1f3d016604c80ed000e0164053800300be206c3b68a6b1f3d017e2ef86050bb2172c02f83f3215d02662ef800700b2029c864405981da000c01f80070bbe01647ce939b02461b1202cc0ed0006152402c81bf07e600fc30280990bb2206440d87b70eda29ac5b18003015e38f204cc0071f2242a41ee81231d2101660768003007e011c0038f99216e0f740918e98808f01640018047284e001a02cc099098e177c0038cbf0d72011c060803f08a20c5c85a80592439027665f8006813311740038457069a029c7a14047808e177c2638007197e017c3028f9f03ca4322036c031004e38f2023c5df04da001c65f809d1425001e2ef8001000e3e6c1369073008e0afc16982c71e8e31d480940478002001c2ef90c51fee16947cd860519a5001e2ef828f000243147cd854b04ca03ac003803104621d9c89680472156335c19b87690f3e000c83980251e8e0b4c0d383790d2e0fac85f40478bbe000486286052265000614780990002031404c806d0c0a011c08380cf1e1e290471740cf820e15ec062809900da181401283a501fd011e2bd80c5013201b43028107008e03fc00140478bbe011c04c803504621d9c89680c50bbe026403680470c0a0fbc0674107852e293207fca6b0ece44b49cd8ca91c99033e8998ca91fe103161328099000301b42ef80470c0a001c6b787670eca44b4388913f0002026407580250af60a542ef8099000e03ac023806d1ade1d9c8968003280218141f58699080e172c60487930392167c375805f235a27a44f8855903fa0c342c54001813203ac01286050bbe011c03680071ade1d9c89691330ed61ccc0188b5d1e823a4483482d3034e000204cc099000e2d7471e802700da1814062857b1ef6026400380cf1df6069c2ef8b5d1c7a009c03680472802181400188f51f220fac59d88a3181227fa067c0250132001c5ae8e3d004e01b430280c5878e1f8429288cc813315ec2ef8099018a000c5df80c5004a3bec0018f7b07f203047cc88a31b4903162bd83a50fa2238204cc06d04ca3d7c2ef80470c0a44c440987110bbe011c30286850d7e3d6a036c5df1f3a177c03681450bbe04f404c800280db177c09e800300da3a7404ccaf3219101b62ef8155208604f42a3802501321dac3998f4905a2033c0018165018a01b400340c58bbe04ba036c035018a06a486083eb215a22dc032806d020e041407f4155827a151c2ef8a191d3a00ac0aa802502b234cc3b5873302b501b606281a92182088c036415b800e3d24015907511520b4c000c00100d203120acc5df02aa28640978e9c82ab177c50c81459d3a00ac2a385df0c0a34cc3b287110d0a1afc7e940cf8a8e177c30290bb028a001c1478b5d00623a741e78d33019e1d920a2c13d0bbe42ec001814387f2513c4f2413d827a0c3407583a50d7e1f44022413d8bbe410c7ce804702861afc09e4143878e286474e413d8bbe3f4c3028c0d0d0904be1e3800305ee432207fd0b3086a4052075c12f01fe0e945ae828f0c0a001c09e8699273647e429485a30b4a055424187630ed61d9c5ed8e4d0f121ccc8968cd70b961afc19b8691008a4ea407582d30d8225344a3413d825e2d742ef90c5167a3a72097ccbf01fe2d7403b8e9f27360f146f190bd08aa0ecc85a40ff874a2d7414785df0c0a001c07f857b197e3a7c864939b078a19fc0228fd5061a153c34c80230ec61d9c29285a10b3e43fc896928b0b9641dc34a82f481ff0e945ae828f12f2) (ReplayFast.packedGroup 6 0x1ac741805f01c60fec8838e1a80d7392c73c85a51d0a005c2a3860d0b92206c3b681cd1a060f5a032c27d06020a6419483990736090c2b9809280a72f442ac8a3b2616395c0358e7a809f2f44742816f147609841eb40398a8e2fa46b78e1a803b02fc00e85df177d007603280390dfe177c7c3804f052e13ac0008b330c2e275413282950bbe4dd414b852703ee0074029811b020501961478b3311aa25e2030c9f300462a745658a8e80ab0c74011404f809e177c35c404f8bbe32fc42b404d87fe0254204404997122e0c2678b8e805b01d400285e50bae15e44e08101223e311a015c01f00ea099c01585df001e00b414c880300aa013448f85ed0091013603a80551006177c026804f14c6266406385df001e17b42c68022809f177c007820d00c217b402740618bbe003c2e0806080ab01d440185df001e170452f8929156617b410689e5239901262ef800f0b8224c437c8613104e1fec28788f6805b177c00f82670056003c2e0828b01be00b40248055124e24ac49885eb041e018624291cc80ab09bc2ef804d001e013e0c9806d1f363fdc74d8fd1010a01941cf40498bbe003c2e08048805b037c2ef800f0b8200b4024ca9d155a24a410585eb27ae16da016c26f0312037c03a802d009e01245da404f81be177c0078075074a178401283f703921e4c54d89f113ea29ec37d80c912f60bc44f6402d805a17840c58448805b01d45da83e911f500ae2ef800f00ea06f4401829901be0282014c3eb1ccd00861c18020803f367c00f802b005a01d41368003051a0a4c4c18c2301a200a414b833301fa335c027800f0046018403a80290006038c00b860d0b02064c7418f8119aa3f12027c28d04da335c14b85930aa61d5a016c29300062f9406980cb076d00ae00f807504da000c14682931306001429685350056085c0a08096805714d4296807504da000c14682931306308c0688005028214d40148cd704c6101432c82cf133227e49688186803f007c2b6801f052600ac6cf800b0006260c61180d10a5a14d4002896b0006458414b800f005200b486f920d183e106c4fa8ac306de2a7a005c293052e003c01484a1001500ae6cf801f0a6a14b414980031306308c0688029000a25ac2f3802d005633dc48c402d852e003c01480032356106c2128a8122c22f5a015cbab183e288a00fc01f000a273c00f8003051a260c61180d1000a00ac345853f005a09148aa8a3d169100b614980031306016c2a080031306308c0688297057e003c52e802d0ab2011e4ac82e6805b00a400180471756013c90586da805709b4001828d0526260c61180d119ae00ac2978097042e00b2015c003051a09b466b801f0526260c61180d1052e00142c98a0300e200ac02b8be5005b00a40118405059e131c4fc92d113322d54552402b85d20a5c2c980031306308c068802901c64594184800f00aa01e454d8017032618347418f811f8a00ac0164079852e003c0148481083e48346164055852e003c01490df1536483402a923c80e300a414b882b001e437c54d920d00c3101402ac2cf25a1007e001828d0526260c61180d1052e14dc29887bd003e015415782451056164c0118289052e003c03085e71535018600180e3002e398c7b68fb50aee0e4a02ac00318461ef429d8537051a0a4c4c18054803f000c61187bd0a7614dc14682931306007c02ac07504da098c00c915511a5007e0018c230f7a14dc14682931306034414b82af003e09b42f383f721b62a6c9d491ab1445007e001828d18461ef429d898301a2098c009801f26fa18bc9e0404f8052000c7658e651f6e14e4819404780062ed481a800301c639c48a08fba807708a4764400397a22c1c023829700aa01e401d8002808f03dc02791b1008e2c1c6cf8b76809f2c1c8d88047009e2bcc1468475052e19fc20484a109da12749069165001e11ac0c98b0714ba2bcc02380fb01ea08ac9318a0480930fa44154047851a46c45798b07008e052c52e882b049a0f2464d4047a36221fc0238d13172d011e5838029052e127c00593c8805b31e45724017802e2f4483280471efe01242048403273641cc00b8bd120ca00b41de8af907ae421422a907908ce12b2024d073002e2f448328f7f005a4e6c1de8af907ae117483f845507e241e466784671362315a023c017005a293200bc02d00e241cc0239083002e0182023ce8100c2011c1f78f7f0a960124740802b04621d8c886806100e2003c0238fc320e641ac046842318a6021a046cf7f005608c43b1910d20e63354132841b18a63f9a023cf7f0a96170401590731dae03a402391f915c241aa024c0610b8201c4839808d00921e0c0078ed70852011a046c0611efe152c0388e81005641cc007809904ca3f9c2d282310ec61de4886808d109a108c62983ef20d502667bf90730a423b5a046c57904a901c60388061a0ca4ea403040718bbe420c7408f7f00e23b5c1328fe70b4a181455e40719efe177c841854b0c0a3a04015907301d230948358047813e3dfc841854b008e46b41f592a080bf177c00b402d80be3b5c01680412436421202fc02d01c6027c7bf805f2106152c02388b7235a0f5c83583eb122901869cd8f7e805b4194071802d1f86018474093a916f23dfa030d06501c603dc76b806104ce3f9c9d18f7e80c303dc07d80f500c2))) (q (q (ReplayFast.packedGroup 6 0x11e4be8041019601bc14a8037018202d40358705022620ac4eb8c310be6011a035c97d07de02d40658037000201040378295013e4f5c08585f70eee30ec0618b3500462f5c03580d08197509c4be406f92fa01048de806f12fa01040148295051e00742ef867f000203cc065847507f2486c13b8b6d01820fbc35d84bd08d627fc56983cd0b75032e065897c80df01bc4be40cb82860eea037c041003a177c1fc921b0da20b9c140405f985a109c081402f819209f45e640299cd239cc0658e6500be39c40178e67005239b401c806f0066068c71b406f8196399402f8029005e10147388cbf1cde150c7338e6d00721a5c1328e491186039c3e1402f807200a473680cb1cca017c738802f0066010c1f78e1900de39bc2a1860d114e206c3b68e730276395411a8e36805f00bc0378e6e805f00e40148e6d0196399402f8e710c1a0fbc70c88a710361db42e28e368053032c732805f1ce239cc1fc8cbf1c3239bc2a1860d02c200cc0178039034e23d401441618072032c7328e7307d6399c20a8e5507f2386402f8e711c6e0b1c19740cb874a38dc7398cbf176a4e6a037ccbf1ce5018e90e8598805b17b40638385041a492406587df0e8e00b43f987ff00c6019c8ac91710e42169404280cd030601bc42f40cd84e206ec57280cd0ee901be063817f02f60af2013c5a5010a009c037870f0e461c9c3bc852b07620a84584415f8d8e2e1208fc15f10a1047637a811c8237177c02241138bbe187a080c5df28ad03ce2ef940081b7003488a408f864213ea035c49107a900ae08d842500d500362f3802b001900b62158345148500ae016804f0bbe09ac2cc802a80b305844cc400d801a016403a89d70c86411202cc08f001b0164250800c811f190c04780db0bbe03cc02f8075009e2eaa079c6370852034a047c05f00ea4f5c4294083930a10a4079405980ea200a006c0db001a01642ef808322c623046388162810701642ef80c8801b01d44b6800d21c10166027896d010601d4006828b04ce438402c83af0bce023a041c96d02e10036041800d00ea279418983ba8107003408082b90c6614c429b82b5039601d48b182670b5e07a4239808282030054a0d804f0202036c12f4101822601d4027800d062226441dd83150065020e4eb808281ef200c4eb400d820201d4006870110e6174c07b816903c2089c184400d82024e3ca0a800d02d201d40b783e9023e23a488e927f0566111a0b7d191042505a628a911b001b137c1fb807d001904060b4810102dd05c603a805f0cc504062f285d700ea04020b7c0750bbe4594683849f001e008c0ed84b90b7a1614145816282d315542f38c94819710ac5a5942c800b1ddc1f383ad000a1042035c42700d5029e00e81728103068c83b4065870a031c0db40578bbe2ecc2fb875d00822d4c06582ad0d7e0c2a022c295008a0cd416a8333093a12843ca81570ade015c03281b924c90196022833505aa1e5430e8a3d051e170a022c86d247e0114053849d094205a4032803f010206fc9324169a49e01f2032c56f288a0a3c316824522aa4b8c9b140038006019202fc00300bd03be00180ee8257000c0954167800625020b2c003047d058e001820082c3000c0f8415b800619ca0acc003036504a6001812882ab000c0b8415380060e52070c00301c1052e001822e8293000c3c5414580061292002c00517f9050600285ac827b001459241378006138a09ac003120d04be00182f88247000c308411b80060f9208cc0030509036600280d8822f000c0de4115800a15aa055c00301550436001811481530014054410b80062202083c003196d040e0018b2a81ff000c63440fb800a2f6207cc005173503de0028a4a81eb000c58840f380062322075c0050439038e002813481bf00140c640d380062412068c00311f5033e00192b68197001487840c980060a62062c003043502fe0018944817b000c49f40bb800623e205bc003125902ce001891e8163000c49040af8006248a050c0031211027600189268133000c4924097800624aa04ac00312a1024e0018966811b000c49440898006257a043c00312b901ee001893080f3000c47b40718006242a036c003126d01ae001891a80b7000c48640538006244a00fc00310d5002e4b78003817a000c149801f0669000e0058d9f00a60a5c00782930006008c41580bd1306483402d847500d601b40388a7d15564d4c4f8407196ae1e9c3a4883100e2051c32980b721da27fa038ca8b268a27b2036c00311122f92035c98f133e262c34f808912f6178c1dc405ba41a008c1dd8197255e505423c848f09be1b3c4c7899f132e25ec21b847280a70a5c007805300461bcc36791cf098e459423c864b0526000c90680bd051a4c8c26f91611306188c0f6805b08ca440441a88370fce1e843d68b57040627c202dc0230012016c12e8a931522263432a8a8c80a74cc400183050612054c08b80b0809f000c03d40399c7200e465f8e84807301c403c8e7900d601b4147826504ce3a0c70d8031002e18342a380390ec61d9c5708789225a39dc02785cb19ae1a4419b80531d0901e600b8e7900d601b41338e830c1a151c007940104ca386c01c803115c239dc1f58e8518121564681858a80e3005c73c806b04ce3a0c306800e80d701ac036c1491ce901ae72580171cf2) (ReplayFast.packedGroup 6 0x2fc03880bd01761614026885914da034c1038052809b013403e813e80e3015c00f804b017e50548b1807114da4d1405d405780ae007a037c85900c3190c0ba4057a82e012c2148ab919f62c1402b8a6d10b201f4096813e80af10a40258ab9071e015c0bb8a0909a616fa02bca770df610a402589a500ae20a455c915d282a33ec3d28b05103a0184306943e80c311d4a058a7680a729dc23a8b80809b0184096404ba576012c277807d009a275c0cd404d809613bc0ea404b8bce49ec27585e100961c0432e863b0c7a1adc91e814107560132025c4e10e02146c0ef86810d6a1adc31d862901c50106020921b074a012c012804b07de42bc03b83f921860fec86480811f3d012e02583ef00ca003c02984290836025a032c4170021012e1fc8781006d009e21586f911ce1fe441190f50fe61e648ac87ff0302133410683850bda031c032884f22e2074c42e92a918fe012c2b180850146150c066802680d7081c1cb87a70e92207c8e54063801e27e421580a0805f064c0074001800200ba030c0010105000e000800280bb000409540578002059a029c0010251003e000800e808f00040a940458002037201fc001167d00f600082508057000401540378002045a018c00118e1007e00080fe803b00045b540198002166200ac00113c5004e000801e80170004005401180020322003c001279100160118119016d00060008005002a147a000c29527ae005402f8000800b06bc00380150022177c0028403051e004c65f82d701e62ccc136803f11b22c8c60d80da80270a3c2ef8011000a100c2048007002a09b4365809b033a2da494284f3026619fc0754005802a0004085800500261afc46e83eb002a12841ef80191bc632fc91f84410e490066009828f000a1afc01b80f3061607a446c80188027005400080131876042a009c005002646f40188037029d004e00288dd002a12840008043021617dc0a69404800b005400389e5003a0004194830d0022177c15682fd055609b414786cb080a131c018801326ce098c29a84e902160594a028c85000a3072018c001002a02d200ec007143e005401e84a105d20afc00885df0c0a00747108e3f1d4a0114018891105561b2c72840458022177c302801d1c4238fc7528e5d237e00c464189110ec614a47288789054a0cdc365403d802a279201dc9e5004605945a7834900f5001e00a803b007a1afc02380070e0e0112023c01502160002022c33522ca076a01fc0110bbe0a3c3e0826c807b1afc5be8295009e09fa01dc04f138200f4000832d002a00442ef810b0bee001c1fe8707029600fc21f803a807f00a41e6864320ad00f6000832d002a378c65f80d5052a052c027815b0051005614a804f0e0a015c0038cbf000200442ef803f002a00f40228b7d027100f600a804f0e0a015c0038cbf249e513c023838907d601749654015807e013c3828057000e378c65f8cfb0bee000405380110bbe1814318918f0c7218840308015237a18040528e17040a00f4074846f02b6244405c808b1d8500fe027870500ae001c6f19445197e33ec2fb840b0002493c05385070022177c302810d08661f4c3b68053007e463c31c8621002a05448de840307a603bc03081150d8a02942a0843107963adc1c685a7224501863828057088a001a01fc05300ae040c0278705000e32fc05380110bbe011c0228b7d081200fc3a2404796fa011a029c103009e1c1402b80071bc632fc67d924f014e0e2424e844100a6513c1f58a0100bb28f45234053812a014c04980890872021a02bc001249e015c02e80a1083a27d202ec057052a014400080a700ba10740308069024e018c5d1808f16cd018e0a293451581018620e899280bb01e403681032682051202bd24f13e60a5400080a7028a008c02b899080a3323464d4047a23a05b44c0401d8022177c3028ea51c423a4c71f85a325dd006e5058038803301fc008c7d10022509c14a80c10022187430c80470032046c65f85df0036056419a833307fe0b9415682fd096e20ba00dc01b0022006408d8047197e177c19a833305ca0bec15582ad05fa180c0fd819f09fe12d425d83fe803700440238019023600740f1801b00c60a5401fd4451bc632fc19a833305ca0aac17e84ff09be1a3a00dc4a100330a3c33f8295008e0cd41998011197e00640cc82ab05ca00fc13280f902b900660088047197e0cd4a1383330032007402882e5003600fc060826503d60244088819f01ae46ec1244051a88a32fc17e82d509fe26ac5f0911d095e014200dc33311ba030406286a48033011c008801d0e0a513c2e781df03c25114199833501fa186400c88dd07e60f8a00cc2fd09fe137c4d540118d7e011c14a833500de006c008825f01e600dc04f87d7051e0064a278149098e018200cc01d0022006c12f804700de0a540798037066a1f5c15f89e519323df2008c047006e006c25087050202044c2fa806b076e004400c805d052a177c19983350f7e04f416b855b068501ae2508101288d006e060829507f2006c90e81df00d603cc1f782ff0202000400e809f153600e400b83cd028a2cdc01189f300af4d1455c401b808200041f78057003602d608580d91c15015e14a806f008e02d402b8334816b01bc02080b5008e0554147803701c21afc07d406f835e011a035c0f30fd5)) (q (ReplayFast.packedGroup 6 0x15740364001801a00f4001800f000e006c03d89b7185603040008bb10f464564002826c80030034186800117ad006e01e8035003620f4011401b800e003401e8003006a003c215806d020e1354244836d190a007c18680d10003000453d4007807a000c01a800f000e006c215929500d9006e003810b00062b64007803d006a081c8ee87a5103a019400783df25362b32003c00f007a00d437d800713ca02ac035806916a10016125825922e2006a001c25b003a00f4002830d004a012c01a800f00460ccc00189f9014225d410c4003807a0c3400184950825000e01e804b001a003c8ae87ab0eaa049c23d8ac700061f3c27292d10d720b6c1eb4003824e012c01e8acd27ba2c7c9688b150556000c77e401d800a0c3401280350096033c006801d065227940118029004e01ec5668a850302049c01080c70091009e01f8329061a003c013842b0cde02ba013c02306520c340078e0f15de1fdc448888d150602bc3a4812723c2009a014c9f900c62bbc4f64005809600d4007802b0046125400280a1285a1ffc3d6915d008600f2002c04b000a147a013c02700910016012803500460c8401e804b001a0074015828b006a008c190803d092a003c37c801b070a00b443188f327b200a4002402d806a008c18c8495001e03d40198891111a00b2015c0250096003400789f9007e008c0158c2d02d600741458863159a4f7400d8a950bda16244798ac68057012c28f4025804a096c01e804b006a008c19a803b107a12540158062807700d400f8025007a0c6c19a804b04b602b2012c04b004a002c5594025806a012c067800d00761e3c4b8800b0046014c26384e509e2125408e81d5068e009419884a1223a2aba01dc1b10076012c005800d004600d40298495273e0104198923d0ea60114023804380860126145801a808f012c006939f247a1d4c00786f9003e033c0928d850516003c00d83a9158a02dc45288a1004d011601a8495003e003c00981d507ae0a2c00d804306ca026444b8893004e2a4a021c00f014221e443a80630059010601a8023092a014c0ea80248077012c26381d500fa003c37c801f006a008c02989e5166204d463281d9028e1fcc1eb91590516006c2f6884f04f200ec04c8359014100ee2f68cf918fe019c51f858115ca0ec43b9403985161cec00d403580122642019c00f085605aa017c31722d900ae00f8125063e0092014d42d0fea1d4426b8ddd049e039408f40258776004c019401d89ca1df200dc00914bd00660078045285d005e2628023011a26445b28a7e8027004c11684a0802701f4009800d03ad004e020800d19ee14b4009801700fa4a4420282151886043a00bc3a5004a004c006836b0086486c0209263003e042c20283df00fa0174a26801b0dc60124034812280270e94012807d09da00da008c08d0013002c00c80110026003c0c98023003a00f40048079020600a2004c00b0022004c00c800f0326008c00e802b007a012c5bd8429133e4104003800906de005a015c03d0046003c0c9830d00560144078402b80f200a624b8a56803b003c379804b0516200c00b84c5061a007403c806d015e02cc24b86530bda0bd43498286803b003c37980690852267c4c3898b070a2c0c2f68653104209d441888708027008c0278019005e3ab4027800b0096004c1868803007200f400384fd06de0022009c02f00220afc027800b00960064014807505b60b5c7558e41007238cc72f854b006a041489187690f3e2c8c2458ea300263aa434b81ab06f6295c88c40138032013c0178011005239047198035057e01d4755854b22461d9c89681050072002c23a85131d36004c03c91190852388c65482651ca5004e017804f1c66049c0098a570079004e0148e411c6600d415f80751d56152c89187690f3e1d8c3c4821f071e0ca41b9837b0cee0ce43758e530006391c0099113085233942948c828027007417a829f0b3e18242b280130a55007602d828b03810046027800b00960064008802f0c863ab2008c011003e002c025800f0326008c00e803d005601e4105842900a900ae24b806910ce01b200ec00b009601ba008c00b061a03da005c019005e013c00e800b002a008c017800f051604bc4f2805900d201ec51280b280170054011802f0022002c616803b008d002e01e8491001620f49179393061a275c415800906de0d842ea81091319002e01e802b00be042c212842723d23214266800a80ab057c0da4015802a00bc1458047001e00dc4f2805900d201ec05985ed0321011e00c804f003b27945754015804600f400e8007026e015403c8047175a00544f2861480ab00640178007009e00ec24b8aea807700dc01d400780ae00f402a801f061a04c4099882b000e128424e82150cc245940ab818f0af2037c0544007800e4f5c081842901da00640278afc80af03040e484ed007a015400f81c9098e20ac008864d000e040c0398c2d0856358c011883d149d00f604e800f153a10a401e801902ca013c74d405386a2007a018cd3f0fea207426c867706d245f200fc0530062007c42c8a6c80a700c4026c04b00c1007e53b800f0df602c400f804d28221e9c3d48831104629bc2c28b610d8e122c332404d94de02c4007801f168e00c40258236806329dc0588a73001e121c018942e803f29dc02b801f0096) (ReplayFast.packedGroup 3 0x800700120014001804d098a0a9a003c0050002000c0058037001e2acc0468ab913e6226c44f8d3f006200e45474005800a001c00a808c800f0014001802313ca002400c8ab2800b002400084ed19ea11d400780230de603044878121002e004a000c011000a00040118035007a003c8ae87a5103a1eac3e48b7b0006001c2078aac800f178c64c8ab9001e33ec94d8ab0800b008c01a803d001e2dec4f98023006a00f49a28023006a00f40078b7b00062ae2000c035007a000c000800515b227e49a28022800b00f400283210045001601e8207001e4e743d587fb005e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28357 : (runProg 6 (evenMask 217) (s28357,get4 s28357 0) p28357).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4205 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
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
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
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
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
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
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h20 h38 h42 h58 h76 h82 h84 h86 h88 h94 h99 h100 h102 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28357 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R (R Z7581 u94 94) u104 104),(R u1 Z4 1)⟩,⟨(R u15 Z761 15),Z5091,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R u102 Z1972 102) u104 104),Z6008,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6696,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z195 1),Z4158,(R (R Z7729 u58 58) u94 94),(R u1 Z195 1)⟩,⟨(R u88 Z1161 88),(R (R Z5239 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2249,Z6156,Z2249,Z2249⟩,⟨(R u127 Z3153 127),(R Z6836 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4747 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1376,(R Z5540 u124 124),Z1376,Z1376⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6312,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3293 127),(R Z7049 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4913 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5777 u100 100) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2658,(R Z6542 u104 104),Z2658,Z2658⟩,⟨Z3536,(R (R Z7246 u82 82) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3828,(R Z7633 u94 94),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5135,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2039,Z6040,Z2039,Z2039⟩,⟨Z2912,Z6726,Z2912,Z2912⟩⟩,⟨⟨Z249,(R (R Z4229 u20 20) u84 84),(R Z7762 u58 58),Z249⟩,⟨Z1254,(R (R Z5262 u20 20) u84 84),Z1254,Z1254⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R Z6190 u82 82) u94 94),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u124 124)⟩,⟨(R Z3202 u58 58),(R Z6873 u58 58),(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨Z459,(R (R Z4770 u20 20) u84 84),Z459,Z459⟩,⟨Z1413,(R Z5596 u124 124),Z1413,Z1413⟩,⟨(R u49 Z2510 49),Z6410,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,Z7114,Z3328,Z3328⟩⟩,⟨⟨Z671,(R Z4966 u76 76),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5836,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2705 49),(R Z6568 u58 58),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3613,(R Z7278 u82 82),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7670 u104 104),(R u65 Z68 65)⟩,⟨Z961,Z5168,Z961,Z961⟩,⟨(R (R Z2130 u97 97) u106 106),Z6090,(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R Z3013 u124 124),(R Z6761 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4458,(R Z7828 u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1289,(R (R (R Z5290 u20 20) u84 84) u124 124),Z1289,Z1289⟩,⟨Z2344,(R Z6222 u82 82),Z2344,Z2344⟩,⟨(R u63 Z3235 63),(R Z6925 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z512,Z4818,Z512,Z512⟩,⟨Z1464,Z5655,Z1464,Z1464⟩,⟨Z2541,(R Z6448 u58 58),Z2541,Z2541⟩,⟨Z3417,(R Z7145 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5010 u76 76) u124 124),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1831,(R Z5871 u124 124),Z1831,Z1831⟩,⟨Z2753,(R Z6635 u104 104),Z2753,Z2753⟩,⟨Z3665,(R (R Z7346 u94 94) u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z141,(R (R Z3982 u20 20) u84 84),(R Z7692 u94 94),Z141⟩,⟨(R u86 Z1058 86),(R (R Z5214 u20 20) u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2189,Z6124,Z2189,Z2189⟩,⟨(R u127 Z3063 127),(R Z6817 u58 58),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,Z4694,Z349,Z349⟩,⟨(R Z1337 u94 94),Z5443,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2377,Z6270,Z2377,Z2377⟩,⟨(R u127 Z3258 127),(R Z7017 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z576,(R Z4864 u100 100),Z576,Z576⟩,⟨Z1503,Z5728,Z1503,Z1503⟩,⟨(R u49 Z2596 49),(R (R Z6508 u94 94) u104 104),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3467,(R Z7197 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5049 u76 76) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1900 102),Z5959,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2796 102),Z6668,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3716,Z7429,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3793,(R Z7590 u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z765 15),(R Z5105 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6016,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2862,Z6703,Z2862,Z2862⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4194 u20 20) u84 84),Z7742,(R u1 Z206 1)⟩,⟨Z1181,(R (R (R Z5245 u20 20) u84 84) u124 124),Z1181,Z1181⟩,⟨(R u42 Z2255 42),Z6164,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3164 127),Z6843,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4751 u20 20) u84 84),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1392,(R Z5548 u100 100),Z1392,Z1392⟩,⟨Z2476,Z6330,Z2476,Z2476⟩,⟨(R u127 Z3300 127),(R Z7067 u58 58),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4923 u20 20) u76 76) u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5782 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2670 u20 20),Z6547,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,(R Z7252 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7640 u94 94),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5140,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2049,Z6054,Z2049,Z2049⟩,⟨(R u113 Z2940 113),Z6736,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4238 u20 20) u84 84),(R Z7798 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨Z1260,(R (R (R Z5266 u20 20) u84 84) u124 124),Z1260,Z1260⟩,⟨Z2319,(R Z6203 u82 82),Z2319,Z2319⟩,⟨Z3211,Z6878,Z3211,Z3211⟩⟩,⟨⟨(R u42 Z474 42),(R (R (R Z4774 u20 20) u84 84) u100 100),(R u42 Z474 42),(R u42 Z474 42)⟩,⟨Z1421,Z5603,Z1421,Z1421⟩,⟨(R u49 Z2518 49),(R Z6423 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z7118 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z689,(R Z4976 u76 76),Z689,Z689⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R Z5855 u124 124),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨(R u49 Z2718 49),Z6610,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3617,(R (R Z7286 u58 58) u82 82),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R Z7677 u58 58),(R u1 Z89 1)⟩,⟨(R Z967 u84 84),Z5179,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2135 u97 97),(R Z6098 u58 58),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6781,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z309 15),Z4498,(R (R Z7832 u58 58) u104 104),(R u15 Z309 15)⟩,⟨Z1294,(R (R Z5300 u20 20) u84 84),Z1294,Z1294⟩,⟨(R u42 Z2349 42),(R (R Z6230 u58 58) u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3242 63),(R Z6971 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4836 u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,Z5693,Z1471,Z1471⟩,⟨(R u49 Z2547 49),(R Z6467 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3434,(R Z7156 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5017 u76 76) u100 100),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1835,Z5891,Z1835,Z1835⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6642 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3686,(R Z7355 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z159,Z4038,(R (R Z7705 u94 94) u104 104),Z159⟩,⟨(R u86 Z1112 86),(R (R Z5222 u20 20) u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2218,Z6130,Z2218,Z2218⟩,⟨(R Z3094 u58 58),(R Z6822 u104 104),(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z366,(R Z4702 u124 124),Z366,Z366⟩,⟨Z1341,Z5509,Z1341,Z1341⟩,⟨Z2384,Z6278,Z2384,Z2384⟩,⟨(R u127 Z3263 127),(R (R Z7021 u58 58) u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z581,Z4879,Z581,Z581⟩,⟨Z1510,Z5738,Z1510,Z1510⟩,⟨(R u113 Z2621 113),(R Z6518 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3493,(R Z7222 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5058 u20 20) u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1923 u97 97),Z5968,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2806,Z6674,Z2806,Z2806⟩,⟨Z3733,(R Z7442 u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7611 u58 58),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z5114,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u99 Z2015 99),Z6024,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R Z2881 u24 24),(R Z6711 u58 58),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4203 u20 20) u84 84),(R Z7750 u104 104),(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),(R (R Z5252 u20 20) u84 84),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2259,(R Z6170 u82 82),Z2259,Z2259⟩,⟨Z3177,(R Z6856 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z437 65),Z4757,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1397,Z5572,Z1397,Z1397⟩,⟨Z2492,Z6338,Z2492,Z2492⟩,⟨Z3320,(R Z7081 u58 58),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R (R Z4927 u20 20) u76 76) u84 84) u100 100),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1628 u24 24),(R Z5787 u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6555,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3572,(R (R Z7265 u82 82) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,Z7647,(R u1 Z41 1)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z5146 u124 124),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R Z2053 u38 38),Z6070,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2952 113),Z6744,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4245 u20 20) u84 84) u124 124),(R Z7820 u104 104),(R u86 Z276 86)⟩,⟨Z1268,(R (R (R Z5272 u20 20) u84 84) u100 100),Z1268,Z1268⟩,⟨Z2328,(R (R Z6207 u82 82) u104 104),Z2328,Z2328⟩,⟨Z3220,Z6889,Z3220,Z3220⟩⟩,⟨⟨Z491,(R (R Z4780 u20 20) u84 84),Z491,Z491⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5611 u100 100),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2527 113),Z6432,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,(R Z7123 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z693,(R (R Z4981 u76 76) u100 100),Z693,Z693⟩,⟨(R u99 Z1811 99),Z5859,(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u113 Z2732 113),Z6619,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3632,(R Z7321 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R Z7681 u58 58),(R u65 Z116 65)⟩,⟨(R Z1044 u22 22),Z5187,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u42 Z2141 42),(R Z6104 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 Z3024 63),Z6788,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4530,(R Z7845 u58 58),(R u79 Z328 79)⟩,⟨Z1302,(R (R (R Z5305 u20 20) u84 84) u124 124),Z1302,Z1302⟩,⟨(R u42 Z2355 42),Z6242,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3250 127),Z6978,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4849 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,(R Z5707 u124 124),Z1492,Z1492⟩,⟨(R u113 Z2569 113),Z6482,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7166 u58 58),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z730 15),(R Z5033 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1844,Z5915,Z1844,Z1844⟩,⟨Z2781,(R (R Z6652 u58 58) u104 104),Z2781,Z2781⟩,⟨Z3692,(R Z7380 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4106 u76 76),(R (R Z7714 u94 94) u104 104),(R Z167 u20 20)⟩,⟨Z1141,(R (R Z5227 u20 20) u84 84),Z1141,Z1141⟩,⟨(R u99 Z2230 99),Z6140,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3124,Z6827,Z3124,Z3124⟩⟩,⟨⟨(R Z379 u24 24),Z4718,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1355,(R Z5519 u124 124),Z1355,Z1355⟩,⟨(R u102 Z2394 102),Z6288,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),Z7034,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z588,(R Z4896 u124 124),Z588,Z588⟩,⟨Z1519,Z5751,Z1519,Z1519⟩,⟨(R u113 (R u99 Z2632 99) 113),(R Z6528 u94 94),(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3500,(R (R Z7231 u82 82) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5062 u20 20) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1958 102),Z5990,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u63 Z2824 63),Z6683,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3756,(R Z7461 u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,(R Z7626 u58 58),(R u65 Z24 65)⟩,⟨(R u79 Z794 79),(R Z5125 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2035,Z6032,Z2035,Z2035⟩,⟨(R u88 Z2892 88),Z6719,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4210 u20 20) u84 84),Z7754,(R u65 Z237 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5256 u20 20) u84 84) u124 124),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R Z6182 u82 82),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨(R Z3198 u58 58),(R Z6865 u104 104),(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u65 Z447 65),Z4764,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1404,Z5583,Z1404,Z1404⟩,⟨Z2503,(R Z6346 u58 58),Z2503,Z2503⟩,⟨Z3324,(R Z7107 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u88 Z1649 88),Z5831,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u124 124),Z6563,(R (R (R Z2698 u84 84) u100 100) u124 124),(R (R (R Z2698 u84 84) u100 100) u124 124)⟩,⟨Z3589,(R (R Z7274 u82 82) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,Z7662,(R u65 Z62 65)⟩,⟨Z934,(R Z5153 u100 100),Z934,Z934⟩,⟨(R u42 Z2084 42),Z6082,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2958 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4406,(R Z7824 u104 104),(R u86 Z287 86)⟩,⟨Z1285,(R (R (R Z5276 u20 20) u84 84) u100 100),Z1285,Z1285⟩,⟨Z2339,(R Z6214 u82 82),Z2339,Z2339⟩,⟨(R Z3228 u94 94),(R Z6900 u58 58),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4799,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1452,Z5644,Z1452,Z1452⟩,⟨(R u113 Z2533 113),Z6439,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,(R (R Z7127 u58 58) u94 94),Z3394,Z3394⟩⟩,⟨⟨Z704,(R Z5004 u76 76),Z704,Z704⟩,⟨(R (R u99 (R Z1815 u97 97) 99) u100 100),(R Z5866 u124 124),(R (R u99 (R Z1815 u97 97) 99) u100 100),(R (R u99 (R Z1815 u97 97) 99) u100 100)⟩,⟨(R u113 Z2743 113),(R Z6626 u58 58),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3641,Z7338,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3903,(R Z7687 u58 58),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u86 Z1051 86),(R Z5192 u124 124),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2149 42),Z6112,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u127 Z3056 127),Z6808,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4550,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,(R (R Z5309 u20 20) u84 84),Z1324,Z1324⟩,⟨Z2364,Z6256,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z6994 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z567,Z4858,Z567,Z567⟩,⟨(R Z1496 u94 94),(R Z5714 u100 100),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2575 113),(R Z6495 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R (R Z7177 u82 82) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z735 15),(R Z5043 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1894 u38 38),Z5947,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u86 Z2792 86),Z6663,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3703,(R Z7412 u94 94),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z4123 u20 20) u84 84),(R Z7720 u94 94),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R Z1153 u24 24),(R (R Z5234 u20 20) u84 84),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u42 Z2244 42),Z6148,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3137 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4737 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1369,(R Z5532 u100 100),Z1369,Z1369⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6306 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7043 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z618,Z4902,Z618,Z618⟩,⟨(R Z1525 u22 22),(R (R Z5766 u100 100) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 (R u99 Z2636 99) 113),Z6538,(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3517,(R (R Z7238 u82 82) u94 94),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5069 u20 20) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1968 102),(R Z6002 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2841 127),(R Z6688 u58 58),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3761,(R Z7567 u94 94),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R Z7586 u94 94),(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z5102,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z6011,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2855,(R Z6698 u58 58),Z2855,Z2855⟩⟩,⟨⟨(R u1 Z199 1),Z4170,(R Z7730 u94 94),(R u1 Z199 1)⟩,⟨(R u88 Z1162 88),(R (R Z5242 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2252,Z6159,Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R Z6837 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4748 u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1388,(R Z5543 u100 100),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6318,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R (R Z7052 u58 58) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4917 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5779 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2661,(R Z6543 u104 104),Z2661,Z2661⟩,⟨Z3540,(R (R (R Z7247 u58 58) u82 82) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3829,(R (R Z7636 u94 94) u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5136 u124 124),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2040,Z6042,Z2040,Z2040⟩,⟨(R u49 Z2927 49),Z6727,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z258,(R (R Z4230 u20 20) u84 84),(R Z7765 u58 58),Z258⟩,⟨Z1256,(R (R Z5263 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2295,(R (R Z6192 u82 82) u94 94),Z2295,Z2295⟩,⟨(R Z3203 u58 58),Z6875,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨Z462,(R (R Z4771 u20 20) u84 84),Z462,Z462⟩,⟨(R Z1416 u20 20),Z5597,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u49 Z2511 49),Z6411,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7115,Z3351,Z3351⟩⟩,⟨⟨Z680,(R Z4968 u76 76),Z680,Z680⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5837 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2706 49),(R Z6603 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3614,(R Z7279 u82 82),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7671 u104 104),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z5169,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2131 u97 97) u106 106),Z6091,(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨(R (R Z3014 u106 106) u124 124),(R (R Z6763 u58 58) u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨Z300,Z4470,(R (R Z7829 u58 58) u104 104),Z300⟩,⟨Z1290,(R (R Z5291 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2345,(R Z6223 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3237 63),Z6936,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4823,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,Z5660,Z1465,Z1465⟩,⟨(R u49 Z2542 49),(R Z6452 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3418,(R Z7153 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z719,(R (R Z5013 u76 76) u100 100),Z719,Z719⟩,⟨Z1832,(R Z5872 u124 124),Z1832,Z1832⟩,⟨Z2755,(R Z6636 u104 104),Z2755,Z2755⟩,⟨Z3668,(R Z7350 u94 94),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z146,Z4002,(R Z7693 u94 94),Z146⟩,⟨Z1075,(R (R Z5218 u20 20) u84 84),Z1075,Z1075⟩,⟨Z2212,(R Z6126 u94 94),Z2212,Z2212⟩,⟨Z3091,(R Z6818 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z353,Z4697,Z353,Z353⟩,⟨(R Z1338 u82 82),(R Z5452 u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2378,Z6272,Z2378,Z2378⟩,⟨(R u127 Z3259 127),(R Z7018 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z577,(R Z4865 u100 100),Z577,Z577⟩,⟨Z1504,Z5729,Z1504,Z1504⟩,⟨(R u49 Z2598 49),(R Z6510 u94 94),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3488,(R Z7215 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z744 79),(R Z5051 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1901 102),Z5960,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u86 Z2797 86),(R Z6670 u58 58),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3718,(R Z7436 u94 94),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3794,Z7592,(R u1 Z12 1)⟩,⟨(R u15 Z766 15),Z5110,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1977,Z6018,Z1977,Z1977⟩,⟨Z2870,(R Z6707 u58 58),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4198 u20 20) u84 84),Z7743,(R u1 Z211 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5246 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2256 42),(R Z6166 u58 58),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u127 Z3165 127),Z6845,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4754,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1393,(R Z5550 u100 100),Z1393,Z1393⟩,⟨Z2477,Z6331,Z2477,Z2477⟩,⟨(R Z3316 u124 124),Z7070,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z643,(R (R (R Z4924 u20 20) u76 76) u84 84),Z643,Z643⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5783 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2671 u20 20),Z6551,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3557,(R Z7253 u82 82),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7641 u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5143,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2050,(R Z6058 u94 94),Z2050,Z2050⟩,⟨(R u113 Z2943 113),(R Z6737 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4241 u20 20) u84 84),(R Z7800 u104 104),(R (R Z271 u22 22) u38 38)⟩,⟨Z1262,(R (R Z5267 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2321,(R Z6204 u82 82),Z2321,Z2321⟩,⟨Z3214,Z6881,Z3214,Z3214⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4776 u20 20) u84 84),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5604,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2524 49),Z6426,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z7120 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z690,(R (R Z4977 u76 76) u124 124),Z690,Z690⟩,⟨(R u99 Z1808 99),Z5856,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u49 Z2719 49),Z6611,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3618,(R (R Z7289 u58 58) u82 82),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,Z7678,(R u1 Z90 1)⟩,⟨Z1023,Z5183,Z1023,Z1023⟩,⟨(R u42 Z2137 42),(R Z6099 u58 58),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨Z3018,(R Z6782 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z314 15),Z4502,(R Z7836 u58 58),(R u15 Z314 15)⟩,⟨Z1296,(R (R Z5302 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2351,(R (R Z6231 u58 58) u82 82),Z2351,Z2351⟩,⟨(R u63 Z3247 63),Z6972,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z524 15),Z4838,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1473,Z5694,Z1473,Z1473⟩,⟨(R u49 Z2548 49),Z6470,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3437,(R (R Z7157 u58 58) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5018 u76 76) u100 100),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1836,Z5895,Z1836,Z1836⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6643 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3689,Z7357,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4039,(R Z7709 u94 94),(R Z162 u20 20)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5223 u20 20) u84 84),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u99 Z2223 99),Z6131,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨(R Z3095 u58 58),Z6824,(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4703 u124 124),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,Z5510,Z1343,Z1343⟩,⟨(R u102 Z2388 102),Z6280,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3265 63),(R Z7026 u58 58),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z585,Z4880,Z585,Z585⟩,⟨Z1512,Z5747,Z1512,Z1512⟩,⟨(R u113 Z2622 113),(R Z6519 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3495,(R (R Z7226 u58 58) u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5059 u20 20) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1955 102),Z5980,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2814 63),Z6679,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R Z7446 u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R Z7615 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z5115,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u99 Z2016 99),(R Z6027 u58 58),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R Z2883 u24 24),(R Z6712 u58 58),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4205 u20 20) u84 84),(R Z7751 u104 104),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5253 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2260,(R Z6172 u82 82),Z2260,Z2260⟩,⟨Z3186,Z6858,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z440 65),(R Z4758 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1398,Z5578,Z1398,Z1398⟩,⟨Z2493,Z6339,Z2493,Z2493⟩,⟨Z3321,Z7095,Z3321,Z3321⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1629,Z5828,Z1629,Z1629⟩,⟨(R (R Z2695 u84 84) u124 124),Z6556,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3575,(R Z7267 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7649,(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z5147,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R Z2054 u38 38),(R Z6073 u104 104),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2953 113),Z6745,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R (R Z4246 u20 20) u84 84) u124 124),(R Z7821 u104 104),(R u86 Z281 86)⟩,⟨Z1274,(R (R (R Z5273 u20 20) u84 84) u100 100),Z1274,Z1274⟩,⟨Z2330,(R (R Z6208 u82 82) u104 104),Z2330,Z2330⟩,⟨(R Z3225 u94 94),(R Z6890 u94 94),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z502,(R (R Z4781 u20 20) u84 84),Z502,Z502⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z5612 u100 100),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2529 113),Z6434,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7124 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z694,(R Z4986 u76 76),Z694,Z694⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u100 100),Z5863,(R (R u99 (R Z1812 u97 97) 99) u100 100),(R (R u99 (R Z1812 u97 97) 99) u100 100)⟩,⟨(R u113 Z2733 113),Z6622,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3633,(R Z7331 u58 58),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,Z7682,(R u65 Z117 65)⟩,⟨(R Z1045 u22 22),(R Z5188 u124 124),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u42 Z2143 42),Z6106,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3025 63),Z6790,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4538,(R Z7847 u58 58),(R u79 Z331 79)⟩,⟨Z1305,(R (R Z5306 u20 20) u84 84),Z1305,Z1305⟩,⟨Z2358,Z6246,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z6985 u94 94) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4854,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,(R Z5709 u100 100),Z1493,Z1493⟩,⟨(R u113 Z2570 113),Z6486,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z7169 u58 58),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5034 u76 76) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1871,Z5931,Z1871,Z1871⟩,⟨(R u102 Z2787 102),Z6654,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3696,(R Z7381 u104 104),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4110 u76 76),(R (R Z7715 u94 94) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1142,(R (R Z5231 u20 20) u84 84),Z1142,Z1142⟩,⟨Z2238,(R Z6143 u104 104),Z2238,Z2238⟩,⟨(R u63 Z3125 63),(R Z6828 u58 58),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4722 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1356,Z5520,Z1356,Z1356⟩,⟨(R Z2397 u106 106),(R Z6290 u58 58),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3269 63),(R Z7040 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z589,Z4897,Z589,Z589⟩,⟨(R Z1521 u22 22),(R Z5752 u124 124),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u113 Z2633 113),(R (R Z6530 u58 58) u94 94),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3501,(R Z7233 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5063 u20 20) u84 84) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 Z1959 102),Z5991,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2834 127),Z6684,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7469 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7629 u58 58),(R u65 Z25 65)⟩,⟨(R Z810 u76 76),Z5127,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2036,(R Z6034 u82 82),Z2036,Z2036⟩,⟨(R u88 Z2898 88),(R Z6720 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z4213 u20 20) u84 84) u100 100),(R Z7758 u58 58),(R u65 Z239 65)⟩,⟨Z1235,(R (R Z5257 u20 20) u84 84),Z1235,Z1235⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6184 u82 82),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R Z3199 u58 58),(R Z6866 u104 104),(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u65 Z449 65),Z4765,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1406,Z5585,Z1406,Z1406⟩,⟨(R Z2504 u104 104),Z6404,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3325,Z7108,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4934 u20 20) u76 76) u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1650 88),Z5832,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u124 124),Z6564,(R (R (R Z2699 u84 84) u100 100) u124 124),(R (R (R Z2699 u84 84) u100 100) u124 124)⟩,⟨Z3596,(R (R Z7275 u82 82) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R Z7667 u104 104),(R u65 Z63 65)⟩,⟨Z935,(R Z5154 u100 100),Z935,Z935⟩,⟨(R u42 Z2089 42),Z6084,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z2998,(R Z6754 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u102 Z288 102),Z4410,(R Z7825 u104 104),(R u102 Z288 102)⟩,⟨Z1286,(R (R Z5286 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2341,(R Z6216 u82 82),Z2341,Z2341⟩,⟨(R Z3229 u94 94),(R (R Z6910 u82 82) u104 104),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4813,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1454,(R Z5645 u124 124),Z1454,Z1454⟩,⟨(R u113 Z2534 113),Z6442,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R Z7130 u104 104),Z3395,Z3395⟩⟩,⟨⟨Z708,(R Z5007 u76 76),Z708,Z708⟩,⟨(R u99 (R Z1817 u97 97) 99),Z5867,(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u113 Z2744 113),(R Z6627 u58 58),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3660,Z7341,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3907 u20 20) u84 84),(R Z7689 u94 94),(R u65 Z128 65)⟩,⟨(R u86 Z1052 86),(R (R Z5208 u20 20) u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2151 42),Z6118,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3057 127),(R Z6811 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4570 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,(R (R (R Z5310 u20 20) u84 84) u124 124),Z1330,Z1330⟩,⟨(R u42 Z2367 42),Z6262,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3255 127),(R Z7000 u58 58),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z568,(R Z4860 u100 100),Z568,Z568⟩,⟨(R Z1497 u94 94),(R (R Z5715 u100 100) u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2593 u82 82),(R Z6496 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3463,(R (R Z7181 u82 82) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5045 u76 76) u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1896 u38 38),(R Z5951 u58 58),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2793 102),Z6664,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3704,(R Z7422 u58 58),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z4142,(R Z7724 u94 94),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R Z1154 u24 24),(R (R Z5235 u20 20) u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2245 42),Z6150,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3140 63),(R Z6833 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4738 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1370,Z5534,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6308 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R (R Z7046 u82 82) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4904 u20 20) u76 76) u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1526 u22 22),(R Z5767 u100 100),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2647,Z6539,Z2647,Z2647⟩,⟨Z3519,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5070 u20 20) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1969 102),(R Z6003 u104 104),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2846 127),Z6691,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3762,(R Z7571 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3773,(R (R Z7587 u58 58) u94 94),(R u1 Z7 1)⟩,⟨(R u15 Z763 15),Z5103,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6012,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2859,(R Z6699 u58 58),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z200 1),Z4174,(R (R Z7731 u58 58) u94 94),(R u1 Z200 1)⟩,⟨Z1167,(R (R Z5243 u20 20) u84 84),Z1167,Z1167⟩,⟨(R u42 Z2253 42),Z6162,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u127 Z3162 127),(R (R Z6838 u58 58) u94 94),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4749 u76 76) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,(R Z5546 u100 100),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6322 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),Z7056,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4918 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5780 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2664,(R Z6544 u104 104),Z2664,Z2664⟩,⟨Z3542,(R (R Z7250 u82 82) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3830,(R Z7638 u94 94),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z5137,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨(R u49 Z2930 49),Z6728,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4231 u20 20) u84 84),(R Z7767 u58 58),(R Z268 u22 22)⟩,⟨Z1257,(R (R Z5264 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2300,(R Z6194 u82 82),Z2300,Z2300⟩,⟨Z3208,Z6876,Z3208,Z3208⟩⟩,⟨⟨Z471,(R (R Z4772 u20 20) u84 84),Z471,Z471⟩,⟨(R Z1418 u20 20),(R Z5598 u100 100),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u49 Z2514 49),Z6412,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7116,Z3352,Z3352⟩⟩,⟨⟨Z683,(R (R Z4969 u76 76) u100 100),Z683,Z683⟩,⟨Z1712,Z5853,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6604 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3615,(R (R Z7282 u58 58) u82 82),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3878,(R (R Z7672 u58 58) u104 104),(R Z87 u82 82)⟩,⟨(R Z965 u84 84),(R Z5170 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z2133 u97 97) u106 106),Z6094,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R Z3015 u106 106) u124 124),Z6774,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4482,(R Z7830 u104 104),(R u15 Z302 15)⟩,⟨Z1291,(R (R Z5298 u20 20) u84 84),Z1291,Z1291⟩,⟨Z2347,(R Z6226 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3239 63),(R Z6964 u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4825,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1467,(R Z5661 u124 124),Z1467,Z1467⟩,⟨(R u49 Z2544 49),Z6454,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3432,(R Z7154 u104 104),Z3432,Z3432⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5015 u76 76) u100 100),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1833,Z5879,Z1833,Z1833⟩,⟨Z2764,(R Z6639 u104 104),Z2764,Z2764⟩,⟨Z3670,(R Z7351 u94 94),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z148,Z4006,(R Z7694 u94 94),Z148⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R Z5219 u20 20) u84 84),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2214 u35 35),(R Z6127 u94 94),(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R Z3092 u58 58),Z6819,(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨Z354,Z4699,Z354,Z354⟩,⟨(R (R Z1339 u82 82) u94 94),Z5463,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u102 Z2382 102),Z6274,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),(R Z7019 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z579,(R (R Z4866 u100 100) u124 124),Z579,Z579⟩,⟨Z1506,(R Z5730 u124 124),Z1506,Z1506⟩,⟨(R u49 Z2607 49),(R Z6514 u94 94),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3489,(R (R Z7216 u82 82) u94 94),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5052 u76 76) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,(R Z5964 u82 82),Z1911,Z1911⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6671 u58 58),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3719,(R (R Z7437 u94 94) u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3799,Z7594,(R u1 Z14 1)⟩,⟨(R u15 Z767 15),Z5111,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z6019,Z2001,Z2001⟩,⟨Z2871,(R Z6708 u58 58),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4201 u20 20) u84 84),(R Z7748 u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5247 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 Z2257 42),(R Z6167 u58 58),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u127 Z3166 127),Z6846,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4755,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,Z5562,Z1394,Z1394⟩,⟨Z2478,Z6334,Z2478,Z2478⟩,⟨Z3317,(R Z7071 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5784 u100 100) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2672 u20 20),Z6552,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3559,(R Z7254 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R (R Z7642 u58 58) u94 94),(R u1 Z39 1)⟩,⟨(R (R Z885 u20 20) u22 22),Z5144,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R Z2051 u38 38),Z6062,(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2946 113),Z6738,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4242 u20 20) u84 84),(R Z7801 u104 104),(R (R Z272 u22 22) u38 38)⟩,⟨Z1264,(R (R (R Z5269 u20 20) u84 84) u100 100),Z1264,Z1264⟩,⟨Z2326,(R (R Z6205 u82 82) u104 104),Z2326,Z2326⟩,⟨Z3215,(R Z6882 u58 58),Z3215,Z3215⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4778 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z5606 u124 124),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2525 113),Z6430,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R (R Z7121 u94 94) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z691,(R Z4979 u76 76),Z691,Z691⟩,⟨(R u99 Z1809 99),Z5857,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u113 Z2727 113),Z6612,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3619,(R (R Z7291 u58 58) u82 82),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3882,Z7679,(R u1 Z91 1)⟩,⟨Z1037,Z5184,Z1037,Z1037⟩,⟨(R u42 Z2138 42),(R Z6100 u58 58),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3019 63),Z6783,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4506 u124 124),(R Z7839 u58 58),(R u15 Z317 15)⟩,⟨Z1299,(R (R Z5303 u20 20) u84 84),Z1299,Z1299⟩,⟨Z2352,(R (R Z6232 u58 58) u82 82),Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R Z6975 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4844,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1490,(R Z5700 u124 124),Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z6474,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3446,(R Z7162 u58 58),Z3446,Z3446⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5019 u76 76) u100 100) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1837,Z5903,Z1837,Z1837⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6647 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3690,(R Z7361 u58 58),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4054 u20 20) u76 76) u84 84),(R (R Z7712 u94 94) u104 104),(R Z164 u20 20)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R Z5224 u20 20) u84 84),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u99 Z2224 99),Z6132,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3096,Z6825,Z3096,Z3096⟩⟩,⟨⟨(R Z377 u24 24),Z4710,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1345,(R Z5511 u100 100),Z1345,Z1345⟩,⟨(R u102 Z2389 102),Z6282,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3266 63),(R Z7030 u58 58),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z586,Z4894,Z586,Z586⟩,⟨Z1513,(R Z5748 u124 124),Z1513,Z1513⟩,⟨(R u113 (R u99 Z2623 99) 113),(R Z6522 u94 94),(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3496,(R (R Z7227 u82 82) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5060 u20 20) u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1956 102),Z5982,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),Z6680,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,Z7448,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R Z7616 u104 104),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z5116,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u99 Z2022 99),(R Z6028 u58 58),(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R Z2884 u24 24),Z6713,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4206 u20 20) u84 84),(R Z7752 u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5254 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2261,(R Z6174 u82 82),Z2261,Z2261⟩,⟨Z3192,Z6860,Z3192,Z3192⟩⟩,⟨⟨(R u65 Z441 65),Z4760,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1400,Z5580,Z1400,Z1400⟩,⟨(R Z2501 u104 104),Z6342,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3322,(R Z7100 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1630 u24 24),Z5829,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6559,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3577,(R (R Z7272 u82 82) u104 104),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3863,Z7650,(R u1 Z43 1)⟩,⟨(R Z889 u22 22),(R Z5149 u100 100),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z2056 u38 38),(R Z6075 u104 104),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2955 113),(R Z6747 u58 58),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R (R (R Z4247 u20 20) u84 84) u124 124),(R (R Z7822 u58 58) u104 104),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1282,(R (R (R Z5274 u20 20) u84 84) u100 100),Z1282,Z1282⟩,⟨Z2331,(R Z6210 u82 82),Z2331,Z2331⟩,⟨(R Z3226 u94 94),(R Z6894 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4782 u20 20) u84 84) u124 124),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R Z5615 u100 100) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2530 113),Z6436,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,(R Z7125 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z695,(R (R Z4989 u76 76) u124 124),Z695,Z695⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u100 100),(R Z5864 u124 124),(R (R u99 (R Z1813 u97 97) 99) u100 100),(R (R u99 (R Z1813 u97 97) 99) u100 100)⟩,⟨(R u113 Z2738 113),Z6623,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3635,(R Z7332 u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3886,(R Z7684 u58 58),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1046 u22 22),Z5189,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u42 Z2145 42),Z6108,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3031 63),Z6806,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4542,(R Z7848 u58 58),(R u79 Z335 79)⟩,⟨Z1317,(R (R Z5307 u20 20) u84 84),Z1317,Z1317⟩,⟨(R u42 Z2360 42),(R Z6250 u94 94),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3252 127),(R Z6988 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4856,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1494 u94 94),(R Z5712 u100 100),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2572 113),Z6488,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R Z7171 u58 58),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z732 15),(R Z5035 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1892 u38 38),Z5939,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u86 Z2788 86),Z6655,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3697,(R (R Z7382 u58 58) u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z4121 u20 20) u84 84),(R (R Z7716 u94 94) u104 104),(R (R Z189 u76 76) u100 100)⟩,⟨Z1145,(R (R Z5232 u20 20) u84 84),Z1145,Z1145⟩,⟨Z2242,(R Z6144 u104 104),Z2242,Z2242⟩,⟨(R u63 Z3127 63),(R Z6829 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4733 u76 76),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1357,(R Z5522 u100 100),Z1357,Z1357⟩,⟨Z2401,(R Z6292 u58 58),Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7041 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z590,Z4898,Z590,Z590⟩,⟨(R Z1522 u22 22),(R Z5764 u100 100),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 (R u99 Z2634 99) 113),(R (R Z6531 u58 58) u94 94),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3505,(R Z7235 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5065 u20 20) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1960 102),Z5999,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2837 127),(R Z6686 u58 58),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,(R Z7470 u104 104),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R Z7631 u58 58),(R u65 Z26 65)⟩,⟨Z811,(R Z5128 u100 100),Z811,Z811⟩,⟨Z2037,(R Z6036 u82 82),Z2037,Z2037⟩,⟨(R u88 Z2903 88),Z6721,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z244,(R (R (R Z4214 u20 20) u84 84) u100 100),Z7760,Z244⟩,⟨Z1236,(R (R (R Z5258 u20 20) u84 84) u100 100),Z1236,Z1236⟩,⟨(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R Z6186 u82 82),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124),(R (R (R (R Z2292 u76 76) u100 100) u106 106) u124 124)⟩,⟨(R Z3200 u58 58),(R Z6867 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u65 Z450 65),Z4767,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1407,Z5587,Z1407,Z1407⟩,⟨(R Z2505 u104 104),(R Z6406 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3326,Z7110,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1655 u94 94),Z5834,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2700,(R Z6566 u58 58),Z2700,Z2700⟩,⟨Z3601,(R (R Z7276 u82 82) u104 104),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7668 u104 104),(R u65 Z65 65)⟩,⟨(R Z940 u20 20),(R Z5156 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2102,Z6086,Z2102,Z2102⟩,⟨Z3009,(R (R Z6757 u82 82) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4426,(R (R Z7826 u58 58) u104 104),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1287,(R (R Z5287 u20 20) u84 84),Z1287,Z1287⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z6914 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4815,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1455,(R Z5648 u124 124),Z1455,Z1455⟩,⟨(R u113 Z2538 113),Z6444,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3397,Z7134,Z3397,Z3397⟩⟩,⟨⟨Z710,(R Z5008 u76 76),Z710,Z710⟩,⟨Z1829,(R Z5869 u124 124),Z1829,Z1829⟩,⟨(R u113 Z2745 113),(R Z6631 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,(R Z7343 u94 94),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3931,(R (R Z7690 u94 94) u104 104),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u86 Z1053 86),(R (R Z5211 u20 20) u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u42 Z2154 42),Z6121,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3061 127),Z6813,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4574 u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5311 u20 20) u84 84),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2372 u38 38),Z6264,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3256 127),(R Z7009 u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z569,(R Z4862 u100 100),Z569,Z569⟩,⟨Z1499,(R Z5716 u100 100),Z1499,Z1499⟩,⟨Z2594,(R Z6502 u94 94),Z2594,Z2594⟩,⟨Z3464,(R (R Z7191 u82 82) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z741 15),(R Z5047 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1897,Z5954,Z1897,Z1897⟩,⟨(R u86 Z2794 86),Z6666,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3706,Z7424,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z4146,(R (R Z7726 u58 58) u94 94),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u88 Z1156 88),(R (R Z5236 u20 20) u84 84),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2246 42),Z6151,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3151 127),(R Z6834 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4740 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1371,Z5538,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6310,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7047 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4910 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1553,(R Z5774 u100 100),Z1553,Z1553⟩,⟨Z2653,Z6540,Z2653,Z2653⟩,⟨Z3521,(R (R Z7243 u82 82) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5071 u20 20) u84 84) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1970 102),(R Z6004 u104 104),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2849 127),Z6694,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3763,(R Z7577 u58 58),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,Z7589,(R u1 Z8 1)⟩,⟨(R u15 Z764 15),Z5104,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u102 Z1975 102),Z6015,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2860,(R Z6700 u58 58),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z201 1),Z4186,(R Z7741 u104 104),(R u1 Z201 1)⟩,⟨Z1168,(R (R Z5244 u20 20) u84 84),Z1168,Z1168⟩,⟨(R u42 Z2254 42),Z6163,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u127 Z3163 127),(R Z6841 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4750 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1390,(R Z5547 u100 100),Z1390,Z1390⟩,⟨Z2454,Z6326,Z2454,Z2454⟩,⟨(R u127 Z3299 127),(R Z7057 u94 94),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z633 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5781 u100 100) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2669 u20 20),Z6546,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,(R Z7251 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3831,(R Z7639 u94 94),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5138 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2048,Z6052,Z2048,Z2048⟩,⟨(R u49 Z2932 49),(R Z6731 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4234 u20 20) u84 84),(R Z7768 u58 58),(R Z269 u38 38)⟩,⟨Z1259,(R (R Z5265 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2318,(R Z6196 u82 82),Z2318,Z2318⟩,⟨Z3209,(R Z6877 u58 58),Z3209,Z3209⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4773 u20 20) u84 84),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R Z1420 u20 20),Z5600,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u49 Z2515 49),(R Z6422 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3353,(R Z7117 u58 58),Z3353,Z3353⟩⟩,⟨⟨Z688,(R Z4975 u76 76),Z688,Z688⟩,⟨(R Z1735 u38 38),Z5854,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2713 49),Z6607,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,(R Z7283 u82 82),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3879,Z7675,Z88⟩,⟨(R Z966 u84 84),Z5178,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2134 u97 97) u106 106),Z6095,(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R Z3016 u106 106),Z6776,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),Z4494,(R (R Z7831 u58 58) u104 104),(R u15 Z308 15)⟩,⟨Z1293,(R (R Z5299 u20 20) u84 84),Z1293,Z1293⟩,⟨Z2348,(R Z6228 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3241 63),(R Z6970 u58 58),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4827,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,(R Z5671 u100 100),Z1470,Z1470⟩,⟨(R u49 Z2545 49),(R Z6466 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3433,(R Z7155 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5016 u76 76) u100 100),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1834,Z5883,Z1834,Z1834⟩,⟨(R Z2775 u22 22),(R Z6640 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3680,(R (R Z7352 u58 58) u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z152,Z4034,(R (R Z7696 u58 58) u94 94),Z152⟩,⟨(R u88 (R u86 Z1106 86) 88),(R (R (R Z5220 u20 20) u84 84) u124 124),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u99 Z2217 99),(R Z6128 u94 94),(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R Z3093 u58 58),Z6821,(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨Z357,(R Z4701 u124 124),Z357,Z357⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5501 u124 124),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u102 Z2383 102),Z6276,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),(R Z7020 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z580,(R Z4867 u100 100),Z580,Z580⟩,⟨Z1507,Z5731,Z1507,Z1507⟩,⟨(R u49 Z2609 49),(R Z6516 u94 94),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3491,(R (R Z7220 u82 82) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5054 u76 76) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1913,Z5966,Z1913,Z1913⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6672 u58 58),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3722,(R Z7441 u94 94),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R Z7596 u58 58),(R u1 Z18 1)⟩,⟨(R u15 Z768 15),Z5112,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u35 35),Z6023,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨Z2876,(R Z6710 u58 58),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4202 u20 20) u84 84),(R Z7749 u104 104),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5248 u20 20) u84 84) u100 100),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 Z2258 42),(R Z6168 u58 58),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3175,(R Z6847 u58 58),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z434 65),Z4756,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1395,Z5563,Z1395,Z1395⟩,⟨Z2479,Z6336,Z2479,Z2479⟩,⟨Z3319,(R Z7075 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,(R Z5785 u100 100),Z1606,Z1606⟩,⟨(R Z2673 u20 20),Z6554,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3561,(R (R Z7256 u58 58) u82 82),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R Z7645 u104 104),(R u1 Z40 1)⟩,⟨(R (R Z886 u20 20) u22 22),Z5145,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z2052 u38 38),Z6063,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2947 113),(R Z6741 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4243 u20 20) u84 84),(R (R Z7802 u58 58) u104 104),(R (R Z273 u22 22) u38 38)⟩,⟨Z1265,(R (R (R Z5271 u20 20) u84 84) u100 100),Z1265,Z1265⟩,⟨Z2327,(R (R Z6206 u82 82) u104 104),Z2327,Z2327⟩,⟨Z3217,(R Z6884 u82 82),Z3217,Z3217⟩⟩,⟨⟨Z480,(R (R Z4779 u20 20) u84 84),Z480,Z480⟩,⟨(R (R Z1443 u76 76) u124 124),Z5607,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2526 113),Z6431,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3373,(R Z7122 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z692,(R Z4980 u76 76),Z692,Z692⟩,⟨(R u99 Z1810 99),(R Z5858 u124 124),(R u99 Z1810 99),(R u99 Z1810 99)⟩,⟨(R u113 Z2731 113),Z6616,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3620,(R (R Z7292 u58 58) u82 82),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,Z7680,(R u65 Z115 65)⟩,⟨Z1038,Z5186,Z1038,Z1038⟩,⟨(R u42 Z2140 42),(R Z6102 u82 82),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3023 63),(R Z6786 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4510,(R Z7841 u58 58),(R u15 Z320 15)⟩,⟨Z1300,(R (R Z5304 u20 20) u84 84),Z1300,Z1300⟩,⟨(R u42 Z2354 42),Z6234,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3249 127),Z6977,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4848,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z5706,Z1491,Z1491⟩,⟨(R u113 Z2568 113),Z6476,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,Z7163,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z728 15),(R Z5031 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1838,Z5907,Z1838,Z1838⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z6651 u58 58) u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3691,(R Z7378 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4078 u76 76),(R (R Z7713 u94 94) u104 104),(R Z165 u20 20)⟩,⟨Z1129,(R (R (R Z5225 u20 20) u84 84) u100 100),Z1129,Z1129⟩,⟨(R u99 Z2229 99),Z6138,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3097 u58 58),Z6826,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4714 u124 124),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1349,Z5517,Z1349,Z1349⟩,⟨Z2390,Z6286,Z2390,Z2390⟩,⟨(R u63 Z3267 63),Z7031,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z587,Z4895,Z587,Z587⟩,⟨Z1516,(R Z5750 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2624 113),(R Z6526 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3498,(R Z7228 u82 82),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5061 u20 20) u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1957 102),(R Z5988 u94 94),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2821 63),Z6682,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3746,Z7450,Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3814,(R (R Z7617 u58 58) u104 104),(R u65 Z22 65)⟩,⟨(R u79 Z793 79),Z5122,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z2027 u104 104),Z6030,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2886,(R Z6714 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4207 u20 20) u84 84),(R (R Z7753 u58 58) u104 104),(R u65 Z232 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5255 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2262,(R Z6176 u82 82),Z2262,Z2262⟩,⟨Z3197,(R Z6864 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z446 65),Z4763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,Z5581,Z1401,Z1401⟩,⟨(R Z2502 u104 104),Z6344,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3323,(R Z7106 u58 58),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1631 u24 24),(R Z5830 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u124 124),Z6562,(R (R (R Z2697 u84 84) u100 100) u124 124),(R (R (R Z2697 u84 84) u100 100) u124 124)⟩,⟨Z3585,(R (R Z7273 u82 82) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R Z7651 u58 58),(R u1 Z45 1)⟩,⟨Z917,(R Z5152 u100 100),Z917,Z917⟩,⟨Z2083,Z6078,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z6752 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4250 u20 20) u84 84),(R Z7823 u104 104),(R u86 Z285 86)⟩,⟨Z1283,(R (R (R (R Z5275 u20 20) u84 84) u100 100) u124 124),Z1283,Z1283⟩,⟨Z2338,(R Z6212 u82 82),Z2338,Z2338⟩,⟨(R Z3227 u94 94),Z6896,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4783 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1447,Z5638,Z1447,Z1447⟩,⟨(R u113 Z2531 113),Z6438,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,(R Z7126 u94 94),Z3392,Z3392⟩⟩,⟨⟨Z702,(R (R Z5002 u76 76) u100 100),Z702,Z702⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u100 100),Z5865,(R (R u99 (R Z1814 u97 97) 99) u100 100),(R (R u99 (R Z1814 u97 97) 99) u100 100)⟩,⟨(R u113 Z2739 113),Z6624,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3639,Z7333,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R Z7686 u58 58),(R u65 Z126 65)⟩,⟨(R Z1048 u22 22),Z5191,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u42 Z2147 42),Z6110,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 Z3036 63),(R Z6807 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4546 u124 124),(R Z7850 u58 58),(R u79 Z340 79)⟩,⟨Z1318,(R (R (R Z5308 u20 20) u84 84) u124 124),Z1318,Z1318⟩,⟨(R u42 Z2361 42),Z6254,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3253 127),(R Z6989 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4857 u124 124),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1495 u94 94),(R Z5713 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2573 113),(R Z6494 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,(R Z7172 u58 58),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z734 15),(R Z5042 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1893 u38 38),Z5943,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6660,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3701,(R Z7387 u58 58),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4122 u20 20) u84 84),(R (R (R Z7717 u58 58) u94 94) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1151 u24 24),(R (R (R Z5233 u20 20) u84 84) u124 124),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u42 Z2243 42),Z6146,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3128 63),(R Z6831 u94 94),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u88 Z391 88),(R (R (R Z4734 u20 20) u76 76) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1364,Z5531,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6298,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z591,Z4900,Z591,Z591⟩,⟨(R Z1524 u22 22),(R Z5765 u100 100),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2635 113),(R (R Z6532 u58 58) u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R (R Z7237 u58 58) u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5068 u20 20) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1967 102),Z6000,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2840 127),(R Z6687 u58 58),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3760,(R Z7471 u104 104),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3826,(R Z7632 u58 58),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5133,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2038,Z6038,Z2038,Z2038⟩,⟨(R Z2906 u104 104),(R Z6724 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨Z247,(R (R (R Z4215 u20 20) u84 84) u100 100),Z7761,Z247⟩,⟨Z1248,(R (R Z5260 u20 20) u84 84),Z1248,Z1248⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z6188 u82 82),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3201,(R (R Z6868 u58 58) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4769 u20 20) u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z5595,Z1410,Z1410⟩,⟨(R u49 Z2509 49),(R Z6408 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,(R Z7111 u104 104),Z3327,Z3327⟩⟩,⟨⟨Z669,(R (R (R Z4936 u20 20) u76 76) u84 84),Z669,Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5835 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2701 49),(R Z6567 u58 58),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3602,(R (R (R Z7277 u58 58) u82 82) u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R Z7669 u104 104),(R u65 Z66 65)⟩,⟨(R Z941 u20 20),Z5167,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2109,Z6088,Z2109,Z2109⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z6759 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4454,(R Z7827 u104 104),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1288,(R (R Z5288 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2343,(R Z6220 u82 82),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R Z6915 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4816 u100 100),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1456,(R Z5653 u100 100),Z1456,Z1456⟩,⟨(R u113 (R Z2540 u97 97) 113),(R Z6446 u58 58),(R u113 (R Z2540 u97 97) 113),(R u113 (R Z2540 u97 97) 113)⟩,⟨Z3399,(R Z7136 u58 58),Z3399,Z3399⟩⟩,⟨⟨Z715,(R Z5009 u76 76),Z715,Z715⟩,⟨Z1830,Z5870,Z1830,Z1830⟩,⟨Z2750,(R Z6634 u104 104),Z2750,Z2750⟩,⟨Z3663,(R Z7345 u94 94),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3978,(R Z7691 u94 94),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u86 Z1057 86),(R (R (R Z5212 u20 20) u84 84) u100 100),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R u42 Z2162 42) u58 58),Z6122,(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,⟨(R u127 Z3062 127),Z6815,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4678,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R (R Z5312 u20 20) u84 84) u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u102 Z2376 102),(R Z6266 u104 104),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3257 127),(R Z7016 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z573,(R Z4863 u100 100),Z573,Z573⟩,⟨Z1501,Z5727,Z1501,Z1501⟩,⟨(R u49 Z2595 49),(R (R Z6507 u94 94) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R (R Z7195 u82 82) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z742 79),(R Z5048 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1899 102),Z5956,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6667,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3708,(R Z7427 u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z194,Z4147,(R Z7727 u94 94),Z194⟩,⟨(R u88 Z1159 88),(R (R (R Z5237 u20 20) u84 84) u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2248,Z6154,Z2248,Z2248⟩,⟨(R u127 Z3152 127),(R Z6835 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z406,(R (R Z4741 u76 76) u100 100),Z406,Z406⟩,⟨Z1375,Z5539,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6311,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7048 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4911 u76 76) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5775 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2655,(R Z6541 u104 104),Z2655,Z2655⟩,⟨Z3524,(R (R Z7245 u82 82) u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5072 u20 20) u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6007,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2850 127),Z6695,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3764,(R Z7578 u94 94),Z3764,Z3764⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28357 ok28357)
