import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s34179 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 990882084149657636) (lf 57349)) (node (lf 6510092321) (lf 100066027552796) (lf 9002983993249698086980) (lf 6510092321)) (node (lf 12175256455500754599946) (lf 891817738707189768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17181843694) (lf 122609640210514) (lf 17181843694) (lf 17181843694))) (node (node (lf 1188963496369373188) (lf 109964250284060) (lf 828755795293700138) (lf 1188963496369373188)) (node (lf 131403384971431) (lf 13423198254) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852499027) (lf 1004410480049553444) (lf 7852499027) (lf 7852499027)) (node (lf 16846315707) (lf 8117369107938839773192) (lf 16846315707) (lf 16846315707))) (node (node (lf 11745222791) (lf 109960826650640) (lf 909824986633027634) (lf 11745222791)) (node (lf 31339772698647) (lf 9297969756748374245422) (lf 31339772698647) (lf 31339772698647)) (node (lf 68725987057755) (lf 122607492366386) (lf 68725987057755) (lf 68725987057755)) (node (lf 3285391) (lf 765688907835981836) (lf 3285391) (lf 3285391))) (node (node (lf 6107144219) (lf 927827290380009496) (lf 891820483057057852) (lf 6107144219)) (node (lf 1581247) (lf 1135019269169315904) (lf 1581247) (lf 1581247)) (node (lf 1990891) (lf 122608700489796) (lf 1990891) (lf 1990891)) (node (lf 3178809) (lf 76973062553612) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204359) (lf 3309933) (lf 7231889380094826070054) (lf 1204359)) (node (lf 1351717) (lf 900818891990007836) (lf 1098987168515063878) (lf 1351717)) (node (lf 8634058124478159274122) (lf 1098983321566609416) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9224480056519836713138) (lf 120953259155548) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2885902347) (lf 12885450816) (lf 7969876238833885413418) (lf 2885902347)) (node (lf 63225878437907) (lf 113261912113206) (lf 63225878437907) (lf 63225878437907)) (node (lf 48934106587207) (lf 990882084351082532) (lf 48934106587207) (lf 48934106587207)) (node (lf 141304224719069) (lf 74772159889416) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9731940489) (lf 98965710602256) (lf 1098976173398786098) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 918839889179967540) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218701) (lf 1099000916571226162) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293453) (lf 7231952416195958210572) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 16107044888) (lf 111056043720764) (lf 8043618171440365453450)) (node (lf 581699) (lf 1008919579651211342) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1004413780866187334) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 9002776810074652622884) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 3187075) (lf 828753598149492774) (lf 303109)) (node (lf 819750800901554310) (lf 7600923335263932383260) (lf 115455969345616) (lf 819750800901554310)) (node (lf 131405532717255) (lf 891789698409218060) (lf 131405532717255) (lf 131405532717255)) (node (lf 2023655) (lf 6051162634893771505672) (lf 2023655) (lf 2023655))) (node (node (lf 9887580933094851559428) (lf 15033172035) (lf 1098971775352045610) (lf 9887580933094851559428)) (node (lf 8929043885775664726162) (lf 113262583201856) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 1004410480183771174) (lf 1777753) (lf 1777753)) (node (lf 2056431) (lf 909801896888844296) (lf 2056431) (lf 2056431))) (node (node (lf 204819) (lf 8264979093723850162192) (lf 882806689282687032) (lf 204819)) (node (lf 67624059232307) (lf 8265105214304626065460) (lf 67624059232307) (lf 67624059232307)) (node (lf 1827035) (lf 105015709335608) (lf 1827035) (lf 1827035)) (node (lf 3490077) (lf 76973062193164) (lf 3490077) (lf 3490077))) (node (node (lf 120956816408716) (lf 963875879145439256) (lf 990910671452045372) (lf 120956816408716)) (node (lf 1026930679425286276) (lf 1135026966556016730) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943819) (lf 1004418179181199434) (lf 16040943819) (lf 16040943819)) (node (lf 3195211) (lf 8117396144929766834212) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 1335320) (lf 7969885243834116915238) (lf 9597689991)) (node (lf 1400997) (lf 1135019266753396764) (lf 1098993765584797778) (lf 1400997)) (node (lf 1728595) (lf 76973062479884) (lf 1728595) (lf 1728595)) (node (lf 140753999134904) (lf 738665109706276872) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 13758472325) (lf 13691846819) (lf 972875381952970802) (lf 13758472325)) (node (lf 64325255864357) (lf 16107798640) (lf 64325255864357) (lf 64325255864357)) (node (lf 121510733439179) (lf 882810541734133802) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 1098953083654602760) (lf 2105597) (lf 2105597))) (node (node (lf 12282159239) (lf 8043708236831480463376) (lf 101162049732664) (lf 12282159239)) (node (lf 68723570860085) (lf 1135017069743407162) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 122610311200828) (lf 876647) (lf 876647)) (node (lf 3162411) (lf 909804097791148044) (lf 3162411) (lf 3162411))) (node (node (lf 1237135) (lf 963883575726948376) (lf 909834883848290372) (lf 1237135)) (node (lf 8486430125394151096454) (lf 860264503768612872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 122610042732624) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 882795692287361060) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 548869) (lf 3260771) (lf 7969939285930133831716) (lf 548869)) (node (lf 12953329809) (lf 13691486236) (lf 107759388131396) (lf 12953329809)) (node (lf 120410416455883) (lf 74773166686216) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896947) (lf 1099000918718709842) (lf 7986896947) (lf 7986896947))) (node (node (lf 110510650499205) (lf 1008895937198424092) (lf 828755797172748330) (lf 110510650499205)) (node (lf 1974447) (lf 105565196386356) (lf 1974447) (lf 1974447)) (node (lf 958547) (lf 909832139095752740) (lf 958547) (lf 958547)) (node (lf 9298289549712696230074) (lf 7231952413996934955016) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1187857) (lf 1008885487810838544) (lf 990889780731052082) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 6863008549512073887796) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 1004411580500721714) (lf 68725718605853) (lf 68725718605853)) (node (lf 3350935) (lf 765688909715030028) (lf 3350935) (lf 3350935))) (node (node (lf 6107127819) (lf 1134992876326060056) (lf 972885277557686332) (lf 6107127819)) (node (lf 1581121) (lf 8265105220901695832128) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 1004421477313478724) (lf 1597603) (lf 1597603)) (node (lf 3359035) (lf 747687702123823140) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3457393) (lf 801731997163995174) (lf 1597579)) (node (lf 1315079680977813508) (lf 8264952078723155656732) (lf 111057922818122) (lf 1315079680977813508)) (node (lf 121509793800333) (lf 738667311078342668) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549875) (lf 1098999268176199772) (lf 16980549875) (lf 16980549875))) (node (node (lf 10403029131) (lf 1638467) (lf 9002893906963499352106) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 138550679928886) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 119311441748167) (lf 105014367191076) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105000128732) (lf 74774038937608) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 1204243) (lf 13422952464) (lf 101160438956088) (lf 1204243)) (node (lf 35737953558553) (lf 112163609280564) (lf 35737953558553) (lf 35737953558553)) (node (lf 1135030266232520908) (lf 1004410481391730744) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3490065) (lf 7969822179145682452492) (lf 3490065) (lf 3490065))) (node (node (lf 4093911069) (lf 109963242799128) (lf 111057922768956) (lf 4093911069)) (node (lf 1630403) (lf 1008926176720978010) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 1004421477447696454) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 801730898994544676) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 972868784883204134) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 112163609083932) (lf 118754504278096) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 105012756348940) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 630578718649188360) (lf 16577880247) (lf 16577880247))) (node (node (lf 1206980094371930116) (lf 16912449571) (lf 1098971775352242218) (lf 1206980094371930116)) (node (lf 33538930286643) (lf 131954281152576) (lf 33538930286643) (lf 33538930286643)) (node (lf 6510288921) (lf 1004418176765280294) (lf 6510288921) (lf 6510288921)) (node (lf 2023647) (lf 972852292208951304) (lf 2023647) (lf 2023647))) (node (node (lf 434201) (lf 8855301925681393827856) (lf 7969885253729721565240) (lf 434201)) (node (lf 138001260109995) (lf 9298167918430513791028) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555800657) (lf 1099000916973879352) (lf 53332555800657) (lf 53332555800657)) (node (lf 3490079) (lf 7748515293456293724172) (lf 3490079) (lf 3490079))) (node (node (lf 188431) (lf 13691846680) (lf 120953259130940) (lf 188431)) (node (lf 12027664488512300269574) (lf 8265105228598277226574) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 1004423676739420234) (lf 15772246187) (lf 15772246187)) (node (lf 3359055) (lf 882795691481989156) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11208351879) (lf 117658683621400) (lf 1098969576328790054) (lf 11208351879)) (node (lf 11409850508) (lf 8855364982673246896156) (lf 9003002018643323879512) (lf 11409850508)) (node (lf 102158438020456222074355730) (lf 1099000914021089292) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753864687800) (lf 747672310303211528) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1140973579) (lf 123158725419104) (lf 1098976173398392882) (lf 1140973579)) (node (lf 7852236853) (lf 123159127523406) (lf 7852236853) (lf 7852236853)) (node (lf 121510733373595) (lf 93464864358442) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105585) (lf 738667310071709708) (lf 2105585) (lf 2105585))) (node (node (lf 1677910025) (lf 8265123208911926280208) (lf 945857083797553208) (lf 1677910025)) (node (lf 68723839311901) (lf 8265069188806141919290) (lf 68723839311901) (lf 68723839311901)) (node (lf 942147) (lf 14966128700) (lf 942147) (lf 942147)) (node (lf 3309867) (lf 990868890010124300) (lf 3309867) (lf 3309867))) (node (node (lf 1826959) (lf 1135020364117164056) (lf 990899676335702084) (lf 1826959)) (node (lf 110514274869385) (lf 738665112055087112) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943823) (lf 12818645072) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 9002893903664964468772) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3211625) (lf 972867686445547556) (lf 548875)) (node (lf 303139) (lf 123155772080156) (lf 945864778902536262) (lf 303139)) (node (lf 120410282221707) (lf 990896930509520904) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846332147) (lf 118754235899992) (lf 16846332147) (lf 16846332147))) (node (node (lf 109960357789828) (lf 12080021539) (lf 972870983906459690) (lf 109960357789828)) (node (lf 1974417) (lf 117659824472116) (lf 1974417) (lf 1974417)) (node (lf 7852466245) (lf 90166329475108) (lf 7852466245) (lf 7852466245)) (node (lf 70926889492541) (lf 7969822176946659196936) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 44531361882121) (lf 6862891436130552741904) (lf 9002956961756329164850) (lf 44531361882121)) (node (lf 101717107957911) (lf 8043600170231632674868) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369885) (lf 1004418177570586674) (lf 8389369885) (lf 8389369885)) (node (lf 3260681) (lf 7453286323483111211020) (lf 3260681) (lf 3260681))) (node (node (lf 10537361547) (lf 12482723864) (lf 1098986069003108412) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 9298239982621621616704) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15369543845) (lf 122608700686404) (lf 15369543845) (lf 15369543845)) (node (lf 3178813) (lf 747687705345048612) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1089541) (lf 3178869) (lf 7231952430489609371686) (lf 1089541)) (node (lf 1368103) (lf 7084387479601361141788) (lf 990902975944425546) (lf 1368103)) (node (lf 120960038027404) (lf 860280996711710732) (lf 120960038027404) (lf 120960038027404)) (node (lf 16443547829) (lf 7248609375) (lf 16443547829) (lf 16443547829))) (node (node (lf 13624270987) (lf 1671235) (lf 7969903260431649685546) (lf 13624270987)) (node (lf 102816485367955) (lf 113262180548666) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116164807) (lf 1099000915631702052) (lf 135804116164807) (lf 135804116164807)) (node (lf 974943) (lf 7748515291257270468616) (lf 974943) (lf 974943))) (node (node (lf 3422773267) (lf 131951059927056) (lf 101162318004280) (lf 3422773267)) (node (lf 106115288719541) (lf 1135017069340753972) (lf 106115288719541) (lf 106115288719541)) (node (lf 1135028616763637916) (lf 105015709139000) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3227925) (lf 9002839847275296391180) (lf 3227925) (lf 3227925))) (node (node (lf 51131384569869) (lf 981883680853491736) (lf 120952453726268) (lf 51131384569869)) (node (lf 178125514752004) (lf 1135039060915486832) (lf 178125514752004) (lf 178125514752004)) (node (lf 197919610052710) (lf 122608834904134) (lf 197919610052710) (lf 197919610052710)) (node (lf 3342661) (lf 9002812838871671652388) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 3473791) (lf 1098969576328626214) (lf 13221798021)) (node (lf 10994736881380117200906) (lf 1008916278163537948) (lf 1098999263142838352) (lf 10994736881380117200906)) (node (lf 62128917192783) (lf 1004418175020449804) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896665) (lf 630578719991365640) (lf 16577896665) (lf 16577896665))) (node (node (lf 13758472331) (lf 878304193998700596) (lf 7305739413381651562546) (lf 13758472331)) (node (lf 4094074931) (lf 14362935382) (lf 4094074931) (lf 4094074931)) (node (lf 14564384969) (lf 91266445205542) (lf 14564384969) (lf 14564384969)) (node (lf 9445859000902036996286) (lf 1098953083654373384) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1677910035) (lf 1008916277358231568) (lf 909828285167910968) (lf 1677910035)) (node (lf 1126004372998078634) (lf 900825491073138746) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095471648) (lf 122608834625596) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3227941) (lf 882782500026875916) (lf 3227941) (lf 3227941))) (node (node (lf 1319063) (lf 123158724870168) (lf 134148204068924) (lf 1319063)) (node (lf 127007486189767) (lf 9298239990318203011150) (lf 127007486189767) (lf 127007486189767)) (node (lf 1639378441600868458) (lf 111057922941002) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3178833) (lf 945846087204700196) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13356032135) (lf 10940022812) (lf 6789203553321033809962) (lf 13356032135)) (node (lf 11142328850567594852366) (lf 8265123215508996046876) (lf 1098999263142936668) (lf 11142328850567594852366)) (node (lf 981902380672499858) (lf 1004396186398179364) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389615707) (lf 7453250292487068925960) (lf 8389615707) (lf 8389615707))) (node (node (lf 3154239499) (lf 138552156905596) (lf 7748515314347014651954) (lf 3154239499)) (node (lf 134702322573477) (lf 131955757547606) (lf 134702322573477) (lf 134702322573477)) (node (lf 138003407855771) (lf 105014769811498) (lf 138003407855771) (lf 138003407855771)) (node (lf 17248821441) (lf 6789149493632830849036) (lf 17248821441) (lf 17248821441))) (node (node (lf 3825410057) (lf 9298239956233342550032) (lf 972878681561825336) (lf 3825410057)) (node (lf 11658900736126696767516) (lf 9298167921729048674362) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 1925349) (lf 891820491177246788) (lf 1925349) (lf 1925349)) (node (lf 3162419) (lf 7969939272735994298380) (lf 3162419) (lf 3162419))) (node (node (lf 2214830097) (lf 1008926169741606936) (lf 7969939303522319876164) (lf 2214830097)) (node (lf 972888033719779464) (lf 860285394489851912) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040714415) (lf 134153237332048) (lf 16040714415) (lf 16040714415)) (node (lf 3342685) (lf 891802893421166628) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1204357) (lf 3178861) (lf 1098968476817358884) (lf 1204357)) (node (lf 1351843) (lf 900815593455075356) (lf 1098987168514834502) (lf 1351843)) (node (lf 8634058124478226456770) (lf 122604674154504) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16577880243) (lf 122610042896472) (lf 16577880243) (lf 16577880243))) (node (node (lf 1006739467) (lf 12483584058) (lf 7305793452179133595690) (lf 1006739467)) (node (lf 63225610018867) (lf 102266795671606) (lf 63225610018867) (lf 63225610018867)) (node (lf 761925) (lf 972882533879054372) (lf 761925) (lf 761925)) (node (lf 68726792364093) (lf 9002839845076273135624) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10035389081661512728584) (lf 7600761199080276983824) (lf 990889781536456754) (lf 10035389081661512728584)) (node (lf 7010591510958326464662) (lf 8264979113515059462196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709890977949) (lf 105015306682418) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178765) (lf 801717706465624076) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 13825064984) (lf 990900775847247932) (lf 14698111123)) (node (lf 12953526433) (lf 123158994157664) (lf 12953526433) (lf 12953526433)) (node (lf 7986815079) (lf 122608700719172) (lf 7986815079) (lf 7986815079)) (node (lf 3350935) (lf 7231889378995314442276) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 7748461264554416341030) (lf 4630585349)) (node (lf 10847144912192639614982) (lf 8855274910680699322396) (lf 1098989367538319434) (lf 10847144912192639614982)) (node (lf 44535523139599) (lf 105012756185100) (lf 44535523139599) (lf 44535523139599)) (node (lf 7986896951) (lf 134155384815720) (lf 7986896951) (lf 7986896951))) (node (node (lf 7453250302387237781643) (lf 14362894422) (lf 945849385739747370) (lf 7453250302387237781643)) (node (lf 133602945163411) (lf 131953878499386) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 860288695038050342) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105583) (lf 882780301003620360) (lf 2105583) (lf 2105583))) (node (node (lf 12013756563) (lf 918833289694183440) (lf 882806687403638840) (lf 12013756563)) (node (lf 105565532897460) (lf 1008918478797406260) (lf 105565532897460) (lf 105565532897460)) (node (lf 778331) (lf 972882535221231672) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 76971183144972) (lf 3375385) (lf 3375385))) (node (node (lf 87971467575436) (lf 864793387331960856) (lf 972892974139195452) (lf 87971467575436)) (node (lf 125907840311429) (lf 1080977173957705806) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449976939) (lf 1098987168514957382) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 7453313358275015016484) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543577607) (lf 10939924496) (lf 7969876236634862157862) (lf 1543577607)) (node (lf 12550758539) (lf 963882480913006620) (lf 8117540285406610391122) (lf 12550758539)) (node (lf 1513271053890756686) (lf 105012756545548) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 17248985273) (lf 630578721601978376) (lf 17248985273) (lf 17248985273))) (node (node (lf 10537279629) (lf 1135006070465912884) (lf 828760195219259442) (lf 10537279629)) (node (lf 7852171315) (lf 16913072252) (lf 7852171315) (lf 7852171315)) (node (lf 51133398278219) (lf 1099000915765919782) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 990866692060708872) (lf 8658067521) (lf 8658067521))) (node (node (lf 3691175955) (lf 963882480107700240) (lf 9002920936257845018680) (lf 3691175955)) (node (lf 35738222026805) (lf 8855301948771138011194) (lf 35738222026805) (lf 35738222026805)) (node (lf 1153045214564942040) (lf 122609640030268) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162407) (lf 891789699281633292) (lf 3162407) (lf 3162407))) (node (node (lf 1269911) (lf 117661435084824) (lf 891820485338775620) (lf 1269911)) (node (lf 127008023109831) (lf 9298167939321234718810) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 115455096930384) (lf 7584211047) (lf 7584211047)) (node (lf 3293521) (lf 90167201726500) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13745036271621) (lf 810733698323603484) (lf 828755793951522858) (lf 13745036271621)) (node (lf 16040452267) (lf 9298239962830412316700) (lf 16040452267) (lf 16040452267)) (node (lf 5973368901) (lf 1004403882979688484) (lf 5973368901) (lf 5973368901)) (node (lf 16980599019) (lf 801715504489578504) (lf 16980599019) (lf 16980599019))) (node (node (lf 11745239183) (lf 702640708586242064) (lf 882803390747803698) (lf 11745239183)) (node (lf 134152566751396) (lf 138553095848026) (lf 134152566751396) (lf 134152566751396)) (node (lf 9224371956933029609626) (lf 1098983323848310826) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3219847) (lf 6789167508031340363788) (lf 3219847) (lf 3219847))) (node (node (lf 84628054252200188107210760) (lf 837755296490422296) (lf 990893080339775544) (lf 84628054252200188107210760)) (node (lf 532543) (lf 1008916280579457088) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 1004413780731969604) (lf 1925351) (lf 1925351)) (node (lf 3326259) (lf 972854492574449676) (lf 3326259) (lf 3326259))) (node (node (lf 4362346521) (lf 1135030259721961496) (lf 9002956971651933814852) (lf 4362346521)) (node (lf 118760746287240) (lf 105012487749640) (lf 118760746287240) (lf 118760746287240)) (node (lf 70926084186217) (lf 1004421478253002834) (lf 70926084186217) (lf 70926084186217)) (node (lf 3440993) (lf 909817291662245924) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 90166933454884) (lf 90117)) (node (lf 10805813393) (lf 102265050841116) (lf 990899677141106756) (lf 10805813393)) (node (lf 12175328513094792527882) (lf 1004411577682149384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 115455969452114) (lf 1990771) (lf 1990771))) (node (node (lf 1188963496839159814) (lf 112163273539612) (lf 7969822195638356869162) (lf 1188963496839159814)) (node (lf 8781505959233624260750) (lf 13691633710) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761939) (lf 891817740586237988) (lf 761939) (lf 761939)) (node (lf 16846250203) (lf 801715507710803976) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892706439) (lf 112159849906192) (lf 909824988243640370) (lf 13892706439)) (node (lf 30239992635415) (lf 8265006131814288850990) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332555816989) (lf 882810542271004722) (lf 53332555816989) (lf 53332555816989)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 3959644179) (lf 981870486713761816) (lf 909834881834975292) (lf 3959644179)) (node (lf 1564859) (lf 8265069192104676802624) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 945863686705791044) (lf 1925315) (lf 1925315)) (node (lf 3211577) (lf 1098955282677825548) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1335431) (lf 3342701) (lf 7453250308979743342630) (lf 1335431)) (node (lf 160532187619362) (lf 918833290499489820) (lf 972888576092667978) (lf 160532187619362)) (node (lf 121509793849541) (lf 1098953083654496264) (lf 121509793849541) (lf 121509793849541)) (node (lf 2007157) (lf 122610311299164) (lf 2007157) (lf 2007157))) (node (node (lf 5033517067) (lf 13087801408) (lf 8117450191423830261802) (lf 5033517067)) (node (lf 92484965266054652776169490) (lf 117659958689846) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 103366625961301253300994070) (lf 1004423674189283364) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606975708) (lf 972852292208787464) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10805715085) (lf 100065222246416) (lf 882806686598266936) (lf 10805715085)) (node (lf 1515577) (lf 7600923348458071916596) (lf 1515577) (lf 1515577)) (node (lf 123709890863261) (lf 105015708975160) (lf 123709890863261) (lf 123709890863261)) (node (lf 3326221) (lf 7305739392490930634764) (lf 3326221) (lf 3326221))) (node (node (lf 1286173) (lf 16912449560) (lf 972888576092618812) (lf 1286173)) (node (lf 614467) (lf 1080977173689270350) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 108858027147334) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 6789203550022498926628) (lf 3506497) (lf 3506497)))) (node (node (node (lf 565253) (lf 3219847) (lf 882796790993616934) (lf 565253)) (node (lf 1035927981531652258) (lf 8265006121918684200988) (lf 1098993765584617552) (lf 1035927981531652258)) (node (lf 113813078204559) (lf 1004411577950584844) (lf 113813078204559) (lf 113813078204559)) (node (lf 2023639) (lf 6124949611188743929864) (lf 2023639) (lf 2023639))) (node (node (lf 1206973497100812292) (lf 15033983072) (lf 8117540263416377835562) (lf 1206973497100812292)) (node (lf 8929061900174174208146) (lf 117660629778496) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288983) (lf 1004411579695415334) (lf 6510288983) (lf 6510288983)) (node (lf 2056415) (lf 909801898767892488) (lf 2056415) (lf 2056415))) (node (node (lf 3557007385) (lf 9297996761853464100880) (lf 9002893914660080746552) (lf 3557007385)) (node (lf 94905178124558541550665754) (lf 8265123228703135580212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827031) (lf 122607895380024) (lf 1827031) (lf 1827031)) (node (lf 3359007) (lf 1098955282677465100) (lf 3359007) (lf 3359007))) (node (node (lf 120957017759884) (lf 1008911876090232856) (lf 118754235842620) (lf 120957017759884)) (node (lf 1026932878448541828) (lf 1080987069562355808) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943787) (lf 972888583004946506) (lf 16040943787) (lf 16040943787)) (node (lf 3244363) (lf 828752498369429540) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 548888) (lf 945847186716491814) (lf 10134560903)) (node (lf 1400973) (lf 7896134290838605381660) (lf 1098993765584830546) (lf 1400973)) (node (lf 6107619411) (lf 122604942622732) (lf 6107619411) (lf 6107619411)) (node (lf 1153056760913395896) (lf 738665111048454152) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 13758603405) (lf 13691846723) (lf 990889780730888242) (lf 13758603405)) (node (lf 7852204085) (lf 16913105020) (lf 7852204085) (lf 7852204085)) (node (lf 138003542139091) (lf 1004410480452206634) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249050865) (lf 6789140486433576091660) (lf 17249050865) (lf 17249050865))) (node (node (lf 14429642887) (lf 8855364976076177129488) (lf 101162318168120) (lf 14429642887)) (node (lf 68723570860061) (lf 1008918479200059450) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 6979838012) (lf 942183) (lf 942183)) (node (lf 3195179) (lf 9002920912068589207564) (lf 3195179) (lf 3195179))) (node (node (lf 1564823) (lf 981897974504865816) (lf 909834884116725828) (lf 1564823)) (node (lf 8486466154191170060422) (lf 630578720997998600) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 120959097602128) (lf 16175194343) (lf 16175194343)) (node (lf 3277145) (lf 7748515306650433257508) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 90119) (lf 3309923) (lf 8117513238520078680100) (lf 90119)) (node (lf 15100813457) (lf 113260167282716) (lf 1098986069003403332) (lf 15100813457)) (node (lf 129206509478091) (lf 122604673957896) (lf 129206509478091) (lf 129206509478091)) (node (lf 8255332403) (lf 990910678095855704) (lf 8255332403) (lf 8255332403))) (node (node (lf 79174032212100) (lf 1008913529384468508) (lf 882798990016872490) (lf 79174032212100)) (node (lf 16174669969) (lf 13423247412) (lf 16174669969) (lf 16174669969)) (node (lf 6241853509) (lf 909817291058266148) (lf 6241853509) (lf 6241853509)) (node (lf 2072701) (lf 7453313342881852227592) (lf 2072701) (lf 2072701))) (node (node (lf 9346855575561) (lf 1080943082922508304) (lf 97863514849330) (lf 9346855575561)) (node (lf 93696104730989123407855638) (lf 7084369478396991160372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 909832140035276850) (lf 8389402717) (lf 8389402717)) (node (lf 3178761) (lf 9002776796880513089548) (lf 3178761) (lf 3178761))) (node (node (lf 6107389979) (lf 11677319192) (lf 990899676335603772) (lf 6107389979)) (node (lf 35738222010401) (lf 8855401031261475225664) (lf 35738222010401) (lf 35738222010401)) (node (lf 8929278100447367282850) (lf 1004423676336767044) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 7305658340891777351716) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7231925408891845099558) (lf 1335443)) (node (lf 12148056197) (lf 8855247889082935050268) (lf 1098989367538090058) (lf 12148056197)) (node (lf 120960038027460) (lf 1004392886252634124) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443662517) (lf 1098999263142862940) (lf 16443662517) (lf 16443662517))) (node (node (lf 11476770955) (lf 1638595) (lf 7453376411968333201450) (lf 11476770955)) (node (lf 102816619602099) (lf 105565599039546) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415315) (lf 90167202013220) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754468896988) (lf 1098953083654209544) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 417811) (lf 13691387920) (lf 972878680487854136) (lf 417811)) (node (lf 35737953542169) (lf 927851486481334324) (lf 35737953542169) (lf 35737953542169)) (node (lf 1008927827197264028) (lf 891817741928415288) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3522833) (lf 8117396131735627300876) (lf 3522833) (lf 3522833))) (node (node (lf 4093878285) (lf 112162266054680) (lf 1098989367538040892) (lf 4093878285)) (node (lf 1663171) (lf 1080983770759037018) (lf 1663171) (lf 1663171)) (node (lf 1108016365720617126) (lf 1004423676470984774) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195205) (lf 7969795170742057713700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221568645) (lf 3539325) (lf 990883183661121574) (lf 13221568645)) (node (lf 1400875) (lf 927851484870721564) (lf 1098997064119550032) (lf 1400875)) (node (lf 999912930287337614) (lf 76972189941772) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781975) (lf 7231754255613330292744) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940491) (lf 16912769148) (lf 1098971775352274986) (lf 9731940491)) (node (lf 31339638579237) (lf 138551351017536) (lf 31339638579237) (lf 31339638579237)) (node (lf 1549291054346977304) (lf 1004421475300212774) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2023615) (lf 990866690986868744) (lf 2023615) (lf 2023615))) (node (node (lf 434205) (lf 9298023783451228373008) (lf 891813888269008952) (lf 434205)) (node (lf 138001260109979) (lf 7084387493895012302902) (lf 138001260109979) (lf 138001260109979)) (node (lf 106390194929471084095537232) (lf 107764957872188) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3522847) (lf 7969876222341210996748) (lf 3522847) (lf 3522847))) (node (node (lf 778263) (lf 113263120072728) (lf 120953527566396) (lf 778263)) (node (lf 12027736546106338197510) (lf 8855401038958056620110) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1126030764498567338) (lf 111063493050442) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3457359) (lf 891802890870947876) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13355835527) (lf 117660831105048) (lf 9002956955159259398182) (lf 13355835527)) (node (lf 1433647) (lf 9298086840443081441308) (lf 118754504409176) (lf 1433647)) (node (lf 133605361377491) (lf 860278799299035172) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 6789167505832317108232) (lf 2056315) (lf 2056315))) (node (node (lf 1140973575) (lf 113263389466702) (lf 7305793456577180106802) (lf 1140973575)) (node (lf 7852171301) (lf 131955220676686) (lf 7852171301) (lf 7852171301)) (node (lf 138003542139035) (lf 1004418177033715754) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105569) (lf 7969732107153134878732) (lf 2105569) (lf 2105569))) (node (node (lf 3825410071) (lf 8855419019271705673744) (lf 945857084065988664) (lf 3825410071)) (node (lf 68723570810909) (lf 8855364999165921312826) (lf 68723570810909) (lf 68723570810909)) (node (lf 942115) (lf 12818677820) (lf 942115) (lf 942115)) (node (lf 3326251) (lf 76972793921548) (lf 3326251) (lf 3326251))) (node (node (lf 8191210140627507527822) (lf 981902372551442456) (lf 107759119499332) (lf 8191210140627507527822)) (node (lf 119310502125705) (lf 1004392885984198664) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040943791) (lf 6980100176) (lf 16040943791) (lf 16040943791)) (node (lf 3539291) (lf 891802891542118436) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3228009) (lf 972867686713983012) (lf 77978150488493595035746308)) (node (lf 319523) (lf 131951865233436) (lf 990900775847329862) (lf 319523)) (node (lf 129206375243915) (lf 1004423672310235144) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662547) (lf 122610042863704) (lf 16443662547) (lf 16443662547))) (node (node (lf 109960827576454) (lf 12080144436) (lf 990885382684377130) (lf 109960827576454)) (node (lf 131954281660560) (lf 123157382692916) (lf 131954281660560) (lf 131954281660560)) (node (lf 729157) (lf 122606553006116) (lf 729157) (lf 729157)) (node (lf 68727329366109) (lf 8117396129536604045320) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 44532435656713) (lf 7084252365015470014480) (lf 8117540267814424346674) (lf 44532435656713)) (node (lf 135802102669491) (lf 9297978767246163886132) (lf 135802102669491) (lf 135802102669491)) (node (lf 12839492374438441861148) (lf 972882534818578482) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293449) (lf 801717704855011340) (lf 3293449) (lf 3293449))) (node (node (lf 12550643867) (lf 12885426200) (lf 909835981346619452) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 113263389507662) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134155788124324) (lf 107759387836479) (lf 134155788124324) (lf 134155788124324)) (node (lf 3244349) (lf 6567806592340562624548) (lf 3244349) (lf 3244349)))) (node (node (node (lf 872488965) (lf 3195253) (lf 7305739406784581795878) (lf 872488965)) (node (lf 30239724199943) (lf 900822190524940316) (lf 9003002010946742485066) (lf 30239724199943)) (node (lf 120960037978252) (lf 860285394758287372) (lf 120960037978252) (lf 120960037978252)) (node (lf 1135041812513980596) (lf 14966161512) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11476885643) (lf 1671363) (lf 909820590197129258) (lf 11476885643)) (node (lf 133603213615283) (lf 117660227125306) (lf 133603213615283) (lf 133603213615283)) (node (lf 118211661586583) (lf 860280998456541222) (lf 118211661586583) (lf 118211661586583)) (node (lf 115457138689183988937637950) (lf 7969876220142187741192) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5570453523) (lf 138548129792016) (lf 1098979471933276216) (lf 5570453523)) (node (lf 12416639157) (lf 927853685504589876) (lf 12416639157) (lf 12416639157)) (node (lf 1135030266232406172) (lf 122607895183416) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3277077) (lf 882782497342455820) (lf 3277077) (lf 3277077))) (node (node (lf 85837127663781805736280076) (lf 1080962874132037656) (lf 6979977276) (lf 85837127663781805736280076)) (node (lf 125907840344261) (lf 963883583645859918) (lf 125907840344261) (lf 125907840344261)) (node (lf 24160051302) (lf 108858899685446) (lf 24160051302) (lf 24160051302)) (node (lf 3162439) (lf 828752495416639524) (lf 3162439) (lf 3162439)))) (node (node (node (lf 882795696314450053) (lf 3506559) (lf 7453367402570055188518) (lf 882795696314450053)) (node (lf 12550791339) (lf 1080973872201596956) (lf 7248609360) (lf 12550791339)) (node (lf 53331750412305) (lf 972882532268441612) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896633) (lf 7748263089678137262088) (lf 16577896633) (lf 16577896633))) (node (node (lf 86321394720901) (lf 112163273736244) (lf 828760193340211250) (lf 86321394720901)) (node (lf 64325524299827) (lf 14631370842) (lf 64325524299827) (lf 64325524299827)) (node (lf 15101272265) (lf 105014501408806) (lf 15101272265) (lf 15101272265)) (node (lf 2105473) (lf 8117513223126915891208) (lf 2105473) (lf 2105473))) (node (node (lf 1677910023) (lf 1080973871396290576) (lf 7969903268128231079992) (lf 1677910023)) (node (lf 1126004372998078618) (lf 918839889582620730) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471083827036192) (lf 5369225276) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3260709) (lf 9002893890470824935436) (lf 3260709) (lf 3260709))) (node (node (lf 1319055) (lf 131954818023448) (lf 134148204101692) (lf 1319055)) (node (lf 113812943986823) (lf 8265123247394833252438) (lf 113812943986823) (lf 113812943986823)) (node (lf 200118633341034) (lf 1098989372571549770) (lf 200118633341034) (lf 200118633341034)) (node (lf 3211601) (lf 972867685371576356) (lf 3211601) (lf 3211601)))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7231925411090868355114) (lf 7305658333200028598407)) (node (lf 11142328850567594819598) (lf 9298140883638609985564) (lf 1098999263142969436) (lf 11142328850567594819598)) (node (lf 1089988771729391762) (lf 860285396368900132) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8389615675) (lf 765686708812726280) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 1080977167783411747) (lf 7969876243231931924530) (lf 5301985295)) (node (lf 134702591025317) (lf 138552827412566) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675210) (lf 93465468461098) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 7231871351402665394188) (lf 3162371) (lf 3162371))) (node (node (lf 5972893705) (lf 10469212184) (lf 972878681830260792) (lf 5972893705)) (node (lf 11658900734477227950108) (lf 9298239979323086733370) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1990885) (lf 1004411581708681284) (lf 1990885) (lf 1990885)) (node (lf 3227955) (lf 945832894541742092) (lf 3227955) (lf 3227955))) (node (node (lf 4362346525) (lf 1080983764853276696) (lf 8117513256112264724548) (lf 4362346525)) (node (lf 110514207752328) (lf 1004400582565707784) (lf 110514207752328) (lf 110514207752328)) (node (lf 8855513644349823500462) (lf 134148203995216) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3318163) (lf 9002902910864219226148) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3195245) (lf 1098968476817391652) (lf 1335429)) (node (lf 1368227) (lf 6715425576528734748700) (lf 972886378143219782) (lf 1368227)) (node (lf 8043708269824413548682) (lf 105012488142856) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846315731) (lf 1098997069152944216) (lf 16846315731) (lf 16846315731))) (node (node (lf 1812045835) (lf 13087752250) (lf 7453367404769078444074) (lf 1812045835)) (node (lf 32439150206995) (lf 105565330604086) (lf 32439150206995) (lf 32439150206995)) (node (lf 958557) (lf 972867685841567780) (lf 958557) (lf 958557)) (node (lf 114852675792889672658288700) (lf 882780298319200264) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10035389081661512712200) (lf 8264843985735028801552) (lf 990889781804892210) (lf 10035389081661512712200)) (node (lf 9076653869361651925158) (lf 8855274923874838855732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766861) (lf 122607492726834) (lf 139103053766861) (lf 139103053766861)) (node (lf 3195149) (lf 801717706734059532) (lf 3195149) (lf 3195149))) (node (node (lf 12550627467) (lf 14362001432) (lf 108858631045180) (lf 12550627467)) (node (lf 17248559289) (lf 131955087179888) (lf 17248559289) (lf 17248559289)) (node (lf 7047274567) (lf 1098986074036666436) (lf 7047274567) (lf 7047274567)) (node (lf 3375425) (lf 7453250307880231714852) (lf 3375425) (lf 3375425)))) (node (node (node (lf 106501) (lf 3342709) (lf 7969822193439333613606) (lf 106501)) (node (lf 100617059360903) (lf 9297996768450533867548) (lf 972892974139195472) (lf 100617059360903)) (node (lf 44535523106831) (lf 882810539720867852) (lf 44535523106831) (lf 44535523106831)) (node (lf 7986798647) (lf 134153237332076) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 14631329882) (lf 972870983906623530) (lf 1155085)) (node (lf 133603213598867) (lf 138550948364346) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 1004403883113906214) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105567) (lf 9002893888271801679880) (lf 2105567) (lf 2105567))) (node (node (lf 14161240211) (lf 8855247882485865283600) (lf 7748515317645549535288) (lf 14161240211)) (node (lf 1531963) (lf 1080976072835465268) (lf 1531963) (lf 1531963)) (node (lf 778327) (lf 1004421476508172344) (lf 778327) (lf 778327)) (node (lf 3424537) (lf 972854491232043020) (lf 3424537) (lf 3424537))) (node (node (lf 990879889489084556) (lf 1135009369000722456) (lf 990907372917112892) (lf 990879889489084556)) (node (lf 1026932878649893058) (lf 981902380201885782) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315742795) (lf 1099000917913403462) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 828752496758816804) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617319431) (lf 927831143100301328) (lf 882796793409601574) (lf 2617319431)) (node (lf 15772115115) (lf 981896879422521372) (lf 972892975481421906) (lf 15772115115)) (node (lf 1513262256791076880) (lf 76972794044428) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16443449529) (lf 630578721870413832) (lf 16443449529) (lf 16443449529))) (node (node (lf 112710479126669) (lf 1135014320561684532) (lf 9002839868166017318962) (lf 112710479126669)) (node (lf 33538930286629) (lf 13826097230) (lf 33538930286629) (lf 33538930286629)) (node (lf 104576584825608357357961290) (lf 860285396771553322) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8657969249) (lf 9003001974662858768392) (lf 8657969249) (lf 8657969249))) (node (node (lf 5838921751) (lf 1008918476381487120) (lf 945857082321141816) (lf 5838921751)) (node (lf 35738222026781) (lf 927851486883987514) (lf 35738222026781) (lf 35738222026781)) (node (lf 9445746397716005191840) (lf 118760074313788) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3211559) (lf 9002902897670079692812) (lf 3211559) (lf 3211559))) (node (node (lf 1269903) (lf 119860458373144) (lf 891820485607211076) (lf 1269903)) (node (lf 127008023044231) (lf 9298240000213807661152) (lf 127008023044231) (lf 127008023044231)) (node (lf 7584211023) (lf 122609640030288) (lf 7584211023) (lf 7584211023)) (node (lf 3342673) (lf 1098968476816998436) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9739988966106397196292) (lf 810733699330375708) (lf 7231952432688632627242) (lf 9739988966106397196292)) (node (lf 11745419407) (lf 98967723868206) (lf 11745419407) (lf 11745419407)) (node (lf 7852466259) (lf 105014366797860) (lf 7852466259) (lf 7852466259)) (node (lf 16980599003) (lf 7231925392399170682888) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892722831) (lf 9663873040) (lf 9002893911361545863218) (lf 13892722831)) (node (lf 134152768102564) (lf 131956428636256) (lf 134152768102564) (lf 134152768102564)) (node (lf 9224371956382669815962) (lf 860288695843356722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 7231889365801174908940) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 864776894657298456) (lf 101162318364728) (lf 1269787)) (node (lf 516155) (lf 1080973874617516096) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 107757508788287) (lf 1990887) (lf 1990887)) (node (lf 3424567) (lf 990868890815528972) (lf 3424567) (lf 3424567))) (node (node (lf 6509830169) (lf 1135039055815114776) (lf 8117540277710028996676) (lf 6509830169)) (node (lf 1663051) (lf 122604673794056) (lf 1663051) (lf 1663051)) (node (lf 62129722695761) (lf 1004423677276291154) (lf 62129722695761) (lf 62129722695761)) (node (lf 3473761) (lf 909817291930681380) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 155653) (lf 3195235) (lf 90167201890340) (lf 155653)) (node (lf 12953329821) (lf 105563585773596) (lf 990899677409542212) (lf 12953329821)) (node (lf 12175328519691862294538) (lf 909832137216704520) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 122609640243282) (lf 7852679251) (lf 7852679251))) (node (node (lf 1188963496839159812) (lf 963877533110681628) (lf 8117396148228301717546) (lf 1188963496839159812)) (node (lf 1581231) (lf 100067638165556) (lf 1581231) (lf 1581231)) (node (lf 7852417093) (lf 891802892548751396) (lf 7852417093) (lf 7852417093)) (node (lf 16846250171) (lf 9002812823478508863496) (lf 16846250171) (lf 16846250171))) (node (node (lf 13892968591) (lf 927820693310210064) (lf 909824988512075826) (lf 13892968591)) (node (lf 65424633258023) (lf 112163609231406) (lf 65424633258023) (lf 65424633258023)) (node (lf 8389369947) (lf 1004410480989077554) (lf 8389369947) (lf 8389369947)) (node (lf 3318163) (lf 8117333081340843999244) (lf 3318163) (lf 3318163))) (node (node (lf 6107127827) (lf 1008892084880637976) (lf 107757508788284) (lf 6107127827)) (node (lf 1564855) (lf 8855365002464456196160) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 1004418178778546244) (lf 1990851) (lf 1990851)) (node (lf 3277113) (lf 1098955282677858316) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597575) (lf 3285391) (lf 765703201487142950) (lf 1597575)) (node (lf 160531180961796) (lf 7600869292068403839004) (lf 990902974870585418) (lf 160531180961796)) (node (lf 112713566560397) (lf 1099000913752653832) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389566517) (lf 120953527591004) (lf 8389566517) (lf 8389566517))) (node (node (lf 80396297311661228071944203) (lf 1638435) (lf 882798992432857130) (lf 80396297311661228071944203)) (node (lf 92487031319406406334308386) (lf 123157516910646) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 103367511432038939215151126) (lf 105014367158308) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754468946164) (lf 990866690986704904) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10805715081) (lf 102264245534736) (lf 891813885987225656) (lf 10805715081)) (node (lf 35737953558581) (lf 8265006135112823734324) (lf 35737953558581) (lf 35737953558581)) (node (lf 139103322218653) (lf 122607895019576) (lf 139103322218653) (lf 139103322218653)) (node (lf 3375377) (lf 7453313345080875483148) (lf 3375377) (lf 3375377))) (node (node (lf 1946378253) (lf 864786790262095896) (lf 990902974870536252) (lf 1946378253)) (node (lf 680003) (lf 1135020369217814606) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 122608834707526) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 801730897652367396) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 891803990382575654) (lf 4630814725)) (node (lf 1035923583015338118) (lf 8855301932278463594524) (lf 990910671452045392) (lf 1035923583015338118)) (node (lf 131405532717199) (lf 909804096918732812) (lf 131405532717199) (lf 131405532717199)) (node (lf 2023607) (lf 6567671468958578475016) (lf 2023607) (lf 2023607))) (node (node (lf 1206980094371930122) (lf 16107462768) (lf 990885383758381098) (lf 1206980094371930122)) (node (lf 8929061901273685835922) (lf 119859653066816) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973401625) (lf 909832139229970470) (lf 5973401625) (lf 5973401625)) (node (lf 2056383) (lf 9002920909869565952008) (lf 2056383) (lf 2056383))) (node (node (lf 237593) (lf 7600923328666862616592) (lf 7453376419664914595896) (lf 237593)) (node (lf 94905178124558541550600218) (lf 9298140896832749518900) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827023) (lf 105015709368376) (lf 1827023) (lf 1827023)) (node (lf 3440927) (lf 7305793435686459179020) (lf 3440927) (lf 3440927))) (node (node (lf 270351) (lf 1080969471201902616) (lf 118754504278076) (lf 270351)) (node (lf 1630279) (lf 1135030265090900064) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 1004421477716131914) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 828752498637864996) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 1597464) (lf 972868784883367974) (lf 11208302727)) (node (lf 11476967565) (lf 8043708243428550230044) (lf 990910672257384536) (lf 11476967565)) (node (lf 7718199315) (lf 1098983321835044876) (lf 7718199315) (lf 7718199315)) (node (lf 135256306548920) (lf 9002749773083725561864) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 7526974222789667537028) (lf 117661167542358) (lf 97863514685490) (lf 7526974222789667537028)) (node (lf 4094074917) (lf 117661569302606) (lf 4094074917) (lf 4094074917)) (node (lf 121510733439131) (lf 1004411579963850794) (lf 121510733439131) (lf 121510733439131)) (node (lf 17249050849) (lf 738667308729532428) (lf 17249050849) (lf 17249050849))) (node (node (lf 14429905047) (lf 9298086833846011674640) (lf 1098979471933440056) (lf 14429905047)) (node (lf 35738221977629) (lf 1080976073238118458) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 12818645052) (lf 942187) (lf 942187)) (node (lf 3244331) (lf 945832893065330700) (lf 3244331) (lf 3244331))) (node (node (lf 1826967) (lf 1008919572671741976) (lf 945863679390908484) (lf 1826967)) (node (lf 8486466157489704943750) (lf 1004379691844468744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 120952655151184) (lf 16175194319) (lf 16175194319)) (node (lf 3359067) (lf 882795693897973796) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 155655) (lf 3342691) (lf 9002956954059747770404) (lf 155655)) (node (lf 15101075617) (lf 117658213859356) (lf 1098986069003436100) (lf 15101075617)) (node (lf 113813212455051) (lf 1004418174752014344) (lf 113813212455051) (lf 113813212455051)) (node (lf 7718199347) (lf 1004423677678944344) (lf 7718199347) (lf 7718199347))) (node (node (lf 900799099506311300) (lf 1135014318951071772) (lf 909820588183748650) (lf 900799099506311300)) (node (lf 1581201) (lf 13691682868) (lf 1581201) (lf 1581201)) (node (lf 7852499033) (lf 1004413778584485924) (lf 7852499033) (lf 7852499033)) (node (lf 68727732084845) (lf 828737103596027912) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 44531361898505) (lf 85771570872336) (lf 97863783284786) (lf 44531361898505)) (node (lf 93696104730989123407757334) (lf 918834391621746740) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321693) (lf 105015306485810) (lf 6510321693) (lf 6510321693)) (node (lf 3211529) (lf 7231925394598193938444) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957988797898440714) (lf 12080021528) (lf 107759119401020) (lf 85232590957988797898440714)) (node (lf 70922862567481) (lf 8855446067257749012544) (lf 70922862567481) (lf 70922862567481)) (node (lf 16443547845) (lf 107764958167108) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 747687703466000420) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3506545) (lf 9002812839971183280166) (lf 1597587)) (node (lf 15369412773) (lf 9297969746852769595420) (lf 7969939306820854759498) (lf 15369412773)) (node (lf 990904631520952460) (lf 860278797688422412) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16980549861) (lf 1099000919389798492) (lf 16980549861) (lf 16980549861))) (node (node (lf 13624254603) (lf 1671203) (lf 891806190077001770) (lf 13624254603)) (node (lf 100617462112403) (lf 13423296570) (lf 100617462112403) (lf 100617462112403)) (node (lf 119311441748119) (lf 122606553235492) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007735) (lf 7453367386077380771848) (lf 1007735) (lf 1007735))) (node (node (lf 679955) (lf 113259361976336) (lf 990893079265771576) (lf 679955)) (node (lf 1405154423445291032) (lf 963880283500363828) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1135030266232520860) (lf 1004411580903374904) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3178773) (lf 828739304229896204) (lf 3178773) (lf 3178773))) (node (node (lf 6241361933) (lf 927840484519739416) (lf 115454224498748) (lf 6241361933)) (node (lf 1728707) (lf 1080987069293920352) (lf 1728707) (lf 1728707)) (node (lf 197919610052710) (lf 108864469794886) (lf 197919610052710) (lf 197919610052710)) (node (lf 3227973) (lf 801730900605157412) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074117765) (lf 3359103) (lf 91266444918822) (lf 11074117765)) (node (lf 10994736881380318601250) (lf 963880281889751068) (lf 120953259130960) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 122604942393356) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 7305541231908302716936) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 16912449603) (lf 828760191998033970) (lf 10537246859)) (node (lf 3825639475) (lf 1671368) (lf 3825639475) (lf 3825639475)) (node (lf 123709622509769) (lf 1004423674323501094) (lf 123709622509769) (lf 123709622509769)) (node (lf 1958111) (lf 74773770665992) (lf 1958111) (lf 1958111))) (node (node (lf 10182836931263069306884) (lf 112163608985616) (lf 891813888537444408) (lf 10182836931263069306884)) (node (lf 138001260044443) (lf 918836590779252790) (lf 138001260044443) (lf 138001260044443)) (node (lf 106389051217826615441096736) (lf 107758515421244) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3178789) (lf 8117450174931155845132) (lf 3178789) (lf 3178789))) (node (node (lf 86441664369572614215221262) (lf 117661166649368) (lf 1098999263142838332) (lf 86441664369572614215221262)) (node (lf 12027736550504384708614) (lf 8265123242996786741326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68727060930667) (lf 111057654505546) (lf 68727060930667) (lf 68727060930667)) (node (lf 3490127) (lf 909817289648865316) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208417415) (lf 123158389325848) (lf 972868785957175334) (lf 11208417415)) (node (lf 25841409253391) (lf 8043744272225569259548) (lf 1098997064119713880) (lf 25841409253391)) (node (lf 133605092909203) (lf 1004393987374891044) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615731) (lf 765686707470549000) (lf 8389615731) (lf 8389615731))) (node (node (lf 3154255887) (lf 119860459233370) (lf 7453367409167124955186) (lf 3154255887)) (node (lf 101716973740197) (lf 138552290541646) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407855819) (lf 972882534281707562) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105537) (lf 738667311682322444) (lf 2105537) (lf 2105537))) (node (node (lf 31337759301641) (lf 9298140877041540218896) (lf 9002956965054864048184) (lf 31337759301641)) (node (lf 11658630518499585720348) (lf 9298086856935755857978) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 13060808272824844697634) (lf 134153237332028) (lf 13060808272824844697634) (lf 13060808272824844697634)) (node (lf 3359023) (lf 76973062357004) (lf 3359023) (lf 3359023))) (node (node (lf 1318945) (lf 1008923970718318616) (lf 107759387934788) (lf 1318945)) (node (lf 119310502109321) (lf 1004393985495842824) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040911055) (lf 14966128720) (lf 16040911055) (lf 16040911055)) (node (lf 3178845) (lf 7969885242734605287460) (lf 3178845) (lf 3178845))))) (node (node (node (node (lf 1106053) (lf 3309929) (lf 9002983975657512042532) (lf 1106053)) (node (lf 352291) (lf 138548935098396) (lf 108858631127110) (lf 352291)) (node (lf 129207314800843) (lf 105012488110088) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662515) (lf 118760074477656) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960827576452) (lf 13087703092) (lf 93465468174378) (lf 109960827576452)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 958553) (lf 945860936114782244) (lf 958553) (lf 958553)) (node (lf 68727329366077) (lf 828737105206640648) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10035389073414974177288) (lf 900805697044971536) (lf 972875383295377458) (lf 10035389073414974177288)) (node (lf 135802102669479) (lf 900822192135553076) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977997) (lf 990896933328093234) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326217) (lf 7969795157547918180364) (lf 3326217) (lf 3326217))) (node (node (lf 14698127515) (lf 1638424) (lf 108857020432444) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 117661436018774) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892455) (lf 107764958199876) (lf 1892455) (lf 1892455)) (node (lf 3277117) (lf 6789167521225479897124) (lf 3277117) (lf 3277117)))) (node (node (node (lf 73733) (lf 3228021) (lf 7453313359374526644262) (lf 73733)) (node (lf 56628540203047) (lf 918836589034422300) (lf 111057923014730) (lf 56628540203047)) (node (lf 1695823) (lf 860288693293219852) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 134153237332072) (lf 2023543) (lf 2023543))) (node (node (lf 13624369291) (lf 13825761358) (lf 909820590465564714) (lf 13624369291)) (node (lf 102816619585683) (lf 119859250413626) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164759) (lf 860285396503117862) (lf 135804116164759) (lf 135804116164759)) (node (lf 2105595) (lf 8117450172732132589576) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 6641611572038928285712) (lf 7305793459875714990136) (lf 12013723795)) (node (lf 12953526455) (lf 963882482523619380) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 945860937456959544) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 891789696731414540) (lf 3293461) (lf 3293461))) (node (node (lf 121506572230797) (lf 1135006070465789976) (lf 7248412732) (lf 121506572230797)) (node (lf 112713432342661) (lf 981897982155374670) (lf 112713432342661) (lf 112713432342661)) (node (lf 24160108649) (lf 122608834936902) (lf 24160108649) (lf 24160108649)) (node (lf 3211591) (lf 7231952429390097743908) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1105927) (lf 3539327) (lf 882796791798988838) (lf 1105927)) (node (lf 11745452171) (lf 1135017067730141212) (lf 134148204068944) (lf 11745452171)) (node (lf 62127843434513) (lf 1004421473555382284) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577667257) (lf 7969624018563054534664) (lf 16577667257) (lf 16577667257))) (node (node (lf 9731940485) (lf 963877534721294388) (lf 7969822200036403380274) (lf 9731940485)) (node (lf 3557187621) (lf 15034024032) (lf 3557187621) (lf 3557187621)) (node (lf 123159866687688) (lf 122606687453222) (lf 123159866687688) (lf 123159866687688)) (node (lf 8658067569) (lf 9002956938666584981512) (lf 8658067569) (lf 8658067569))) (node (node (lf 3691192343) (lf 1135017066924834832) (lf 909828286778523704) (lf 3691192343)) (node (lf 1126004372998013082) (lf 7600923351756606799930) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 141302345474265) (lf 12818448444) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309861) (lf 891789697402585100) (lf 3309861) (lf 3309861))) (node (node (lf 1564833) (lf 138551887888408) (lf 891820483728162884) (lf 1564833)) (node (lf 127008023060679) (lf 8855446079352376918102) (lf 127008023060679) (lf 127008023060679)) (node (lf 200119438647402) (lf 1098989367538212938) (lf 200119438647402) (lf 200119438647402)) (node (lf 3244369) (lf 990882084149493796) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122313) (lf 13087506460) (lf 801734197529428010) (lf 1122313)) (node (lf 11745452199) (lf 8855446047466539712540) (lf 134148204101736) (lf 11745452199)) (node (lf 1089990970752647314) (lf 1004400584444756004) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 765686710423339016) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956875) (lf 1008923977362178134) (lf 8117450195821876772914) (lf 9731956875)) (node (lf 101167217918116) (lf 123159932829786) (lf 101167217918116) (lf 101167217918116)) (node (lf 8191345281055680184474) (lf 105014769844266) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3187075) (lf 747674509326467084) (lf 3187075) (lf 3187075))) (node (node (lf 5973155865) (lf 810733698323546136) (lf 9002983986652628320312) (lf 5973155865)) (node (lf 11658900736126696718364) (lf 112163609378880) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1876163) (lf 909834889686761540) (lf 1876163) (lf 1876163)) (node (lf 3277107) (lf 9002956940865608237068) (lf 3277107) (lf 3277107))) (node (node (lf 6509830173) (lf 1135026961187029016) (lf 945863680867319876) (lf 6509830173)) (node (lf 972888033719779464) (lf 860288693024784392) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1974385) (lf 134155384815696) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 909817290051633188) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597573) (lf 3244397) (lf 6789167522324991524902) (lf 1597573)) (node (lf 1400995) (lf 6862999529118679597084) (lf 990900776921169990) (lf 1400995)) (node (lf 8634004080183119200394) (lf 74774039224328) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846315699) (lf 1099000919121363032) (lf 16846315699) (lf 16846315699))) (node (node (lf 2885787659) (lf 12885426211) (lf 882798990822244394) (lf 2885787659)) (node (lf 63225878454323) (lf 13423263798) (lf 63225878454323) (lf 63225878454323)) (node (lf 958533) (lf 1004421475165995044) (lf 958533) (lf 958533)) (node (lf 114852675792889672121417788) (lf 891787497708158984) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 9731956877) (lf 8855139796094808195088) (lf 97863783481394) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 9297996781644673400884) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733389981) (lf 105015306715186) (lf 121510733389981) (lf 121510733389981)) (node (lf 3244301) (lf 9002812825677532119052) (lf 3244301) (lf 3244301))) (node (node (lf 14698111115) (lf 14630469656) (lf 108858899480636) (lf 14698111115)) (node (lf 1153027620231119008) (lf 138552156946556) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047274535) (lf 1098986069003329604) (lf 7047274535) (lf 7047274535)) (node (lf 3408193) (lf 765702101975515172) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8117396146029278461990) (lf 2483134469)) (node (lf 127005875364007) (lf 900825489059872796) (lf 990907372917112912) (lf 127005875364007)) (node (lf 100949364644900102929465358) (lf 882782499154460684) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7986667575) (lf 134148204101727) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944059559947) (lf 15033172003) (lf 93465468338218) (lf 15944059559947)) (node (lf 6863008549520194945170) (lf 13423345728) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 105014501015590) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105535) (lf 891787498379329544) (lf 2105535) (lf 2105535))) (node (node (lf 14161436819) (lf 9297969740255699828752) (lf 7969876246530466807864) (lf 14161436819)) (node (lf 33539064487979) (lf 1135019268364009524) (lf 33539064487979) (lf 33539064487979)) (node (lf 778319) (lf 990896933730746424) (lf 778319) (lf 778319)) (node (lf 3490073) (lf 990868890009960460) (lf 3490073) (lf 3490073))) (node (node (lf 120957017759898) (lf 109964048203800) (lf 115455700910140) (lf 120957017759898)) (node (lf 918844288368394372) (lf 1008923977966157910) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315742763) (lf 111057050402890) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 7748461263454904713252) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764803079) (lf 981891930814890000) (lf 882796793678037030) (lf 4764803079)) (node (lf 15771984011) (lf 1008918477186793500) (lf 9002984000946279481426) (lf 15771984011)) (node (lf 1513271052884099088) (lf 122604942589964) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 17248755897) (lf 9002641686692668473352) (lf 17248755897) (lf 17248755897))) (node (node (lf 13758505101) (lf 112163273785402) (lf 882803388063383602) (lf 13758505101)) (node (lf 4094107701) (lf 14362968150) (lf 4094107701) (lf 4094107701)) (node (lf 104576584825608357357961242) (lf 860288695306485802) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8657969217) (lf 74774039298056) (lf 8657969217) (lf 8657969217))) (node (node (lf 12282159251) (lf 1080976070419546128) (lf 972878680488017976) (lf 12282159251)) (node (lf 68723839311931) (lf 1008916280176803898) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564941984) (lf 122610042732604) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3227943) (lf 909804095912099852) (lf 3227943) (lf 3227943))) (node (node (lf 1564827) (lf 123158993305624) (lf 909834882237677636) (lf 1564827)) (node (lf 8486466157489772093634) (lf 107764958093380) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 118760074313808) (lf 7584210991) (lf 7584210991)) (node (lf 3162451) (lf 7305793448880598712356) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9739988966106397196292) (lf 878300893853155356) (lf 7305739408983605051434) (lf 9739988966106397196292)) (node (lf 16040452263) (lf 102266258800686) (lf 16040452263) (lf 16040452263)) (node (lf 729171) (lf 122606552842276) (lf 729171) (lf 729171)) (node (lf 16980598971) (lf 7453286321284087955464) (lf 16980598971) (lf 16980598971))) (node (node (lf 11745222795) (lf 810727101253746704) (lf 891810590002561074) (lf 11745222795)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1004403883919212594) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7305676342096147333132) (lf 3252619) (lf 3252619))) (node (node (lf 1946378259) (lf 109961631989784) (lf 1098979471933636664) (lf 1946378259)) (node (lf 516151) (lf 1135017070146060352) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 107764957970500) (lf 1892547) (lf 1892547)) (node (lf 3506487) (lf 990868891083964428) (lf 3506487) (lf 3506487))) (node (node (lf 4362346513) (lf 95667980976156) (lf 972885278631592004) (lf 4362346513)) (node (lf 58829174300683) (lf 882810539452432392) (lf 58829174300683) (lf 58829174300683)) (node (lf 13577380161132323242064) (lf 115461539561554) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3490145) (lf 945846087204864036) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 286725) (lf 3228003) (lf 1098968476817162276) (lf 286725)) (node (lf 15100813469) (lf 13423050780) (lf 9003002007648207601732) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 1004413776705437704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679219) (lf 1098993770618060882) (lf 7852679219) (lf 7852679219))) (node (node (lf 110510650499207) (lf 981891931620196380) (lf 828755796904312874) (lf 110510650499207)) (node (lf 1433745) (lf 102266661453876) (lf 1433745) (lf 1433745)) (node (lf 680005) (lf 1004411579561197604) (lf 680005) (lf 680005)) (node (lf 16846119099) (lf 828737102253850632) (lf 16846119099) (lf 16846119099))) (node (node (lf 7600842263877932630150) (lf 963849490866044944) (lf 972875381953134642) (lf 7600842263877932630150)) (node (lf 65424633258007) (lf 927851486078681134) (lf 65424633258007) (lf 65424633258007)) (node (lf 6241869853) (lf 891817741525762098) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 765688909446594572) (lf 3326211) (lf 3326211))) (node (node (lf 3959644171) (lf 1080949679992307736) (lf 945863679390810172) (lf 3959644171)) (node (lf 1564847) (lf 9298086860234290741312) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 972885284470063172) (lf 1990819) (lf 1990819)) (node (lf 3326265) (lf 6789149506826970382372) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1204363) (lf 3375473) (lf 6789203551122010554406) (lf 1204363)) (node (lf 1315079680977813508) (lf 8043591149838238384156) (lf 111057654382666) (lf 1315079680977813508)) (node (lf 121509793849485) (lf 860277698176778252) (lf 121509793849485) (lf 121509793849485)) (node (lf 1675407238955417652) (lf 122610311331932) (lf 1675407238955417652) (lf 1675407238955417652))) (node (node (lf 9597722763) (lf 1638563) (lf 882798992701292586) (lf 9597722763)) (node (lf 92487031301390908245950482) (lf 131953610063926) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215052822) (lf 90166933577764) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754468946140) (lf 74773770502152) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 720655664502898824) (lf 105562780467216) (lf 909828284765143096) (lf 720655664502898824)) (node (lf 31339772813337) (lf 8855301945472603127860) (lf 31339772813337) (lf 31339772813337)) (node (lf 139103053652125) (lf 882810542673657912) (lf 139103053652125) (lf 139103053652125)) (node (lf 3457297) (lf 828739302619283468) (lf 3457297) (lf 3457297))) (node (node (lf 2214830093) (lf 864790088797028376) (lf 111057654333500) (lf 2214830093)) (node (lf 1614019) (lf 981902379933450326) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1004418178912763974) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 7305712384087305895972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 91264834306086) (lf 9463472261)) (node (lf 1035927981061849222) (lf 9298023790048298139676) (lf 118754235842640) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 1004413776973873164) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 6789032397843495747592) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094170578948) (lf 16107724912) (lf 9003001993354556440618) (lf 1206980094170578948)) (node (lf 1482805) (lf 123158187999296) (lf 1482805) (lf 1482805)) (node (lf 53332287348761) (lf 105014501179430) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023663) (lf 945830694042075144) (lf 2023663) (lf 2023663))) (node (node (lf 204805) (lf 8265006115321614434320) (lf 891813886658396216) (lf 204805)) (node (lf 102816351084699) (lf 8855446060660679245876) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 122607895412792) (lf 1843297) (lf 1843297)) (node (lf 3473695) (lf 882782498147827724) (lf 3473695) (lf 3473695))) (node (node (lf 221199) (lf 1135012667535654936) (lf 1098997064119550012) (lf 221199)) (node (lf 12027736550504854511682) (lf 1135039061183922288) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 990902981514461258) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 9002839860469435924516) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 13423370264) (lf 91266713518118) (lf 13355786375)) (node (lf 1351821) (lf 8265069172313467502620) (lf 990910672525819992) (lf 1351821)) (node (lf 63227757748243) (lf 1098955282677751820) (lf 63227757748243) (lf 63227757748243)) (node (lf 140753998905528) (lf 6789149491433807593480) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 1171471) (lf 119860190535770) (lf 97863783120946) (lf 1171471)) (node (lf 64325524299813) (lf 119860592590926) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139083) (lf 105014769614890) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050817) (lf 7231862344203410636812) (lf 17249050817) (lf 17249050817))) (node (node (lf 963870385950048390) (lf 8855401004873196158992) (lf 7969939296925250109496) (lf 963870385950048390)) (node (lf 68723839311925) (lf 1135019268766662714) (lf 68723839311925) (lf 68723839311925)) (node (lf 876611) (lf 6980100156) (lf 876611) (lf 876611)) (node (lf 3260715) (lf 972854491232206860) (lf 3260715) (lf 3260715))) (node (node (lf 1564815) (lf 1080977167783411736) (lf 972885277557784644) (lf 1564815)) (node (lf 119310502125765) (lf 860277697908342792) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175194287) (lf 122610311200848) (lf 16175194287) (lf 16175194287)) (node (lf 3391835) (lf 882795694166409252) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3178857) (lf 8117540260117842952228) (lf 155659)) (node (lf 1008911880453062800) (lf 119857237147676) (lf 909835983628353606) (lf 1008911880453062800)) (node (lf 129207314784459) (lf 1004421473286946824) (lf 129207314784459) (lf 129207314784459)) (node (lf 16577896691) (lf 118760074444888) (lf 16577896691) (lf 16577896691))) (node (node (lf 900799099506311300) (lf 11678277678) (lf 93463857561642) (lf 900799099506311300)) (node (lf 1974465) (lf 113261777895476) (lf 1974465) (lf 1974465)) (node (lf 761945) (lf 105014366961700) (lf 761945) (lf 761945)) (node (lf 68727732019261) (lf 7748461248061741924360) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 18143082815497) (lf 6641530507245635469328) (lf 1098976173398556722) (lf 18143082815497)) (node (lf 101717107957927) (lf 7896026217641687826484) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725987057693) (lf 97862910869554) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227913) (lf 7305712370893166362636) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 12214255640) (lf 107759387836476) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 9298167925027583557696) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443547813) (lf 107759119622212) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 747687705076613156) (lf 3522875) (lf 3522875)))) (node (node (node (lf 7158066364012550996100) (lf 3539313) (lf 828753594928267302) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 7084369465202851627036) (lf 972888577434910794) (lf 1026919682161262724)) (node (lf 112713499443340) (lf 1004393985764278284) (lf 112713499443340) (lf 112713499443340)) (node (lf 16980549813) (lf 12818677864) (lf 16980549813) (lf 16980549813))) (node (node (lf 11476787339) (lf 1671331) (lf 909820588586516522) (lf 11476787339)) (node (lf 133602945179827) (lf 13691732026) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441649815) (lf 1098983323445657636) (lf 119311441649815) (lf 119311441649815)) (node (lf 974959) (lf 882780299124572168) (lf 974959) (lf 974959))) (node (node (lf 3422740499) (lf 123154966773776) (lf 101162049568824) (lf 3422740499)) (node (lf 1405158271937314840) (lf 981894682009878580) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 9298167940976811278492) (lf 909832140437930040) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3195157) (lf 828739304498331660) (lf 3195157) (lf 3195157))) (node (node (lf 6241624093) (lf 963869282075574296) (lf 118753162035260) (lf 6241624093)) (node (lf 1613893) (lf 1135030264822464608) (lf 1613893) (lf 1613893)) (node (lf 197919610052710) (lf 108858631249990) (lf 197919610052710) (lf 197919610052710)) (node (lf 3293509) (lf 801730900873592868) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 91266713354278) (lf 13221601413)) (node (lf 10994736874783047434250) (lf 981894680399265820) (lf 120953527566416) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 945860934504169484) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 7453115184498247565320) (lf 16577650871) (lf 16577650871))) (node (node (lf 112710479093899) (lf 16913031292) (lf 7231952437086679138354) (lf 112710479093899)) (node (lf 33538661834789) (lf 13826064462) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101272279) (lf 105014501376038) (lf 15101272279) (lf 15101272279)) (node (lf 1958079) (lf 74774039101448) (lf 1958079) (lf 1958079))) (node (node (lf 1237015) (lf 927851484065415184) (lf 9002902921859335503928) (lf 1237015)) (node (lf 855786745484361882) (lf 8265105215404137693238) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 106390194929471084095537184) (lf 122608700391484) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3195173) (lf 882782499758440460) (lf 3195173) (lf 3195173))) (node (node (lf 1319067) (lf 119860189937688) (lf 7248609340) (lf 1319067)) (node (lf 118211393167559) (lf 9298167932724164952142) (lf 118211393167559) (lf 118211393167559)) (node (lf 1639378441600868458) (lf 122609103339594) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3539279) (lf 90165322678308) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13355901063) (lf 10469269532) (lf 1098969576329019430) (lf 13355901063)) (node (lf 61026049810471) (lf 8265105201110486532124) (lf 120953527664732) (lf 61026049810471)) (node (lf 1089990970954113218) (lf 860280998322323492) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615723) (lf 7231889363602151653384) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301739535) (lf 123158993854560) (lf 882803388868755506) (lf 5301739535)) (node (lf 134702591025331) (lf 123159664394326) (lf 134702591025331) (lf 134702591025331)) (node (lf 120410684874907) (lf 1004423674591936554) (lf 120410684874907) (lf 120410684874907)) (node (lf 17248952545) (lf 738667311950757900) (lf 17248952545) (lf 17248952545))) (node (node (lf 2214797321) (lf 9298167898639304491024) (lf 8117540271112959230008) (lf 2214797321)) (node (lf 11658900736126696767540) (lf 8855446063959214129210) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892581) (lf 134155384815676) (lf 1892581) (lf 1892581)) (node (lf 3506479) (lf 1098955282677628940) (lf 3506479) (lf 3506479))) (node (node (lf 2214830105) (lf 1080981565829988376) (lf 1098986069003206724) (lf 2214830105)) (node (lf 118760746303684) (lf 860280996443275272) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040911023) (lf 7248535632) (lf 16040911023) (lf 16040911023)) (node (lf 3277149) (lf 891802893152731172) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1138821) (lf 3342697) (lf 9003001990056021557284) (lf 1138821)) (node (lf 417827) (lf 6641611578635998052380) (lf 108858899562566) (lf 417827)) (node (lf 120410416439435) (lf 74773770788872) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880275) (lf 118754504335448) (lf 16577880275) (lf 16577880275))) (node (node (lf 1138699) (lf 13087719478) (lf 1098971775351881770) (lf 1138699)) (node (lf 32439284441139) (lf 138550545711156) (lf 32439284441139) (lf 32439284441139)) (node (lf 7852499013) (lf 1004418176631062564) (lf 7852499013) (lf 7852499013)) (node (lf 68727329235005) (lf 828737105475076104) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10035389081661512728588) (lf 918820095554453520) (lf 9002983983354093436978) (lf 10035389081661512728588)) (node (lf 100617327796375) (lf 918836590645035060) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 1004423675128807474) (lf 139103322218715) (lf 139103322218715)) (node (lf 3457291) (lf 8117369110137863028748) (lf 3457291) (lf 3457291))) (node (node (lf 12550627475) (lf 1671192) (lf 972886377069330492) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 119860459274330) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449944167) (lf 107759388057668) (lf 7449944167) (lf 7449944167)) (node (lf 3326269) (lf 765702100633337892) (lf 3326269) (lf 3326269)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 828753596270444582) (lf 2483101701)) (node (lf 10847144907794593103878) (lf 8264979100320919928860) (lf 1098989367538286666) (lf 10847144907794593103878)) (node (lf 44535523139655) (lf 1004403881369075724) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986896983) (lf 134148204068959) (lf 7986896983) (lf 7986896983))) (node (node (lf 13624500363) (lf 13826023502) (lf 9002920928561263624234) (lf 13624500363)) (node (lf 133603213631667) (lf 123157785346106) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 1004400584578973734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2105591) (lf 882780300735184904) (lf 2105591) (lf 2105591))) (node (node (lf 14161207443) (lf 6862999522521609830416) (lf 7453367412465659838520) (lf 14161207443)) (node (lf 12953526453) (lf 981896881033134132) (lf 12953526453) (lf 12953526453)) (node (lf 794719) (lf 1004418177973239864) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 909804095509331980) (lf 3326229) (lf 3326229))) (node (node (lf 121506840682637) (lf 1008906378532012056) (lf 134148203872316) (lf 121506840682637)) (node (lf 125907571875973) (lf 1008919579919646798) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 1098987173548294214) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 7305739405685070168100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1006706695) (lf 878287698908119056) (lf 7748515307749944885286) (lf 1006706695)) (node (lf 15772016811) (lf 927853683893977116) (lf 134148204101712) (lf 15772016811)) (node (lf 62128917192721) (lf 1004423672578670604) (lf 62128917192721) (lf 62128917192721)) (node (lf 17248985305) (lf 8117197971152999383048) (lf 17248985305) (lf 17248985305))) (node (node (lf 112709673787525) (lf 981891933230809140) (lf 828760194950823986) (lf 112709673787525)) (node (lf 64324987412517) (lf 16107765872) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 1098983323579875366) (lf 1794139) (lf 1794139)) (node (lf 8658067553) (lf 972852293551194120) (lf 8658067553) (lf 8658067553))) (node (node (lf 5838675991) (lf 927853683088670736) (lf 909828287046959160) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 8265006138411358617658) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890961569) (lf 6375997500) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326245) (lf 8117459182130410602508) (lf 3326245) (lf 3326245))) (node (node (lf 1826977) (lf 113263388508184) (lf 7969885260326791331908) (lf 1826977)) (node (lf 118210990497927) (lf 9298167937122211463254) (lf 118210990497927) (lf 118210990497927)) (node (lf 200119438671981) (lf 1099000918181838922) (lf 200119438671981) (lf 200119438671981)) (node (lf 3260753) (lf 90166933291044) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13745036271623) (lf 878297595318222876) (lf 9002812842170206535722) (lf 13745036271623)) (node (lf 11745452175) (lf 9298167905236374257692) (lf 11745452175) (lf 11745452175)) (node (lf 8929206034056095482002) (lf 860288694903832612) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599027) (lf 9002776794681489833992) (lf 16980599027) (lf 16980599027))) (node (node (lf 9731956871) (lf 1008926174237950042) (lf 882803390479368242) (lf 9731956871)) (node (lf 134152768102578) (lf 131956025983066) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956933029675162) (lf 93465736896554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195139) (lf 9002758782482003574796) (lf 3195139) (lf 3195139))) (node (node (lf 48932092846089) (lf 819740897712504856) (lf 990893080071340088) (lf 48932092846089)) (node (lf 1564735) (lf 927851487286640704) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 909834883244310596) (lf 1876131) (lf 1876131)) (node (lf 3309875) (lf 8117540246923703418892) (lf 3309875) (lf 3309875))) (node (node (lf 2214797329) (lf 1080987063388209176) (lf 945863681135755332) (lf 2214797329)) (node (lf 118760746303624) (lf 1004403881100640264) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129856946281) (lf 972892981051457618) (lf 62129856946281) (lf 62129856946281)) (node (lf 3408225) (lf 7969903257133114802212) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1138823) (lf 3260781) (lf 765703200144965670) (lf 1138823)) (node (lf 1466531) (lf 7084360458003596869660) (lf 108858899759174) (lf 1466531)) (node (lf 8634058123378647646346) (lf 122604674187272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16309182643) (lf 120959097700444) (lf 16309182643) (lf 16309182643))) (node (node (lf 5033271307) (lf 12886237248) (lf 7748515309948968140842) (lf 5033271307)) (node (lf 63225610002451) (lf 13691699254) (lf 63225610002451) (lf 63225610002451)) (node (lf 1761367) (lf 990896932388569124) (lf 1761367) (lf 1761367)) (node (lf 139105067245789) (lf 909801896486076424) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956873) (lf 9297861653864642740240) (lf 1098976173398753330) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 900825490670485556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766813) (lf 1098983324385181746) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260685) (lf 828739301277106188) (lf 3260685) (lf 3260685))) (node (node (lf 14698373275) (lf 15033171992) (lf 1098987168514752572) (lf 14698373275)) (node (lf 565315) (lf 963883583377424462) (lf 565315) (lf 565315)) (node (lf 6912794663) (lf 1099000917779185732) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 7748398213060121411620) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 828753597881057318) (lf 4630618117)) (node (lf 127005875298439) (lf 918839887569354780) (lf 115455700910160) (lf 127005875298439)) (node (lf 100949364644900102929432590) (lf 1004410478438940684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023667) (lf 134155384815724) (lf 2023667) (lf 2023667))) (node (node (lf 9887580933094851559428) (lf 15033720928) (lf 93465736773674) (lf 9887580933094851559428)) (node (lf 8929061901273753084066) (lf 13691781184) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 122606687060006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056439) (lf 891787500258377736) (lf 2056439) (lf 2056439))) (node (node (lf 945853788618670227) (lf 7084387473004291375120) (lf 882806689014251576) (lf 945853788618670227)) (node (lf 33539064487963) (lf 8855364995867386429492) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843423) (lf 1004423675531460664) (lf 1843423) (lf 1843423)) (node (lf 3277083) (lf 76972793757708) (lf 3277083) (lf 3277083))) (node (node (lf 990879889489084556) (lf 927847081589604376) (lf 1098993765584617532) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 1008926176989413466) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7181262891) (lf 945866985240674378) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 7969822192339821985828) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 286744) (lf 9002893904764476096550) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1080976071224852508) (lf 9003002015344788996178) (lf 8633913991695749628042)) (node (lf 1513271053890756624) (lf 105012756578316) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 140753999134936) (lf 6789140484234552836104) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 10537246853) (lf 1135009369000796218) (lf 97861904072754) (lf 10537246853)) (node (lf 3825639461) (lf 15034056800) (lf 3825639461) (lf 3825639461)) (node (lf 104576584825608357357895706) (lf 105014769451050) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8657838145) (lf 1098953083654569992) (lf 8657838145) (lf 8657838145))) (node (node (lf 14429642899) (lf 7896134284241535614992) (lf 990893079265935416) (lf 14429642899)) (node (lf 33539064504349) (lf 1080973874214862906) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564909216) (lf 120959097602108) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309863) (lf 909804097522712588) (lf 3309863) (lf 3309863))) (node (node (lf 1826971) (lf 131955086458904) (lf 7969903274725300846660) (lf 1826971)) (node (lf 7896134315035445444742) (lf 118760074371160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 118753631862864) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 7453367401470543560740) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1188959098322862084) (lf 878301993364799516) (lf 7453313361573549899818) (lf 1188959098322862084)) (node (lf 16040452239) (lf 105564793733166) (lf 16040452239) (lf 16040452239)) (node (lf 6241804357) (lf 882810541331480612) (lf 6241804357) (lf 6241804357)) (node (lf 16846315739) (lf 801715505831755784) (lf 16846315739) (lf 16846315739))) (node (node (lf 13892706443) (lf 864770297587499024) (lf 9002902918560800620594) (lf 13892706443)) (node (lf 31339772796967) (lf 138554572243056) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510321755) (lf 105015306321970) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 7453250294686092181516) (lf 3260675) (lf 3260675))) (node (node (lf 3959660571) (lf 112160655245336) (lf 1098979471933669432) (lf 3959660571)) (node (lf 516143) (lf 1080976073640771648) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 107758515519556) (lf 1892515) (lf 1892515)) (node (lf 3522871) (lf 9003001976861882023948) (lf 3522871) (lf 3522871))) (node (node (lf 6509830161) (lf 98966515908636) (lf 972885278900027460) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 1004410478170505224) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13577380161132323209296) (lf 115455701016658) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3514795) (lf 972867685371740196) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p34179 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe4e36c8392a67714dc36d84570aa10ec61cf83b0a67300dc982533784ce3cca99ac09d00514cce34a85d4a66316f410a809d0452093c997d2bb0e994cb698786e10da14cae1d485450a860f92993c6f1264d4ca6051824e8ee321043b853278a7e08342af532581f6049a991c13d08ed0c2e1be830aa64315a43d5476186f21d8298fc03907614c761d4806b020a0f9283ac215042e41d2122c21b00e209f412242b9805e4a3c15c831ca63702b420d5319832a064420d53178a864a44017818f03d5255e22b845112ad4c563cd9313909e1db2988c1d503ce049a987c6790cee162a986c21b04894c1e056841ca513086c94452fb87020e7297ac67b0a3e1a9a978c18109bd4b262a28105259145d6056841ea1ab147c354481d8a6e08043b0855110231e8c3fec7ff0ff91d8610083968387187c09e82c0838307040e781c2877b15b41de85d48eb3167c02f83cc8e1b02cc2bf857d0af2097c0cb802e8dfb4a0437cc07f0ad71d3c2b4c8430e19001e8b880071d2215ac2b446f58346135c34585308cd319f436846658cd21adc332456b807200dc97d913c8ad34c1c89e85911f7e45cc940915d0bf61d3c3a886f90dfa204440e84b18b6215842e94227a5fa1d42014c0330222030a003d2f522ea15dc2ba85730ade34e4003801f004e025c01485630aca15ac302860722ce4354983913d0b223efc8b9856922a602dc05690831e5200f4978874d0dea1d643b08251044e0cec81d82c505fa08e402f914907d20f8c25984b1063d15a6003917325ea45d4014860522ce15a42b28097004e15d42b9847522ba135c2fd8405254a174a981c7ad25f317ec37e881d0ba508963ba87a8805345cc97a917500524be47df4029800e4bd410882210b2608941d185bb00520fa48ae914925e717ec2cd85d325cf15b41dec8191082200a014c5bb0051089697a800722ea454c0568f29007a089481d82270ec21bd43a692f0844f001c8a980b7210616f41088097003e15dc2b7824f04d60912112c007015a3ca401e80b7210616f497a82210b26084400f80170aea15bc2ce92810e9a1bd4401856d074245241f483e1081a0ef2003d2f522ea15dc2ba8571000e4c0c7df8211260e44f40259173005e0104973822720761674112874d0dea200c24d916f25e60e8c2dd856c844f4bd48ba80070aee15d4983913d009600bc9738226a5e7454c21192f2a5cf18143039167027a4352113d3031f7e010497a917505d6084411387510dfa2074983913d22e64b9c24d930d22dd4b9e9818fbf00824bd48ba82eb0422089c3a686f5100615d4983913d009645cc97390830b7a4c448a983a30ada166c9879148a62315d42b892f3a5e6107a973c0070aee15bc973530f87d20ef2111c211044508a6108803d04514c36211915d22a64c2e2fd93098b76174a983d2f5093a45d2982c21105ce08a2981d2f522ea4be62c8849d22794bde2de85d2a5d31a542eb4007a2e644ac97b908325d2019c8a4859b00ca40ec02a8021000e3efc2c8913d007e099c79440078b7a000c10992f522ea15dc2b982e704461d3437a87590ec21dc411c8251000e0bf419d82c521a94bde032903b04264bd48ba92f91f7e0b9c8b992f704454be69748591227a00fc1328f28a5d34be4032903b044a44f40339149074245cc1d887ad0dfa207497a917522561a5497485d6a6030ec42ea92ff8f5a4bf641e881c844b084c2c882251f7d4bee2c88fbea5f345cc97bc74f0df2204403391490b364ba42d852eba5d61d8297ac58f1f7e163489e8045073e0ec42c78fbf0b1a44f402287058f5e1c143aa9280a5e7126c244916f09c2459a978c21104520b9c89552ef8c9e059418e52ed842208a23dfc7bf25d721043d452e98bf64572973c275048900a68b991710ade025c1d1915d0bf600a42e992a5080500a6014801f086a10dc1f09148a5cb007c00b808ea5c71efc420874ca5c316142b992df88520f0a96ec2eb04514b6e327816509754b663a98733904a1cca96bc7bf10821c6296ac04f077d4b4e0d680c8812b19ec27b4093812a005404952d18a7e157a966c3ab25994b3e2dd85d4a59b172405b841ca59715842d848318ee2210441852bf8b664afc3ac52c98be21132355c3a707791aa635486b50d554abe037802e8013002400192aea58f151422647bb8fe61eea951d2a30ec1209e4278826a58b21043df47b3874e0f0a3bac6f50f65001e003800505a61dd2961c3a70b220f0a960c7b3257f2104407529f874e4a7a95ec5bd0b763e6a95dc8410ec14ae63da87c08f0f001c00185bd049d1c2638487868f031e0419652b78012000495ac59b07954ace2d992b18df220423bac33d0c0e0aa2380c7010ee91ed637c87b4a55f16ec20152ad84c23c02955c3a707814aa63e28768a54f1754952c7bf2547210440c52a18daa17fa3adc8430eb54a7e2c683c2a53b099c79f47c58e0a1f1294dc8410eb11dce3b99299907a1d9294bc59d0b654a563fd929390561c9a948c15f02c600ba947c16102ba00ba946c67b032a13da945c0ed02314a260388246872b0de41ca4277815e09dc12f528783a207640df52858322065420f528383a6076c0df52818422089293fc6bd0d6a09641aa527da25e17ec898527b9732115c4a65279809e49e2720c035007601047205279884a0f0a93bc2010725) (ReplayFast.packedGroup 6 0xe7c98f482b8b7e4ca2414c53925e11ffe1d092b48fe7010496e42a3842e0a8a1cbc379072d09c61bf8270849b08541264251842a0942127c215049d101e1d184068fd307f494545518a6e15421e3c3a1078d0f361d083cc861b0df41864239842608e211bc213046d09ce1bf827288070e8c201430986fa0c22154c21705510a9610b82a48f4f0de493b439186f20e421c7c379071d0f261d083c887970e841e54469874a11a226fc53909bd10f629e843c89b714e426d473f8f4e1cfa3d2c7a70f491e3e3d3878e8eff1e9c3bf472b8f4e1caa0e6c7ff03991d063ff87408f9b1ffc3e647998ffe1fa2394c7ff0e511cf63ff873c80271e6400947978f321e5a3abc7990ead1c8e3cc87228e2b1e6438a47798f321de2381c7f30e051f663f987d88e431fcc39040a590560292412c82b10511f2e41587ca8fc320fc3f0480d9092211a3f3c8490fcd1e2e424878a9007213c4014707909e1c1a3f2c84f0fc91f2642787c88f13213c3c4418d904a0632405c825106d1fbe41287ee8fc720943f14795904a1e523c2c8250f091f5641e87d48f8720f43e14793907a1e4a38ec83d0e391f4e42187d28f07210c3c1474990821d22379c8410de51f7642087dc8d672144359480990aa1aca402c8530d65200e42686b28adb20242b6474b900a15b23a4c8030ad91d1e406856c8e8b202c2b641cd8e9207323a1c74703991cfe3a581cc8e2f1d140e647078e8607320c6c73f0319029638b80a480271c1c00947038e06004a37fc6ff00251bee37d80128def1bdc00946f38de6004a9d1c1f50a6e15443fb884902fe211c339869b0fea213c3c482d906870dec1a1434586f60d1226ec53909b9129629d84a4894714ec25144a78a76129a21fc53d087d10061d18400880b0e8c20243ff87460ffa2a7c5370a9d152e29b854a8a9b14dc2a6539384024e4a1e0c3a7078102562a080948abf14fc2af439d87020e729b4c21b26d14b7e1d392dea6df0e9c9b75375843a4dd29b2c38326c94cee0ff933aa72f1b7c3b053418b7e4d0298cc3ab26314c6e1d5931aa647187c9915175875645d2983c3ab260d1d661d08758a5c3013c97052d5874e4b52946c51f25190a0e1c38282845f08641175279875649e21dfc3a7077d13ce2a084f287770e9c1dd44218756108220dc3ab083510661d584188897151422544498a8a1122227c545089d0c6e1c2831a863f0e1418f4321870a0c82237c3ad08dd0d5e1c1835686a30e0c1a8434f87060d3a123c21b048d090e10d82428493086c1244277843a09da15ec21f05790b0610f82c088ef0eb423b4471875a11c2120c21b04810f8e1d483e2897f150c25f44bd8a8612f225dc54309750c661c28318863b0e1418e42c5843e0b1215fc21f057d0b0e10f82c284bf087412f43e587520f921f0c3a907c10f761d483dc87bf0ea41ef441d8756107220fc3ab083d11d61d68474896f150c25b44b98a8612e22adc53f0ab513ee2a084fa89ef150427b44f58a8213d227cc54109f14a161d592848ab314fc2ac455d8a7e15729b9c3a9272d4d9e1d693668b1316249b9533f84324cfa96dc54325b5070e10f81c2a5df0e1497753a18ff21cee41f873aa73f17ec7dd42458b5209123bdc83f0ef54e76129834ea737064c0dc505f8482090c00a856f045d415e82b905ea733169c330539780e216a41f24101843e19f433b82c481fb040407e802ea72b15f4012930ca72714dc36f854ea4ff066c93f5391a70618029c6c49527194e3e1ad9388a71b122424e91f0a7172af44ca8329153911ce1d68472a0af122424e9056a71314349bb51f3891247ca8fac49d091247d29c3c19d01ea07aa9bbc20126ed4e160c5867508c613722a9c5370aa50f0602583c0a707178c2f0858aa70303640e04e599d4e06ac72c537fa40211f48fc525fa40e121c92f44738c3e11ca9bec191019a06e29bdc6e30d4941ae2a1864b07aa12f282fd06b090e417a9bcce09090e367a8dfd1bf090e4642239c13d08e54dde29b86df0a9e20441ca5375875617242c553738afa009412352df809e4b7a1a9c38306a54dc6024806501151dae3cc876a8787108c1e1536f80a20f0a9b6c01d004a022a9b5c02101154da60328246a6cf15042a1846ea6c7169c2d186d0854f085c1535361a6c2126424391baa6c34d849b153658cfa0d4a9b1d18b23760fb423e91c0a6c3123c24181af230e0fb48dc535f8b7a08541de439d8dce0e729aec3ad08e54d6e2cd805d26b316cc9abc081104f2054389c7f30e251db6413876ca6ab03b4139435587060d529a9c3830cfa0d529a8c193037d4d3e9a4934c8bdf17bc2f5858aa69b085404e82508abf1bbc2af534b8b7a085404e933504a24d2695d8718a68f1afc35a8666a68b1b5434d53438706184430a8350a683085405182508f5f1fcc3d7533f8b22014411747358fe61cd239bc7990e6d4a2636086b50c013b4e769849b09063b52769ced309123b6a403c5790af61a223b2c5a92511113629f80fb08991d761c086f1041a0e72393c6f10ab919ae37386a682b3115c0ff86db0a6e17741bf80ed06761fd43fd884f10561d0c3b6884d0e4e20a499e8273022e04642fe85ff0496167402d809d006616f412887690eca1fcc41e8703100e1d74009856d0472056431c81cd0d6605ec3358354a67b17741bf80ed04e1)) (q (ReplayFast.packedGroup 6 0x1d5439080c69967166c1e34c2d998e334c6598c2d199e4be43a854eb8bf6174aa74c0410761539e25494e580ce0f8aa71c0a30b7e101265cc09f005131ae04f80c6985b30b46358041185a31ac65c82c725d953862c692dea9bf109c07254dd8d7a1b2c33054db87060e14a6cc13d0c3e0b12a6bc04f0f6553563a98cc59016189a659c5bd198a32caa69d2fd0ba15346001800504a21dcc1544cd78eaa1c840614cbd89c214c265ac17126b530b61338c2d03aa07741308cbd037232cc0d594d1197a334c65c86c507061af41c08a31067a32d41788cd70d4a1a5452354d1997a32e436283830d7a280c19e835d196a285417886a4a99f1a5419e8abaa99b185415f54cb86b62c72a64d427018d531e04e80c6998b0e0c1c385b70b76097c05b8cc4a98b0cf4a61c5bd2699530638e8750a97f06e40d594bd943e28741ae8a2ca977166c02e83cca97316341e054b18b3616caa57c58d29570fb41e04cb9870a32e4a578cb529562a12a57d4b118d60e141c094af197232f41c2838116160e0c58486c50d7a0d741ad8b1314361a9c2938b0ca96332e41c18385297232d4a588b0904c232f419e8cb2a9730e0c1c282bf057a15cca5bc019045d32e61c28381067252c41c08cb9296b26341948a88a9670e141c08338a95f0b2ca5754b1a95632d41c28381059a52be19c8cb8a95b01242c7822ea9570e0c1c282bf057a15cc30a8019045e335c1758c6aa9530e141c394a780ca0902a37c5dd0bf92e8e1bd86731005254e0e981db28dd25464a88b1f06ba2c524a8c36106ce2d424a7c953129e2e8422a8950929f115c228894e92a7254c5d184531759529623684bea8371874a0d54a3a2ca0bac7dd54a183b213eaa0ec0f32839527e05880a7085d1f2e0ff80ef0f96154aa4ec203037d526e040856b25d94abe0f58137255d52660cf868709ed525e07a80f7005d524e3759492a87f1b94a1f53aba7560e5a1a1c17f0ce60d0aa4ac52129291c9e1068726a92b1b943535493840e156aa48c20b25a1523e947802f055a0c72a46c2b106a5522e2288a52a913059425f53a183f64e82a43c501131104de09d813703d552161c1819303d5520e0c98354a903142c2649376a8ff17c4082844ea79b064407f93cc8f171e2c3ce547da8a20ec298ad31504e14ef610093bca8f7064c9b25479a52a045aa1bc193286d51de1298354a85f50bc08b52f18a6e131c0ab92f10aa551cea398199057951d602d8238a8e7070c15f861d09ed51c62ed87cb887a1f2c3fd546f81c606e2a35c15b28d551b60b284bca70b4e1434d546b8a760dec31e82970eff0c2c3bf8808a8d30eb41d584f4a8cf1024a3347cf8e7e1f3a3e4c7c90231519e35a86b909f251960ed92c6a8c7016c2ce92d2a747143c9d1546183021372a2fc1db09f15176958874aa8b700fca2cc3b128af030ca2ac7230f61514e128805b0e061da2a28c5b3289f4ac43d5544d89924e4aa02c20728094d4607193508d0b1a1412d8354a897471c24e9188a8934b74045544780961aaa9e9c67b27a551161e9844aa887065428c81bea883067c1a944a382ae118c251543984b250e2a1fc5210ab950f63f387f6a877081c291940489b7118c26d47418ae245d20d9c39503661d043d145258dca1492a1cc2b5005d50de1299352868b05fc1a25435831e0644017434586c60d12a19c15502f150c60ca81bea85f4a4c3a1542d83264d4aa15c6b70d7e1a9aa14c5d5284f1c8c411542581c60702a11c6e5284319f4353541f8c8e1b42a0ec5df0879506e30c86d0a833177c13854178b665056958874ea8271e8c3fe8552a82300fc063540f80ce0232a06c5c704bd145e33d85170d4d502e37994098e9a4bb29efc36927bd501e28786d70aa14fbe1b493ee868b19cc1a254058dde1572a01c58d25551a761ca869d280320343ce53ff832a4f4a9dbc201276d4eb69d685fca743154c9d08178a7fb4ac440d53fb87f610f29fcc04f0d554fde3728521275d4fd63ab87b0a7e74a542a953f1a51e0c7a9f7c1f30a1e4f9a9f6c68709f54fae06a80cb005d4fa629984f8894f18f40ad84a6a7cf115c9db53e580ca4c329f1c5e70c014f860ab8178a7bf1b641ca53dd832a13e29edc5a907c54f660ed8126a7af060428493d58ce2137a9e9c40909f14f4611493cf844e17529e6c40d01714f2e20492c8a793081c291855ca78f0f3c22553c5879e113c36384bca78707cc9e0c6dd07294efe28c855ca7571ca43d145258a4a4eaa9dec6df07294eee024822ea7731ff43b753b78dbe0e544088550a76b20942ff53b381ba10ca9d8c67b09f120be3d2882ea75f082c2ae53ad905a154a9d5c2070ab91cf639e87a2a753060433893a788c613729d2c551105b1ff441647c98f921c929cec28d01251cae08c872b0bfd4e1e33884dca70b20343fb537fa6764d5694a8118a653081c968531f8ed61d1a980c433085e102429652f18e0e1fd296ec06100c607aa969c7030e894ad60e688048e571cac417528b8bca113a93bc5e50c0121561e784bc90a703bc08c48518dae143c2a7478f8f1e2002427c13d0c3e0b0a0acc38302b10ae61c282b8909b0e7c98046fd806e1bf2424d38d26fd211e01d92d2903b0de440e484387064e72420c541270d20fe29c938487870eac1e1483d86fe4d52393c53f0e4d0e4e1bc8392906f) (q (ReplayFast.packedGroup 6 0xc14249865b1a252c3600782a8831b0cf43ca836d03f21b641cb87a30f3607344018131014219c40c64305808a0b1c976874d0ee24aec055812b09262c3419e82a305520c0c18285650c160934128826f04da02845ef8cf89a1b0b1c1c183812a8e05325efc38306ee0e04317865b15762aac4c88bdf0d2207e495a4cf98cb63852586c2630926553a2d7cb0d05ca0114976874f256216ba639c5bd0ba916be0558d191a3a16742d785fb1a192c360558385059e31cc24e849319f20bfc58580e3161933e61318cf919ba553e32d8cec98e70b3c1c1954c9613313c63f8b0918ee12742498c73195d553619e8a868ef30aa43bc87468f231dc43c84c738cb63262584cc2718e60c8c63d82f5059202ac17f8383070a2c2419e826318dd36363b882a696170e0c1c2838116122c2c1ad8a1a992b158c1534c4fa9b636346278c7f090e32526fec6c50d7a1a92627cdfd29b612241338c4e9bfb37f4aa5c383070a185417882be9c0f4a6c11b4dfd84ce31926c6cd8d1c0e536c2438dfcaa93006401380e4aa8f0da4555554580b61bf2aa1c383070a185417782be9b1b381c6c6554180b605c403d553f84c63382a9dc5bd0baa0d8c9a04e07aa7653b4a9d94db07060e1416382eb057e18542438e06aa770a54a9d82c705d60a82a9dd53b044554f62ce85aeaa7702ac2ce9416aa630e1c1c082929bc7378ca635523844e174a616c05d2a6102ae0558c2d0d9e1af430083870702548aa9cc59b2a6f17ec2d8553580fe209c2d8553387ee4aaaa98c4370795548e06e8292a9ff16f42dd8cf12a32372aa68c33d29a14ae621b800925724adaa7ec59b0b6153e62cd85fb0b624ff42e9505fa572100a616cc2d295238a636786bd1ba70e1c1c093111b6f18041494dad802a4aaa6bad4c51adb1da439094c69a7b0e1c1c09311052534d61d88d2baa5a1eaa68fc61326b9341e34c94f898370cf46704c01808a00e45f3476b8b02097a14fc09d013e3384a8c8d74815753fc61680ab07060e1c1c282430af2090400f825f0436417c163859500aa2d3414f94fd0ed635c46938d0319c20e84a9882171b36352c0958607067a341c1548d7518021dda3b5c383070e0e1412185790482007c12f85950af6008402a829f29fa306c24e8d3d0aca18346b68d2b19ba34d4691833d1b5a1ef43b5934d268230d469784991a3e45d26b6c383070e0e1412185790482007c12f85950af6008402a94fd2a6236dc67c8d6d1c0e0cf46d687bd0ed64d349a08c651ba612648ba84e11c5136b61e6849f26b934f610b839f07060e1c1c282430af2090400f825f0b2a15ec010805529fa36b46958cdd0932121c69e8d3526ba11d4270849f1a5e0f342df931f8f761d126d6c217073e0e0c1c38385048615e4120801f04be16542bd80212a6233e46b68499090e0cf47148e071a0e11d42708dd29a3f138469e4d078b7e4c7c9a04c1b969a0a7c67d9531093a347a14fc29f295253f41c283871b5a09041218b4d00aa007c2bc85951836341c5f880391969306e1c1838704be306c01c817126b1306e5f7826717c200fc60d8bf9298a4bae97583b09b5b0a7ca548bfd29fa35c40b8803526b50a7e7178d8d04c233c4a7e8dad2952305402e8039070a0e1c1208243169a007c2bc85951a320a7c6e5841d086a548c1e5553184360e141c382f320bd54be3899528815753fc0558c2caa5b4ac42d7552b89c211baa5ad4b5150954a602e8080a93701040b8949aaa4f0b3c6a555258e3202faa8fc03f07625154a634c018f76300420e4b4d87060e141c39525048102ae1c18385070e02ac5a6951f2a4b0084162857b0485547e1c28387048135f602e817101012d361c283871a0631cc120804500ca2fc46be928085430e0c1c28d9b299a340a055c383070a0e1c10b82a11b1a3294717839f295230540558c59106e1ea43d8875704522d341208243003e15e42ca825f0e9216f467840aba9fa36b402e8045070a0e1ca8f8dcb04860e0c1c385790b2a0a7c67880ab04bd547ea7e86cf03ce0e141c382430af2113c9834c01886a0f2a382c09d01850a8638282a1180252a45fe4c01980252a460d4c01aa3e011460095238eea54863d483b0980353f41c283870482090ca548055003e15e46008c05083a10d43ff551f808a0e7ca8f82170b7653b45a6951b0e8d547ea7e8385070e16542cd824900ca30025a6c383070a0a7414c8b4c85431c14a548be6853f16f41cf821707060e1405183b10f521d2437982a1053e2d32382d4fd0e0a35c4641951d808a334e66992808e0b01d4a7e86cf0d7a1c146548601191e0fcc2fd8b9a9afb1d543d788368e0b166c02e80370e0a4a043a687550e9e1dd438992b10ffe01fc2d884551af91c1641b80370e09546e3ab9280aa330e0c1c395178b9202dc12f54ff985a0e141c394ff0ade090aa8ac03705ae4bb2a89d45d0b655446a0a85b0aa1f16fc201550d80321eca6f1c1ad1bc553fea7f8c2caa17505c97655098ad64a02a83c53d01e60732a82c7b50ded540e3a687750ffd54063068748a9ff0e141c387b3002a0902a7ec385070e16a40388248a9f70fa41e054f9a5da089c96754f7803e0392a7ac067012153ce2e994f190461d5c11154ef8e9a1d543a892c50e424bf420180c308aa174aa76c04525f34bb4669c755199f1ebc1d84cc7813e) (ReplayFast.packedGroup 6 0x3694621812719aa18044b34c038b3a16542a185410a8a4dcc1ee932b07ce0084709848708e233225f6c5430a8a300c9b98bec9a5b4dcc65f4cbb8a86151469693731975502610887790e920014a044c2f8a86151461755af8a861514ad755df8242022aaeec7150f79576e18782beabb3013c95555d78a821514212931aa6074c0c1d8544fa89e54daaeac80f0b59574e1f392aa92cf17ec0888966aba300fc1d887ad25fa53ac6ed55cf8b7a53e266ac5430a8a16742cd8cd4ab9b1ec43918704ab9702ec13455c9aa224a02ae3cc971b0a3034ae2c5912955259e2a1854112cd570e21b8db0ab83515406355bf9bea36ecaded30b086e2064962954eab7714fc2a087550ea21c8497e80c70baa27ce0d189f2ab730cf4abc496b8b3a016c11b496792d6118c4b355b78a7e150c6038c0d1816027c2dd85fb2616206441092c50e42553c202955d08a6118c5ea55b584c20d5266acdb526e63352ad9c6bb0d921982ad8c31f058156be2ce859b18db31b49b98c86ab33080436f839710224e4aacbd4550761548629f854309a9257e21b811112bd38e660695a91b4d1ce639c81788f9f1f3c21e4e338a861514acc4e2388a603bc0ff93f30231384e2a185450b3a166c700ccc126e635ca665c5430a8a332c9b98da89bdb01940484dbb8a86151466c93731b7536462a185450b3a166c66693731b55350e9629520983302ec21849db867a4d0237dc9db1c261becac4847d1c01276eacb8d910df6276ca578c190cb605c46a14dcf884e4c6a6d8c05f0b3e0f2a68dc53f0a860fb426a4c5d8a8615042389367004215ec99546fbab5e36441d38e3913b614fc2a18541028e122424a849b028238047098e2326464d9c23884d51a3615cc970801907ce0fb47198217078631746f68db11832373c1d0805d013e10dc37d89618f86553a4afc5430a8215144af846312c156be24e8e388e2f1f8438b55ad80ce4caaad5c6c30d7614fc2a084290d4a14a2ad4c5430a8a019c1f483deab4f160423b55a58a821514acdc0b70b921082acac615058527ee21189fa93e71a2c29649dbab36276c70089f90d9a1aec29f85411bda180423189f193e627c24fcc5410a8a118c4f149f5822210dc48249db93b627d44fc8c5d0852565c6c849f98a824d9c2c085450a8611c401384211b9e0e8c2bd8021265636c43098e3908e6346c16c8217025215cc29f89f513f21a2c29681a32b2a384c01d809f029a1cb4379805d093a3064a558d90ab2b568caca959b08c614fc2a084c313e1568e260958c93e711444f949f993f2276e4fa959b0d861aec29f85410a52276c2318e0126ce184c3524d69a9c21a924fdc5410a8a106c20c80170ae21eca4efc45113bd27e64fa86cd0d7615144fc85271bda1804acb8d910852108c62e8dcf13f626040d58d6893f707a429f81d7086e36c44fd89f708aa24244e883e9024d27eeacd84c308a2384c1f389d293f337b429f89f90a8a27a436686bb08a218044fd49f593ea388c2858e230a7e150428289f093eb388c29f85412b3e27d427f89f8ab43150c2a09586ab3f1b0c35d86a69307260cacf89f10a1e27d2acfc5030a1227e2acec6150c6550660799418ab371b3435d8601262a37b2accc3eb2b094c5629f85430a8a27844f6845113dd1d8641685508bbf1b7c3b080f30bbe4c52acbc49d090e38e4acad5891c01564e38e870ea76b1b742ed81fd08aa4ed41cb55918db6115c99d882d905a17faac7c71d0df54ed69da87a0a803500434d5509aa120212ac6c6bb0d92197a585c2e51615562e24e848718d23144ac4c61326cd561e1d69322985f310c9b98c2eab0b019c1ef55838d0e067c1aa548b86d20d8c4dc469d8db219c434e53db80e24f6aa43d48b1495260e4c194871309560637486668cd31b8c334557f826e4d729ecc1cf27b155f637593aeaaf7017c11b557985521dcca6154ef813e16eca7755778dd2197cabac6c70c0155ce269855eaae319ec279556f8c8612daab6c2110fe555ae2e4841eaad354e4ab3d415250155963748600876f0ee41db8accaac701dc05f556182220322aafc07b001602faaaec09f0185555eaab86e90da1556e29481950a6555660ca84faaaaf190c26a5555a82e4a02aa9c4350805553e04f954eaaa3166c02e83caaa9f16ec2014c2d8b3630b2aa6c30f048d551e2ce94748eb71d6c37b553f861e0b02a44c64f291134361ee83e500ce0fe267fc09f0b764a9c2014cf984b2066c1a745af82660b3c15485af25d92f7e022928096170114976468f8c0e4bb415385af8ee21d32182d3df0e0e1e6a181c3eb011906ce0f981b2831b2c24627818d1a9633fc16a8045015635940d4c59d2a1506365848c4f03aa07740c68c3b186606e4167830305ea0be424981a8846702ac1098383070e08ca181c0ab16160bfc1818c34846708d411987470de616dc04b825e860712742498c650353196c629418d9612313c182818d189e340c167838304c65534670418d8082340c1678bdd05ea3654976874d0eaa1d4c3a892bb0ee21cd497e953f0f2a0c8c09580ab06ee0cf42de81a905520a8c12682510d221a3c304830304de09b405088051a1a07340f7818c86df05cc04041a9825602ac1bb833d0b7a093412882a906de0dcc15185d104de09b405086090c161b740d4830325690c162d782f505f2)))) (q (q (ReplayFast.packedGroup 6 0x9d42df8ce293e31624020895f0a86150424e937919b20eb4991847126ce348409480210af6180c16a89f1054e0bf412343fd84220e8402e92ed0e9a1dd4379874907fa55424f8cccf0eed16264af89f10b1230946408c2f893a32c2612c5430a8256cc617849d26f2309466c4c2f8a8615046608d85184b11c49b38019004215ec2b995f9045d16264f8895f08ee07940ef86c92b12361464b8cc9008608646128c2f00920194af1813f063a1624120802f04aa099c675958b1c0a16f4ae84c2f9a6e32d46064c25ab12124c32d8df893e3257c23b8487091204b423e8c811982367c6c489f1078a14fc2a183f309a927c610c846103ca077c364804900ca3424af194ad1a9e0c74682813f058e1624120860d005e09541338ce3187e56e46cc495f88ee257c2b993670b1a3334ad589fb184a12244f8495f88ee257ca558c2f25be27ec62e849508fa3094ac489f098bb371462a8de12b7a3862612cc511b82376cade8e0493e3375c63495bf1c7d257e23b81e903ae15144f88c5d25be27ec720895f2b1236440938c25198630ac6468cad12c6324a612ce4117d62f946038c25183e302c66ac21129de1fca4afce4113f61b3435d895f17ca1804adb8c1e92bf39044fd81e903ae330c6158c8d192e049c4af8c9299874d6c60181492a1531766178cc3199a31742418c97181a376c01b805d19aa02040b8865b1a6d335638a88172a72381262ecc2f199a379c62e8715102e54e47134c5d8cb63172666cccd1c5a12246fd4ccd8936120c7044cc3874e150c2a08545264656242389367004e16042108cc3093632c46128d211bae37d401b82d5086e32ec9764cc3994638b46098de71b92345c21b9515197755443ddc7bb0ea930be6179589197638b424a8e0c9977126c2478e1c93e311dc1e28051255627c41fb4c2f985e123c2418df8985f37ec23e8e0c93e311dc4f8958904420ebcaf8933f0c5e32ec60185b3102a1c4c617848318b932ee29f81d703be1504a708c6d837214b262ecd3f13f2304a617d5c71a6e27e601a8d7c93e311dc4f889f9091230bc6fd8ccd26ce36d4ad94c2f8d861aec29f81d703be150496f81b917db1a9429649f98d9a07a435d81d70a8a309471692df13f631a40938dd71c7e18046fa8963822210dc2fd896293e31aec364849b0906336470493670af657ec330447788ee31b466a8c5d13e2579c61749f199862fb435d853f0d9215046d28d911b7632ec0b893150cc256246d3846313e227e26ddd33f05e636ec2448da726ce36d62bd95fa9b431644028953298bb11dc6368da11b76163c62e4dada56232da665c2f3045d32de60185b298bb31746d38e13090e332c65b8c2e9b433174afe4ce58b2232de02895d298db150c2a28c6c985f150c2a28e008d1f0f9ca90447799aa2fb401b85430a8a384c66584771b4e122424384831b761a3c9b98cc107ce16346d683de8d1f35cc6d594e113f630bc6d08db52502027c2dd95ba88ef11dc2a18541075a4c8cac4847126ce32dc6dd80210af60b5c24d868f093a4cac6d582fd1ae6330c9708249185e09ac13a8db52662339223bc12d025611dc6d3861f196d56b601b92809c2733545f681730a7e150c696c99f0986266a66acd2d19aa56246d3848708fa35cc665865b2bc111de2a18541025204b423b8da69a5b15142a193732b52330471984931995335635d86c919aa38cc32f4cd599aa36ea684c2f32959335666184951996342424e8d72997f0194aef4c038b2a16742cd8cbf17da56b42ce859b197e2fb460182c70b2a330c66a95af277652b42b98dbb05c60b6465d8e13196d335616a82df196e57a465d4cbf9806166c2ce8d2d196e33541688cbe99ab16742cd8d2d196e335460182c72bd60b54ad755eb8a8a150c9b984c100ea05cc99f83f5132934b666a84c10d761b243338cd509821aec364865f19aa16742cd81731806185469682e52b5e099c0eb81df185e06e40d589729a5b16742cd8c03058e16542a185451a5a384e6618d51861e0b04010954c99ab166c2ce8d511b76332c66a849d1c2532de2a18545196d35462cd859d2be5335660182c70b36167466a8cbb05be4cfcad74cd58b2a57dc2cd859d2bda300c2cd82e91aa1300e2cd859d0b2a335466595ef1c2657dc6618d0918062fb2684c3ed009637b2601c59b0b3a57d46dd859519aa332caf78e132bee330c60185630a86150401a95ff2b5e4bb43a687711a1212246d395eb08e157fe2cd859d2bea36ec2ca8cd5199657bc70995f71986300cafd95fd8912369aafdd33f0a86150423880212bf30ccc12355f78a8615141f383dcabeb166c2ce8cd52be7332c32d8c02abe30bcc99f55ef8b361674af3c49d090e579c6dd55ed8cb636eaaf5c021048d342617e830f1a1204ac15355e980ca5532af3d5891b4d57962b4872e9b231b3435d860099ab166c2ce84951b76166c2ce958908fa369a65bcd0926e632da601cc030d921aec3334c038b3a166c29f8543180656846c895b31b4e13542438e1307ce33526d3c5430a8a33249b98da69b23300cad0859b1c6636446d355e38b1e0bc49dd55e18d761b24a5786609b23166c2ce84870912384ca578dba980716742cd8c0319860794364831d0b2a4da460186bb0d92198466ac59b2b12369c2ce8bed0d9a07a435d81d7090e120c7098d9129c2) (ReplayFast.packedGroup 6 0x5a3e1d483a707e15a36b3281f903e62612b45d68b06ba0da451b568b96e20d6c53b568981ba10bab43c2532905137633881810a1213723c7c57305850d16a03878f06894fa60cc93e8929724444a5568586c22d4ab41c5310ab95a064279488927f017c11c49138d821ae429386a6922324444898363127d291e1af8361148d24461ae83691221433686682d51f6559fe1008552acfb04f423a5655855659541a955fdabfa4b42b3dc6c10d721a92b3cc5bb077953de00a94f69d933b240b8915cac531b0436396289397272c4e84b5186be2d42b3bc2ab19f159d612c80b8ace7290c5ab8363171d59c6b388a6106ba28d2b38d61306b62d9a5b6c35b16d90c260aa8308acdf0d74519566d8b420f927d7c2d91f5d59ae36086b90cb61a92b34c61505812c9e07d844a945728ac5938b5906be2912b33c0f700e51be601b86f925d9599610081f503f625eab31c5c304bd59862d083dcacbf03dc0b08072963715bc58d565d972229141b18b58ac6358dcb184a3b86b20d941b38a3aa0c31674830565b938607bc5214b1b8ae217ca515d65b14560d6c58d565b86ca0d6451c56598b821072b2bc0a9014e07aaa36d46d125501ae03583e0acab076418e565382ca58d4190565183020732b27c14513fd272e22889caac9b0accadb564b843e0c82686cd0d07dd5926ac1852aac8f15ec2c085f2ac8b074425d54a582fe52923c8c79106e533ae2938ceaa8830acca205643863a0c6c0b0930cac83134ca48563f85560d4a5d1c21b043e0c6a422cba30ce60d8c422869a9b4f17b46d3563d85660d4ab1dc523275d58e625d84b702c60f82b1bc3ad075212dab1ac21f075a187c2c55633855e0c727d5c2d91f5519d633a818b09b958c694884bcac5f0adc310562d820e07aab08c4bd2c2212dab15d35d09f558a627d81d9097d589e28f93dcac4b563c063562385564bbaa1fc16506410836106943ea8db151ca36562182b61292b0fc145029228aab0ac6b90d8e5852b0ec6b90d8e0cdc3304aa382aa055c5515019866a19827d6c1fb03ee24ba6facdf51f5a4062aeec05d2976577403f561b80ce112a7d6c2d905d63eb2b0cc6d70a16153ab0bc46309495856269865eac27143c1b487a6ac23057c23a560f85564d92b06c6db0aa53e9e36d854a9c0338047d3560b87e613449b956098b36542ab03c05d019253f2a84c0372a11571e09c81ea9b7703ec05480ad1b76571c225468d8d1a200ab02c19f032e11d2b01c165063d58062678666abff00f47974e079c0e1d32046c0210119534ea6987508f0f206441192bb0eae1e1c940557b8b3e55eaafec1d1097957ee0f98369072557de3f3879cabeb04dc23a55f3807a4e8c38255ef807a03149d1d4c125014b8e9718404968f01049404b3f8dae4e8a49dcb3f1276114c5a355ed89fa10ca496c931125a57ae228892e954f26845648329154d3fce21486aa9f4f3fcc16c8fa6abd3213c19055e7951626540a18a06abc326842648afa8d47146c35155d380e24c32ae8c05b26412e165c284531719571e03784af07c556fe385807eab77005c00f8090ab73196c2c9541380ca018c19053938402504a3d3d39310221e9aa09c6df28261e9a064c82700fd0316064800301894c8601c807f264220daadbc19306a556ce14085f2ab5f080c0dc55ab80ce0f82ac5c60702560aa2abfc12b054d55862b9856f061e553401082c48b5f18342d75533ab1255fa978c1fb25e10ae62c282b8a6d3191c9b4454d89fe1532a90c03d2ad1545601f83b0aa1b00ccab047cb88a61f2aa4dc2df29354e8e1b093a29afb07fc6be5507807a4a024f8c04113e119a61c18668a94b0dfca8353e783fe4f9a9d4c5072751525632394a486870d8c1a154798cfa52529dfc207277d4f7e0f993dea887081ca21540783ea501a9e9c51b27a54ffe28e93fe9057085441547a78dbe1e9a946c541251951b656d845315bd519e04e85bd049d5136270841ea6df0e8c04f95630de54da62c38585252200bc1eb84bca6cf13fca26535b881a03fc225532f8c9e51b2995c2532b05399616f82e31cc94c8e36386c10c424e0a98ac5c1084138fe2d083e09c3b01ac0f54e1385ca0b447d54e0d8666090a700c2d505d643fa6fac2d505d6447a6ebd41b058536ee2a280fb03d521ae10d83a90b524c3a434c86910d6162a4d3cdbb029605144d34dbb92f6052450f4a2986b20d6c5144db58b9202dc293851f083d36b680082eb24a1369e2f4858a9b4b145420494670aba073c0e984f90d824b1a6bec0ed08ae51e499d481d8dbe2072378c0ef08aa176c21f455b841a1bc42ad4d3f816a13a420f4ceb8d721b043514cd98dc2197a667c20301b64c92666c20525f51536261883f287a1532665c8010f4a4e5a664c4710ae65432661c59126dd0a9e30382a698eb0bac16c8c74997f136452d4c698b1a535a5e5c5fb086e12845e54c5d85de0b02612c6152b6a0b0a4f8c2df25d9257e2c78cca8fe7011c65f4589a9c256aa2b6c2110fe64cbc41543fd92be16241fe95890ada0b9416f89f11b0a34a423e865b1b1127c6ac484871ab115b62c4804125da36b43a743fd8b120104108895f08ee0e8460185430a8215144f88cc11b3e0bac2448d85075a4c8c23893671a0a04a401380210af6180c2c084211af20ff45ff936905fa4c3415387010ada)) (q (ReplayFast.packedGroup 6 0x2b746688429084a38846e68693254d33ce40c92ce99a338c456e8cd1034636746798e209b3b14e429b8e371ace1a545e08519178933ce29c85370d26144c3f7881f04c617542de8cf299a335340278591194e38c42b78add0a7a14e46688097015a37342dd8407258a20649998d6699a314f429d80e502120a1c0908d67182e0b9c99c96ab0e9a33443ba930d2ba601546ce52e98bf6363a6a6cdb91b2e2b7429e85371b1e17ec22c87d310364ba46a65777802e022abb5ccff0c4a08a2953d7830b764a9a3ddc7bb19655da629e85372eed38f617597029c6f14e429b851f0a4a2efa715c53d0a725dfa67bc26319ed37562708dcd106e1ea496297831c6136e624e8adc9b3b0f246d74c67815a00ba611c02126b92b76bb48d9d0a7a14e4bb58c231c6e5de43e887db0eea4b143918cb31b7238f4633811115ba38acbbf8dd49c57108c4238e2a9c7b32cc6dc8e3d2f0637542128add8a7a14ec5668adb079e2b72bc1c53d0a7216ec1ff576b9c6e5de43e887752ed65da46ce804b196636e4bc0c3e9012132ce29e853b19655de6bbc8e36aed314f429b977d0f561f4c22c97691c795dfe04f8400aefb010c1d8577b80920242bbcc53d0a6e38f4bbbc5fb08b15dd637593c8aee71bbc2ac577197362e4c5cc976f8dde49dabb6c05d07915dae29e853b00aa019c1e48db8ae9314f429b9748aed317ec71b576780b60202bb2d2bb014209440c186f2aec7149c35457618b761012bafc03300fd5d762ce9450aeb71b6c2a845d18d2a1742bacd3bb0ade4f92babc94d1732114c5c957558c5218b46d35753870a1914368556b816e55aaba8c0712ea132fe0d68cbeaea316a41f0574f8c9612f2ba6d41b057d5d2e30d86170da15d26a7484592e8f1f543d646118c22183c36857458b1e18ca9c2c353027e1a1c340846e9a771b5c28586250ce64e142a54d399a7634e40f5463f8c8218fc2c557438dda0cdc66645fd8bb611542fe53ab83fa4eaa395c1fd01de1b742ed84550e555d06321973f879e21540f0844ea5af557496b954ea7574eac08c473d8e7a4e5ab9ec67b0cee1afc2688cd90c5a58441ea930eae771b6c0ff84570aa53e4e16c8f92ae73175ca1380c4810b190c25e4083810a000404157378dd6134c2ac566187ba5984b9ac5a50da15cce2b7822eae4f2544b934b078bb6177458357318b224aaab97c21b05052cae22a8b2aae5b148ca49572b8ade4aaab94c1fd07295c9e5be835916c11db62ee85fd0eda09cab92d3ab022d4b6602092ed25b20532b91c61308dd5b8eb71920aae430bd430a82c4ae3f023c0308067089d5c760ed80d92b5d5c6e2e28418abd3059499792db2ba657a2a0ec38905251dbea0c941d0f9a1dbab8cc3fd0df55c5e37592d0ae2b084402d940a88cb0e9420187c70f8a004c2328744ae270d745015711aab656bc29956ff87525bfab87caad140e0d6c55e548d816e545ca46802eae1b29045aa8363170d5c2e5028acb06c62aaa53cc35d14f159ceb459672ae130a04b7457078db61b5c5c8570595ea2bf42848a10ad7f1434b5f5541806a5502b70c2592dc156ce2e195b2ac671924b1954418d0e5102b81c03725d959063759640ac9b1a04b2656278cf6589ab01c64f2c05574e2d495d2a92b057ca4a536f80664dba957c3a9255d1f3e29e87ce8ef3085c3bc57018a4e5092b52d6a52c195bfe2d0858aab9b57341d856fd8032008404856fbacc609a2b7cca09155e0d6c55f56f78b821062b29d65325b55bd600d802301215bce8c494ed1fa538fe0338e3eade313244e256ef89262122b76cb752b322b7a1c7c1790e7a0e3ab75c5a1088256aab74c0652d6d5b9e05a84ef03415b962448f48adc7121c930456da11615b48c156e183360d527f4c49d1fd15b7e00780c0adbb14342838af4adb71c8c41185d6adb3082c99256d78b46090a5c5c4c717155b5626189eea74b1b6c9d285fcada706ac6ba56d1828a2812b67ca9906b62802417c82f2d3d5b2e35c86c12d955b362628aeead9718bc35256c98b420fdab4dd69b15c156ce2d195b2ad8f16ec2de907ead8b2b3c56b8ad508a25b0e55e881d15a95b0602e86f8953f265c55f8329153d5a7655f881d15bd5a6e56f845115b54d2699a934928cd274e5678ad508a22b5a07cc0f9024d272e4e589d2aa1f5a745cd482f905e5a6a7cfc0a32a1d3e667d08f99090a3e7ab5fc4ff141d402e8058489202d5af62618adcad770bec18782f8ad731a94a7086a6ad6f168c98656b5808a542ab59c5a304fa4c328b6c4b309f5450e8a1849d090e45b28a1d143091244ea76ad6b3093a121c76a56b39d7612247584fe9890e40327f1cfe309123fa2b58cab906b6284ab51c35b2d451d8636d8760ad5f17a48ba8b26ad5b18bc66c56ab80b61be2b1cce3f2c72008423a56a98c0a189ab3ec61f2cf95a368ed8db120b950a62de809d2852030a9facea91fb2463c01c883727ea4bb2b2dd68d2cb55a9e36086b90d4d5a9636d882cad4705fc0d95665a32e46bc8e191c51e7654847e9565bacca596ab50c13708e158e636385a12c725982afac6cf0d9a57d25bcc1f903e625f25bbcb7916ee2deab4fc6dd072d5a762288b92ad371b742fe4b7788a22dda9d6c6db27595a6610096978dbe154c40893bcad2b18bc33046638c5e198ab49c40908955a460e881e1024d) (q (ReplayFast.packedGroup 6 0x2e62473c4cf08f11fb62c683ba8c8f1634955801b0b15183e67b8478897317b41ec844e88f30ee429c853708f2191c363860f0c2612e425d83cf03a24b445d4460f8d8e58dc2f483b92c220f3c220860f0b1a4aac00d96fe8c1f17941dc85390c1e369c2c78c1718c24ba45d5464788f214e429b844f079e2ea49948539139e0514527460f8a72239a23cc8e9258e113c20483cf08f2113c1ec83cf258e105420483ab077214d429b87ed11c2162c323860f03c612ea3f6c3ab0c2613842c5855911dd11e61dc85370b1a18045eb84791b1e17ec5d6855909c22ed223cc3b90b1a2f5c29b87ed173217ec2ac8e1109c211e46ff4bd79b2e385c23c848b1c06138471248e9877214dc5eb88e90b1a307420484e1088215641f78b9891d30ee45eb86130d8e58dc2f485ed11d2162a60ec3b90b1a163c60e8c611aee363c2fd8c4498c33184bc18dcd191617ecba44c61a58a1ea43e087d32ed253a46534c1d8772163460bcd970926385a5ebc6c717ae12e2474c6c10a6e23a40ec81d125a223bc204916d089523a6363853710aa23846d288e88c8f38c436892c70c8e10542c54add8d721adcb9f43c9833200ba1dccadd07920ee424a8e1097af1b0422094a1097512e625c84b703c21b1c2274bbd84064c925dad7170c8659125d0c64309752d0629d8539265229b429c853b13d705144f54a6593c6051453247ef8a7a14e45da44978dd65242234c6b90cbd0ee629c853b0a6e11a41dc8c6117a511ae224844b0d8e078425f43b98fde0f2456e8ba11c6e0ee460e844908961b040ed84fa87732e843f7849708921fbc5d0849728be0eb423483b90a6e2d0428d8bbd08d623bc6d344979c6e0f2456e83e707d6363c60b84971baa38825dec53b0a6e2ef4a2f4b419c6e2e8423487ef07922b7429d853709a22f5c3128b41254e0f9c6c79305092e3882953c5e525922c9cb0e8292977b146c5de4e3788d213543f79465077211a45d085371c6e0ea4a7a88e9254d53d63f7946508d214dc360955929cf29440a289d0a8cb0ee43f78469174214dc1d684d5095211ac22488e91b4d517e224844b0d82517a5e4c4f309ea1b04a324ba18a7a14dc234853b179213445d053eda9de08a25ddc19f27d911a61e48add1776155c2344bbb8dd615742698bbb0a2a133c99cc53b17292eee2678bbaa60b0f2456e83eb183a363c6ea8c16a54f112496384a907b2076c71884fa9c6f58a42244e318cfe1a0c2c54db981f6113a3f7c7ef079211a456e4bbb8a7214dc29d8e308fdf14e429d85370fde2eec6dc8e3197a6134c5d34db98a7a14ec29b851508122f2260ec3e7183a363a5ddc7ef0a7214ec7188db9177538c629d8dd18a6e2ef26dcc7ef0a3214ec52c814513b136ce3ab95069b5f1b1c22084be8fdf1fbc67bc5390a6e133c630c4d1175130762428dfe8fdf2b741e484e1091237fa203c4a909c251342c0846e87930f2420347d184ea574a265c3eb0961123614395d2880f2b74203849d1b2d0c0e0848302880f123470b84cb07721f44630804f084a4aac6e883e71b6632cc3db87c3080d1f461dc848d1c2e52ac60e84cb15ba14f429b811108b61f449628e2b1ba2108c3f7448d89960ee456e853d0a6e12347128429084631846e88e2b0f821ed43e98cb308b636bc6d94407880e33da6d7c11129f630726a6c6eb0ab1350e02587b299571f543db44cb95ba1fbc6a183b915ba132c24a8e168997330c1dd92df295632ac2658c61022230726a1cdb91b2d335601f8d431c553346ba383b099430faca7344078a7a14e405185bf080d326e29e85390a7614dc5e983cf17993216372949089630124a7a43b99a9a2b741dc83c90961316e2b085ce988b14f429b978308b231063e987c098531794ab24be98dd22f8e321865e8fc7019cbc044b18962125470b87e327f210a43f7c49b1c491f8e2c88cab07da0f9c60e8db3006e32cc3ebd51b0f79144e1f68092899714ec1f683e7183a36cc01b95dc8963164429e85390a6e12c46558c290bf611643e887d70eea4b143f187ef196638ac6428c8b09961fb42118ca10d2606b428944cb8b2214ec29b83e907ce2fa464d817309951fb629e85372ee112c62b784b118c217ec3f6804b17c60bac62d47ed98c217ec29e85390a6e0bac3f686ab08b21f443ed8775258a1d5c65997832e0631046228be32b565bac2048ba9175632f637786008fdb1fb45f18c5b806e4bb43a787f1a56216d23f6c3e91882166c65987752ba912c61e4853d0a6e12c43a687550eea1f64659845b1b6604240888c1d0fbb012c1f4940e89630bac11443c98a7a14dc2fd84590fa61f6440d881509610ee66a68add19a2316c1dc83c908d3126c71043c98b22329c3f6956d0b22329c01e8e310a7a14dc3a687550ea253bc3ba87dd0fb24bf46e6845b0222305c02586ab1c6214f429c853b07d236bc1e383c90ac2158c00685d508d21a2c65e8dfe8fdb00f429e853b03461fb43a687550eea1c84063950d0016305c1e4804b1b5e0fa435547ed807a4c146b343b98b22329c62d803d1c6214f429c853b0a6e0ecc1dc8cd50346367471086930a261fb43f887750e46031ca8680c50016305c08483c9281e36ba6cec5390a6e14742918ba899ab316c01e8e311b3a108c66a8dcc9b3b316c29e85391c4210c40d68a4b0812293a668cd4d1c62) (ReplayFast.packedGroup 6 0x386c6ad86c50d7a38543528695142934e66ad8c53035607540ee81b911be326405581e30706079c1c2838105e634e417f96cf145d237e1638dbb1ac2356c676833d0442363c09780ab0d8a0e0c35e8e1504d216f4a7086a51c36383c30386950b3a237ca044d619c1607546ad8dbb19da0cf40ee81bd035e35826ddcdbb007a098c6294dbb870e0e0ca8b8dc31c2a16ec6ad82c71a0e4bb470587550ea21c8497e8dbb2666386a6ddcd8f025e5384629809f1a2d36ae1c58ddc9b1f38546c78d1329b6121c6fb4d8f9b56363c6d580bb075e08840c64dab98a600fc6d58ced1b7606ac6ad4dbb9aea356a6d5cdab007e01146298265193136ae6ad83870706545c6e183af1b5602ec132818c9b57314c04f81ab2b2e031a6cdd2a32989365634a85bb1099363e1338c9898331e8c3e684550bb603bc9fd80ef08aa1e8c3948c19022d362e2a1941e9b0f506c1624d8384f64c32226c20b015a113435c86cf0bda36eca4841c581f64f141e7969107e21094593411b87d252e208ac115038a046a6bbc37d02aa1cfa4efc9dd13be275a6b8c1d906a506ce36c81810a1206ca6a5c1fd0f9303bc3e486f089bf1544a1e84de9a87134c99346818d0258f2693c67d0cd5340e1e78b2699c315bc2bd863299a31bb466649d18dda2742653c62f0cc931fe322866698771774416c6db2e76115c41644e389c611ba60dc48722812ff6b3e948897bb0fb4a234b4b8d8e5ba418f4a7d843a08641344a1da8aa031205fc03d25da530405f475bab2e03121dfc5fb007e334422f438da27a121c8b3438b807a4fb21bbc21d2e5d0c0e103971685934cbcae99602854b0e140ae95c70543191418e429f855a0c62137d435037109b60288591077d04c63ad8236825f352c13682c7025e31fc0988ce104c630ec114829f0eaa1c8468b413184da0b1c0978c7f0156084c1c1838504de0cf468194d9189e360c14f803d074a04c46cd8615058a06ac096801900424bb4b8a874d0eaa2ff4379872100be11f405f8d710606361a098c26f067a340c1c28383026109be137812f18fe0a8401e818c854309b4163812f25da31fa137c74d04de4aec097934d031909be2de8d9484db09b40978c7f2a4e09b405583852966349c17f8a8484db0e0c1c28d03054204c6a6c84891b0504be6538d0314fa2f74055838306ee0e141c08a1d1a4e0bfc1338c3b04c2306c6a58d9519c22d2c16494c507160e34137826d0ece1c0415182a5026204bc3058609256928766538d030256287416382f31b36181c6a14d618706280a6a1cca71a0609841338c1b1b2a3384abc8c3a943b329c681838303aa07741338c1b1a9606e461d82d10356287253eca7d194e340c60dc2611836352a53ec383070e29f268bc03b0356031a67bd5232a0d33be39188232665329e1c1838529b2552c6c184891b35328e65191ff090e496a651c49308fa47da62bc1f903fa2422000c00119461bec6f3826104ce389c6b08cef18ae322e0d585bd007653ac633d427298d305e10a809d0de5304e028973080031bec0008de70bf6389a000cc172a3a362caeb8dc9180616c440788170eea1d5c94095ad0002304cad48dab0ffe10dc6f34c45803e5dda60bcc57182e372471395070ea24bf4ad28cef0b7a14fc2a285d32be6379c22a8c1d88ae2ba260bcc57013e30746098c451b1656a46d583a1007a08449408755182e1c0c02f9718988b12747169589090e37ea60ecc57188a3724ad28cef183a57ca630d457106d311662b809f007a4a043aa8721018630760888de6982f04b40958d172b4237ea5ebc49d090e44425e4c425009e03920ccc199027d2ed6ad6941529612eae70392808abf081c2af4ba7ae762044b4f4b9f89fe4d9ca1e883e93db0654103851903791fbe28394608fcf03b4a1747df8fce1f7a223c20301b206fa1dcc7ef088e0ee429e853b09a6133c5cf47ef888e0ee429e853913da2e9c3f7852314c91fbe1dc87ee974f35342234b418a32524a4f6c53d0772111cb8b86eb0ab214544f6814513ad27b62238207077214f452b43c9833a0f224ecc04718cd111e1dc853d0a6e2ba21dcc9ed088e2d0456e89d90a6e2e6422383b90d6a4ffc29b89d913da111c5a08add29cd2d064ec83b9088e1ad429d853716824ffc474c8e914dd2d0629d89d91ba10ee622386eb088e2d0435c83b90a7214dc32b974117512d0629c853b0a6e1bac5e949ed888e195c1dc49d98dd6111a4e8c335199923be198875c8a6b067c5dd84730a6923a60a289ec91cf067c29ac68706a511e642587a50729111e23c84470a7614dc5774479888e11e426993291682111c29d8da513b2111c29d814514b111e6223853508f121560ea855c8a6b369499c4479888e14e429d8ba6888f11e40e981e1088e14d429c85371752191e32184d110a9183e1f78d4307ed111e23c81d3088e14d626792d0888f111c23c860f0c86079c0f085350da2191c1e785371731191e25f84ed0891183e223840908920f641e783a908f2079c29a83b90c22078429b86430da21a0c323860f0976138c215460f879e369420484a917921474a73444788f2078429b86c70d82111c25e84d1099e2e644e893ff175511e623c84d111ce183c29b88ef11d24b1a477c60f0d8211e447388ef09521104aac853729cd2eae0a28a5091df14dc22588e98812))))) (q (q (q (ReplayFast.packedGroup 6 0x2e7c43a88bb287e4a3427e88db119d215e1c486ed28d2215a43bc32310fe228c668887690ff0ca444b4877828a21d23c1c7830e9d00b60168329112e00b4195832310ee2254a1982ab03b2210a43bc02d06560cec4688894860b0de40c0830490af4bec0e893950b0900b619188a30dda333401645858c8a0c7a252c6d70a9d00b6191942f028a0fc401683ad07562eec451875d0a5a235437692fb041207b4a34888d10ee221c445888110ae586426887f90fea22143f0931308c6055c25286af0c7a20f443f82311ae100b645186ed28d20fc42c2802d0cfa4bec0e781d106a61dcc9ca86a50ca218bcad848d1a72a226c15588d091db142cacc48e5801a053246dc35d26ed21b60fc969e90d3118cb104867999659fa2c1c1ff26a915f61d483ad1172522444b41b386d206ca2bac0e30a5104ce306813287e315d4436857507e2131443343f189820fc22bac4c128ae15d447a84c111ca0fc6b2083f08aeb16142ba85830afa21a2436c4c3098a21b2434c4c910d10fc61d383a926da0fc246cc6710db21a6a3c5c78b0685235e0ef86d091ab0e9c1d6944b090612648f848d1864621f6322831a8ee70eb41d3877323e20eac8ef887d0aea007411782c72a5e0bc48c490f30c1a04cc13090a08ee723447f6413382660cf41548773268123464689597013e00fc1d887b10e46030c084936c8f7f10dca8a87bf2a9d234643e826711a1234e0c9834e91a30e9c1d68f4b090e3dc245bc211007a027ca05488391b228ea43eceeb116e0e9c43e918929d21ec43d6875725fa220cab691c6910716142ba86330756468c34592cf238921f677588b711da220c17283a7075a234c43e946111ae0104a2b92ed11aa1d5423187af29d247c243ec87d07560eb446d836306d223444518bbb11bb4c9c2964883916e220c46983a7075610aa441c8ed11060e9c1d591d7085b0374216488391060dac1af836511e2237469388a291db3bac1d383ab245a23b47fb91dea45b0e9c1d68ff723e123b677588b70b0a15d447682e511a6149c319952e91db0e9c1d5943f245a1364a5f88eca45b0e9c8fd8ff7a9d21ec43ab8b0a916f22dc16394ed1dd53fb61d583ad090e48b2775c3a91fda0eac7fb8fff086e22dc8eb81092a3623ac06e8eeb007e027ca2c51d7a6da565a45bd59726da0e9c1d591df0752475ca8d88b7086e479aad5c0372a464a026b8c2ab06360c6435f8d70ab2f5a3c45555718ba64bfc41b46638dc2198a49fc59f127d54be1d383ad271a480492ec48724b9549e35f86a4a8c3146ca30551b87520eac59354f589825bbaa73c0ed299707fc08b50b9890e42e2a5fc0e30859314e1758c52a97b0c5412354a1898e4e822adc4d30ab5217628684ff10ae50fc42e5493840a0e72941d283050551a614288a2a8cb0cdc3ae546187560eb4ab854578c8658da23fd1bd239211fc8c6545589a6379aa28c1d903a206f2a25c3a7075a496424391faa87f0654a34543d8bca1122a19c2ab054150be44a8865028621d20c7c18f0379507e30d846e97d313445f4534da69a2b7a46cc36911b128ee46c8a3b2995137e0c584dea8130cccb1153ff8cf611d29fdd3fb05ce314a9fdc2d105d23ec29f6d6bf2e0913b636884ed1b1d4fa689f848722d14f0e3188664a69b2824b098ae2a673066cb3a532988a22b3a992d1e7093a492a982c48724854ba628d8420a54f0cac1938a9aa54b142c57152a3ac26243292dd6572c5945b61ea864f2ca526ce3098632930f587c4c3814b1365459e370866696e713842964a798c62164a51cd65d14f228e41b48b7294f30d6c53c4b8b938a2e2c5c64aeb95d6114c57d51119b9204f496d4e378f5a4bf42eb4bd589922f52716c15f1741389e30984749c4b1b1c35c86669c4318a4316858a9373271c1b089b89c37512c24984952321385e249849d24d93856958953c9c2302dc2174e0f8b4a190c1f24e0b87ca15e42104e078aca0aa2701c1ab018937fe32283209bfb4fa4297446d87520f540af84bb08da162a6fdc03f1bef167469a4de78dca14842ac4b0d867a2c3412849e788a6279a6eed641011537562f2966c9ba31b8435286bf19b10ede35583b707752c8e2288b229b9b1bac26794909b93193ca1f4dc3a8a220da6ddc4e12cf935b66b694c29b571714273841e9b1f5d2c23a4d5b8b1a18ca69cd52f0ea9344e3098c9989c211d2629c2d505ca43a258ed1cd093a462a21ec0ef03e60de429e969f0f4659443d088250f461f3439486dd03fa17f42ed80ef087a045c2dd80bd0baa4a94bb04b138a1a2072580c35b278520be194882e948f5a0497748df865250ca119cd5b1b1e04bc0ea81dd046628c446f81ab035e314ca708e0a946306f4a7081b891bf237c4ff823305ca0b4464c954b1a252366a5e8a3b148e28c2119c8df07060e141c38e1b05d234e464c80411bfa4bb43a687571c2a1a542448b1d11b22c4c5808df729b6344c0958607067a08ca69cce1b0d8a1af435282e904ce237c1c181d503ba0e04a5f8c52837f038c0df4ced8d8a1af43534233846633b246fcd391c16237c68994db090637da6b0c7330ea6088a69ccd391c36237c68994db091237da69cc8df1a260b1c6c7812f07060e14a70858d0c2a552c62982c5193200641e18e151b56370a46fc8df1932099c6ad81d503ba314c0dc81ab1a72) (ReplayFast.packedGroup 6 0x4cfc6824d018d86077c130835519fa0b1c99f9379058e163c6f24cfd8a82150c67e958705d212246ac4cfda8620ba468041e5a81607946a482e91a4931f6a17822e83cb31f4a05943119fa185416386c903ca5c64118831f057e1b0c0ef95b4a8630b44a0582d91a4a35bcac48d590cb6357623e8d5c9bf3121c6fc542f802a4c32a05d71905ba0b8c6b7940b059a0b74163823106463404a0bc6c903ca0c7c36181df0c2a56d415f540b864631f2a00c043006a2ffa63ecc7d05be0b946924c7d98f20b7463e53f1932a0cac55e45af867a16ba9f5d5a70841128625087589b6736cc3de4e098222318249dc53f0a8a24ea63ac5410a8631d4ac38e08a72b35e4ad28ce2a6db4db452a41bf837e13f4acf5391aeba20da0dfc1bf0a7e15041d6939109fe141453b53918a8214fc1d68a730a1629c25e0c0412a1506fe5e084fd03ae077c0df538d8ff64a4ca65496d8a1625b25e0c4fd0d861aec353853f0a82296e52d8bbf0a0a2f1252dc50b09fe2f02281c503178a2efc2848a5c8a07140c530850114b5140e281850f1781382670482eb192d31d663a8d2105aa32c29c3c50d09fe296a23bc05b00ba11da9c1c6050c0e3614ad08d04a6ff1aac1dd80150ade0f829b6d66f147925e6a45897906ba25ea9aac63d2c413ebe1ae87a693df0bac7d749e18982278422884c3174227ba4f0c4c109862e844f0532d808e5122991c6310c56162a98fd5d3265d4c5eac182c4a61f1c64a635291a82e56b2947c6db0bfd3bae0768eea9fdb14247f64e1d8a4210c2037c06f1c394a360cf86872c7d4a0e0cf8687293211cc1a9525d9b7a06ea916cfdb05b23e928f8c103005d2bc6578845115c9034e06995aea3af14045694ff981be03345ec4fed83024e1cafb95fa9ee3574c96497509dd7115c0ff937e9c631154af54e218512545a6ffd31f079537ce33d86a49bdf1b1c35c86609bd70844a054de5a96e56521b7c03506dd1f7e2d0973484131f7c104401d803a52326efc01d1c41276600e89d89bb3007471843c9803a0f22137c01d04dd36f600e94349b4f0074b9e463f803a18fa6d1c01d27e135fe00e97549aaf0074a1c4d4b803a369a693c01d2645343e00e949699e70074a4745ef803a17ba674c01d27d5332e00e9382992300749964c57803a4c5a625c01d261d302600e928e97b30074948402f803a00ba2c5c01d0b151b7e0ab86df29412f26371860097534ff42d64ba7881222aa5cfc6250a161a6a53ec7770fb211723bcc12b0c0e1de21c7c1f9071d21fe43f842e9477190c268958091af077446b4913843e086c6ff48838712220a47ac4551a950ae62c382b891e30ccca1944e38c36138a475c20118ad23860568bc8853f057414f48db8dbe5c1a1dcc3b91afd23561dc8c0891a30ee46f548cf87723792465c3b91921231e1dc8c4a918b0ee46f748c3877236f245fc3b91bb122ee1dc8df291730ee46d140fd8772377a015c01d04d600ac07e48b5ad5e36e2459c6132a650ae632482b890ff10cc28e842090c322bc43f8860915703ec96348718a3e111a430c871028a2182453c6a70d82180228bc6e50a2d228e1dc8ce8913f0ee4687489b8772355a44cc7c31f3d223e26495989117225c20e485ba6824aec679460d807e531a2d7c60d29a216ba42cc0e30de30814a184377aa3a4632145c333043e086c43e402b911e00ac1bb828b1132114c42c428b91160a2c45a845111890dde4478377050e21621bbc377111e0a1444f4377805607fc084888f1116226c1bb885b277a5a5c26086f111690dde1bb888f06b60d744658871115e086c10e85271226038c941489b851223121bbc377111d226644588b48de31e8c3e6872909fa306442986f100ea0f141fb88e086ef0ddc44c402b805622fa42dd3e7276e114442d402b911e0a1c015488d824252ac217457f83fa5a7a015c6eb00550dde10f821d069e0d440ed86c106ed00ae44788af114e2234269888b0b0e00ac011857f0ab24b441fb851503a2074c1f2847506ee1b1c25d48978a2a108244ac6eb0ab92236011801b0115222e08285f106ed1f7e3ef883e910f038ca21487f81c629f22f5c5eb0505154e0fd84c90aa5215e42b86650c8a0ce2198c331199921de0f783430a1e1e343fe8175094921d625493da90d30074374939090cf194432b86d090bb2ebc5288509175111a63638468909319042d54773a71a2124a7a925c811f012c04743918db250041c8442d86ce29821f8c5bd007221321d6c5070a2214345ec43ab9e7206b48d843a989f613d433d8532874f4f640dc401d803a22aa016c4bf09a900763b9802d114608041d4951b0ee600b445183ad003a0fc41d383ab2b32217427e8451085a23aa3b9c3f10ee6134c461402d851a00b2432cfb71f7210dc7dd43a9875a00741f89599174e0ea242ec01d07e215f242bc6e90cbd15f636f8866875b231c148802d11550ea627e885c841318f4434402d874e0ea49b683f2803b219442b801d2c8222aa00ec877005a0074acb83a9075a522426a40258dda082497d401d804a0074048802d90ae59040168323050e0a349ca88a3065221fc2be889b118616140a28b9f03b221d445d84470a3a22ca42bd36d10ad221621b8ff890af215cacb48818dc25a5242bc8ab09a61344016832307e20eb443b88571146226c45c88c3028a)) (q (ReplayFast.packedGroup 6 0x13c627888d6992f1a642eb4133a476441c85d91af0266488a649d15f22521a648b14c91a00a400434c8fce991b24a42298ace990f376427c4c81869a097a63cc67b034131d604f81e498e310dc96b4c6d8792104405c4c6385d60b5488b4c559ffe0b548834c538a1e14045274c51833631360cb802e988f3aac08891b69887314c9164c3f9b725c7a61bcad712522b546dc9328985f4dd42174c2b87ce21d2612c02b0505307e036806903d5303e0ed9319250a17a42274c0d88a22422605c0391c11301e754919d13f21c542b487b10e9e27c47ec8c0b231e301c6d04c0b906e3aa2603c591180e52ac7544c079816301c163933e98171cbc2b48c1307ce27e48ce4c07806a05c4028859118260f9c8e791b5233a01744fc870b0e1e1dd438e87ff086e46a493c83c31e82472c08881ad18075b7c0a64bffac0611ca5fdc2d92afd2fb605981ea97d7191480c4be5840a4e6a5f1c41d0836171427b42818502598a5e5c64309a2199a4fdc64f02ca57a4888802f1a1e066c0f5406f95ce14045764001800201ba4fac00128912706000932c8fbf00043ef48678002219a4b1c0012e992586000925a89db0004276493f8002363a479c0011b0d0a9600082a48f8b0004b5047458002375a37dc0012cad1b46000974a8c23000430846cd80025982364c0012ea519a600086688d870004aab46bb8002506a347c001255d185e0009484826f000409b458980024b722bac00126c515160008c908a87000436841eb800207aa2a0c9c30986270229fcd2d09925b3223bc0472bbd1196000806f07c107a637584cf17c5075e2bd861727ca0c820dfc561080501362fd92f68003000402183b10f564ac465b86fa80030134000958c809b06fc68d804c817f06ac05f41bf809a06fc6c48e331ae636040eb8d791a4200046cf938303d236621fec2912ead07a62dd84370d9a1aec2a286fb0c02300c2fd88f30e8a37fc3e2800b0805075ead28ce31b3216f40008d9f03d220640eb41e9ab4a338c6cc85bd0002367c10a8541187e01340df8d891c6635cc690938325761d24a3385950b3e09ac9f28cc083cb08a401e8cd6837f568c000c0010cb60792000c001037e30fc2a08d79009a0ff46c48e331ae61becb8c8c031b0216cc96095c2837f06fc0f2c0010df6300c02681e50d761b243338bc11a1232020dfc00103d200ec0df41e9813e02749ca41bfab1200046c2812d009a38cc6b9971900be196c694821304620e9437987030e9a1d7c4f8893f19020bfc29f8d04800306fc0009589009a52bcad4804b29c216341e186fb2e323644601821303d200ec23b847d1b5238646e28de100be16ec04f843708c911de02680751c7237046ed8e052b8610dc4b087b683d3150c2a28c5518c6311c6268c511796310a026c04d17d9075e9998d4e809b349423b83230d761b24333804d17d611dc0df800103d2075c2a2817117f61a3c2c489fb190e30ac0938c8d13ea324a23bc04d037e000436681e90d76075c2a2857508ee2f945f58c2b0d86320434789fb0df6321c6468cad1926049c30089628d8701345f285750d86196c6174be59a4a2f9223bc477037e00042c4804d03ca1bec6018d812d6a324a5fdcc81090e325cac48c2e88ef11dc2a08c07009a32340df80010b1215046bc803903ca4be22a0c1bf000215042a28dce88ef06fc00085890df6300c0268bff17d6320401c847707621ea43d592c525622fec22a85b097f701345fd4bff83ca53b460181e517fe5c0c3a792b12a6e36625fdcf9f04c631c223bc477264115d62ba8bfb1b123784607804d193a00dc0f281bf000215042a28c0b18aa04446068dc50846106c04b80c3298208a2606c1e507163862605cbfb1b1206fc2c4800097f7013464e81e529d92fde3a78bf3a56253f22bac57517db01345f58be583ca1becb8c8c03252e542c40b80450eae2ffc0268beb03ca06fc000858904522f924b3c27504d115d64b3804d0aea32c4ac4847d192d15d60b9857492cf1aec36486230cbd24ee01b950a8d87013463c8d2517ed15d60f2971918ea5c0a1fec6bb0d921304333408188a62b02026c6bb009a1b2433080810df5077e26189ae8103013404081bf0002562436681e90d76075c0ef83fd1a6e34a4a708c371a66049c30089671a8d0ff61fe81de8a7f0bc4a0b43fd82e211dc01a8c0326b1077e026808107fa084c60181bf000256240f281e903ae2ffc60694e113f60e946c88c07024e302c60f85fb0b7624ec2d882f1101e54045f94081ab1202042438c0c8103010c60184770b662054389808102e2121c69b404d8d861aec0ef804d12be1a940df80010a7e15042ba852c83bf077c32d8bec83bf352463694010df61aec364865f05e656244af801903be09845fd8cfd1a0a366461f96d319c52fee6018bfb1b86353a0efc6c303be30926a4c6bb0d9201344af865e98db1b0c35d95f10d4a099c0eb81bf000214fc0ef854118d92fb60eb81df037206fc00086c30d7614fc2a08bec9a430e7c1d08d729a030e8cb3c4cfd892637e263ac56b1a4107966a482e519fa079432d8d0118ea35746ac4d499a02079467e8c75192e196c23e8c9c9a4b1bec601929099fb340467e8cb105ca35ba690c0372ecd344634a884c98eb1184ac48c749a0350c467e8d012b1256846904d01a8620b1c6808d11090e) (q (ReplayFast.packedGroup 6 0x11d22bac2310ae95ad62d38542887b115421e4131842604c2630c03918c122de1d188b6860b14e418255718b7a55c2417c5dd105d57a610a9764a70b065c9c2516da2da4cba69dc3611a75193e32795e89aaf087c6ab4cf3974633cab57d2c92ba55a86a368adead2f16745e05695836e06d44e0549fa93e041a15dc1970575528e80c85330c424e0c2c552019c6647ec24d9200a277124c23e913a912f225c217488b816e222a67eccfd29455a3e8db849d23095a0689c849d22c9510ea21842e868b0d1456f567fa826546ab3ccac715260cac4cf5675863a2e8c60453a3a746086c18c5671937a050c51e51f9890612648fc5661acc22a4ab37c01f26194fc69f88a8aacc328440a1899eacbb187cb02884e9b472e8c6d142bb90c20aec1aa5657827207aa92fd25f2ce50d161a28ae2aca75574a139308aca325cc4ff832b140959165038ad906d22af2b1fc6e90cc158f6546836715c547ce8f98b98a4bf59c492f5285ac7e58f251bd285134528a651b8a29164a0d7c5ab4a2994520d9458c4a37948628a451b563fae160da41ad8abaac7b2854b898a04ac6f0ac41a75621ac422772b16c2b306a158ae4cf9629828a2842b10c14514b957ae7098fd305aa43821a9c6a91be614aa15dc25b05760d4a441d5eb1d491e9e44187a6a6eb545c3409374a6db4db41b4835b16c147ce8f9939316e9587e53087a6ac3702cc12f525f96a628fc1b18b80a3e759c45ba5193a4be464c8f955fb94422c7c1b48b30abe3220cb8555eba3923f545da9198abbf04dc49f4a618a16143453055dd937e05145204b95972a2722aebc1711d95362e6c58542abab1a5476855c7aba60fcaadac67b0a85229e37188a6ab63019442455a986961d12ad3c20301b6049aad2ce6129da3a6aad1c03f0eb5568624e8489230d27ee1c289faab3f02740f255978bc2178c97c4d059a0a0be2ac6c5e10bc64c8c6f755898462090c2bac0ab0ae94cb63ef932cab03180493b9314a63f4c7c6e442b385660adc19c557f8416049a704c3d507ae3822abac3c909e955b60ec80b91811555e2398772aa6b0d2c09c82c4aa67449474396c11f651a1e343962a9b132efc8c98d88aa5f06740cd8688aa370e14604802f03d604e4190550182ce07aaa7ac2f927360b12a4ec99502922a2a4dbd4f5136d2d3e9ec949c936f26dca508b4ea9eb05541c754d1933e2b1c1948aa495e72bcc4d184c715f935762c48d5ca70f14342858a14977f4e1c5df850714b9530656f94bf8a1a28223f1c04b0fc552f632585aaa267192c89954a182ae0e3aa4bc5e72dd14d369a68abea91f14b4219548d870607aaa42d18d093a4742a34ceab093a3a6aa30c8611bbe1a92232c00125c61192629c6e30c021b04b5c485d90ba314c2868a54a8b31af4367860094e713fc53954578d6e55d2a25c0451bed512633094af0ccd510e21084e9086550fe05a83c9084132aeae18437195550e6820914d22ae417e2df80a3086e417cae14b95898e2e52620cb392b322c822efcabf15be2b6c2ef8a8288bb10dcaa78c4108b950d655e857d15a950ce059802ea8632b544ca84c715a150be57e96991595506e56f9699157d505e1a48dd6931325e44c4540b8c221aec17c540196ea15f45cc53a38c9a0c729b4c4330a2a566a236d36908da52529cccab70ce62bf29cac6bf27292e364ca8851828a281a124d3990cc219141244179971a596c0bc873b0ff2214452253958b9619329c1c42f0866103c29653798b0215e41f68c2ea6c716ac2c54357832e07ac09a835682cf007c0b353598da24d729a7c40d258d2fae3768beaa65b00041f14c1f983e0902994c99714124c660a18a8ca5c74b8c1f952f988d2389499183389bfb37f401752e387f21344b3648818c8a0ccc44052dd8dc21b2295bd6d11325248e49188faa55f0204493434594120d1455749238652248a942c3291551496e2ba8246a45b01742cd92d2a02f126424e9016a40f376c9395193893a497a6c5cd8b0c96162a7d5c50f1445318e6318fab202944ce1ea85aa8a83150426484c5171125b627f896c91ff07ec47f51179bbe37ba888c42f0a3a566a883c4e12b3542ee243849d1ee9411609b935ca03314cc5b9842e9c73127424d91fa9c67124c24a848f240d38663ef83e08c9b1934324858a9c133764702c3c909f137e62e285429bcb067c0f54de18ca619642a14ddb893a126c9024167804e059a6ebc6550cba150a6e7c8611896361a6c8c1711b21371624984992381301e60391309b8718fc33044af87e612bc1fc4dc19b0e1afc4404da98cfa361a6d0c3a10746464a6cfc6450cc136662d394bc9b2305d47514d8f9d0e05cc8954d89a316120c8c34d878c5e361637086a49b03076c6bcc1d3037935ce35f86b50cc135be0db81b503d532ae655845c9abb059c0f54d598b3a41126a7c2eb226529f653e82a69a93166c69a42bb8576162a6a3c2eb236d34de7e684371f9534ae69595149a67016c2ce953485c70b8c7ed4d2d886e4adc1d849b3824604740f5490f80c2586a47ec58d136523e648788fd029623e2487c1450292243a694d34f0e0934966ec8c9c9a430f2427b4d1b8c4217ba682c13502cd33f616f82e3200d338ea779506998300f49d1803d2ab932de2dd92e28e9716dc3a54cb18e0a305c38c4cad868e09a264ec5c50841) (ReplayFast.packedGroup 6 0x92cae6834494eb10cc53a92c10d112ee603387e307d612cc47a808b008e244c4308659058e0ccc53c862f0c561d942f78de104d2095c12986890b160f54b798a75885e2ee4219491390c2196414982692512180493b97570fbe565c6ea932325b6441c994442d885a2c845118369167923d625983eb00ce047c092808911ea0ce453a816525b6244c0f5813707925e1a53ac0670242049453a8c41811209ba53ac28714e92e2e5df96bd23f6121c92c49c5977e31020bccb8b172205e44e24a75aba623d408f812506725904044812109660fac3f180670646218413497af2866009c05b80b3085e29d468f8dc589ea2efc62091fb1b8a124c7094a758a56347c1d448f5824212cc43088f507aa4c8cbab826891eb048404484b300ce049413782ef0c5618bc3f18a79058e047c1f59045050e2184b2082692eae162c1e8870d2e2610bcb5e9711075229d2259c3eb00ce55dcb9784b3067219149fd808b0526011c47a968722da059496d884f27fe0c828b6d3fb11ea019c045804709660ce4322916d27ff1f44134516d80ce022c02383eb0fc61b5caab83209207240c4ad84c712b123d61f584b32eaa4fec033808b008e55dc14984692e5e0ce496e87e30b260c8c134827504ae45b4aab893900ce022c02383eb0fc601d447a843320321dca7f2c5fb1fc94fee14395d3024a12cc19c83eb00ce02244fd811f02425d5423495770fc60c8c03a886104d25ebca1980b7085e22ac49c977927fd12ce19984b307d655dc033808b008e0a4c3f1826905f2094ca6c87728967049408f81210fc60fac044833300ce21841348c43005e02cc6ae81eb09661dca621d65705f12cce7e4849d1fb524e69fd8c4291eb0f1449c8b2116765d3447a93ff079e2cca216c42d17020dac51f442d86ca10b2620c9ab166a2ce42638c40ade75be4b7997b909264634b4b9042a3f714fc8fd57b989263f222b6c56d23212ee62088409177159b62f8966ca8670c44b2b943303d55ede8f3951d1ffd5ed6ac0842eaf670f44205858a8daf076436b57819c4209a2b09cad515ae2b3c22894348bd3112c6dc85e91a7d50065ba9401052229245cc950f2f02584c6dc96cb17395ec61e484fa93cf241422b89e6af5f1914a8d57ad8caa546c19c57aba9ba595c17b57a99bb213da550d4d1154e114455055dd88a25772bd3d75704bd1e3e322832106661e3c9dd57a58d961af432f53958c62183a5edc6c727292f4616196470e8925c64b88bdb08a62f42bd1cd9927ca5ba44038542af4300bcb2bc1352cad5e7e25984ad07dd5e766ec8542af3715c412f51f98d961af43335193a326126c8fc4c7f8dd631fabcbc6450cbd3e86bcb899e931f263c19289929f273e4c7d05797af2e25cabcccfc305aa435abcbc98d13222cfc4d15795847a2122a26d44d0b023262bc9c4f12bbd523609c8135291a0afabc8c5c1083d5e3e2c282c0af1b1b84330574b8a2a55f2b67d74b2d9d5e2e4df89c508a2270abc4d3e50ade15ec2ba869f0c6556d69dd858f0cc937e637395b48b8317046fc4c63aaae318a5dbc921152a115c549495792ae2edabc3ce2717415e1664e93150d915e064e48b2902862922bbfc423253d382e6a58db88b8b17042e28dd69a5313842384d0d8b7a34a25dcc3ef1c16343427387de92af255c4ae845317715de65998b3b08a22ce2bbbc20327351b7e5488a93131a1b7c5445567aace4a5abb8ca93151e114454a576997322e4c5cd845128015c26ac294e50bda22aa92dc0652e12496a960c69f2e5d496e364925a981b4b0494b4a75977e29d25cacb95173127ee4fd821f1b9124164858c0d12095d9e803849d1fc15d9633e825ead7b5af456f575da8260ce2babc5c70b863782baad6150dd61994b9797538d920ce2ba6cb3b1272115c59c574b893a12649385749a36206ac7b44dfd879213e405c8dfc8d07596420e841b0d06378298bc41d0836160498b4f7783563ddaba3d1e9093a4942ba0c51f038128de51b8aca8ed70d1c3b582c4ad7f095cb5f573f8c8a33cab9cc5790ae2160461756d5955e2afc1ae8ae2975b1a640d8973896f72dec5d88bad1f5e2d7a5eacbd52daa27da5eac4c517a95c5624b9714ae7b5b2c2d58dce97875b2c2d58544976f256c5db845517855cd60c9961aae6317ec51c41018202361a692cdd7109236e4692572f8d7e1ad432f5713ae26545ab8fd56b11ce545ab8cd1c5232e3cec22e91a2ae2b4064219571391ce566aa87d50f1731441e217910708655c2e44b843295432664550832915815c1e1ae8ab6ae0b26441ae89a2a90f521c52856ef88a25c32ad8c861011656c42c5568b92f2271a80bd20129da405a60ec98909925a2a5b4c21d027a536412c802e95d707540dc4a75a3f653b48074a6988ae11545b4491d94d224742298a74925b24b4575892d1c623072b6fcd4b089d5736570892b08ae2b7a52ec03f2b99295e52f8a5708a22972b68c2ab27455b3e905849b24055b364038574ad7f08f42c5536b80324daaa71d1c709364702954c82b2552538a9ffcb21166a2ce436f89aa973f0b9ca7646d783a206e205fc2e5017d0c1636b8b9e83e707cc1824e398cee4ffa417c1f9105d09be430826e8c3f125471c41d78c3e075a445c5c911153fce0278ff298bb185462e55358c3a54d2b5cc4e1084615c420f80270ae6)))) (q (q (ReplayFast.packedGroup 6 0xd14267963b1aba34a40d08cad0c410d1626a852d068a0be2597c093024210cc26082912b76225cb094b2d96ee521c1b48ad896471974ad48dd694572d5c1b08b8e934b5ddcac1852c92a3556c8c947a7ab322adc1ae8afc8e1b2544b938b308dbf2cbc5988b1f165a288425fc4631fd90e463228165291207acb2e97932dd20c821a2d5af2eee0764a6c84be82030e4408083450522218432d86530cb20fbc025858d0116180443495970c2a504a337d369085d17ae8e287a723850e462f58089010e049408f812102020d1419196410cb6194c1f7858d16d22f1410e975718820e4419c8fdf28661c340f58c09016e096409080750c1e14fc21884fd164e04243378c550dbd19be5e38e13145628a4acc8b228723092c10e865b07de1634b20811f024204243118323058e18bc31582ef06664e5499196df2e26529c218859509fa14b44738bcf07222db4b2d967314725d6c40e87f52e1a4c4ca0c84c913490e464898be3183a17ec2d6881510261f6497e845f0ba6175cb78866f072130768d38f3f18ea3f5a5f1cfd9209e5a5c8e74913ace628e44df8451122630725e7c109179e4a148d74bcf94ea2f1eb8c91c50bf6470a53ad67314ea28e25e2cf990bd52da614385ea8f4f17ec8d745eb82020d142f582928cff2d945bf835d178d17ae32d865307de012c2c6808b0bd618ac30a975c8bd7022c032936b005621842f78de10506171cad84101868a0c8c5b48861188a040419c8fdf0bd61ba442b92890c0249dc9f184c107da134cadc9497199619fc023826318124decb1681d70f4e388c8c947a784c6011c6228fe901c610ac27e905717c65474b3095f1230a1e9c957467f90c218049f1936b188a332c1349663056e349c47384708bd704042f584d32ea917ae2f5834516d20a4ca3f810106723f7c322832300ea19fc025808b282611cc29f8fdd125a2f1436f467f868a0fbc2f5c10116d20fb432e8345052651fc19c8fdf0c8a4dac62288610bd609fcbc2867f13b2388c6e294128cff09a4219827909ce1b222f5c10116d20fb4adc865d09820d1414983391fbe19149b58c4510c20c8c7f180470fe6098c045802b0cfe504c2f5857b08e618741599461179e3fa6072969523252f3e149947f00ea038c21584fd125a2f3cb474fe3852609a4217825304f22a343a289389a8f351c7e74bc585ca46ba4b8d36b12e104060808b69188a21841a284d10c8655bcb18808500965e7a5b1cb6306ba2f12711c047188a5a54a6f4b338c0249dcb2c4aaf9fd23f8a479c35d155d15562aa979d0a6119fe2f7828304ae19349b1410196d20ccc08084d32aee0a4c2699717039e1bac9b596152e5e51dc47982f88203040417c427f883a15c42e2860e82030ccc5b4936b02022ccc804834516d20ccc13f8b3308e6464c9b58c452ab614cc29496950372074c945867f259a4c5a33fd559177619fc1624b3396d20a4c13f833326d62ccc02583ed08d2022c01587b300ca15cc141825305892cce239834516d209fc8c9829328fe0ccc9b58c4516652db68d98fcf2d2e411a599d55b0a5211cc99582c50b02187420e84fa84ff2da49b5834504fe134c5b682f906662cca5b6d00907dd2cce2699717039e1bac14996152e5e51dc479427f96d24dac13f856d85f20ccc080427f96d20d1413f856d00960fb4045846900ca01842279577052650941418253125a4a1429f91ae8adb0be46e2827f85f22da41a2827f07da108c8048469089211cc496853f2496122491d427f85f20ccc1638b69068a0c8c1f7865d04fe0fbc32e84c109fa311443083230512180493b8593294e178443482b304be09a407184270ada5d9ca769285230915b65b696732b325c34229894a84ff0fbc260936b188a0a4ca3f827f2d2a09a443f859326f109fe13584fd00ea083c296932b11e609e413f8d5d09d22f3c59994ed0ad92f3eb3988db2b325c34711894a92e3012c1f6808b005611a4032828292cb25c44b2896f08aa2f3a4b2c45108ae2592804c3ed2aed27a69fe85d693c704dcb738d5c82f35664aee81789303114426489e913024f5c4f14fdf89a24cba4dfc9bf08a25bc24dfc4c9137d3f7680484892029341653784c51309278626489e0988713440424b698112021c092811f10c23e645b483390c8a50cc38681eb181202dc5b4833901122184092811f010e3e64322943318861c360ec832104ea1c349f24c43810e3e6408f8125011221845b4833928660d14225964105220c8c0f58165127201d4bb886de96d3049408f8f990112021c1a28861188600bc05981eb06663414268956f16d20be27ccc12104d138e62198c6d0a593716239919297c73e647f48fe11fba417c7ef4bb98eea36c25b6cb6d29da46048c1904320be422a5b6cfcb1f2e3e2482f8fcc94eb5664b77491386d22db247ad7950a8912ce2fd8bd4868b12cc47a83eb068a0c0c033808b008e4dac62288610fc60c8c0e0891307aa0f3c134824b0fa25d5c991887f06723724aca82530bbd244e181865912260a4c134966d04ae094c6f0861114ea36ac96496bd12ae5eda4bfc14b029225fa489cdd50c010d1603388f50116011c9b58c4510c212cc32c865307d61f8c191891317720ce49f1826904ea095c12982792b2a37843088dc9064207640e8971714ea0d1471c8ddf0d3e0f445f18dc4868b) (ReplayFast.packedGroup 6 0x1974265839104ce342402480872c824114137847106a65c448c947a7804e012410c956d26721e3a238c02d0092075c092808704ce066408f8219050e5d64bd6826f0672197426583912c82130413083231c7210bc219966b25ba02d427e867d03d6053c238832300ea1e9c4d39599071e052c4c247a786462a42238ca292b32269a0ccc199159a075c092802d03325dec2c496fd2b760a1c19994a70caa132c116973d05da1974260826704c2342410c8323085e10cc69284fd09d21b041a881a12c7611c4080968e88e30a445bd8101290a17ec8e9819d893a463a0ccc02d03ae0a1c19994a700921954265822d2e7a0bb42608125023e099c6848219010e590426881792e22464c09b8471005e06746ae4179805a0124092826704de047c14882611a1208641918e39085e10cc01784fd134a2dcc29681990812053c0bc80752d1e59cc3d388db0c434e84b454179864601d40bc962a83af00b404982611a12075c1f689712aee0a4a0ebc02d0092022c03381d707de024a0ebc02d0092022c030806300ce4dc49b58093188a099c1308d090cba195426884d303ae0ce49dd878f282615c4ac184730c4226dc944937b290614a42168d88936f09841498283232659ac2944621885e5ed42108233a8fe0a4a0ebc09309a6134432a865d098200b4024808b00c2019c9b8936b188a099c1308d0904320c8c03a82ed066608b40eb823325124dec4348b3306a218842388abf04fe566427e93dd14c109fe5b189b713b908ce191829304d651fc141827f0d8217bc1a886a50c42255c238968f09ae497c0d18233138a00fc1d887b10e46531c063809f215d27167ae92a91e0108ce7a3909d23da43bc01d8d7483af4dac622842f086634a40eb82931a4e25420ebd47f0506155468d402d805a0e1419c82c703c61af458495430cb618bc1198b6d024252440eb87e3010a14fa0ebc1dd2b5e0a440f18383025e075cb5e94ed159a191c647891318f5075e084838703ae2712584c02d16262db409082692f4a00b41c2833907060e1c598804b16112cc6a8c8121058e04bc5988acd29da0fac6478c8319521efc6444b3181562cc46134b6d8d9e1af41c38db6966301140d48c58962700b41c186cf0d7a1b2c1c38951024209a4a8c96890096197c584c3ed2b765e6c95549c5825e53b45848a5d18dd2546ab2829291eb3e4c16a82eb20ed225eb3984c9131225e458989c68adb19142b646598c5e5cbc6c345dfa57231c22b6c5ef11e91556219842f09ce32721a6cb9d16ea0da452441d788665a24a8b971308125ddc296410195b22af41ae8aac81a70d9c1b28a54805b00b408094b902025bf40498121023e049401680d30cb6125c32c8653050e56ec19181d706720d34bd38268869b024c143931f02425ddc473834d086625fc4e2434daf120c840ec93650a59075e08096fd0126048408f8125005a034c32d8497050e56ecb7a83230c5e18ac134824b2eae5e9c991977711ce14b423a8433171612e42ef40d385de3174aca8311195a07aa016c10101260a1c09095bb005a1b8413486a50b8e5d92016c02d067204040498287024a047c069834d25b6059432781d72c0a07aa1a6c1010126034c24b802d067219142b6834d2d7a318c54640d3820200b419c86450ada0d340498287024a047c32e95b901a60594267839103d612a44a840d3867204040498287024a047c09096fd2b765bd426a93af01a614c444b853104d2239cb31825f0af2155244bc3111bca225a069c10101264ebc19c828702425bf4add97770a32225ca0980912f460c840ec80d2952301d44c68a8929422a4244bd6fb0e8915b60498125023e0484b7e95bb2dea012c1e0802f1bda59fc2b98589195a0b0a1a6c02d067219140808093050e04841a6856d19b22cc22b6c10101265a240908433005a0ce43228287024a047cadd96f50cba56e42b6851b27ee5e1426a84b902ca0e442a28ca11b5d15b608080930242047c0928287005a0ce41a69689086615b40b284cf03d613a4296456d8202024cb4485c52b7219740908287005a0ce41a684330c8a5bf4add84d51a52225c0498287023e0484b7a82692a2e15b403383e30fbe0d2449c85f296d347d4b7145f3ac9e26322b6cdb92dbe1b04b17434dad125ddca8b8268805b0404b7e856d02020ccc01685f30126125c163834d288e14cc80b434d8202024c01683330be60484add96f5069a2cbc3f18b31ae2a1dca597c6432ade58c40259714869b024c1438125023e0484b7e95bb069a35723b5d38328850d361a682688be7024c143812502425bf4add826903720d363b582f8868b543c8f9402d82025bf42b68101005a19741998093050e049409096fd2b760d1432e84c102020c8c1a68093275e4d321a6c10101260a1c092811f02425bf4add85330a62133c6ae84eb033e5bec6eb4345aeee5bec1a2402d8cba0ccc0808093024a047c09096fd005a019c3f1968908665bac6eb84e7068a14b426783e31aba201c1a68268868b502ca7a402d8caa04040498287024a047c14896fd2b765bd41a2804b078200bc2b785710ae6018c2c485f30896102421184752afa00b22f9c3330be6375ca9a82f8868b195432e810101260a1c19994a72b765bd41918a792d12171469286c101260484219968914f2049408f96fd2b765bd459784091a96)) (q (ReplayFast.packedGroup 6 0x2cc62869598963302bc5f64b098c865802548c4d307f1229e00c9358895f229c257864d09a61bbc430828f187e4fc24fdd2b12a71229e257864d09a62b34257864d09a62db4257828f287617d41338b092c8a148445344ed895613b2334c021020e595a257c6690dd22ffc2c281d125f60764b018385095e2a449f84669895e2ffc1478950895f2ffc257864510fa1ba4330858502ba565433486152e8a191443e86e90cc216140ae95950cd2074497d89fb17020a242c281d10c8a1ba459880d101c2368a334cb190cd12cc693b8b3116d927ee8178e87225e3ecc2ce9290895f27ec257828f04ce2dea257c4af165f559458cc8610bc2178c88b44af97fe0a3c2fa8b19170255942f28b2f095e37ba597c0e3165e09a25b3cac706ce2bf2257c9fb17fe17d458c828f05121ba4148820f250a2f14ab286c10bca2d9caf38263095e0d440cb966898831ba443086290c5a332c3004c3fab1a180260ec3d107b2135260dc59b1ab12496499892706ba24925ffc86117c75634ab249239246249a40fccc5103d2f3e497892712663ebc4924bc7924e4e4c4974bc5924e24bc951893281a7034cafd4b95924e24341b48932816302c420f4b6d852217d44948b6796da2d9a5c5d2f716fb4bfc1d84b7b96f657b45be4b81ac7a2afa5bec2910bea2d9c5b6892a96f70a442fa8b6716da249cacc892e91e72afc571948311e52dce0f0956c96db2dcc5b681111d1237ec7334b6d9c8e3c8401c8b6d1de12dce74a81111e592db62ce8f2d1a6a3c825b3d161227240dc6fd8f2696c74dec6f9971a966318042f0842f095e02d4a2144af87e651641488a91000212bca4f81ea965f44442194b238d7e16aa58cd12f1d0e448c8178b13807237da584cfb3225e448ca25902e952318041f980011ba929d660d916a94e744e4a768fba94533edc7ca8fbb1f0e417c7dc49fb898219324f1d6e106a20ac41aa802f03b227760ed8072938f0a24ae949c5a6ae16c24dfc0df019a368a4dbc6fb01c92696b828992931f21f44a84989a0f2449c817912920be44924c1d52325d926061758e988da31b44237497984b6162a4b8c0711b4525461d694b49227099c17d48db975a44aa44bd4d325011f1689e951d1f7d1e9e4bc8989138e0d6c4dd478f82e63a323c1c32f0f064bb225ac4b5208903e610580f88ed74f6c6b8464d9c4a559227bcc8d15a9132e7df94ed227912f6326831e88d317c42344471822224a2234c1050505105e5ff94d88783595c16240d7876a035c02943bfad5e4dca1d6d2a7131d0e466a588aa871f0b2412095d30486058cba743458bba4eb213fc99509922b520ebcd4f1f6505e6b2b82c2829f352c224402d805a34240a797a5005a053c1c283390d8a361c0ea826703ba06e419184cb02f22db408481d70a8e134c136812f068a0e0c0cc41d796da1304a0084c107060e1403a84d1157e497cb0f827e82f3053c016838506721b146c381d504ce07740dc86cf070e254408481790a8e134c609812f03ae0d1661c8d551ad60efc6b241d787064a120ccd36d157905e601684cb029e1b3c1c2838712a252a44248339045a0bb43628d8703aa099c0ee81b90d96342410c8179010e304ca51843282f3053c1c283870d9e2544260802d06720bb43628d872ef613441f68178829f00b40a7977b00ce0664031808503ae04942c480491bda5bf4add97170522099c1308d09064611a461f838f2b0606543c78339045a19641c88b9506890e460ca83c10ed50e3e016804903ae053cbbd8067033234242348c3f00c6021409296fd2b765c5c148826706460e3c5ca9768871f34241c7859107810e3e21793eb0ee5053e0eb81250332047c016826704c234240248219010e105cb97814f19860f24636802f026e13dc21184fa829f075c20b87e3033200b46848287267e0ccc130804905da0494043826704de196410c832319860494b8b811f08d2113ca53972f06a20a4403a852d08620fec3d38643097a5844597814f0c06025c1c8847113060e3c29783ad14850e3e247838e88e346648e5904b2126438c79e91c90742166c02f82130b7a04ac01d92d2872359cc297839108e226fc44b47a78a5a1e9c3e294e30a5e0eb468247c5a38246c48e584b323911e9eb39852f072211c42a0452f875a142c5394471acb659cc46d83970f461e6451c83911302207220bc1d7010e04940cc8287023e00b413382611a12012410c852f06664eecbac856f07de27ecbd783e50f4e105c23846dfad0a2e02312cb1906ba2d22310c35906ce2d9a297c1d7010e04940cc9717023e0a44016826704c23424024821906460ce4176826f0c425cbc32c83510a5e0f240f586251bfa14cc27b979f13c51896016833903ae047c310812503323424043821900920c8c133829105da1964130972f06a214bc1e481eb2e2e31b45ec853f02f114be13797170c4a14bc5df84712e8e0f3c70d891324bd1896b8b948e8c4306641f744718f8a1dca1c8ca392ce60e4453a95991f4e0724a38970c872301d4b398a7511b656643104199805a571432a865d005a132c0eb8287024a047c1308d0900920864191819906720e44bac84712b765bf4bbd8c092cfe16243c78b232b06185cb3595870dbe034c8df862502922752069c0d316fa0dac51e4471805a06649dd857303ae0a1c08f81250672) (q (ReplayFast.packedGroup 6 0x33bc06152ff99a20a4a90dc1371a250b6616c958aa0db149c0e0494d9736253422a8b92a0c341b4830921aa5df076c09f52d3a82e0b1218ac3150485129e2538a9aa5a32b24acc8afa8b5f48348f190f9214e0e8c2df833d0b5d3dde96881af1eed4b4679d81ad2381258e370967b12c63612960d367149d4ae621486a8a3f7036c1d34885910a3fba8f9d1f323f54abe2fd8d32a55312b482252a783563d42836c59b0b3e41b2952c5670ba908e62ce8238964759ec59140c9819216ca89dc52d18da14ca1c6d13b0719404e9e79506a02340442fd9012a4b319f4889c6e50d493f7633291670c652c56069936511ff2c5447f83651fb931d6430859316f52efe5df8c7485630ac49c250c39e4e07947dd4c8185fe2a6246bc67d1b0902ce05988d70b8e3202807c3df07ba0054b954fab99d2049a5fecbfd25dd31d676592132d8240024f7c9ef22420b5480d4947acce251a5a8cfc31e5a31d48aa4947ac96546a47fcb511479209e413808289df2cf47d58b38816b04ec05a84ef27d50b3e86191c12226499c80792590b7a0b3a346c5f70d1923ae47588ff03ee251a09fc1e1027e03fa4eec4fb13ba5ec24e1c5a507c91b7e8c882d921b9188631086de91ff23ac47f89c296471a945918b7aa5473db40d591b4970b429c04e8f5093ef0f3c0a74945928a2e1422b89f6a3733ba41758f6e91ff07fc47f516d92422a3c2298a929bab24e47d34dc98d8e372419081611ba90206acc808099e70054010891c98bb4e1c62e8afc98ab246c0424b6f87ce112a099cc55026529a65348b6e847f08fc6795133a50e12ea5b3cb67152531361a78cf918990e3e1c79132900f090cb6b88072d6902be12f961b015e5402530ca612c413e9e59c850b1679252e4a59514991b323429646678dd6134c3334cbf87a25b7a5a4c3f32ba612ba543ca87152e0d745444b458382470479d91b9197e468a4dcd51125d91e9e3d384c92ce5189631284c913712d0e5a28b490a0a2d0a5dad2131d9640045da924c8ef316043bc49d9a9ee2762297c5470a5d21c60ca88708c970cccb9f410382065112067c0cf27990f5632583d48bdb17b47d34d1b8b92346a584c6eb161137e61c08df89bff0364bbb44658d9e1192236c57308d930be1d08dfe803b087400e47798af230ba2d7c2d90ef10b3e16785ae9ccf1b84a304a778a5e29da4a4c949123b0f4c8b6491b83b207847334919923a246c22b8918a52306bc93d4919923a246448d43ab87565d2293dd12d035a3c7a693c52303812dce070805296432dcc18e46498af61924b2142e3967a2c841ae8b1683af075c16f82dd05c5075e0eb82e505d23f1a4ddc6b71a4d252e01f95c0928726ec55d835f142912deb2b82bc87ab0f5425b491f89a60c0a488c94b1222250c1ad891e8df3044437c525fa63a4dcc141505f9faa0bac8e6504ba3324694849905f209506461e885ed089102e60c880b8a497520cb244c47988e3d0a1f1d2c7089617b41f151f3893647ca047c065011d3f8e96495d31fc5490e6a592c6a47b00ec0208ee8875706bc1d5523b9ffa48462449006a3f747cc244923ca3e7490c2419250a3e32ed492a496d9d8e3ff49088bb5247d25a64b68968a3070064a9f857b2a99023600c808ca2db03fc2274949805e03fc9a74945928a2522893c60705ae445ea6a82229bb3074c96849d990c255244ec4d798dca4eba000c0011bb125164a289469763113c6078d7896d7115c2298b6a92df2ec48db82d921bd25a64b7850512d1152e9c6854aa223005c11750bb840e148c9a85057a9da3b9280bc47305f1405606680df005d2c5658a8b1f06b62882804c35914053f8e225844902065ada5d8c2d105d2443a5d7c1db03a606e21a5c31106260d2c46b81ea93770dac7f149b993720d641b389ba928b114422b8944974b2ec45d7845117493fa68d98ea11f9e2ed48ca4fe386c2280a5a9c92915ae115c56a49f788aa2e0a482c90513ca11544fb40ff81fe47c251fcb21147e0d7c5a94fdd86b228ca7d7d27b1735246622889189f4f0f64a5e41df8992077a7c9cdc91b6e4b6a1d3c203074d399e05c8bd89c730444ad14e2382222f9a709c39f074a47925d5c59d1755187630e9482869707ac1a581789bfb30241904dfb8cf6507a6f6c1ab1ef53796b66930c9a9f1c846a74dd989a6133c1ef4dc5984a0a4a5b8cee502223f3a5a2c4ff0a162d12592cb3709fe2ce2515c283052518963128a2b06ce0d645b846258c4a2c926d7cafd2e0e2b1a1a8d5832cfa0d441a7861b2c0913d60ca84f494ef29dc2828a70969b2d346d749638cfa258a6dbd67d2b06213a6d7c243183e54d42ba47e786fe1f9a6c5ca01141a283c1048a029b1311bcb2386d09ab34e740164d4fa98e031c04f908c9a8f00fc774491b923a246c22a8a669a4f1afc36386cb1b153496a4682c088d351fc3b28468920f34946a344c388ae130c26489069a4b0b9417490069a3702dc1a4825e92c306dc0da896096fb2df42e94c79848615d433e82310156090c1208c1f0aea007c0108c789a0b2a1c4ff835b151132366ec84fa99074a9456f4c71ab26020a631d0bb2dca3d4a343c19f11ce0ac434349c580b616744e24c5d8a22284261fcabf15be2b8c504836927112fb69ef8ac0970316f42dd908c96f7312c3524b6d80ba526a253c4a71585) (ReplayFast.packedGroup 6 0x15d418a4a3f92422a4c54a8d7d14f528d63708352944728fc7388a3506b2288a738c35b06ca2c5a4f9c2290eaa1c843a692c5007a16ec04f840527a2031c26b89f2914f229c3d94d2d8b1a5762064c0c91ce2048477f90af216a42cc2fd81091a5a1f8c855908d0b3616b440a87211c0534b60648e71024242bc85a90b30bf60a442178ae0819342cc696881501924a5c8114d2d806a0324811805b02121c4c03f40c9a15e03247cd90b504ce3bfc24690ab00ba0424baf8715102e54e485940c99a5a39c406490231d0a017401b810900fe1c5440b94b121653a1624690aa81930324696cd2d2a3a426a064ce71216600dc02d81090b3a0322696d0b3215e1f8c09090ab1dfe548485a4b7f8852330a44bcb7f1f6201045bf8fb1223e225c816859d2b92443c88f85fb22412fde08895d0912f447c5bf8fb11e3a3a1401b8bf704ea41dc1358289050a56b43a69121257616f412690e91a5a2b241ae88969e3b44845fb828700ca09d483b826b21f6436c0458b7f1f62011c78e82df26612fde88f8bf71a5a44825fbd11f16fe3ec45fb8e8525aa48625fbd11f16fe3ec43f995d31e3a43fc5fb9506a1f701940168b7f1f620a340458939009653b487d52d597ee56b294ccbf7168d4866ae990fea4230ccc1504e3f8e4200a271bc3b116161eb2630d32100163182696c5fb221d3496a2b963e97bf04449574b7fa242447c874826704c23c7483b803b0356531c3918823009a443a5b2d50719ee1d3c2b0952c9677109496a4b0b813a4a6438e92fd2986031c306c36318e50fc62d893fd25ed0dae1f8836b06d22a221f8c9ff06ce281213cd4c5067a1d9c3ca8372801326fc0598009228209e41f8875704ce2f7c7e243f18f6253a41338fc484f302cc4df800922823cbc01f81a304f21ec4391860d2822422404f921922ad09e64df80b300120ec48a04009801226fc05982792422370434581a307e23c84134907b295a2cec9b643f1937e002413c80b31e4244fc3458b0b0ea24bf41f885d6967700cc7444b0b81660984a838fb484f326fc0598009227e448c6e0949301c64de41f88b3b16fe0d6413c8b6487e317ec89c4009937e3704a49868b0012036407183f126f2099c1498263286e2c2c2fd8fbb008a21342de90809617175c59d8b7f16ca20841ac87af29d23eca1f8c009137e1a2c89780432efa21343d885bd0eae421c58582651f8500264df868b03460024796803f23e245549b69219210d00264df92111b821a2c0048269295a349472383f11df13496345803f109a068c2db96c71296025cba0906d083d00264df8d250166149434581a3260e175440c88210eea4b143d788371c6e0fec8f88e47085e3c9c9818d2d00123c8c21a83eb1c7e2f24a874e37937e1a2c71b5307937e1a2c2dd8e379c6e48666da81c09c6f3c948a885fb1c6e5452692c9bf016648648b9913d260e3ca469281c0a60f02cc4df921925ff44f48b9917104ce098c7df9083008a16f4981915ca4334864a159166a433149429391670c865af2908d3832f19349634581a323e2454c6da8d25210547c604f92cf284e50424dfc9bf1b82524c4a849bf90c21b8432286610c5a47c434f8c4b137e08f490849bf8c8a26fc9438584a4234e049bc92fea3e31b8432286610c5218b41c28dc110c2150c66585ef1a964354ad9942d23e20a84aca80212d6d258606c8960a3e30c5c36b80df019a59d286ac645137e1b5c2c24ff9a7724cf24b6c4bb10c23fe436b46d19f6a121c7de426f81fe4f1a12dc2030112021c13740b38166096c2c6937a84f3098ca16425b81661634430906d03821b5c5758cc30f661a8434f8269002e006413c86d112da096ca3d858b0aea18bc32d978e92db2bac0e086a104d209e434f886110ce17bcb3146d181662bac0e086a120da330c134858d0f66005c4308baf0fda36d436897410032389c02580150d3e1b5c1fb87df17420f9213cc6150c2251ec13c96628da3163496392c91a96598c30a947a81671aa4bb18cc323e209a46da93832cf614945d780b30da2075c9638bc9120e255c01683a68da359ec9c191f12ec6330c13480b3175e1aa46da8525258e2f2436889572ef20e9c01682fa81671b9c1028285016606e2368d67b23e22ebc3549763198609a46da92c715d64e0c86a86d112da4dfc1f38cd88da31b8466c86d1127e134400c86aa92db5d8c66193830d1633645ee896ca3e31aa4bb18cc321aa59ec292868b01b24dec9fc92e10ae245d46298dd107ce2f742248957120e1344237896d92da48448f884891da147c601b92ed0ea6202cb5491f1243123ae08b94cb11d52ec65d893069457098c51553838d6e549a575c1dd15d537161308dc4a6f7038c06f87b2a6f321845e4967b0bc2178c6ef5373a55207aa663c03d198e541a692cd250c194db6a638d25a84e31ca1a5c34b1a4935462b9856f1aa14d96024940e8c1f070ca4c94728777183c1dd4adda6ca2b729b4c25308d14d9e0c093a69bb30a440494add899a0f3c56e8dd9089d4d961e786b90d8e1334afe4af195e22bba9b1d73326190cd619a802ca26f53b47909141071644da9abc323153e0b24b5e5351957e265c1958a8ca69f16f4128532f9ea61a54799531f90c24c8a98bc28d00593f1e57e8ab714221e2e3c593de99df3f147718fc71f6a3ee47d9803f0b76)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3eec297803d2be62eaca83809f0ede540a248c26122524204233c33d007634321eacf271e463cb42fd8ef107ca4bdc77c826107a9000e10d801d0242000c7968f271e5e3bc479085fb28963b8c1308ef900862e2a18bc5bd25ce4bda10ad39f1f85000e00e81e30436021c0448467024a047c10a821d062e025c017809f092204dc001826119a61b42248d5191a5d119e10d81e3003a085489f903104c2096c7da43178212516c89f903108ce167418b80c32a5a1c6a18bc03d04c23ed210ac109042a516c89c9141219e41ec89f804d10324aeca629122842b000c04e9081210e407483d90890b3a513c1d841e3843600740908125023e021c0448109043e08541f587e303c612cc18b8097005e595c61a809d19b90c5e18b846728b63cb479385fb1e5d119e89c9141071f17ec89f4317862e578c1c7846722ba44e4248916488cf516c8a0907b227e40c4209c04d07cb16745d4438f9e523c842488f30862f0c5c7968ef11e42512c7714317a8b60e3a0f1c2150fc60fac10d801d0242049408f8087011204242098467062e1b2c0f194db09750c5eb01821f2cae00bc04b933907ca0b1415e891b0c2a0b1c130831688cf048400e821507d61f8c233842f2c825af2233d15d1e5245c48b99153227a16ec01f9302882708541f58e2511550f961f2960313860c7a1f2c3c129b215ec30c84bb07c9085610a821b003a0484092811f010e0224084846708263c9a233c11f024a12cc2339161207e452c8aa82612b8636cc7e14467823e04942598467229a458c8209157181a570a233c11f024a12cc084846722a2027c130852f9f7600f466b950688cf047c09284b30242042413084668967087ca8c80b72f41119e25a803d2a0e5484a7791448827087c7968f23186a3cbc77885fb2cae32ac01780b71e490e3e7da95f320f5096e01e9566842b086c00e8121024a047c0848f990826096c843903f229645ec89782150742167c2de95e322fa0e3c34a8819077a1dd4302875922d2127c239425b82420074084811f024a086c209825b1e463be4ae78f2e84b7048400e8109023e049410d841308ce422483e90790bf611745d6907f210a007483c8121052204240d5825b2b46297c211907a88cf048400e8109023e049410d8413013a119c8a690410742017c01d80c319621c643ba8759093e04b4239916a88cf027402688210e4200ec0614413a2c640dc8a38d311e4e458484082130b3a0e8402f809d0b7a00ec0618cb10e321dd43a487590c06119c24f904522b50f5694c8ee2872b16f4981438fa66653ac8be431794e644dc67742a598a24d4a10dc21b0af60a1c9f2421b871e02240438ddd043600740908125023e0a440848287294e4f94ae982a50ade32fc7ef802f012e0e5418b8cf907aa545c5a88413111a430c25a81e51e5212cc79744b59f8a3b8c7db85df1f71104e0848b51004a0a443d990c3226e5de47e28fb31b8217ec33f43d582420e541344317872a022410d8087024a047c0908287294e0a9401793e50af200946ee96b32952007418b81eb163221040cd8dbd02f2220417d913b2a5e219c1ea96730f4e14bc8b743958112086c0438125023e0a1ca5382a5005e574c7ef80251bba5d641308dc12cee0e521ead3ed22590e5610d801d0242047c043808904b644ec1ea83ed198631b41ca43d588662984b7c912c871f0a1c044821b010e049408f94a7054a00bc9f2856f0af619141639759004a5acca54801d1fba0fb49be81d70cae219c670867d0d3e1d149d98a2321990d5e0a2814913fd0076146801c859307bca52401d90c2007212ec2912f150076090825b06ae0c8c3bc8665059218ac32c91f91c4a4d1c0928121050e02240438ddd023e14b429983c903d600743f184232f62411425a963118aa0e3c12e9322803b0c8c8fc86590a5a0f240f58533268e0a1c708842f17b2007429f86591ce10d5e3bc82c90cb204841438089010e37740e0835708664d5c61f4357824202243bc832305924f0c3d984311c4a047c3f1844f024a021c0e0865923f24d1c6ee83d5026e0a947168d212b360d5c29f8f7714ee362a1eac12101121de419182c927861ecc21880871bba0704332862b0cb24d1c01796e10822104c23a858b07aa0e5614883951eee29dc8e0926524ce5cc4922439585221e9c5ea93ed239646c42fd91c885930c8c3bc86650c4638949a3812502420a1c04480871bba047cada8951054a0b2496e86c9005e1b4c2a08e8511fa1f8c690844f24ba596c134927f016e57c42188503072a2d122a0c3230ef24d1c71289510112021c092811f054a4b7409082870c8a19946ee887c872b0a442a08af32cf20e549db879d15e2203426388d9133921f60178f1d04b24e6c89d4779824a04841438089010e3774191811f05220fac1f6877912a20e1432282a5005e3a149be8e110dc25e3431494ad0c5a1a7cb6f826924b609645e8887c9c2344ec70885329e3b3384aca96429d0b10cc9a842af855e19223bcc3231b8213441f683eb098202240438ddd0242049408f825b0ef218ac17d82f72f560984239802f2276464a3bcc3231b820a1c3bc8261187e39c621984fd227614b4325958329a24a149bb92b68ef30c8c6e0826914f20bd4b6f8c3f0ef210bc68d943f00391ade34a8278849f002c02a824f04d64c3218ac6bf0d6e) (ReplayFast.packedGroup 6 0x1c8c271968f23a23aac8e98b1d1c3646fc2fd8df720a2098443a9097233e4cd46168f43084e46aa271c2ed05e6225c0958043075e2d74bbe87b10e461ea43ba92bb090e126410b839f187e334c92b87eb1c76481c70b926309c6488402e8c2d2aa21bcc91c8435012e13842e2842089c712a419b84e309aa444c32e93c92c89334e1d7977d0f524aec3d88723187e099c17682f3112e010cbbe87ab25621ea495d8c551ede5314636c261218131562fd92cb260530fe2d78b5d05e63b7c92a96cf187e54347c14c3f85e649d41768897084e48dc61f80a3867a028c9a74c3f84ca43222d7cc130b5e0b1c17982ed16ba099c0218c3f18aa5df43d487ad0ee24bf46368cd30356127444b8f85025617ec2eb83631c0e4c0a669ccd3093a3d0a669d77d0f621c8c24e8cb7a66a32ae130909698db51a40d5849d1cb9315662a849d236d31560d58c51893a3dba61fd485035612747c14bb9a3320e8402e8cb104c2424a39bc737035e06ac7be47379e8206b48e545af85e61cdc2d782671ea516be39b9337035e2d7417685af21ea3c3487790f71cf643e421385fb0d2a43b42dd85cf1032206c3ba92c5256230b48758bb9086a5d44a9e902a97733e7c13290728b5f1cdc99b81af05e60bb461f8bb9240a4824953905d084e3dc48ed859b04c216ba5dcc737266e0b1c13382611771313610b83bc987f06bc17982ed187e481490492a7084e167413285ae987f06bc34a89e9240629f67a7842723c2216c13290a493d31a543038217035e16744f48b7b23d2109c68091dc93d31a542fd89e92a6d0c5e2fd8217062d1cde1798b5d05da0b1c05d803b03562dec74d90dd231e46448c68111042e04ac30385fb0796410c39b9181062f166c130908b07420c5a39bc7652ea20bf421a8a7c80271cdc391814d2ac6004a606d0e703563c6a605c26121512f565ea81af035a3cfa5eacded23912dae01d8bd4943b044450e4a6996d629a25eccf7d0d2a3dfa5eac0350086392a5dccb211df52eb6ad091be85070a4c1308282975308140dc454b88ae1b6c2a54ba189620fba35bd1db21321adc7a24b7b9e8e06ac8c2461fa402187c719849924d12d8e13090ca96bf06bc0d58f7e96bb0cdc01644b18092019c2588b5b8006022a5a8ce6f093a39da5a2c81f0bad2c8634a85bd18e62064586d2bb0ee22c3242dc33d10b52c363038b0c9383108cb8f47eb9dc2127475c473faa1e149452446758b125dea2b4c041006a398a2a0c9c116bd09ce2ee827288c30ccc2c241a781b20e9a0d2c05d0a81016662586a6805311840d681a7035606940198261212a473c6b18d672392027439f8cc3084646cc8d3811100524d2c96b87190e3610e421b92c50ad2466cbb08ce50cea01648e1473f813a06ac8c68c0b236501663f581730e7e016403e472f80660534398872f0e3a15a4aaf4af3ad721ecc00b801928992bc671692db058124760db92a91add11b62c0846c854b218415245078a0e4d9a011c023123929de0019708838b000c0e244a58a1612924f1c0691b0526fe19189be832f065cb1b45a190c2278a232c5a108c915b61c2856c8dc72e8c59044ed89da4d622c3c6e316c511b62c3846c923b005448e4687a8821a1a539c86116f517a60ed85e894bf0874b5f46218c420b8a42cc51d10b1288e29086a893871bac10596828d931bac36444a583f6132425249c196b611445ae49b98936120c7ba499ba016246e24d8483201923ae1b58acb152e0d9450a488da52249ec0d58f2a90fb000c0484841a7864aaa3bcc29113a51d66148800313a51d0627e84310a0512fe4cd899d134625cc25f89928da717ecad546d1866e0a4a361c1ff27e623aa2e5d3471c4a172a26bc4d72ec11aee01b92812a8a1d3422a8bb88cff10945a087410f6518664ab8b412635177e04f9507196e16ec66385092025150604f8033022206fcadf452f851e00b225dc04b012112d62fd84b3a59633da250c0431c6d124602e95052975119e2f286c288bb16744dc406d846202aca7b806900da35ba1e5c1111a6506fe962877500ba10dc0df83ca8827458ca1c908887cb13445d043d58d7e1b1c4334395a9fe38ba1a5c9c128b254c214ed2bf2a8d0a6e28e81c08437135cb3e41e3a612027ca644089a3ee12249064087808612747858f83072a3dba001d3170005007635d834a8007078c10d801d0242042400187e3010e3cbc86c9041229a017c1d0808904c244c484480c9813a00ec09581ab182e5492044d0411e5e45ec12d8fc4810f000c3f183ed03c6086c00e8121024a047c043808907aa032486990d7204e43442fd952107ca3e8c97b826120e103261ea810909220a6c10c828d04c2313420980c920fa44946cd804c8193032414e4413a10e119c89740c9852204242fd845d0826032483c8bad07ca42142eb84230d1619fa14ed03f2b9e407214dc217021212cc1d084a1013a0a6c81f8f870bf6166c0f2803d062e0a74686429b813a0e8402f84131f8600f40f28cb105363432209c5fb082512ce8a590331f6e17ec2ce95112a0d128608484a1015640fc80e903b0bf6087422e9035016e00bc09b847d2071128608484b3210e3f0c8b8821d2f3235040f28229012e1d340178775026e12848b444b3aa4231dc7df8f95096a087405b802f026e11f47de4491a06e45848a3805f0922)) (q (ReplayFast.packedGroup 6 0x483c1d0805d04c232c485a405782de05a4095821700760e8c04f80130182205c38c87710de60b645fd805b00ae0dec19f81cd0efa1f66186863b0b650296051810d16ba0bb40528f1b1cb63df47b682170c0e108c3a4cf610e923d641f384951ef11d2602e859b086e30bc13085bf1e1102964638b5d05da1d242118f171ed2029472b4749814611c434a8b5d05da1f647288e4f1c8a17ec1d185bb042e181c2e788190e9216742cd84950912390c7268e551856394a3ecc0a308e21a5446382ed0fb23c4c7ae885b25591f6605184710d2a043417685fb014a3c443a1c5bb0b9e20643ba8c2d1e1e0f9c24a8f14814b11c405182c70646029434a84950bf6175c41088230fb21e5c22f959906e911c6051810d16ba11c47248f411e7e1c6e79e84231e723cdc98588190eea30b424a8f3507ce3cea238c0a3021a2d7423891cb1d52108c8da91a90222031404f84e3892a1c640df91c507ce4672238cb5d08e2108c75291c9236254342fd871b0e464ac441185ad0ac253aa238c03b021a2d7417682c708e246cc8728ea7234e0444095809f0e5e03040b98719238606fc1f3919a88e3028c01d810d16ba0bb416384710e860f9c6d0881f0bf63a8486f91a1232a085c095860709c5207e1308b810ba6353c410474380762d7475191af23461a5e2f585678222594a238c49501450326064847089c716ec04f859b00261d1a238cf33231a463c5ae8e9b16d60434236c3f3230a17ec0888d332086574c135934904c2422a064cb5d16d6028c08682ed058e03247868f4f1c963d4461e8f4d09123d2424a8f4b085e0fcc7a384a90bf60294694952b1a6600842bd95f91de503265ae80a3021a0324902842f07f20fcc097848923ee1384254941f08de34a42c08027084211046eb40c996ba028c17682c701923adc58e91ea88cf16ec04f933304cb509c68b40c996ba2dac051869526da1224097810d085e0fe41f9843316a23ac4737910709c212a4220941f1bad028e17682f3112e099401a80a304ce03248c8920d1ea606ac2b340c985e60994133977d0f621c8c0648f4306e732dc8db40c9858e0bcc1768897042e04ac13282672efa1ec40648723073e00d41b981ab002602745b1950d08e10dcebbe87ab256200d47c28c551edd032639191d11f0606aca86925481470bcc05180c904ce3e12064c2f30146495c17980a323a606ac13282ed112e04ac08682c702221cbc0b9926d07ce48841d0805d01922d8a051c26505da0bcc44b810d06e6119c0d5826716be3e0c2118f6f1ec617ec2368ef72a7a203c95d826101463c2a236c2f31ec63dbc2c8805105da225c985881925761dd40518c2d1e163d6c1f380712ba61d941df8d9904aa11b452f446784ce0bcc8e8837304ca00d45ae8f43035a473421191b7188e46ac2fd965286e70bcc1b982671e86099401a82ed112e04ac0868b5d058e311c3978173238e0f9c8cf83a100ba32c4655437384ce138c132803505da0bcc44b826106e6108c7bf8d75218d0dce1b9846709c6099401a82ed05e6225c13085af0d2e04446ba9653216d1a5e7858bd925ee108c40c8f632576028a1b9c46704ca00d417682f3112e0b1c13085af0bae208441187210f2e54341b9833d1e15119e132803505da0bcc44b82610b5e17ec2338f828b5f3dbc6ba90c089c70bcc27e86990d52099c0e08a1488e33dbc6ba8c6c84cb0bcc5ae8ee11d560bb444b82671cba00ec0d58470821b2d7417985af021a099427182671cb9138e1798b5d1dc23aac1768897007611c66ba82611ced0996179810d09c6099460991ee84cb0994271810d05e6304c90544679aea4322132cc1305e616bc271810d08ce099490685fb08e2043427182f3241a464401a82ed112e16bc0718f530acf35d4605447185e6294c14889150222099c9974467acf65d8c5e48c1314a617ec9064265821a138c2d78b5d05e629548fd89550222304c0718f52821b304c086411382e62752086cb5d09c629f4086869708ce46142fd811323f611c499b411389c646142d78a53266e0a440888914821b119c27182ed0d2a334c08690ef093647a421391dd10b6099484e410d89360bb427182c70b5e29f42338cd3021a43d434a82f3092a2d840718a54821b17ec34a86071689029609585fb0d2a00d4086811319ae05340b48077014a203c40c8c5b2a6d0296303812b042e1a543b882d906f60cf419f8743014a207c2e740a58ace16ec05286f299af181c34a87351072189a669c4670d2a16bc179843309fa12545b08ad896a300d434a936d1466098484e4a338bf65b6ca86469788ce29f42718b5d05da0bcc6098e9b1d5e39ec34a85fb0bae20643b882d9067a09845a844679826138c519918f0d2e1a2c17984950112119c19b819904c20d42233c4e305e62d748f6920723f6148c19b8467129e0984149833308d1119e8f691ff025e4a2423384f69467138c2d78b5d05da0bcc60991ed1d7243e424491f7093612549038a3316c229548fd8955022209947a84b6186465d8c2908a51066e566451e4a33a31e429c1a8833d14665d8c5b04a7d89c629f4609920894fb138c5ae8a7d18263ada61fc2611ce929f627185af05da0b1c24d8c132406463487b91eb0d2a29f458ed0f70c0e1a54a868875998a1c7a271c49d05e6010c1d78b5d2efa12643d487b10eea) (q (ReplayFast.packedGroup 6 0x28e30a8d5a81130a444d040878d2a072a02bc267054e015c052810f0226021c06182f3093a12548ff8307035600d409582171bb6022418b815b23b6028c25491e3074647b41df811120ba030402d958e82b70b1c183849d1bb6022418b8489241212546cb8d93035600d409582170742017424887030dee1bfc3bb87b50e662fec16c9551029a47b49aa815b067e10ec0b78716862f2e1404f810d23c50c1e24e8f50854f0bcc06180a5010e044c02b82c7054e0c1c24e84951e950c1e34a81ab04f2119c24e84950c3e1dcc8ef810d21410a9e08980870d2a0bcc06180a500ae0b1c1538307035609e4233849d23ea5b3c852810d23c10c1e24e8f4e854f044c0438695018602940878057058e0984153849d1df60cf42de8b0d078e20642e885fb16f50a9e34a8035025606ac2448279093a126c84f90a3054e119c84d42a78c0e085c27080a30d6e0a9c24f8d2908de009c2c0841e854f166c1d084912976025c3da874b083d028e25480a2810f044c087805705e6021c1338cc31f0a06ac9068e3924ad021e13382610186044c0878035014a0bcc0438f532da642a2043c2f3022609840878035014a021c0d585af143a0ec2043c26105e6021a0cec28d16e9044e08982f3033a099c7a1419d85e6044c0619191021e20dc3d8872306e5044e061849d231a015c052810f0226030c0ce849d0c0e00d41798495231246142fd83cb20860c5c15391812316574c13584892692461c84584a9021a0efa0cec0c303390bb61359348854f13f434986a915c5044e02b8cc3093a4cda087cb5d021e015c1798cc30fd5043e02b8cc305e62d74a3480a500ae2d74163810f02261a5424e82671986392c0d58279093639bc75a810d08ce3ab20e5c33d078d044e087805716ba0bcc1338e5d0356330c75d84a11cee12644a58edb013e0434762410f85e62d740618ed4821b1384ab540a585da0bcc44b8057014a12746618897093643d2052c2ed00ae02940868cc321f1043605282ed05e6225c02b8b5d021a330c87b8e7b21ba43bc2fd810f07e6044c876846704ce3c32089ccc321ba098483985bd0ba22084390933509123c3487880ad080d043e17682f3112e029402b8cc321ba1a5487790f70bf62e745cd967b17910436052810d05da015c66190f2821b0bb40528057021a330c86e410d85da2d7402b80a5021a330c73d410d85da0bcc44b869516ba0434061c051018504361fc8dd10225030e02b92c2814b0bb4179849d112d028e6948027080d015e009849d0145004e009849b014500a68c784292395004e13380a316ba004c02b8e59014a3cfc0148489237902965ea80a305da06ac7a78f19014a3e0202bc013014604345ae82ed00ae030c0d58695021e072c21182a71e26391478885fb0e850a9e0d580a3021a0b1c15383e704c22c8424a8f02854f028c303869503560b1c59082a704c23bf2153c3a10b3631342dd82611dfd072e34a81ab1e2e181c24a8f7719ca3d5c1d0859b26be0984782410f83562d741768f0d00ae028c08689e907e63bcc19987648187004c02b810d16ba030c5b58e9b08da3cca061c0a3021a2d74061871b1c91030e051810d16ba0bb4061810f1d4a108c74f410f821e04440e5842304c22e0484694eb0413509c99a41cb8076438c09581cb07ce2ee20e5c4951eed043e8d884232341030e01d810f07ce1254061410f8b760e8c0878e791d423a7410b860725e5043e04f85bb074600ec06490df232a085c0958607245903262fd8566818746bc34b8ea280af028c0868b5d0e6e015c8c78f411d52108c01d92a32352044404f84e30185015e05182ed181a181c10b8737021a2d7495381ab08463db43a48e5a8027032423880a305da004c02b8f191f023dec052c69508463d7c42d82611e0d015e0868b5d05da0b1c01d80571dba494c937911d0222108c095872f246a05cc04f926b01820f9c38c81bf243d015e05182ed058e119c02b80a503961c7c405810e8397028c34a803b26da2d74a868c3e821f1a543038626814b4464211910280af489c211924c802711c4051810d16ba0bb41638323014a00ec009869508ce015c5198209042e04ac30383c7067e0d0424a837b0802004404c83bd021e0dd42dc81cb060e189c41882a68b730b1c0518607198a1ee21bac5f916890c1e34a83c706f60cfc303812b0d6218ec18387070c4e1e6c41c883b10661cd43cb92b1029a0dd443685ac821f05bc087872e839700ec37981cb02d220240a687a50e621e4c1cb8374877b165c2dc83bc8de71f3c95a955101fa0f9c45c4401858e028c34a860710ea345a104d1090846440202bc4670d2a00ec02b86070412189a1e3c79105b1082641c883b106a1c843cb92fd018e03141ba85d701321b742fd93aa80af3a042118e7c8027028c0868b5d05da004c7418ed908463b0c04f80570e321dd43b892c505b22fec104849507ce3b5a104cecf07ee3afc260859b086e0f1c104840080af00ec0634013918a00ec051810d05da0b1c02b910d249e085c0958607084648a41d1809f0026125492483e7242e166c3a385bf04c242fa02bc03b01460434176811100ae446c2119105013e030438c81bf21fa0f9c24a911480af044401d80a3021a0b1c191812b0e5e05cc02b86f30846499c1f3921d074201741308cb121891bce088922f07ce) (ReplayFast.packedGroup 6 0xf5470e85b90aba073c0e98095084235fcb6f849110d6263c44689ff140628141ac90cc8d9b288c32d8de68bab175463985bb216116ae9e7928080b350ac2d58058834b45948ac81a5229d1b2e290858d0d511b16b8180371a711af60ec84b48ceb3bb40d58fd68027004c33a46b7802624721e0c01307810f5600983d48d63004c45346a580262582000c01300011a5e0098962803b004c00e46938026486a347c01325a51a0e0098d88896f004c25b46698026201a057c013015d18ee00989b689db004c2764627802635ba30fc01326b105e600981788c23004cbc846078026595a2e2c0130b8917c600997568ba3004c82245c180262f0a2dcc0130b8116be00986828b4f004caef4589802635722bac0132659159e0098e188a8b004c6f045438026375a27cc013183d138e00989b2896b004c4fa44a180261f7a248c01310cd11c6009893e88db004c3a2443b80261bea20fc0130c21101e00986cc8803004c3474137802604da1fec0130b110f2e0098544878f004c2a141eb802607aa1dec27d2dd10e8e009937287430a5431182f8872b004c5e880270cd10e2e0098b1904bd0e1e0fc88de870b574cb5b8db887070a44b4d438182ea3b2211fc5a7047d07ee1fe950e83df07ec0fb81ef12b6149448b40df8026081406f8c5686eb068c98c897f13550dce00c82b52ce90d0600984a911650c5ebd99242860f015c6a8822e85f30be402b82f685e7015c9dd42eb896a5054a8342a7a5d620aa14ec9b506d225d210bc0032d21079e2ce829c83bb40849a0905283ab4cfc13441a98be20a4a097c205067102ae4b9814b1319004e35e86cf025e06a405580131fe6374a009c12f00261b2c35e9448815707540ee81bd002602ac0d4812f07061af41c286cb0702085ca2494dd0b1a0a9c9558c5d003218bc31482c512a233ec63b8d4103ce2fd210bc2eb0156327c009812f07061af41c286cb289253743178c11042e18a415f42eb87060e049428d5e854f1af442a40ab8352304c0974013835204bc1d780ab04da004c99f40ab835204bc17582f3297232a41838c2717ce00d46528be70156323c15392ae860f04bc0d48d2c85e70bcc1759543025e06a42c68383070e52e4aec804117e22f8416a92ed0eaa1c841838bef2a2e0c5a183c09d1a2e2fe2179c2eb025e16340d495d900ea38a210bc12f0b1a06a4aec87ed05e656b43aa8721006e0e0c1c381e71a2a30cc0d694c7198e336ca8b8d0a83cf56b43a792b1015616740d4812f0b1a57640f38c5f2a6e31220f3c12b05aa04bc0d4858d25560064aec80ab00b61b140ee88b703ce371c27c8e27090636fa0f3d5ad0e9e4ac43aa8721006e079c25a821685e700dc055821307060e1c68c8c5905aa04ac976874d0eaa1cd439082f31c3e06b4a63814d26de33c4a8b8dca85e704bc2118de91c5e0e2c6e542eb86820bac1c082f3005a3082179ce3b1c6a56b43a792b101561674a9b8df085d70d0418382eb05e6305401b8e2f072a4a040d4812f0d561d4497e87550e4204bc2ea86931c3e10a42118c591bd232e46e542eb81560d04175969686830bcc1a081a9025e32bc7f9849b193d0d066138ca501562f9c6548c8f067f00cc5ef4307a8b204bc025804f1a79079e1c183872a2e378c67341a9825e0cfc13381a9191e0d0405581d503ba32942ce8307195217eca9b82631026079c63d8c6f25fa23842de85d1146232ba183c33f04ce06a41838be7015632942ce803500b6323c084807f0e2a205ca9b8ca886830cfc1638267035252cc1a08c7683530dcc1639459060e01040559531021206a4b558c1486e70cfc1b9812f0d8a1af46b48cec86e70cfca2c8385070252cca98895101b223ac6914341870a0e041d6433f8d9e1af46e98307a8b2000ca9842178156016c62f86f91951079e055859d2a6e205c409875725fa088c9858c88831b108c579412f825e0c1c10b81e71aca38bc60a8039031a099c130954b18b233c4b698d18831b04bc055818d17ee37a20f3c12f060e085c0f3833e862f2f9c5fc831718090cfe0978c0101561674a3e41e7aa96079c02b94b283cf0984133834104c20cfc5fa81e70212318219fc0ab27222fbc5fc837317e1085e183812f042e552c684833e86e70cf41b9433f84c2099c19f8cf118b235947178d19007e5b4a19fc1d503ba099c0dc8261068200fc19f83751ad616f49818d5486eb0e0c1c083751a3a06ac9b6868b25090dd619e83732da635121b9c0ab07060e14640434181560e0c1c28c39186630c461a82ff067a2a6219fc0ab070a337c66d8cdd05fe06ac5004217825e085ca8e8c7a842f06341c38383017609a4a8b842f042d0c5e0d58cc6860f0c1c627818d0d7a1b14352838304ce098461c8c3318be3194a678c30860f04bc1c18387060e545c1308317195238ec5cf8d6a862f04bc01f951d191231ec6ca8cae860f0c1c17994dc860f02ec134812f0d7a1b143528307062e00fc1c1838103ce33c471a8d650d2a4db40d1928483cf00fc05582310d9e079c1c08df70bea0a0a18bc6bd0d8a1a941c183811ad633d404e92850346252a183c0bb26210bce1c0802c85b304ac0a642a79c46323a10bc38115d65be20e5c44f123105be34f86a10ae9056e2548d1e822713441fb410f8dd24f8a061cb9913921324b7640c180ae4cfa052c0ff0895)))) (q (q (ReplayFast.packedGroup 6 0x2af413f937683bb26441948a98835b007c4b8419b95162b641b38abc81570d5c055413da9721992035c3e100d6058c0d6405990c204f4b1a85e100b104e68da8fcf1e7227cc8d0405989da187c2388c87095613c2029cd0500a628141af8aaa80a70d948044031851a0bbc31683390622014c0188019027208bc271826880630bbc0298db70c2a18b43298339061e196c7c9831105fa0164370802d043e1a2caca833b0cfa0d54ac183c70d4e073c0ed819b03ba16dc018949101ba492a018c269045e00c41fc84972862328c4268eb305ae41620eecd4b262a3e4c17e868b2dfe0fd44a3803103ba50c429082b483bb328c2ea881910424aec3d783b11d66077416bc1e723f90ad659481491391014e17786150c5a0ce418782870dc20164016821f04c217c4131858b00a60ad4aca867d1aae1284b2f42b5804e0ad412f405985de1b8432d833900b20c4c177858d05220c8c30a821f25561fb400c80952b2a19f41e38d4b2d4e13f4b62405985de4cfc2c6861500b2073c0ed8179003a0d1cb5382cfa5be09a202cc30f06220c4c177933f005a138c02c83c704d25b2416b40598b1a185410f86c10d3e19ec33e8c4b00b20b0c1e88019004e3274218929e82cb4a54b9d413381da1b0a097c8611995041e94f80191a3d037e06f865b0011037e06f942d04c61b8497a80df28f659f4317862915e25084293942d1b6a064c33e88610c5a149434581a3175256bc004854505ae00b46bf8ccb09420eec1fc810681bf037c0044107a86204ba06fc1070166037c32d86e125ea2184314862d0a4a1a2c0d181c120da1a7c2a28d7f19965bdc0979317074d04be4ab92491ece488c8f891e6820f037c32d86530dc24bd443086290c5a18bc29280bb01b2038c1338c41020e059419c94cd050a57ac5928a3e820f033432986e125ea038c3088263188218bc316826701b2037c32d88610c521494b9181070d4e15140db8d7f0bde255c1ca8132820f1b8497a97230c5e18b413380e304c6310406f865b10c2149434f8c4b025e041c4e894cd059e57ac592423d87f22b32097c6c101b20a1419c823d1b0228aa06fc52501be14fa083c10718820a4a083c69f2701037e32d86530dc24bd443086290c5a18bc0b28339025e037c6bf85ef2c2258e41eb828d26fa041cafa896c81bf196c31486e125ea194cb08862f0c5a21840b2812f06720f1c1e5869f07b20f6c146828526fa041c2d380df22650596b0881650c9e4b6c2f7967d078e21ac1904299825a4b6207ec0fd05311a3607e868c8a7b03f43f3453b81fa35da29cc0fd1089073607e81cc8a6f03f4383448581fa1aca240c0fd100911ae07e88028773012c94f42d78be2399a169d15f22f217ec8bb42258e1a234c06941ad8c4e53da07ec225117203f416b83b9035a0b4c027826f87ce500a07ec46b04de03f44658487117e12a4239889f05aa53b2235c26703590b5e07e826f89260ee40d682d329c2123c4674225844a1dd43d4826f077206b4a74871484df06b4169858d11a232cc93c87b7118a0b5c4614225996623420d6c1ad044a12644674225835a089424980fc844b234411288b905a609bc45f88c7035a184c254952b08d5089646381ad007e0892235ccd5118509be24381ac84530b9411441ad918e0b4c1dc826f08d6233c0d684810fda231c46781ad090214f429d84850a6e298c2668d4c8a6f231c46781ad0a762b7452c4485835a0b4c2c6853d0a7614dc5338a6f079e22e44c287b30096014446a88cb0dfe05243de87572e051206169858d0a7a14e429d853709020ed4b9b8a67111229c453784091c12517a240c53d0a7214dc5258a511b4a293a235c4810846230c71587c70eae11ac6099507119511ae29e8537090a11ac53381ab113511ae21182d30b1a1c5c1e7844908d621843098d4a8e2f14ec29b88e8890b14e429d8515090a2b744f58a6c890b14f429c8a6489030b4c2c6853d253e1c643f680190036012c07e88d502e611f445f8613031a347c4fb89d684df0b4c2c6853d0a6e0704137929f0e321fb400c801b009603f446a817308fa22fc309818d1c4e347c5a089f713c909be169858d0a7a14e429d85371b3a108c28e8523076a23dc5e68bd3193609bca4a89f685af1f0cbc142d391760b4c24e83b885a722ec16988c705ae013c2148b7f0d56232c468853d092a03f45ee83e711aa22e465d8e3c88f704844ec42d7919e126c45d42d391760b4c24d88ce85a722ec462847b117e0b4c4658485077212044618dbb113e0b5ca76448588f622fc0c6848111850b4e45d88c508f622fc29e889b0d2a33fc4618dbb113e0b4c59082611145120629e871688f712141dc871b11861204467871f08f603f238fc4230e311c6e24283b90a7a553c3e087b508f61c5c07e88cb182623441f38cb311711c665ee8cc311a20edc46a88cb07ce56b43dd88b88e2f553c3e387572ed508961d8822519651c5613388ca8dff14f429d976c8df70be417d833307810a6614c866d0efd1be615089508def19146d146f38dd658ea367c61702f11b36a8e8e5e837f027c0df446f999211ba0dcc2632e6a06e2365c6c11b564b1a1eac0331ae90d660fe9724841b1e94b9440d78006035a04aca230c5e51e451186cb10c21494290820d0dca515431495d918264aac00b80192b2a1b345848d1f1bce) (ReplayFast.packedGroup 6 0x1e0c7800722dd063e895917304663efc34c804104663efc0c78263210645cc2de85aa800f067c0c7800725bd067e97f818f84663efc0cf8e911e5200f4895917322e20b140c7915d0bf609941888090858b08cc7df8f29007a067c74882e3058a0fa43e2431184663efc0cf8e9100960b9426542e3833e024c74842c5a2e245cc1198fbf229255a48ae429f8356252a132c2331f7e45c40cf8e9100ce019483095c8846745748b8826704c245cc7949083191644aa0dbc09d04ca4bda0cfd171053e063c8b98233207601d48ae83f907ee17ec0db8f29006604440649153033e271c4ae41b784ce45cc8ae8075053e0fe40038fbf05d656b4794875125fa4c2c0db429fa2e6001c8ae829f1f7e00dc17595ad1e521d543a887af25fa0ec4985913d1676454a14fc29f182644f214fd173007220dc3d6826704c23ca48418b0b225508ce2ce915d04663efc01b92810e9e4ac4a9b9172846745741339173067e3ca20dbd27922a5067e21188db22dd063e0c7800307ee000c7488109050e099cae98fbf2a8a40ea0c7c0031d223ca40199171021245741fb82872ba645cc957903a827f11840b0829f027733a4b4840bd93ce2412056c03b1ac2053405e8dea814f04841a5402b814e06dc28980cd28a204ec06680ad009e06dc4308cc3014e4a7c1db94d7033e15c43549175027e10ec0c7802f014a01cc01582c50e4e08ca162c293280a08ceb508c83176904fe0e9820708960be4b3e96a123e504ee06680ad036e04ec66180a7009e4a7c1db94d7033e15bc2b889e322ea112c09f820705f25aecb3e8243021e0b1209fc617027d06de06c80a6827f558417c413b809e2f74661929f05f6067a054c2bd0c3a0b02053ccc3009e02a407280a707da4b92054c121014f029c027929f0275029e0538121027e06da053c04f04c60edc47080e5014e4fe4a6b8bdd253e2dbc2b980ad019a1aa405484d30a062ed44ab828f041d02a6aa4847501ca029c054863b04660d5493f92890aba0b164ab91f2836f0b1c06680ad076e04245df80ad076e22d41488a57028a277a0cfc0ad27f20edc0cf811308dd067e06691f3015a535c2b8917527f2033409d8d8116de15cc1db81b7027e5de4148819e836f3604a2889390d9e048c103819e8353120c24d926082f3120c24d926282770334056813b27f20edc8f9899b1da605e4269899b006e1aa4a6b857122ea140c976874d0ea21dd497e81a9058a06dc24491ba858b48c490e8c2d24dd06de34a8b3c835349cc919930b24e105e635484d30a06169a09dd4d70ae611bc23a84ad2a9204ec27140cd815a4fe406684d30a5504fe26993f8819b4fe405684d3016614a2056c17901b206a40bc851925c2013c94f8cc327f20edc05680cd027e067eb50943d2b9904fe0f08263027e067c144943d0d4a0084089935c833f098c09f9583120e147c28c84fd0176044c7f4847305f228fc1428a86827f560c483851f0a321304aac928901ce13f405d8d731fd20c8c09f828525a22f3c2a58dae827f13f405d86d1147d033602781a9015a029c0bc82632b06147c0da851925be15dc2b892e1253e330c1db8dab083a0634222813f019a0afc614854313a2075cba682e31fd103362a182fa815b02b40d48cc302f2013c94f92e1036e098cac1862704661adc96f85772ab2067c066423385f60be43038311058903360668c09067235ca056c31d03524b7c2b883b7015a10749458232863b06a40bc8627009e098cac18519036e4b7c2bb857125c24a7c66184fd01760edc0cf80ad083a30241478285089e0f04b0e8939147d067e0d492e102f21adc02782632b0614640db929f198613f49fc8b6f2ab21ad49448957120e067c17c83310781067e05d8285147d05e60d492df0aee4b84027929f27f205e4a7b80e511c20f24053819f0746134c1d4419f8aae14ccb3d93831bf2083a0bcc04f03524b7c2bb85710ade4b8494f8cc3076e0424148811d024613cc27781d90bd234fc27284eb033e0a1c14689dd04862c6cb5d81791272150c18e8527270657c4a9944ef83524b84271804f04c64b7c2bb929f1986048c08e80cb2b0630241e084ee89e7048c08e860709df24e417c85f283534fe413182672b0606a408e812301b2032c146804f076e535c94f85710ae61aa427784f50aba1ad435c84f3089e107227ac6fb2be205e46ea888289df15cc08985d08353218413393f9009e0edc0d4945f09ea53dc0729549079255d470280a72762186c944929f26ba0e8c266820f12ae0e6448382fb09de2ed227ad3f9076e06a4a2f8267009e13d4b1389ed27ba4a2494f8957120e044c5da90171f4d06a61db80ad11c2303c6c081bd040a49e42b8841d17624a2c0d44509972e29242848b9c8b4f0b9482f454580820b9468342138426518a1dbc3e7076d149e16186f88a0340f47e096ab1d2513c623982f889db5af49a644aba5361dc464a947488e313e40ca866884af095c1494459885e282221bcf272102547c89c43ff98ce4bda1fac5bb0faa1f0c97e845907fe14042e743e184322f8a1edcc2d086e22643db43d98b7e1b4a1e5c4c10cc90e5629b873886cb0d9416f898086cb399472f435f8e7a4f821abc1112a0e1bf43aa800b1c7d0d1e0ab961686271a7c35083c685af2a24acc8a92838711ccb0181c2856b05bc670421f95aa)) (q (ReplayFast.packedGroup 6 0x95c7c2803b18261674a3e920c853f017c14f84bb0a4d0a7e020806520de019c910829f22fe0b7c2cf950b24e90a7e6ac805f882a0fb4906805f2036098413390cb23a63e1404e829e882b49b420a84932419105602f901b0182199202fc05f22fe1054906845d85be53b220ac05f22fe000c3ee922124ea52c440b875713e1017e00188610a4e017c20a906e80bf49d400187dd2442017c92b83ed008200b499391d305ca11749768e312a05149e8e98ff72419147e6c88d8e8a37142c53543df87ba0f7c2bd8c228a3305cca8444a78c461992183c057060e00548c14317862e5b7a0dec205032a06f220ad36b188a012c032802e843f0e6c0164217a7be57dc9eb41c585220a340e28a1301122b2410b851915fd085e5648a132bc24e240a496b11b522a520e2c0dd051a13f422884150a36129c0e28995043e5c3c0a4867d1b0e2a2a0e2c0dd051a000c10b93d90a3e13040e284c91331147e148864714162b044cc938f029256645588a8f2c1e2a82253c6db051a596c29f854f0ff21fd440087e10fca1e9429384a70a3e2b9c57285031331149e5038ad3132a140c568451f81f60a3400193d9094e149c43084470a3d149e4c98ac50a062b0a28fcb010a3e2ad455985031321147e33e86851ccd129e50289732b320c8c1958dc113fd105614684fd0a5a1054253851f0812340a28fcaed14162b044cc851986d25202253d645043d105636d828d2cb614fc2a787f910021f843d284a708121052253caed17da282a20ac0dd051a10545938ba7078a29dc36386c127b25a4427d847311ce0c8494293c1094d144e41e945304e1140e28386ad068d14061739116861b00ac1f941a59e62069474c413182620c3225bc617096d0ba61748896841b1a6c106884a89eb00cc0b881ab2a821c4438787330e3a300a262d02f225e3a1c898833f2251033621480cc868f13141a344f383a21af2277c45729cd111e2b784468783010c1e041ad802a06b21b9c02706e5008e010802289d7218459144e5858e1892271c04f0cfd1216191898e888f15ec65f441588123f8a1f8cfc91a6a3f5a10ac2151f89058e0b183f1297e065427e844687e3151c0fd8faf0bca2f242858b9c82c713fc5cb415f800603ec9e2815f02c604ea1ddc3fd0121075e31186d503ae1a32136c1930556210a0ebc6350cbd069e641969c803712140eb801b09a65cdc33386eb16125c5c48f8665268e38949e18ca7077614c4430863f0d62073c94f84fb002a1054707401b84da075c2428cc3058e0fc43328e252786329c1dd929f2aca0fa400d95cd02120a340d3848d0a66298409f8a9f0a010fc61db83f08997074c97d43f184da121445783f11bde5594ae68db92d350fc62c6862b10d25734705969a84db075c13684d307e109b60eb848527860eec1f4826c87e3121466182c7098200ac1db8dc119060fc429985292e86506cb4e96d5251a2a7a1f8d001249a0fc4b049212895b2ef4b4d4485932e0524546426d84ca265a0ebc7ed04da075a23cc1fb1b723eba0ebc1d705f62a3223ac159267511be3758d9e88c3588c3b541dd83ba2aaa222c3b307dd01162228045007a3d1a222cd471fc110ee32184d110c258c4033802e814b218405243f58dd6370a1f8d001007a3da21f0cdb90eb10f262c68615025d0f06020803b1dcd0ea62cd947c8703179c2f185e52cde59620f5d6b70c01059e0fe832e816334fc30880b102ce07aa1a5c645268e5952197c6d908f22362167d5d32dae113a12bc121012507068eb8ad882734c5c289408b8fe2206a042c59b2aa900160028267000a164409c83e907da012c04291af232e470c8e28f3b01160f0cade91a281173cec01d91c50bd63ddc1ff8261212102160028cc304ae04e41f483ed0006012c4308381059e070421886651c4a0f846e08d4d058a022c9b582cb00c633cc9918c43081e347c9f68084859f00141c0804b059e0cbc09c83ed264e095c00182c526d609841498e2518490cbe12b83e0859f095c1c0800507c221840258257000a16441e1834b04c204e41f4838105ee0b3c6d082c7000601d449691b52366354c8ca91291e72468486f9075211e2e042cd81750076544c2d983f10c1618244078815102e17e42fb848525761c84384929328ce55743f4832e87472f6c3714381a67e00121a5c0050b224eec002825702720fb41788664859f053c22586130c2a4bba002c00504af04e41f6825701820fa4001804b01164dac016806318860a3c29f82ce86631094607431180960242171c06501210b3e8d788612b9a24b405284252cc9095e993802c810b46c400193611231001609c83e907da000c025808b00c6019400286650b1a0b1c430862b1c4a55941658c430622162c29f8d432e6e095c16740058272000c025808b00ca018c9b583e907da199494f80851c4a161417196690a7e0012188d06123862f047e942cb9c4a2122002c007235e41248cb91c3238a3f4c87083112a7255a416582ff0aca203c0028d8c863b102c0a74311a35e465c8e194f923890b8e3758de7083e356a09cc7e32972304c09c8d5903ae0bec2f941398126012c60994b90d565bf409088610382349c21180a50eb2241c09c42cda19a0b7c1668fa481232d6c04842c580924dc4032887c84cb3b241c0878e846716144a8419f8d9615d20c7c3f50f6d) (q (ReplayFast.packedGroup 6 0xd3a11bc1091eda1c1485f4211a11e380c78041f180865df43d887230e0a3ce207cc435283207ec07c8b0483db00b4b6c41ddace22c7a0edc419083615c488841cb932e06e60a28a08836328dc1ae81dc834b415c799416b988614fa08bd1b30d2a4952086d1290d2a0692078c263215d031e7688ec70c0a1402038c06500e20fda056cecf2baa3a82050c1ab1f9d027e14f8979058502667508e731da2394401d81ab0395021e187839907362d32042d565079255da03dc04b05c5004604391eb00f642747f08263230a3d1ca83874d0eaa4a6c390801104d609d482a859d046e002c68b4011a3da021c7f0807b213a098c7a395070ea61e543aa8721230a35ec04f842f2a2e0cec042869116f60b9468b80c506da002c00780110132026c1c481fd015a05ac0e685370f461c940788396810b01ec84e8263013e10bca8b833b01422dec04240a1810e3f8403d909d04c602847a3409f810e3f8403d909d04c63d1c04f80a196f657ba04fc07b213a027c8ee9517067655ac8f680871fc2098c7a395070ea24bf48c282110142175c952808503622b8c541851708ea2b7a042c109010e3f8403d909d04c63d1ca8387530f2a4614042941d06e1028603d909d013e4774a8b85c923da021c7f082631e8e541c3aa8721008a46146bd86950d3247bc8f4810d1c2647940508a09018e002c0078099013606e45f282e5015a11f40f6816b23ce14dc32d8725227203c6a4d8118814301ec84e826316f5027e8f680871fc201ec84e82631e8e541c3a692c5008a16ec2ef809f198e10142d586f523d10216043807b213a098c0228fe123d64a043a792b10bea3d1c25991ec80f747b40ed85bd010e3f8402080851d5e0a6489c82df0aea4bb43a687550ea61d4495d87350e261e1497e94c304a20934005800f01e2028403d814d03e214f408b87252626174c139830106590a660428eaf010e3f84ad687550e26076c2de874d25760944005836f23ce1d4497e91852666196c8f7408583b6021c7f08041230a0b94976874d2576530c7a38047010a09e60338090810b021c7f080410109076e0438fe103b647bc13c913905c2088c3a892fd0b7a4ccc8c2427983b647bc13c833b09124794427833329b1076e13c833b010e3f8430a91eb0082076c89c82ef2bb60b0c15f90550032008417e92810e9a4a6caa380911d5d076e0438fe113e21d4497e91850c1a47ac0ed8f470532021c7f0827906760b7c0ed8f4713e21d4c3c2832323ca536420b82fd065a1fcc2ba4299810e3f844f8874f25620b7c14c85750fe64a5c82a4279a1de0cf48c241db810e092cae5416b82d605a489c802d1d5d021e13382611e8e47b48c2909d00762dec04391ef03971a549b64087810e43bc17886150b1e099c5bd8f470076098484e91ed1ada0ceca5b82c2810f099c5bd8f470076098484e918523da0b44a62833d010e04ac13c87690ece47bcabc868b0e6a1c043ca858f0c0618cc16c82a306da015c1949138810b475404291ea812b164417980952956199204ad4ad0c5e099c2c880512556000c622936b05e652bc0ed809504c20b14a7d8cc3043238943159565059610ec2c582830b96103cba183c327da14fc7bb81cb2489025613082c50b2201449558003295e0bcc10c9327012a076c7128505050502566618095295e5cb499385910a9e4d0c319459f93460d9c4c642bda9b238b415e43df87ce0f7a174c6df05a20ba2193d063091241a2192c325143e25d41948a1a864b0c9c4bd832512ed0c9e1958327145d095612a8c248aef007c00b8090886f068405341d1886e3c9c0d5912882bb07440f0815d1f5515d60b88eae8aaf00f467145438aae150a113c22725d9159626996ac8abb079c41e455b89a623742ad44dd80ae09a226cc2932d6e2f2210bc21709ba136434e45599f9e3a8482391b3006e016c5d5454fabe200121efc4a907bd152e24993248a870e64107452b81be5d8c566430d861a0fda282c6ef09a62ffc30083332b2d12d622a885289572b3c494845515ad0b3e1208069059d1126068843087270bfc25587808697163c178959c83b7076c0e984b4841b10942244203851e049e4d0808902922a52044c52b024e022457d834b0406284c4d0974329022b22044c34b0406284c0938089126223bc56486d90a862ae4339850507260c8c322854b0c4608321c9c1270ce623bc56486d9011224c44d081f707261e74406869b0c460ccc237454b8dd61982282c1270a0a2b844438af68a8723bc1018a130112150a1a5c2031426049c044834b15920d7455c852b0a8709b4149452b824e0d2c5648aa70a562becaf088ec8a57080c509891f15ad0d2e10197431425049e57f81271426080e0a289a0824f5c04570408981120a3456440898112150c57d40898112152c5094089811214ac1958a9507120d2c55383230992151c0fc8203137e2bfcb0c88010f4a0364b8e8127277a000c1ae84d52c462ae2295c54f0a16143427f852a8a9f223c044454b828a02222a1c6eb01122b849e4814514250d2e1c4808906460cac5538a950c8a198c57f850b0a8e57841c4800726ee0cac553835d152a0d2c55c452b95fe284c4388af68a53005400f823b1b45149e2ed86db0f9512ee9bb8fc6882b0bec4a8429f8b020adc12f42578a2a156202fd27500be0a7c80d82c520de) (ReplayFast.packedGroup 6 0x36774800d02523ba41728f3882533db47a3825100b63d9c976874d0eaa11f424792c50e2652e4a0187ed1eca3da4728801908460dbc7138f5d0016135a006cf6b1dd23d1c311825100b63d9c7b68129001a3c4c09582d525da123c3a6874f0ee24ac4a8596090b6a158c2cb85991eaa17e415483e90a7239440b992d8801b1a2c7748f4704a2016c7b386151e720b940068d5b05de3c9c0ba878306d24b62094cf6d1dd23d1c02d8f671e720b94111875125fa11f42478f651ed206349678f5c80b73d1c14c94af1ca204a4774805b1eaa017415f405b8532099414c8f4704de00640ad8f6507ce3db40948ee9295e394412889f102e2120c15f874d0eaa3da4005805b258a1c4c12a8ef51eba5d442dd955282533d1c14c8ce51eaa330ca578e511ed609447b6829f1e4e05c44fc870b0e221c3c95d87750e664bf4a5d849f02523ce416e814d0756108c7ae953b25590a7e0608f4685333d1c12882991dd202547288c1307ce3d540608f6b196a3c9a14cc2211ed646e47b784951ece12247b28f4704a258247aa8c2b2d2e3bd2006cf4704a2003414c8e51053e3d9c15fc65b29363c9a14fce5125da15ac1b742999e8e046c7b596091ea9099632d8f26825304a40968d1f1ec909560c684231eca0ee423e8e511ece54a41db8f5484a348f401a80951ca108de0088487235908461ed909283e30b3416e82e505a23e8a0e8c62111a610b20a8d73910fd04debba8b2880a7014c2ac4107a8fe0b3a063c027002e095205ac15102a61c0a050c779002502665d682d117ae0ba203fc04b0775004e04c84fd002601fc1468995159a05c4b61852310a1026603f801300ea02645a78b8c81330374050401380fe004c008809901aa037435540998212026472880b51cc657bc0d58ea0816b01fc0098c1300210266009801100fe02540258099051a356403d8091016a3eea04cc013002201fc04a804b01320a346ac807b01223c9c05ac0630466500c17d40998026004404c80b50846042466095ef0356468205ac0130022025408480b51ed2031c80040b580fe004c0088095009602d424d9403200d031e1d595ee816b004c03f8011012a48f494087550e420424423804b051a356403d80911e4e018c24d82331ede52bc42040998026004403f9446802702641d7807f02423564b7a8013016a011405080c70a96164cb44810d020e5a02086d58509aa102c1fa4107891a0a34b0184148197127480340c7aa3a400c05fc3a91fd502d603f95bb1ab204841468109058a012413080ad1e4e297484040ad8dee4e2a009c09900fe35640928121051a0ebc0568013058a578c13081d906324e2c0e840ad813204841d78045024a047c08480ad2a3a3ba40d5875a815b042479c8fcf2bde330424383ab23421a4c8d640a180fe2b3204cc0992a3a398a04cc267013204247288261007e02b473994291d9d026602182671ca209841d38ea11ce63b3c0d58d751cfe0bc4055407f813201fc06e8003023a048c18680b5002202841fc8341090e3b1a05ac00301323b3403f80dd061a1234734859d04ce398c75088610246047405a813719d20f5c0838ed105ce2f0205ac003013201fc06e82671cc6035494f8ea1015a031a050c00301323b4424e8010813301fc06e80cb01aa000c04c801100720474091826704c62184050813719d204340f8830d10c20d04254840107a602d405f41f180fe028408e812310c204dc674805502121bf2086c00307f102fe00890051f9e401c95e8d10814301fc04c801104ce0424050848d017e55142439062817f121c7fe40a180fe0374001830c81330a1c03f80dd013200ac00180a102e609940608ffe814301fc06e89968133042437e802b0006042402d80990a32419204cd5d30619020e90b95d320cd01fe08680a1000602642b48287021202fc1f395d303e24a043aa871300fe020c02d817320c907c60018287017e574c08680990ad23b34ab38e68817f043400180990ad202fc7288ebd2a0e1d3c95894b11d9902fe08492810eaa1c4c03f800b00ba3d5405f9194821b028400180990ad20a1c0848ee91cc60434385870f0e3a55744238ff52002108c0c68ffd074a04b40f88feb00ba305c7ce821d13824b3491d86150b1a382a0f8c3b708fa3ffa086c0031cc6042403f808300ba05cc7f583e71ffd028600180990ad2042400883b10f621c8c0798ee901420312079d51d00210266001969127b207c4008933f2b5e0a4409380c104c20a1c146809907560844502897313fa099407991f30d5213c42668c5c81e70bc490882508133000c9ec81f100224cfcad78261051a13f4079899312e60264178834f13220d6cb2093b7133d026600181f10022030499f82f7052a4f64ad780f312e64a8c14689931986108c13081090132370404189a30e160da43c592bb211e4d048d040f383e2004400180c11986108c9ec933f2b5e0b1c14881270b2201441308219050e0a34084826507ce2c9c0a28a0513fa282c36e80f305320bc46e08a15015a04347b691b50eda13d48b1410d846e043214cc3a304a32804194882f22523a34793908107aa434a11bc171013108468af83ab2bae25ca0f8c00304c20a349ec810900860e9cbbe87b10e4608dc108977d0f5a4bf43d887230086098408481f10e0a16f463993330d160dac7b7928505e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2340028ea7236604440198051253e09bc8cd805d00fa1c2c38781bf0e3a469c42384232391066e09180db023a1d7404680051d4e46cc1338f3f022200cc05691cf0912126c8de91c9031a469c96b84350179048e091808c823b099c79f91b3011a473c0028ea7015a098414982ed212902368e7918d04ce3cfc04685f52a2a1eb497e92f7023902368c691b30336099c79f804901b602b40e89365058a4b94046919b209a1efca8a91a70f521dd46d88435129a253c21985150eba4c546e241d183362e840cd91b3231a0fac8cd8261212a099c2de8f3f007e2974a8a8b7d08aa1ea43ba8db1058a41320cdd18d023a46cc75388370f621c8c99a929c81b74a748d9819b23a2342475380c101b646320cdc49d01824632056c0ad03364a72056cfd7015a001475381090dfa551402e904d091a466a0cdc0ad000a3a9c8d9819b06ae3f5a0cdc19b015a001475380330212098484a8c710e09066e0568123800a030489781711d4d02b605681231d4e05be0018acc82474634091951d1fad048e8c6929d2366036e01c83b10f621c8c09140ada31a042406d904d015a574475340ad824204e40019317225e036c0248577051a02b206dd68901b6000c0b78ea681b7066c8c680db08663a9c08f8125093a474434984872379066e09080db1d4d05be8c6803900ea0fcc1d887b10e4603748d98f3f266a1f4484a40dba31a46cc41b87b10e4601d40b780db0fa2472484a8427266a3cfa0b7d18d1d4e04248cd805d2641048e99a811d84c2425206dd75109fa10cc08e812301b610ac8d9918d1d4e00e41d887ab0fa6042421a84090916116c8e1854710ba1aa41a0847e82a3098c84a4139a3663cfc7eb8129000a0d5c753412986ee3f5a054c64d18520a446ec8c4526d60a24004828f28ae0fac1f68bff02520124bac826704c24eec2798da3015215c4119887f083a07444c441298522376462283ed0252038c0a8826882530a4401e80852d41045e0fd803c81e700f493b81fa810b02146ec408f9452262402082e50bea28a420996c713050216a2b866681071274982405b958e137c562403d8106016c80191b305ca020c01e805b24a642f42de90030bea53ca01ec08324a6016c8018263001a05bc8d9803d1d9a4a043aa8735022e458416d81ab02e22394a4d4083810a023c04280f3010a0104940875125fa0a3c0948c5301064a2414885f502724bdc470842511e6423a09cd30925ee42ba094c263010a023e00680830bea2d92042c08f001a016c0b78e630066020c2fa808516fa158469540858022016c2fa813900360214094413980b63f3c047800d02de398c0198289010617d409c881510261c4c97e82190d2a401c1128f8d03360882112d5d31fd601741b782218cb63ffa10cc0830bea175a09cd4fd2a7a3facae98f8c811f020c02d82631f3a17d497b808590364ac402d85f529fa54f47f589c71f19020e02d80832009016e133805a8107021409c80832a3a0044110829107da52bc0478cfd2d2e419a09cc0832a3a004409c80859d9e00dc11085f525021d3c958953d0432419a041c5f5010a0034144816f007a3b3c94092d501061d3a042d51d0022515c2fa85b50dd2197c042880f04c6163493c910d257642fc8da89db2451086680285f5138e4b5490b419b82e6271208bc16f2a3a0044006828928ae17d4ab286e90bc617942f095070e9e4ac42da8861022e495432d93231bbe491c47e847d247d045ea83874f256216d431184890cbe48fc1ef819b022611cc8858117224d066ea83875125fa2a040cd8ace81073854041416f8a5e05ba0cdd30925ee1dba0b7c05b051200342fa816f007e066ca8e900516fa158469a419baa3a400a0b7c5f50022006c0b7900324a633dca8385bb0ea2489c97e8423249a325c002416f82de00f494087510e9e4bf4958953d0b6215842ca85d327ca419a0b7c12910364ac4a7e87e31fd504a680285d726123fd42118c9080b717d4006816f00b60254008803f2a2a1eb497e92f704c202540088b7d0ac234d485e405b82de016c14485f5001a04a499f8011095e098401f95d316fa16f485e8d49215905be02d8289051e46d40b78bff267e2d24597819a82df016ca2b8129295a58fa094cbff00b7016c0608011001a4a8c130951f217d016e0608011001a00fc14482910bea016c4af8d09051e098400a8b8b0022015c85e8e73211e2c4c81283072b8e1364112405b801a0304008803f0bea09845c5849d21810036094821904c23c04793800d04aa0d44128849909263da47b3805b1e260bc46db405b8cae3ce416e86131eda16f419e812b00b64aec3b8824d26820a8c1358f5d05fa0bfc2708c991dea00846f2816f048d016e79c800d0086184c2c78f6d00b60ebc396881905b2068c639868b0c664064a32948a8433003410c8c5084ab00342438f6480b7016c7b382510cb6088e1288f6b04463c9c12a82c51dea16742d9880f0ee20b1477a94ad2bc60b1c1308f391e263c0409582ff067a0a8a12acf271dd211740064223844609467b7849d0019088e728821902e23c9a10cc05b0cb63d9a094cee92a3a003202dc493001b00347b7805b092a3d9a006c05b1ece04a47938f47001a0254728817300a208642c6822f132a0b1c17883f71e2604ac24783931ed23bd41e1826107461d92094cf470182) (ReplayFast.packedGroup 6 0x5a449ec95af0026218406486850b164c8c53c88d701ae5a6c566864709d9035e1d9964481934a1432c8dcf2df25c3c1d995b8805f0a34001957f01ce0c8c9ec95af06663734b208acd27ee5d2c039400180e209a4191812500060a1c146969127b256bc430856f0af200bc10581ed2afe0e2c07388f10c82373424b9641112a000444585c10d0e01ce25f8aa3157a281c56c81f315a500be017859500060a34b4893d92b5e004c14882c710c2049c03980c913a641ac29f865920223174b158bc1038a4992064c291024e15bc43080fb09720c5ca1885eb0cb25912039c013052201ca017c013052221840178073ad362b3407d8446805f0a44093859504d2000c143828d2d224f64ad78013058e01cc01780370bf63aa449d8fd880e7004ca8b8431038a58aa017c0130522218412c865b0cba235c0648b2d09a2000c43082f901ae0ac41a48d0f005e128403940c98ade03ec6a58c1d089d01c603885790ade0494001828d2d224f64ad78861019212f408696410522049c009938b159a49f49fb9644821b0a4400181270ade15e44309691097a0a349ec95af002604349c5927d1b825912086c8611b8215bc08683d1025104367058128819309a403885790ade000c143828d2d224f64ad780130522042424685a31b720324105969b186e0fcc1fb83b505f637042488129274608fc15582951a3611240e2810c82533174148812700265a6c550962b038a0b4a064c38b2da213e2038c00310c201c409f8125050e0a349ec95af04d204a42c585c7019104a631882fa81930a440938dc1002621842c5937507221a142e182fb250a124493e8497154101c600182872d22004c1488109091a278c121930d2afe23c400f82690502503461b80c900e10496092800327b21a042b985810af60a1c14696912b5e0424163886104d20e2ca8b825f0416321c21880971b9e1d04b7c8f3d03ca3f52092c57b00060a1c2c093d90d0209a4b48838b0416545c2b995af10c2373c31582f92c6a3232091c01305222e442288b8e82430d541a782f11ae5047e2628f1e823b055431c846b0c160c2a06dc76f2af5024632281ad1746000c246815d0b09000e0488003273a4c5c06d80750522047c0938995157a1b740fc83970f3e1cec08e8a9d07960e1a08ed31701b637bc048931701b6047208fc46f271504766b986c88123004c001931701b637bc1f084b101224e7417d93f0821b3f1c56341018522049a048d31701b6199400987590122000cb7a96fd262e036c6f788ab07c22b34086914281234c5c06d80130fc602446f783e0812304040488423024a2252048c101024a01fc00193170096024404a96fd0aee048406d8013121e10c43ac85230a2a068465682f72bcd0406001944681b704840b780030202048c08e96eb096204a421996fd0aee049408f93170ca2195c24883130b72107c27385550d1237fc98084cf29ca338423080da823b04040948003273a5bf408e812302725bd42bb8287023e4c5c9c593f10ca2195ca4482af0c6216e426a96df2e1504e60018acd000604a4b7e811d262e004c148812714ea17ec9f441018026040424b8758820305bc00196fd0252040408ec1231a2610ca080c003273a04a498b8151023a0054001939d01f64c5c1f184090272125c98b8003020250c40034101800653942d2931722ce50c49c593f115aa2af423081c102024dda0a8c09100ce04e67128db88253000ca5c4123a97210ba086cca102b612a42b7810c823b000c96d938b0719036e2c482f52a6a032624882fa811b53c499940878092024203ecfd9010e3f4403e847d1fa5021e03e8fd3010e023424a8fda811b01f47e980051cc205cc430858d0fda184caec94030032389c0468fd5031a14547e78b7112020a441c889ca811b01f47e984fd0119021e03e800507ee036c01b807d1fa600147308fcf16e217ec0438fb302ee209c2da4087806e036c77280051cc23f3c19f8f89023a00cc0648fcd0846271c2468086823b036c772803700fa3f4c0028e611faa3f3c1fb8b710bf60cfc2a48f8908be1f6c39193350fa23e5a06dc0db00fa02347e940dba9c23f6c03e84951fa501f60028e6100fa3b940158fcf085210947ec8fd5023a0f9c06d8036823b01f4772802b08523f54696849b1fb5036e2fd8fcd1f9634dc0c78c2c80fb3f647e7803701760014730833f1f1201f4134408d891e3f5203ecee51f9e2dc403e87d11f9501f62fd80332c0d017601f83af006e20dc3d887572b5a3f2c2cd83f0806f00dc002808c80a3011c13c4037a39e3a9c046805100ba01f409380db209a3f5c8d980ad0d76466c01b8425017a110c220802b2b9a4c9c515403780a23f5c02e8ea7006e4a043a692c500fa049c06d904d2366469c08e84551f3e054208ec0512a8a3f5a06dc0510271017604680511fae01f47538037236602b409380db04c642542de92810e9a4aec962805d0dfa11547cf91a7084a238401584e32b99036e0288fd723660d5c79f408784d209d414980872e3d02f621288e100561862046c0510251017602e824f0b52466a03ed1cf1d4e01447eb807d1e7e098c84a85bd0bea56aa03ec051017604e2028c0db011a01445ff933e80a302340028ea72366099c79f8111015a036c08e875d0246066c8e88051238624244858901017a0fdc1e784c280a3)) (q (ReplayFast.packedGroup 6 0x17606e8000809b000406b828d00021a2c06e82910006002419180132d3622bc27684d102bd00060048001015500c60f3904e80070404b208031009a0174379800313aa051452a400380ba00c410580090646004c001829101ba0a1cb6c957f160e039c37584971b9a2254ba597750d06130427e806916f25a7c3cf87a30f361cec3cc931300e617ec0488145139e4ea44e6409180d22de400483230026293c4be8a4d1432118c41f93e104e24d2c7b9407380120c8c018805d2e965dd40348b792d3e1e8c3cc8a0706d2085c5694069851a26f40a28a3c80bb00c402e89970dd64efc0dc405d809a2e740268069033a00241918997172621b43d1879b262601cc06c805c80e71e645cb8671132e07e4471837900120c8c0098003021214245048829036606047f68439017600ec09681cd01f2054c658406980620134004828d03da22d422680fb04161bac6e68895138606d40cf404d809a00c49fb8009051a07b464286e501f635e422686cb0a4a19541e396cb2bcd013601893f700260a4439f8145132d00c60508ad5000601345de828d00d20774001804d27b22ef4034800900620c8c9cb87a30ffa01cc504897d012229549e992c08123000c5de948112f901ce03480728063002414680d3162a23fc01888d680e7052c0a289a880d30134004800180021372026c04d00120a34191801301ba030a026c0dd1731005600191fa80130a3400480d901ba01349944009809a000c039800900060a1cb48804d002a01a411981d52b8d01a6004804d03aa017400a843309fa000c026806907f21304010c9a72b325982004c04d0012047c0554009802a002402680ad00420a1c03480130522027c3e8809101465c4cb4483e7016e001c9a3977111d656dc27240a38042000cb4881c307ca028a04fc0150012013405680210006098414396911886027c0519713086213f41d38069134e59840f881df2b31028e001969100d2004c148847300ba269cb3089e12b3213f430793ec813f000cb48809f05410086001969112a21be41198021013f0e9c00180911fbe0a1c9ec806908e6027cb448431014614b46b984fa813f3f7c00195172b364a0c21183f28043024410e828700d203ec08f8447070a4d6c010809f07664c02056c003009a01ce0348013052212b4994404d8226013400980690705017600183a6809b044c07b8009002a01a400180dd27b20004026843307f20fcc260848d2b5e02dc29695830219013606e804d00030984000404d802a000c06e93d9022603dc0048069009a001c1fb9347091a0d54ad787a7016d01361da800301ba0b1c08484c107ce03d4ad3804d00e6017479690872b3e3f0a02ec05d0025013600193d900d2004c090810d015a44c483c802f1e3e0824026410d80260a4409440f58006037414393d900d2004c14881d301ea043409281212e3a02dc094ca392ce61144b868b310a365662092c0dd04d1048e8aa85fb22ad044e07b8009002a047c07d806902260374091411f800603645de411380d20a44530853305a6049a07bc009002a044c092828b01ee024408f4125822603ec0348003153e03746678123a6020ecc43083170c5619946f783e71b71047e7058db90c6237ba089c06900260e0c00180dd050e5a441488aa10516024447882a102260fcc0b58295055a0ed468795a7023e317494284ba823f004c12e811f024629045c3887716a9048e009829108a2048c522887716b1047e5c18b8f16ae290c5c48b030686055c164878c81ef0a1c15740099b820024055401581ae0052061c163018500560348003002a2ef40504015802a0004af34015800621849ec969100d203dc9c593f12c660244ad7822d1c16005207bc00304c24f641488127002603dc004935324fa370447f40f7800609849ec8291024e004c93e83a703320484069406980d25904609806904ce5904034875d000655fc07b80f5023e4e2c9f8822b0c95047e0019641023e265c0a283a71491047eb208291024e01a400182612afe03d49ec811f0eba004c9fb97750aaa0d540cc927c823f000c13396d8821b278c11f84f8816f000c08f40738006042474b8fc52d824532034c0730416000c3758895050e02dcabf806913c6092400082b4816f590406b4073851a02dcb20807301af03745664073ac823734001957f27162b3407393f72e965dd403940c992e642ec4d240b78c8a2e8c001831b063e058409a813a81271ba4599408981da0e52038c003012500be0178e6100e2030499f80b717fe0222038cea9006e3a6c750802f00e2398205bcea1006e17ec754407184ce392401f93030b7a0984736402f806e3a840178ea90bf6098c5b28e4880bb17ec080402f9d5239b475085bd006e17ec2e9802590461d5c5a3401580260a44a438025242222044788b77052a2e943c585408003000c9ec95af058e0a1c0928071000200540178003050e0c5424688611c160fcc13482912b661234146801300ba02dc23c96f9069a508c1899258816f19bc217973908662cb405b92e880bb004c00180372b4a4fd40d285fb05d601747e4401580e20a1c000848d04d20494064800306660904b6b801500424aac1fb865b0d1e0be2064c00100e20a1c017c56f1c1900060388125000200bc14881270026032401b85fb1fb2413c12d8f4081930a44191828d0006) (q (ReplayFast.packedGroup 6 0x2ce7dd807b094e45945a3874f25624584a58811b228d00ee004803b00f70fb4038403b801200ec8ab804b000e1f8c09e831100c61994bbf973702d500ee00491630fc645341fd8fc500f64104209803b04c657fa01dc7d72b85002674680b31d2e00ec74580091d2600bc2a28e5e816700ec00480b304ce10c2059c0b300363a2201dce95005e002474981af01663a2474b85fb00361094723803b192e0ffc4118e6b0eae09841148e5e801302cc7448e97001253847238e950bf600ec01781ab03c63a2c211801a80133a640598e89001202d4745818d09123a3a05ace471d2e119c017400981663a2474b8e99085200ac4cb826304ce147c7358e5f06ca1a5400440b39d2e0ebc0598e8904ce1b32059c0b31d2a17ec74640b39c8e3a240598e5f007e02d42e985611a6a3a5205ace8910421ebca7440b39d1200fc1308b8b1cd500ce01980772c4902c600d84ae812f1774076837f03fe58340f78345187605943fa880100ee01e4989933d107a16f404e809f2bd2025c987409f8a7614dcaa380b50ebd025e076817f02fa144a029c02d07f100e606f86e10d450076a2b8660803300646e0801916ba00e401780df2706014cb5684c10dc2015c00e8c751b0a07cc35484fd1b5259ec19b8323058e2f241f9809707a25d8c04f801129da398a04fc18f025256641ad809e8073006406f80530dc2015c00e8c751b0a07cc33c967b1be62d741998bc907e606943b283d104d6031c21080970aaa098c08680110072077204bc019066e037cb3d8053179200745ae83f31b0a1b8402b8c7507a207cc35484fd06465a6cb4e405381be3614b9780df2cf62f2400c80df0d522b3429084d50dc2015c00e8c750a5607146c286771b522d7419b81a504d6025c2f689d300a5025e13d86fa80a75c3c2ac401d8032370400c80df1b0a1aa46d486770cf202ccb97805716ba03340e2826904ee1bea00cc01d0166082406f938319b200741f686a9019a0f9c6c28d73018200645f5839909a61b8451a83b309d6259c63c401d8032082406f8d851ae60e645f580f7270619e435486e11be6007405897630155007600e8019051e082406f8d8501ee4e0c66c84d30cfa1b846f980532ec605cc4cb8b3516722cdc58b81b30a99014e06f82090dc237cc354938319b236146b9867d01ee37ec00c839900a604142698096820b041476a81250aee10da082c1b5014e3b52029c01d0412037c6c280f71bf61b84029826718ea16545b4893b155d014e06f8209270633642698053012f10bc51a4053803a037cbb18a8c803b082406f801917d61a5c6c280f71bf6026200cc0df1b0a4a2406f82091b0a35cc9c18cd9005a134c07b8dfb0d5259ec00c976301660074adc83f304c2099c2b781a301ae4c7492f81ad0d96354404b805305d2252c631405382e6020a00ec0190166037cbb180d7041236146b9938319b20ce407b8dfb09a619dc3708a73027e3074b4d80828033035c06f82091b0a35cc9c18cd90672134c33b8a3500320f9c1d9813e8033037c1048d851ae64e0c66c86a9038a035c135802d09a603dc33b867d2cf61b841f98109003a11b4aed8105263a0064b9980528213082406f938319b2134c51a8d851ae6035c01683392cf604240638321033e07840d681e48213082406f8d851ae64e0c66c802d07e6134c51a80f71bf60c8c26086a909fa0efc21382d712de318c76a81110211082629595e680a7043402940af8b8602ba0fdc1590aa1037e06f862f015507ce35f856481f30cc407c41f1807a035a0e0c5710381017e02f8ee08267151c09940fd8c7203f2035c06b07b907062c081c082cb115c0b294ca813f29a404f41ef88ae160cb9d41078eca041a0f6c3eb28fd07961da8b728107020c00841df8a8a46da0eec0112a3a3e741538ff482c331740b080812c55075614481ea817b02f47e082dd1fa902f617282df2259010613e80d6801301040044001800202f20e8c8612f5107364308504838b00042a141c3800212aa0e0c861063901ae000806a837f218480a4133800204ca0dcc00109e506ce00081ee835b0004141406d800201b20d2c0010da1067e4308dfc833b00046e2419b800245b20ccc001179d063e0008944830321844a44177800225a207fc86101fd05ce000974c82df21844dd416380022d4a0b0c0011789057e000892282bb00045e3415b800213da0abc0011729054e0008924829f21840a7415180025a820a5c001122104fe430856c827700044b2413980022eda09ac001120504a60008918824b00049b5411f80025732089c86125f10436000892c8213000447c4101800238c207dc86110d103e600088e081ef21846d340f5800253da073c00128d90396430963081bb00047d640d98002039206bc00105250356000820e81a7000449b40c3800224f205bc001125502b600089208147000448640a18002249a04fc00112810246430858a80e7000449a4069800224a202ec00112b50136000892e802b000447d401380022562001c9330003000c00980150001004e02683830025013608f80008013089c639400180060174a60805d009a0024191828d00022b8c4cb8a09157e050cacc8a8d09821962000c0130522000c02e969b051a000406a8acd024e0134563899f14222bf436e814315265b2c0118a110176098cb5182a5156d) (ReplayFast.packedGroup 6 0x6000800a8083000402040678002070a02cc001024d014e0008986807b00040d2403b80020672018c001031d009e0008162804b000409d4023800204e2010c0010251007e000811e8037000408640178002035a009c001024e29ec0568d7d152500160008a392ce6115c0a5400180320a3c00b94570002199c00086ef002e00b430081cd2c2a00945484001803e004c0028017003610cc217800118525594692852d01aa00b4274846507e5007e00b801b003e1304010401f8026001400d843309fa10bc000852d081e55942f1931f11d6007a010c0530c99007e614803d00020084b3c965127122b0422980a08037000400b8013003614b421180d5003e34945f480c12aca043c000800504d214d401d80ae803f004c00b8001076603ec31580aa8037004c00b83b3076a30a40028431003e559407d862b079208bc00d401f8026001400b84310766349407d80c1003e0accbc0401f8026349400280c1086230a400d4001804e004c00b92890046007c1d983b5075e50ec01e8c290bea55945ff8d250c9a037c2f1822f079223f426083e70336080c1d680012b6e00c408880670331009e0118013002e007c1d9810f2aca349407d83c90c91008e1478013002e007c1d9802300da009600b802d2512196c03583f68047004c00b9289003e0ecc0128027067204bc01182b72b6d008e00980172512009401386b9003e215c1f385e10bce0ce4060943b007a30a40cd8059061e07ac0118e011bea23d4ae789ee80b3005c6148013287600f400280250336215c944802719d6178c35c833900f6515c00f80c106460ecc2fa807f09fa4a1c19080590352246c4dc8b6502f101fe01e8c29033202040a4899e804b005c0169289003e030400282c72aee0f9c08780251c8201fc01b807d1836542a03fc0132ec6005c00f83b301f6593400280c104d2388421884fd00f60c8ca1d803d185206640408dae80f71304abb8013002e00b426083f72512007c1d9806b00db18ac07d406b804e0ce41e482451b91019e27e8177032a074200fc013000a005c219851d085e30a437495652b02007c2bb92e280bb08ac116823f0121008e00f823b04bd006e00282892e2609a200bcc29002e056c01e4017802650ec5c640138dd249dc0358acd0026006c26093270399004e147810f159a019c00983390dd2005c00d84c12f2e037c01188fd1776017406f84c111fa4b6c29f405d80361304bb9855f0a61005e00d84c100260ce4374979700ba001413485f104be005c566929f00cf004c00d84c100a50176009852f0026030400d84c10479012e20f80192e89006e025801b1412081cab98acc80970a3c0098323157e2b7c61480e70af9006e1ba828f157e004c1918acd039a2cc456f4013851e2b3451d804b132e019c04280a92cb601d455f801b026a01741af80128037012c4cb8067010a02a4b2d8075157e30a401e801b272e114c3cf8bb30e76131c9f0401b932e019c04280a9000a008c00d845902862ffc59c4067959a006c05883f91852582a025cbff26a1008e6148022806300142fa8f231e5a4b5477140278dd25d4a011c005259a09a40118057004e0a24018841d002e007c9b140318af215c463e4027851e008c02b8027002e107419c86e90b5e1714bcb40278046015c02581db01824b3400285f512be08bc2b88573083a009c14795830b0e0ce416182fd0c8a0c8436b95f1005e00dc01881e7203e55c4821404b85e615c42bb841c8047330c01184af0702271c1f98cbd022d008e2bb8092803b03ac08c400584ce007423b810f0aee019c09286e90c02098cb748047051e00b40548bff1bde1bdc06c9669090a007403a8001011e109c24c8004803b008c00e83f90dd255dcab285e30bc24c7c02583032bcd012e07980e32bcd007600e804b061a2b32025c02300962a44614801d00d7054401e404b803a012c37480f280974a24377976f0ace128407a806b28090076944801d0dde5dbc02584d3099e101a025c023003a50ec1f98b8c804b1ba41999588803b0a3c00e8c29007a1304191937901c60582011c0250046038c01540238046038c012c025003a00ee19980aa804b013c012826308520074060832326f20a3c19c95650bc60a3c2f0811309824c7c94482890dd2562493b82c7007a00ec0b081e9201e1684942802f006e01f460d893a80771304b9b8160804b00ac011cc692aed007600e864d0dd2043c9448bff04c6008c2578b492ba6562426a8a472b062ff2011cbff0dd218046f7858d26f602aa00ec64d0dd2134c011804f28060072011c4d3095e008c5ff95e680471ba4bba940500da0752005c0d704ea038c1344005aa3a3f02000c001000a44fc8a08fb500220bac79085fb04c641ec97b85bd0f0e206ca7c826b256244d4a9e95d32061001600080112282099c790838f000900260b780e4800b098489181b720f500060048095001201ec059803b00120014000800b1f7245541758f2480171934025802300160432011c0710622389401140018fc6009407c842508f602a4000807f28fe081406b40258fc600148aa8123228a166c2d6881325fa098c97b907e80171994bbf8d4c800b16ec00282151f861f8c1fd88651f6e166c5f985ad0f82203c201877500161ffa002c6650116155c7968025259e53848bb86990009022e2fd808b2615)))) (q (q (ReplayFast.packedGroup 6 0x1fba009c0130045009607785db0dba07f41bc87a30f361e8439487cd104a12d421f85fd00ee166c2e695130b6619b4407846b0eea18dc1e64023804a00ac5448029004601640088a93003200c403980c3103a4edc1ae802d01a500c60118a7b00522a4c02c801100562a24100975b10021e942bf93e7004a0064543802d86465a1c12989510d7e1ad436083730a5206fc134804b1ae5009601289fe80570a140118a7a80532a4c27f850b004a00a45168a27141219ec01c402980323e9c5a180e30535008e0128a93004613f427f806d005219ac33d8b372e02289a014c06d1526008c28580251f4e28b442c8b42804709ac00b8025015a01642ee837f15261b6c00881ff26761fe43fa9591274a1dec989933d107a16f42ce89ff19a22744191898d004604745424025803201640088025034605147d04025815a0cec549850d004a01642ee81f500225d6c3fd882525261fd498986db267a13bc41e946f251e530c2ce92b30ec5009653d8019050a2a2454981f500b20044286975b10021e949ef8a96804716cc448889328b9004601180ad001a004454440218c8e07849e340118026072c0088021002607f422a8019004a26d414e8975135a26c49e08add0ce21e8c4d787990a0d0096009964e8043004c4d481451441004e48f81368023369428a9737165500363ae8727066e006400685150a46156caf3400d9a862b32002c3ed004200441f5951d001a400c7f580050b360114a3e400d87da0084009826704c210cc217800d07da004401f83b10f5a01d40128029024a344a014c011090e00fc11b90b916164902012c011007e1274b47805f16164302010c03103da008400983eb024a005c012804704ce038c13181b9030203fc052875d0d721b045a59693084e002c97d96dd039e02f41aa80232e42244a012c1ed002e008400983eb07da1d74012844f03a6254c1ce9300804b1d7435c8ccd2602037cb3d402180260fac1f68323005a15dc09283990042099c16282f31a12015c0438049086610bc14285710ae6018c03083fd09d210840bd843503021b1cb3580251932134c19a80230a5a12dc04c402580aa049426080750022003401f83b10f521dd494d8025282625bc54280ad14f626341be815503ee0222012d67d05820c9c17e8db104724852010c02d073204942bb801307d60fb401280212a3a004401480e101c6098c23b80a700c200ac018c4d3003500ae0529693084e06841a8865b232500a61f583ed00260094010951d00220164219842f07824a043a6877504d200a421a968d0bf647646d8905a8053222c00d40258aee087c00983ed0fe601946cc83bd078e155419a8106804301640168021000a00a4bbe80590f521eac3ba92b1004a00c42fd8ff11b62570c080802b1ff500c602c8fef1b620404442802b884e1c9a012cf8b1f2254e47c7402180b210bc1fd83c1004200a41d880250f563e2c7c889fb1f1d00a67f28fe6804b0ec43d48775004a17ec7778ff11fb236c40d584552b4500963d887230f521dd47f78eed0cea36c422a80c4804300447e78f8d200a3fac00683b10f521eb43ba929b1616036c6d840138026008402c802d07da00441cf84c1132e22b405b82851506025c2698ade80430fac01281f128fe0fb40088021001a00fc03a8abf07621eac9588059016e2b6c0fe872b29621f22012c02501be1b9ca49875d06a500961f680110042003401f83eb07621ec4391875d004a14ccaad8ba8804b00340e581a3040a06ec63586f1181e296c912402187da004c00882672a3a0012009c4d3003d003ea3f81f0800b01c400783eb000a400a007c0511ffe01c400783ef29c2004a002c0050022010c05f4005801e0014a708fff0027123c800400fa00e032c0088013092a3ffa002c005002652bc1338569002652bc002802b084a10a400780211d9e3b2c7608545005d00860078013009e09bca57800500561094214865b0042485c8b18c0702e20b943624021805200840128c9316da484a014d19516da44a2012c6990041003e0028013005640142128ff50b76013c1378feb295e398c214900100fa06bc007865b1f75003e0b882dd13f200d4385800f025604b496284051f52086c7fe40218042494c90b91630b360b6ca8540218b5616ec2de80f080270014009802b084a48ac214925124ae099c0ef90068027099c002802b0852004c24d90008027001401584250852004c24d8dad244a16ec04691b08027126c9274005802600ac2128021000a019a010d2c9002d004e002802b08521c9c013400589a6006c0028285009e00ac214842504c60ecc9bd807b09a60f9c05d820d0322517c0528fe30d825a9c9f682bb2096250c01e8012800b013c0158429084a099c13183b326f601ec26983e707da0084106819128be029436096a700824fb415d8004804300ac01880210cb64ae2010c021004a01ac1b4842508520ebc014407b80560f9c1f6807b09a601fa014c07d005e00dc84991a507b200a203fc01907664dec1318425085201fc010802500d600c41b491a5233200bc108803680ff0ecc9bd80d104c61094214804f041a0644a2f80a5029e040c36093ed05760ae41238005800a412a03dc02b07ce10943ae801b041a112c35c84ca806b00d40a695e52a5101b6135801680d7008428880248017016450884570145) (ReplayFast.packedGroup 6 0x1e000800d000e000400c802700b22b540348ad9140e2294454940700460124556400780025d0ca4e4005801a000600086eb000a247c9e48acc800b00140038019002a016400b800911d64a14129800f003628545548a3702aa10f401e401b801200644759285002e094c0078005002a001c0fc805906d221cc4378a0106525a7c9b48a0b08aa00e2004c1cb002e00140008015000e00640048013140e01640fc93c10f4220943d187990f3e1f843cd86eb0dba0de4269973704ae13f4507867102ce1a740eb801b08aa282c9648add07f6136c506401b80b200c42ff8a0b0d5e2b741a38a0c8027051400a4009828a2852002c001000a5dd405b4005802a05140514001803200540009629000e07e402c800906560ca4008801302ae001440893c08027001c0fc80590dba115c62e855127ce1fd494293130096003c55493ef1401003e15588f103b20d3a004c00703f20164b4f87a30ffa010c002c4a50005000600f80070032005402c8005001201345b38daf01c600042bf879f0f361dec989804b11a6520c1348197052a0aac360822b00762a9411883088003064c342964d06460004a684009802a13240038015003e00240f880e3000a00642be8323065600445d7800f002606c43228529003609d486a401b81c60164134822b0c96033c05c841107f6149c0378aed00422ac2007c015000e0cac008801902a609b40af4009800a007c0038019002a016422b800302a6142c26483670326566400886850d020c8c0af8001acee35c402e8000800b001c00c801500b2003c00284572902000a002c00f0036009c00f8005001214fa002c01f00b2003c01380e3009a00dc2f585fb000a3d04088802e801f0164003801503f24f043cf87e1003e006400e802b2d3250bca1a8025006600b4007840915de0f142518af4804b057402c80072d3222f446081f927821e8441280248057006400a853f04fe016400381f927821e84412802d00562bf402688c1117a00960128ae8805701640fc93c10f461ff436e8552803b00540ba800700b207e49e087a30e52068cb4c804d118222f400e401f800e006402c801f008e004456f80b715c600fc9f78a9f141200acb6a8c83276d00ae00a826d28125af4015404b8496094c99e8040808f0054003832b007f007c00c81a68057007c56f88b1007d00a61428040802b011c02c80150052267c22b886310be00644d1802b12e6501c011899100930a140ac80408057011c00c80292e860a14020899700565092023c00700b20054014899f08ae218c42f80470032268c4d2859f27de25cc4cb80e30a16207423a83230082004e1298012808f0064014899f00b2005422b8007276e142c4d14029801a016400c89a30daa005400381fd132e011cb94977512e60124014899c8093016400a85151b4a30644cc4047800e00644d18369019100d622b86db0bba3bac99d87610fea1ff498980350ab9011662e81fa8087317499d402b8022268c02c8015133e218c42f84fd267611d43fb8991101a19cc1b08304804b0094018402186ba4f9a00ec1710282051c08c8115003a00aa004c4d1004210341e783ef038211141da80088083005c4c58041028a27f2020c98b2e8605240084029a7be1e8c3cc83690a2219c4014832e807f016445680b7012e2a0a01ec46915d900e601293b4806b0df431e848080674b240f840318bb64a82003cabf256e5dd40038abc805703a4b124007958e264c00c8acb094a1fec94980590142227445092b7006a132404b8a7f0a1600c455586730daa07dc003885315824f2c96483fb00b5001e02c80a1114222744c9803115564adc0d184c900322b2c252803301c600d469d801110021fd400381c9021600ac111400780b2006456586d500622aac1bd80a1132607dc29d853725e22a6c0b68ac3066613440034033838e060c0c38165006607ba01ac0a100b2115c01a8ac68063005c9958abd003201640508031158e115c55f81f104a600e4b4380e311a609a41a8834b1ae603040414039932601640508ac708ae1b6c2a987f50fca1fe43f08ac509fe1324502852d0a0649142688ac2806300c450290bb157d00d648f8abc806305144c9402d879e003a015c0a108ae1b6c26485530ff21fd40a481410ef60044199807700f2227445081ff06462a6c1be8035021614dc04d87030ebe20540158c3b005a20b2015c37d00f24c4c36d845703fe00c42ee802b068a09cc08e85bd042500d603b80790db6115c0ff8165026603a4381875f102a00b4b52803192d61f62016c6af0bb204c2015cff92e75008ea0387f7101a1fd43c4850f0ce60d8c59f8343268a0e840084013832604841344011804600440068a88802300c43d18729015a00b4008802b03fa004c0e481690231004e01a802300622a34545973709fa1bac2698257015a00b400887a30f321ca43cd86dd0056004c0fe8379003200e4516887910f6289c01e853727aa03b407783fb142e4b24512403d83fa071c0c2818906b200cc08c4039828a00aa01ac023151600c454686eb09a6095c3d187990f3e1f84015801307120c8c1948b0918fe0c945878503162100c601686dd015a004c1c4801911d65ca2016c01300a500ae00c89b51516008c26986eb002602b400c8975053a4f7c3d189970f325cdc12b84fd136219c40b380298912)) (q (ReplayFast.packedGroup 3 0x5d0c051886f10e6002c022400d8022052400a400980b2000c36a8013002a001400380010032284410297430dda0a1466889d1002201041918aa506fe17740aa80fd001a002456f400d80b201042ee8aa5002222f446086d5156e4e642388361052e51ac01b8aef09a20af487390290b9a08d4a89400981c62f92001c015003200040028afd0026285400680170006016499d87f52626200422b88c9119a03740078abb06f6002402085dd01da35f4775933d107a1d8404e8079013d005e02c8003119223340078abb03162be442c8ae2801f11d4014400d803213f40028afd0026285400081bd09fe2be2004c2850001) (q (ReplayFast.packedGroup 1 0x1c000801900b2002c376800d050a5d0c19b80410146280c5e5867318ba00d4506400b80020a14020800900b2000c36a8013002a001406e8019001a) (ReplayFast.packedGroup 0 0x90006004c00a800501ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34179 : (runProg 6 (evenMask 217) (s34179,get4 s34179 0) p34179).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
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
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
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
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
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
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h42 h50 h76 h84 h86 h88 h94 h104 h106 h116 h118 h124
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34179 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7274 u104 104),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R (R Z5060 u20 20) u84 84),Z7762,(R u15 Z768 15)⟩,⟨(R Z1893 u38 38),Z5994,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6664 u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R Z4152 u36 36),(R Z7427 u104 104),(R (R Z165 u20 20) u36 36)⟩,⟨Z1168,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1168,Z1168⟩,⟨(R u42 Z2142 42),Z6196,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3163 127),Z6814,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4741 u36 36) u76 76),(R Z7605 u104 104),(R u79 Z343 79)⟩,⟨Z1349,Z5430,Z1349,Z1349⟩,⟨Z2351,(R Z6408 u94 94),Z2351,Z2351⟩,⟨Z3324,(R Z6939 u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z622 15),(R Z4913 u76 76),(R Z7688 u94 94),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5724 u38 38),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2534 113),(R Z6544 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3581,(R (R Z7034 u116 116) u118 118),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3816,Z7297,(R u65 Z25 65)⟩,⟨Z864,(R Z5105 u36 36),(R Z7796 u118 118),Z864⟩,⟨Z1923,Z6026,Z1923,Z1923⟩,⟨Z2961,(R Z6691 u116 116),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4211 u20 20) u84 84),Z7448,(R u1 Z211 1)⟩,⟨Z1254,(R (R Z5239 u20 20) u84 84),Z1254,Z1254⟩,⟨Z2191,Z6219,Z2191,Z2191⟩,⟨Z3215,(R (R Z6832 u94 94) u104 104),Z3215,Z3215⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4770 u20 20) u84 84),(R Z7632 u118 118),(R u88 Z391 88)⟩,⟨Z1393,(R Z5533 u38 38),Z1393,Z1393⟩,⟨Z2388,Z6448,Z2388,Z2388⟩,⟨Z3378,Z6972,Z3378,Z3378⟩⟩,⟨⟨Z669,(R (R (R Z4934 u20 20) u76 76) u84 84),(R (R Z7705 u94 94) u104 104),Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5764 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6572,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,Z7201,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3866,(R Z7341 u118 118),(R u10 (R u1 Z43 1) 10)⟩,⟨(R Z964 u84 84),Z5140,(R (R Z7821 u104 104) u118 118),(R Z964 u84 84)⟩,⟨Z2015,Z6067,Z2015,Z2015⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6714,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4239 u20 20) u84 84),(R Z7473 u104 104),(R Z269 u38 38)⟩,⟨Z1285,(R (R Z5260 u20 20) u84 84),Z1285,Z1285⟩,⟨Z2242,Z6256,Z2242,Z2242⟩,⟨(R u127 Z3254 127),(R Z6856 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u42 (R u10 Z463 10) 42),Z4845,(R Z7650 u118 118),(R u42 (R u10 Z463 10) 42)⟩,⟨Z1454,Z5573,Z1454,Z1454⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6482 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3456,(R (R Z6990 u94 94) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z5006 u76 76),(R Z7723 u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨(R Z1762 u106 106),(R Z5810 u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2738 113),Z6608,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3663,Z7234,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4054 u20 20) u76 76) u84 84),Z7365,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5164 u38 38),(R Z7841 u116 116),(R u88 (R u86 Z1103 86) 88)⟩,⟨Z2083,(R Z6095 u118 118),Z2083,Z2083⟩,⟨(R u124 (R Z3119 u116 116) 124),(R Z6753 u94 94),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u86 Z292 86),(R (R Z4554 u36 36) u38 38),(R Z7583 u94 94),(R u86 Z292 86)⟩,⟨Z1303,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1303,Z1303⟩,⟨Z2326,Z6310,Z2326,Z2326⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z6883 u118 118),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4878,(R (R Z7670 u104 104) u116 116),(R u79 Z555 79)⟩,⟨Z1507,(R Z5671 u36 36),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z6520 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3517,(R Z7014 u118 118),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z751 79),(R Z5030 u76 76),(R Z7745 u116 116),(R u79 Z751 79)⟩,⟨Z1814,Z5954,Z1814,Z1814⟩,⟨(R u127 Z2834 127),(R Z6636 u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7250 u104 104),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3771,Z7278,(R u1 Z7 1)⟩,⟨(R u79 Z792 79),(R (R (R Z5064 u20 20) u38 38) u84 84),(R (R Z7766 u116 116) u118 118),(R u79 Z792 79)⟩,⟨Z1899,(R Z6003 u104 104),Z1899,Z1899⟩,⟨(R u49 Z2927 49),Z6672,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z180,Z4174,(R Z7432 u118 118),Z180⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z5224 u20 20) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u42 (R u10 Z2146 10) 42),Z6202,(R u42 (R u10 Z2146 10) 42),(R u42 (R u10 Z2146 10) 42)⟩,⟨Z3175,Z6819,Z3175,Z3175⟩⟩,⟨⟨Z353,(R Z4747 u76 76),(R Z7614 u104 104),Z353⟩,⟨Z1362,Z5509,Z1362,Z1362⟩,⟨Z2358,Z6416,Z2358,Z2358⟩,⟨Z3328,(R Z6944 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z633 15),(R Z4920 u76 76),(R Z7692 u94 94),(R u15 Z633 15)⟩,⟨Z1606,Z5739,Z1606,Z1606⟩,⟨(R u113 Z2539 113),Z6552,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3589,(R Z7177 u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R Z7321 u94 94),(R u65 Z30 65)⟩,⟨(R (R Z889 u22 22) u50 50),Z5111,(R (R Z7801 u104 104) u118 118),(R (R Z889 u22 22) u50 50)⟩,⟨Z1968,Z6035,Z1968,Z1968⟩,⟨(R u124 Z2992 124),Z6698,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4215 u20 20) u36 36) u84 84),Z7452,(R u65 Z225 65)⟩,⟨Z1260,(R (R Z5246 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2217,(R Z6226 u118 118),Z2217,Z2217⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z6837 u94 94) u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z406,(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R Z7636 u94 94) u104 104),Z406⟩,⟨Z1400,(R (R Z5542 u36 36) u38 38),Z1400,Z1400⟩,⟨(R Z2395 u106 106),Z6456,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3397,Z6977,Z3397,Z3397⟩⟩,⟨⟨(R u10 Z683 10),(R (R Z4969 u36 36) u76 76),(R (R Z7710 u94 94) u118 118),(R u10 Z683 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5779 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z6584,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7220 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R Z7348 u94 94),(R u65 Z64 65)⟩,⟨Z969,(R (R Z5148 u36 36) u38 38),(R (R Z7825 u104 104) u118 118),Z969⟩,⟨(R Z2024 u104 104),(R Z6074 u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),(R Z6720 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4249 u20 20) u84 84),(R Z7487 u116 116),(R (R Z273 u22 22) u38 38)⟩,⟨Z1289,(R (R Z5265 u20 20) u84 84),Z1289,Z1289⟩,⟨(R u42 Z2255 42),Z6272,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3258 127),(R Z6864 u104 104),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u42 (R u10 Z475 10) 42),Z4856,Z7655,(R u42 (R u10 Z475 10) 42)⟩,⟨Z1491,Z5583,Z1491,Z1491⟩,⟨Z2465,Z6492,Z2465,Z2465⟩,⟨Z3465,Z6995,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5012 u36 36) u38 38) u76 76),(R (R Z7727 u94 94) u116 116),(R u15 Z735 15)⟩,⟨(R Z1787 u36 36),Z5824,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),Z6616,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3680,(R Z7238 u94 94),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4098 u76 76),(R Z7382 u104 104),(R u65 Z126 65)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z5169,Z7845,(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨Z2109,Z6100,Z2109,Z2109⟩,⟨(R u124 (R Z3123 u116 116) 124),(R Z6772 u104 104),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4574 u36 36),(R Z7587 u94 94),(R u15 Z302 15)⟩,⟨(R u10 Z1307 10),(R (R Z5288 u20 20) u84 84),(R u10 Z1307 10),(R u10 Z1307 10)⟩,⟨Z2330,(R Z6323 u104 104),Z2330,Z2330⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6910 u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u10 Z567 10),Z4894,(R Z7675 u116 116),(R u10 Z567 10)⟩,⟨Z1516,Z5683,Z1516,Z1516⟩,⟨(R u49 Z2521 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3524,(R Z7018 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z755 79),(R Z5035 u76 76),(R Z7750 u104 104),(R u79 Z755 79)⟩,⟨Z1848,Z5963,Z1848,Z1848⟩,⟨(R u127 Z2846 127),(R (R Z6642 u104 104) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,Z7256,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3794,(R Z7284 u116 116),(R u1 Z14 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5069 u20 20) u84 84),(R Z7776 u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,Z6014,Z1906,Z1906⟩,⟨(R u113 Z2943 113),(R Z6679 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4197 u20 20) u84 84),(R Z7439 u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5229 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u42 Z2150 42),(R Z6207 u104 104),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨Z3192,Z6824,Z3192,Z3192⟩⟩,⟨⟨Z366,Z4756,Z7622,Z366⟩,⟨Z1370,Z5516,Z1370,Z1370⟩,⟨(R u42 Z2367 42),Z6428,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3355,Z6963,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z7696 u94 94),(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),Z5751,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2577 113),(R Z6560 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3598,(R Z7186 u118 118),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z35,Z3842,Z7333,Z35⟩,⟨Z917,Z5127,(R Z7813 u118 118),Z917⟩,⟨(R (R Z1974 u104 104) u118 118),Z6042,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u124 Z3006 124),(R (R Z6703 u116 116) u118 118),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4219 u20 20) u38 38) u84 84),Z7463,(R u65 Z233 65)⟩,⟨Z1267,(R (R Z5250 u20 20) u84 84),Z1267,Z1267⟩,⟨Z2229,Z6232,Z2229,Z2229⟩,⟨(R u63 Z3242 63),Z6842,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4781 u20 20) u84 84),(R (R Z7641 u94 94) u118 118),(R u1 Z423 1)⟩,⟨Z1421,(R Z5550 u36 36),Z1421,Z1421⟩,⟨(R Z2399 u106 106),(R Z6466 u104 104),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3415,Z6981,Z3415,Z3415⟩⟩,⟨⟨Z691,(R Z4974 u76 76),(R (R Z7714 u94 94) u104 104),Z691⟩,⟨(R (R (R Z1735 u36 36) u38 38) u50 50),(R Z5787 u36 36),(R (R (R Z1735 u36 36) u38 38) u50 50),(R (R (R Z1735 u36 36) u38 38) u50 50)⟩,⟨(R (R (R Z2670 u20 20) u36 36) u50 50),(R Z6592 u116 116),(R (R (R Z2670 u20 20) u36 36) u50 50),(R (R (R Z2670 u20 20) u36 36) u50 50)⟩,⟨Z3641,Z7226,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3884,(R Z7352 u94 94),(R u65 Z71 65)⟩,⟨(R Z1048 u22 22),(R Z5153 u36 36),(R Z7829 u104 104),(R Z1048 u22 22)⟩,⟨Z2038,Z6080,Z2038,Z2038⟩,⟨(R u124 Z3100 124),(R Z6724 u104 104),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u86 Z283 86),Z4376,Z7569,(R u86 Z283 86)⟩,⟨(R u10 Z1294 10),(R (R (R Z5271 u20 20) u36 36) u84 84),(R u10 Z1294 10),(R u10 Z1294 10)⟩,⟨(R u124 Z2276 124),(R Z6283 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3263 127),(R Z6868 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4864 u36 36),(R Z7660 u104 104),(R u15 Z513 15)⟩,⟨(R Z1495 u94 94),(R Z5653 u36 36),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2478,(R Z6500 u94 94),Z2478,Z2478⟩,⟨Z3491,(R Z6999 u118 118),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5017 u36 36) u76 76),(R (R Z7731 u94 94) u116 116),(R u79 Z743 79)⟩,⟨Z1797,Z5836,Z1797,Z1797⟩,⟨(R (R Z2775 u22 22) u50 50),(R Z6623 u118 118),(R (R Z2775 u22 22) u50 50),(R (R Z2775 u22 22) u50 50)⟩,⟨Z3689,(R Z7242 u94 94),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4122 u20 20) u84 84),Z7411,(R u65 Z130 65)⟩,⟨(R Z1153 u24 24),Z5183,(R Z7850 u116 116),(R Z1153 u24 24)⟩,⟨(R Z2131 u106 106),Z6176,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3127 63),Z6785,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4620 u38 38),Z7591,(R u15 Z314 15)⟩,⟨Z1323,(R (R Z5300 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2340,(R Z6338 u116 116),Z2340,Z2340⟩,⟨(R u127 Z3300 127),Z6920,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u10 Z579 10),Z4902,(R Z7679 u116 116),(R u10 Z579 10)⟩,⟨(R Z1524 u22 22),Z5704,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u113 Z2526 113),Z6534,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3553,Z7022,Z3553,Z3553⟩⟩,⟨⟨(R u15 Z760 15),(R Z5047 u76 76),Z7754,(R u15 Z760 15)⟩,⟨(R Z1866 u104 104),Z5978,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u127 Z2852 127),(R Z6650 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3749,(R Z7263 u118 118),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3810,(R Z7291 u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z5092 u36 36),(R Z7781 u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1918,(R Z6020 u116 116),Z1918,Z1918⟩,⟨(R u113 Z2953 113),(R Z6684 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4206 u20 20) u84 84),Z7444,(R u1 Z195 1)⟩,⟨Z1239,(R (R Z5235 u20 20) u84 84),Z1239,Z1239⟩,⟨(R u42 (R u10 Z2154 10) 42),Z6214,(R u42 (R u10 Z2154 10) 42),(R u42 (R u10 Z2154 10) 42)⟩,⟨Z3197,Z6828,Z3197,Z3197⟩⟩,⟨⟨(R Z378 u24 24),Z4760,(R Z7627 u116 116),(R Z378 u24 24)⟩,⟨Z1388,Z5528,Z1388,Z1388⟩,⟨Z2378,(R Z6438 u116 116),Z2378,Z2378⟩,⟨Z3372,(R Z6968 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R Z7701 u94 94),(R u79 Z657 79)⟩,⟨(R u88 Z1649 88),(R (R Z5757 u36 36) u38 38),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2596 49),(R Z6564 u118 118),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3613,Z7192,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,Z7337,(R u1 Z39 1)⟩,⟨(R Z941 u20 20),Z5135,(R Z7817 u118 118),(R Z941 u20 20)⟩,⟨Z1981,(R Z6058 u94 94),Z1981,Z1981⟩,⟨(R u63 Z3031 63),(R Z6708 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z244,(R (R Z4232 u20 20) u84 84),(R Z7468 u104 104),Z244⟩,⟨Z1277,(R (R Z5255 u20 20) u84 84),Z1277,Z1277⟩,⟨Z2237,Z6246,Z2237,Z2237⟩,⟨(R u127 Z3250 127),(R Z6846 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4817 u38 38),(R Z7645 u104 104),(R u65 Z449 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5555 u38 38),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6474,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R (R Z6985 u94 94) u104 104),Z3432,Z3432⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),(R Z4991 u76 76),(R Z7718 u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z1757,(R Z5793 u38 38),Z1757,Z1757⟩,⟨(R u49 Z2701 49),Z6599,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3647,Z7230,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z3982 u20 20) u84 84),Z7357,(R u1 Z90 1)⟩,⟨(R u86 Z1057 86),(R Z5159 u38 38),Z7833,(R u86 Z1057 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6090 u116 116),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u124 Z3110 124),(R Z6728 u116 116),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u86 Z287 86),Z4419,(R Z7576 u118 118),(R u86 Z287 86)⟩,⟨(R u10 Z1298 10),(R (R (R Z5276 u20 20) u36 36) u84 84),(R u10 Z1298 10),(R u10 Z1298 10)⟩,⟨Z2300,Z6292,Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R Z6879 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4870 u38 38),Z7666,(R u15 Z524 15)⟩,⟨Z1501,Z5660,Z1501,Z1501⟩,⟨(R Z2501 u104 104),(R Z6512 u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3498,(R Z7007 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5023 u38 38) u76 76),(R Z7738 u116 116),(R u79 Z747 79)⟩,⟨Z1808,Z5865,Z1808,Z1808⟩,⟨(R u63 Z2811 63),(R Z6631 u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3694,(R (R Z7246 u94 94) u118 118),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z152,Z4133,(R Z7423 u94 94),Z152⟩,⟨(R u88 Z1159 88),Z5191,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u42 Z2138 42),Z6188,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3152 127),(R Z6807 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4733 u76 76),(R Z7595 u118 118),(R u79 Z334 79)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5306 u20 20) u84 84),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2345,Z6346,Z2345,Z2345⟩,⟨Z3320,Z6934,Z3320,Z3320⟩⟩,⟨⟨Z590,(R Z4909 u76 76),(R Z7683 u118 118),Z590⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5713 u36 36),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),Z6540,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3561,(R Z7029 u118 118),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z764 15),(R Z5053 u76 76),Z7758,(R u15 Z764 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5986 u94 94),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2870,Z6656,Z2870,Z2870⟩,⟨Z3760,(R Z7269 u116 116),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,(R (R Z7275 u104 104) u116 116),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R Z5061 u20 20) u84 84),(R Z7763 u116 116),(R u79 Z786 79)⟩,⟨(R Z1894 u38 38),Z5996,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,(R Z6667 u118 118),Z2912,Z2912⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R Z4156 u38 38),Z7429,(R (R Z166 u20 20) u36 36)⟩,⟨Z1181,(R (R (R Z5213 u20 20) u38 38) u84 84),Z1181,Z1181⟩,⟨(R u42 (R u10 Z2143 10) 42),Z6198,(R u42 (R u10 Z2143 10) 42),(R u42 (R u10 Z2143 10) 42)⟩,⟨(R u127 Z3164 127),(R Z6816 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4742 u38 38) u76 76),(R Z7609 u116 116),(R u79 Z344 79)⟩,⟨Z1355,Z5460,Z1355,Z1355⟩,⟨Z2352,Z6410,Z2352,Z2352⟩,⟨Z3325,Z6941,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z630 15),(R Z4916 u76 76),(R Z7689 u94 94),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5728,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),Z6546,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3582,(R Z7035 u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3817,Z7299,(R u65 Z26 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u50 50),(R Z5106 u38 38),(R Z7798 u104 104),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,⟨Z1955,Z6027,Z1955,Z1955⟩,⟨Z2965,(R Z6692 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4212 u20 20) u84 84),Z7449,(R u1 Z213 1)⟩,⟨Z1256,(R (R Z5241 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2211,Z6220,Z2211,Z2211⟩,⟨(R Z3224 u118 118),(R Z6834 u94 94),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4771 u20 20) u84 84),(R Z7633 u94 94),(R u88 Z393 88)⟩,⟨Z1394,Z5534,Z1394,Z1394⟩,⟨Z2389,(R Z6450 u94 94),Z2389,Z2389⟩,⟨Z3380,Z6973,Z3380,Z3380⟩⟩,⟨⟨Z671,(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z7707 u94 94),Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5765 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z6575 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,Z7215,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3868,(R Z7343 u94 94),(R u10 (R u1 Z44 1) 10)⟩,⟨(R Z965 u84 84),Z5144,(R Z7822 u104 104),(R Z965 u84 84)⟩,⟨Z2016,Z6068,Z2016,Z2016⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6715,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4240 u20 20) u84 84),Z7479,(R (R Z270 u22 22) u38 38)⟩,⟨Z1286,(R (R Z5262 u20 20) u84 84),Z1286,Z1286⟩,⟨(R u42 Z2243 42),Z6260,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u127 Z3255 127),(R Z6861 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u10 Z471 10),Z4848,Z7651,(R u10 Z471 10)⟩,⟨Z1470,Z5577,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6484 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3460,(R Z6991 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),(R Z5008 u76 76),(R (R Z7724 u94 94) u116 116),(R (R Z723 u74 74) u94 94)⟩,⟨(R Z1763 u106 106),(R Z5811 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2739 113),Z6610,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3665,(R Z7235 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z7377 u104 104),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5166,(R Z7842 u118 118),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u42 Z2084 42),(R Z6096 u118 118),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u124 Z3120 124),(R Z6757 u104 104),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u86 Z293 86),(R (R Z4555 u36 36) u38 38),(R Z7584 u94 94),(R u86 Z293 86)⟩,⟨(R u10 Z1304 10),(R (R (R Z5284 u20 20) u38 38) u84 84),(R u10 Z1304 10),(R u10 Z1304 10)⟩,⟨Z2327,Z6312,Z2327,Z2327⟩,⟨(R u127 Z3292 127),Z6905,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4880,(R (R Z7671 u104 104) u118 118),(R u79 Z556 79)⟩,⟨Z1510,(R Z5676 u38 38),Z1510,Z1510⟩,⟨(R u49 Z2515 49),(R (R Z6521 u94 94) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3519,Z7015,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z752 79),(R Z5031 u76 76),(R Z7746 u118 118),(R u79 Z752 79)⟩,⟨Z1815,Z5955,Z1815,Z1815⟩,⟨(R u127 Z2837 127),(R Z6638 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3729,Z7251,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3773,Z7279,(R u1 Z8 1)⟩,⟨(R u79 Z793 79),(R (R Z5065 u20 20) u84 84),(R Z7767 u116 116),(R u79 Z793 79)⟩,⟨Z1900,(R Z6004 u104 104),Z1900,Z1900⟩,⟨(R u49 Z2930 49),Z6674,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4176,(R Z7434 u94 94),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1218 88),(R (R (R Z5225 u20 20) u36 36) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u42 Z2147 42),Z6203,(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨Z3177,Z6821,Z3177,Z3177⟩⟩,⟨⟨Z354,(R Z4748 u76 76),(R (R Z7615 u104 104) u116 116),Z354⟩,⟨Z1364,Z5510,Z1364,Z1364⟩,⟨(R u42 Z2360 42),Z6418,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3351,Z6945,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4922 u20 20) u76 76) u84 84),(R Z7693 u94 94),(R u15 Z634 15)⟩,⟨Z1618,Z5740,Z1618,Z1618⟩,⟨(R u113 Z2540 113),Z6556,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,Z7179,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,Z7322,(R u65 Z31 65)⟩,⟨(R u86 Z907 86),Z5112,(R Z7802 u104 104),(R u86 Z907 86)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6036,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u124 Z2995 124),Z6699,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4216 u20 20) u36 36) u84 84),Z7453,(R u65 Z226 65)⟩,⟨Z1262,(R (R Z5247 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2218,(R Z6227 u118 118),Z2218,Z2218⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6838 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u10 (R u1 Z414 1) 10),(R (R (R Z4775 u20 20) u38 38) u84 84),(R Z7638 u94 94),(R u10 (R u1 Z414 1) 10)⟩,⟨Z1406,(R Z5543 u36 36),Z1406,Z1406⟩,⟨(R Z2396 u106 106),Z6458,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3399,Z6978,Z3399,Z3399⟩⟩,⟨⟨(R u10 Z688 10),(R (R Z4970 u38 38) u76 76),(R Z7711 u94 94),(R u10 Z688 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5780 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2645 u116 116),Z6588,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3633,Z7222,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3879,(R Z7349 u94 94),(R u65 Z65 65)⟩,⟨Z1023,(R Z5149 u36 36),(R Z7826 u104 104),Z1023⟩,⟨(R Z2025 u104 104),(R Z6075 u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3061 127),Z6721,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4250 u20 20) u84 84),(R Z7488 u118 118),(R u86 Z276 86)⟩,⟨Z1290,(R (R Z5267 u20 20) u84 84),Z1290,Z1290⟩,⟨(R (R Z2267 u36 36) u60 60),Z6276,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨(R u127 Z3259 127),(R Z6865 u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u42 (R u10 Z478 10) 42),Z4858,(R Z7657 u116 116),(R u42 (R u10 Z478 10) 42)⟩,⟨Z1492,Z5587,Z1492,Z1492⟩,⟨Z2475,(R Z6494 u94 94),Z2475,Z2475⟩,⟨Z3467,Z6996,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5013 u36 36) u76 76),(R (R Z7728 u94 94) u118 118),(R u15 Z737 15)⟩,⟨(R Z1788 u36 36),Z5825,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2750 u118 118),(R Z6618 u116 116),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3684,(R Z7239 u94 94),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4100 u76 76),Z7387,(R u65 Z127 65)⟩,⟨Z1129,Z5171,(R (R Z7846 u116 116) u118 118),Z1129⟩,⟨Z2121,Z6170,Z2121,Z2121⟩,⟨Z3124,Z6781,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z305 15),(R Z4592 u38 38),Z7588,(R u15 Z305 15)⟩,⟨(R u10 Z1308 10),(R (R Z5289 u20 20) u84 84),(R u10 Z1308 10),(R u10 Z1308 10)⟩,⟨Z2331,Z6328,Z2331,Z2331⟩,⟨(R u127 (R u124 Z3296 124) 127),Z6912,(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u10 Z568 10),Z4895,(R Z7676 u118 118),(R u10 Z568 10)⟩,⟨Z1519,Z5684,Z1519,Z1519⟩,⟨(R u49 Z2522 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3525,(R (R Z7019 u104 104) u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z757 79),(R Z5042 u76 76),(R (R Z7751 u104 104) u116 116),(R u79 Z757 79)⟩,⟨Z1853,Z5964,Z1853,Z1853⟩,⟨(R u127 Z2847 127),(R (R Z6643 u104 104) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3741,(R Z7258 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3795,(R Z7285 u118 118),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5070 u20 20) u84 84),(R Z7778 u104 104),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1907,Z6016,Z1907,Z1907⟩,⟨(R u113 Z2946 113),(R Z6680 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4199 u20 20) u84 84),(R Z7440 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5231 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u42 (R u10 Z2151 10) 42),(R Z6208 u104 104),(R u42 (R u10 Z2151 10) 42),(R u42 (R u10 Z2151 10) 42)⟩,⟨Z3194,Z6825,Z3194,Z3194⟩⟩,⟨⟨Z371,Z4757,Z7623,Z371⟩,⟨Z1371,Z5520,Z1371,Z1371⟩,⟨(R Z2372 u38 38),Z6430,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3357,(R Z6964 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R Z7697 u94 94),(R u79 Z647 79)⟩,⟨Z1629,(R (R Z5753 u36 36) u38 38),Z1629,Z1629⟩,⟨(R (R Z2593 u116 116) u118 118),(R Z6561 u118 118),(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3601,Z7189,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3843,Z7334,(R u1 Z36 1)⟩,⟨Z934,(R Z5128 u36 36),Z7814,Z934⟩,⟨(R (R Z1976 u104 104) u118 118),Z6050,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z3016 u106 106),(R (R Z6704 u116 116) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z4220 u20 20) u38 38) u84 84),(R Z7465 u116 116),(R u65 Z237 65)⟩,⟨Z1268,(R (R Z5252 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨(R u63 Z3247 63),Z6843,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4783 u20 20) u84 84),(R Z7642 u94 94),(R u1 Z426 1)⟩,⟨(R u124 Z1424 124),(R Z5551 u38 38),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2400 u106 106),(R Z6468 u104 104),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3417,(R Z6982 u94 94),Z3417,Z3417⟩⟩,⟨⟨Z695,(R Z4976 u76 76),(R (R (R Z7715 u94 94) u104 104) u116 116),Z695⟩,⟨Z1750,(R Z5790 u38 38),Z1750,Z1750⟩,⟨(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60),(R Z6595 u118 118),(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60),(R (R (R (R Z2671 u20 20) u36 36) u50 50) u60 60)⟩,⟨Z3642,(R Z7227 u94 94),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3885,Z7354,(R Z87 u74 74)⟩,⟨(R u86 Z1051 86),(R Z5154 u36 36),(R (R (R Z7830 u104 104) u116 116) u118 118),(R u86 Z1051 86)⟩,⟨Z2039,Z6082,Z2039,Z2039⟩,⟨(R u124 Z3101 124),Z6725,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z284,(R Z4388 u38 38),(R Z7571 u104 104),Z284⟩,⟨Z1295,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1295,Z1295⟩,⟨(R u124 Z2285 124),(R Z6286 u118 118),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3264,Z6870,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z517 15),(R Z4865 u36 36),Z7662,(R u15 Z517 15)⟩,⟨(R Z1496 u94 94),(R Z5654 u38 38),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2479,(R (R Z6505 u94 94) u104 104),Z2479,Z2479⟩,⟨Z3493,Z7000,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5018 u36 36) u76 76),(R (R Z7732 u94 94) u118 118),(R u79 Z744 79)⟩,⟨Z1798,Z5853,Z1798,Z1798⟩,⟨(R (R (R Z2776 u22 22) u38 38) u50 50),Z6626,(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z2776 u22 22) u38 38) u50 50)⟩,⟨Z3690,(R Z7243 u94 94),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4123 u20 20) u84 84),Z7413,Z139⟩,⟨(R Z1154 u24 24),Z5186,(R Z7851 u118 118),(R Z1154 u24 24)⟩,⟨(R Z2133 u106 106),Z6182,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6786 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4637,Z7592,(R u15 Z320 15)⟩,⟨Z1329,(R (R Z5302 u20 20) u84 84),Z1329,Z1329⟩,⟨Z2342,(R Z6339 u116 116),Z2342,Z2342⟩,⟨Z3317,Z6922,Z3317,Z3317⟩⟩,⟨⟨(R u10 Z580 10),(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7680 u118 118),(R u10 Z580 10)⟩,⟨(R Z1525 u22 22),Z5706,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2527 113),Z6536,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3557,(R Z7024 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z761 15),(R Z5048 u76 76),Z7755,(R u15 Z761 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5980,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2855,(R Z6651 u104 104),Z2855,Z2855⟩,⟨Z3756,Z7264,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3811,(R Z7292 u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5102,(R Z7788 u116 116),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R Z6022 u118 118),Z1919,Z1919⟩,⟨(R u113 Z2955 113),Z6686,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z4208 u20 20) u84 84),Z7445,(R u1 Z199 1)⟩,⟨Z1241,(R (R Z5236 u20 20) u84 84),Z1241,Z1241⟩,⟨(R u42 (R u10 Z2155 10) 42),Z6215,(R u42 (R u10 Z2155 10) 42),(R u42 (R u10 Z2155 10) 42)⟩,⟨Z3200,(R Z6829 u94 94),Z3200,Z3200⟩⟩,⟨⟨(R Z379 u24 24),Z4764,(R Z7628 u118 118),(R Z379 u24 24)⟩,⟨Z1389,Z5529,Z1389,Z1389⟩,⟨Z2382,(R Z6440 u116 116),Z2382,Z2382⟩,⟨Z3373,(R Z6969 u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z7702 u94 94) u116 116),(R u79 Z658 79)⟩,⟨(R u88 Z1650 88),(R (R Z5758 u36 36) u38 38),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2597 49),Z6566,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3614,Z7194,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3849,Z7338,(R u10 (R u1 Z40 1) 10)⟩,⟨Z960,Z5137,(R Z7818 u104 104),Z960⟩,⟨Z1984,Z6062,Z1984,Z1984⟩,⟨(R u63 Z3036 63),(R Z6710 u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z247,(R (R Z4236 u20 20) u84 84),(R Z7469 u104 104),Z247⟩,⟨Z1280,(R (R Z5257 u20 20) u84 84),Z1280,Z1280⟩,⟨Z2238,Z6248,Z2238,Z2238⟩,⟨(R u127 Z3251 127),Z6847,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4823,Z7646,(R u65 Z450 65)⟩,⟨Z1447,(R Z5556 u38 38),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6476,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3434,(R Z6987 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R Z719 u74 74),(R Z5001 u76 76),(R Z7719 u94 94),(R Z719 u74 74)⟩,⟨(R Z1759 u106 106),(R Z5802 u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2706 49),Z6600,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z7231 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,(R Z7359 u116 116),(R u1 Z91 1)⟩,⟨(R u86 Z1058 86),(R Z5160 u38 38),(R Z7835 u118 118),(R u86 Z1058 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6091 u116 116),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u124 Z3113 124),(R Z6729 u118 118),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨Z288,Z4420,Z7577,Z288⟩,⟨Z1299,(R (R (R Z5277 u20 20) u38 38) u84 84),Z1299,Z1299⟩,⟨Z2316,Z6298,Z2316,Z2316⟩,⟨(R u63 Z3272 63),Z6880,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4872 u38 38),(R Z7667 u104 104),(R u15 Z531 15)⟩,⟨Z1503,(R Z5664 u36 36),Z1503,Z1503⟩,⟨Z2503,(R Z6514 u94 94),Z2503,Z2503⟩,⟨Z3500,Z7008,Z3500,Z3500⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5024 u38 38) u76 76),(R Z7739 u118 118),(R u79 Z748 79)⟩,⟨Z1811,Z5870,Z1811,Z1811⟩,⟨(R u63 Z2814 63),(R Z6632 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3696,(R Z7247 u94 94),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4135,Z7424,(R Z162 u20 20)⟩,⟨(R u88 Z1161 88),(R (R Z5208 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u42 Z2139 42),(R Z6190 u94 94),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3153 127),Z6808,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4734 u20 20) u76 76) u84 84),Z7596,(R u79 Z335 79)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5307 u20 20) u84 84),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2347,Z6402,Z2347,Z2347⟩,⟨Z3321,Z6936,Z3321,Z3321⟩⟩,⟨⟨Z618,(R Z4910 u76 76),(R (R Z7685 u116 116) u118 118),Z618⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5714 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z6541 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3575,(R Z7031 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z765 15),(R Z5055 u76 76),Z7759,(R u15 Z765 15)⟩,⟨Z1871,(R Z5988 u94 94),Z1871,Z1871⟩,⟨Z2871,Z6660,Z2871,Z2871⟩,⟨Z3761,(R Z7270 u118 118),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3767,(R (R Z7276 u104 104) u118 118),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R (R Z5062 u20 20) u84 84),(R Z7764 u118 118),(R u79 Z787 79)⟩,⟨(R Z1896 u38 38),Z5998,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6668 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4168,Z7430,(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z5222 u20 20) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u42 Z2144 42),Z6199,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3165 127),Z6817,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4743 u76 76),(R Z7610 u118 118),(R u79 Z346 79)⟩,⟨Z1356,(R (R Z5464 u36 36) u38 38),Z1356,Z1356⟩,⟨(R u42 Z2354 42),Z6412,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3326,Z6942,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z631 15),(R Z4917 u76 76),(R (R Z7690 u94 94) u104 104),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5729,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),Z6548,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3585,(R Z7036 u118 118),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3823,(R Z7300 u104 104),(R u65 Z27 65)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5107,(R Z7799 u104 104),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1957,Z6028,Z1957,Z1957⟩,⟨(R u42 Z2984 42),(R Z6695 u118 118),(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z218,(R (R (R Z4213 u20 20) u36 36) u84 84),(R Z7450 u116 116),Z218⟩,⟨Z1257,(R (R Z5243 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2212,(R Z6222 u116 116),Z2212,Z2212⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6835 u94 94),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4772 u20 20) u84 84),(R Z7634 u94 94),(R u88 Z396 88)⟩,⟨Z1395,Z5538,Z1395,Z1395⟩,⟨Z2390,(R Z6452 u94 94),Z2390,Z2390⟩,⟨Z3392,Z6974,Z3392,Z3392⟩⟩,⟨⟨(R u10 Z676 10),(R Z4955 u76 76),(R Z7708 u94 94),(R u10 Z676 10)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5767 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6576 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7216 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7344 u94 94),(R u1 Z45 1)⟩,⟨(R Z966 u84 84),Z5145,(R Z7823 u104 104),(R Z966 u84 84)⟩,⟨Z2019,Z6071,Z2019,Z2019⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6718,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4242 u20 20) u84 84),(R Z7484 u118 118),(R (R Z271 u22 22) u38 38)⟩,⟨Z1287,(R (R Z5263 u20 20) u84 84),Z1287,Z1287⟩,⟨(R u42 Z2246 42),Z6262,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u127 Z3256 127),Z6862,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u42 (R u10 Z472 10) 42),Z4851,Z7652,(R u42 (R u10 Z472 10) 42)⟩,⟨Z1471,Z5580,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6486 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3463,Z6992,Z3463,Z3463⟩⟩,⟨⟨(R u15 Z728 15),(R Z5009 u76 76),(R (R Z7725 u94 94) u118 118),(R u15 Z728 15)⟩,⟨Z1765,(R Z5813 u38 38),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6612,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3668,(R Z7236 u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z7378 u104 104),(R u65 Z117 65)⟩,⟨(R u86 Z1108 86),Z5167,(R Z7843 u116 116),(R u86 Z1108 86)⟩,⟨(R u42 Z2093 42),Z6098,(R u42 Z2093 42),(R u42 Z2093 42)⟩,⟨(R u124 (R Z3121 u116 116) 124),Z6763,(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨Z295,(R Z4568 u36 36),(R (R Z7585 u94 94) u116 116),Z295⟩,⟨(R u10 Z1305 10),(R (R Z5286 u20 20) u84 84),(R u10 Z1305 10),(R u10 Z1305 10)⟩,⟨Z2328,Z6316,Z2328,Z2328⟩,⟨(R u127 Z3293 127),(R Z6906 u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4882,(R Z7672 u104 104),(R u79 Z557 79)⟩,⟨Z1512,(R Z5677 u38 38),Z1512,Z1512⟩,⟨(R u49 Z2518 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3521,(R Z7016 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z753 79),(R Z5032 u76 76),(R Z7748 u104 104),(R u79 Z753 79)⟩,⟨Z1817,Z5956,Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R Z6639 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3733,(R Z7254 u116 116),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,Z7282,(R u1 Z9 1)⟩,⟨(R u79 Z794 79),(R (R Z5067 u20 20) u84 84),(R Z7768 u118 118),(R u79 Z794 79)⟩,⟨Z1901,Z6008,Z1901,Z1901⟩,⟨(R u49 Z2932 49),Z6676,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z189 u76 76),Z4188,(R Z7436 u94 94),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R Z5226 u20 20) u38 38) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R u42 Z2148 42),Z6204,(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3182,(R Z6822 u104 104),Z3182,Z3182⟩⟩,⟨⟨Z360,(R (R Z4751 u20 20) u84 84),(R (R Z7616 u104 104) u118 118),Z360⟩,⟨Z1366,(R Z5512 u38 38),Z1366,Z1366⟩,⟨(R u42 Z2361 42),(R Z6422 u104 104),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3352,Z6961,Z3352,Z3352⟩⟩,⟨⟨Z643,(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z7694 u94 94) u116 116),Z643⟩,⟨Z1619,Z5747,Z1619,Z1619⟩,⟨(R u113 Z2575 113),(R Z6558 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3595,(R Z7181 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3831,Z7331,(R u65 Z32 65)⟩,⟨(R u86 Z908 86),Z5114,Z7803,(R u86 Z908 86)⟩,⟨(R Z1972 u104 104),Z6038,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u124 Z3002 124),Z6700,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4217 u20 20) u38 38) u84 84),(R Z7454 u104 104),(R u65 Z227 65)⟩,⟨Z1264,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1264,Z1264⟩,⟨Z2219,(R Z6228 u118 118),Z2219,Z2219⟩,⟨(R u63 Z3237 63),Z6840,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),(R (R Z4776 u20 20) u84 84),(R Z7639 u94 94),(R u10 (R u1 Z415 1) 10)⟩,⟨(R (R Z1418 u20 20) u60 60),(R Z5545 u36 36),(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R Z2397 u106 106),Z6460,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3412,(R Z6979 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u10 Z689 10),(R Z4971 u76 76),(R (R Z7712 u94 94) u104 104),(R u10 Z689 10)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5783 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2668 u36 36) u50 50) u60 60),(R Z6590 u116 116),(R (R (R Z2668 u36 36) u50 50) u60 60),(R (R (R Z2668 u36 36) u50 50) u60 60)⟩,⟨Z3635,(R Z7224 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3880,(R (R Z7350 u94 94) u116 116),(R u65 Z67 65)⟩,⟨(R Z1045 u22 22),(R Z5151 u36 36),(R (R Z7827 u104 104) u116 116),(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),(R Z6076 u104 104),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),Z6722,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4251 u20 20) u84 84),(R Z7567 u94 94),(R u86 Z281 86)⟩,⟨(R u10 Z1291 10),(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R u10 Z1291 10),(R u10 Z1291 10)⟩,⟨Z2273,Z6280,Z2273,Z2273⟩,⟨(R u127 Z3260 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u10 Z480 10),(R (R Z4859 u36 36) u38 38),(R Z7658 u118 118),(R u10 Z480 10)⟩,⟨Z1493,(R Z5589 u38 38),Z1493,Z1493⟩,⟨Z2476,(R Z6495 u94 94),Z2476,Z2476⟩,⟨Z3488,Z6997,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5015 u36 36) u76 76),(R Z7729 u94 94),(R u15 Z741 15)⟩,⟨(R Z1789 u36 36),Z5828,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2755,(R Z6619 u116 116),Z2755,Z2755⟩,⟨Z3686,(R Z7240 u94 94),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4108 u76 76),(R Z7389 u116 116),(R u65 Z128 65)⟩,⟨Z1141,Z5178,(R Z7848 u118 118),Z1141⟩,⟨Z2125,Z6172,Z2125,Z2125⟩,⟨(R u63 Z3125 63),(R Z6782 u94 94),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4604 u38 38),Z7589,(R u15 Z308 15)⟩,⟨Z1316,(R (R Z5291 u20 20) u84 84),Z1316,Z1316⟩,⟨Z2338,Z6330,Z2338,Z2338⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6914 u116 116),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z573,Z4897,Z7677,Z573⟩,⟨(R Z1521 u22 22),Z5686,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R u49 Z2524 49) u50 50),(R Z6530 u94 94),(R (R u49 Z2524 49) u50 50),(R (R u49 Z2524 49) u50 50)⟩,⟨Z3536,(R (R Z7020 u104 104) u118 118),Z3536,Z3536⟩⟩,⟨⟨Z758,(R Z5043 u76 76),(R (R Z7752 u104 104) u118 118),Z758⟩,⟨Z1859,Z5968,Z1859,Z1859⟩,⟨(R u127 Z2849 127),(R (R Z6644 u104 104) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3742,Z7260,Z3742,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3799,Z7286,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5072 u20 20) u84 84),(R (R Z7779 u104 104) u116 116),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1911,(R Z6018 u116 116),Z1911,Z1911⟩,⟨(R u113 Z2947 113),(R Z6682 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4200 u20 20) u84 84),(R (R Z7441 u94 94) u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5232 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u42 (R u10 Z2152 10) 42),Z6210,(R u42 (R u10 Z2152 10) 42),(R u42 (R u10 Z2152 10) 42)⟩,⟨Z3195,(R Z6826 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R Z376 u24 24),(R Z4758 u36 36),(R Z7625 u118 118),(R Z376 u24 24)⟩,⟨Z1376,(R Z5522 u36 36),Z1376,Z1376⟩,⟨Z2376,Z6434,Z2376,Z2376⟩,⟨Z3359,Z6966,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R (R Z7698 u94 94) u104 104),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),(R (R Z5755 u36 36) u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2594,(R Z6562 u118 118),Z2594,Z2594⟩,⟨Z3602,Z7190,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3845,Z7335,(R u10 (R u1 Z37 1) 10)⟩,⟨Z935,(R Z5129 u38 38),(R (R Z7815 u116 116) u118 118),Z935⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨Z3018,(R Z6706 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4222 u20 20) u84 84),(R Z7466 u118 118),(R u65 Z238 65)⟩,⟨Z1273,(R (R Z5253 u20 20) u84 84),Z1273,Z1273⟩,⟨Z2231,Z6242,Z2231,Z2231⟩,⟨(R u127 Z3248 127),Z6844,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4799,Z7643,(R u65 Z446 65)⟩,⟨(R u124 Z1427 124),(R Z5553 u38 38),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2401,Z6470,Z2401,Z2401⟩,⟨Z3418,(R Z6983 u94 94),Z3418,Z3418⟩⟩,⟨⟨Z706,(R Z4978 u76 76),(R (R (R Z7716 u94 94) u104 104) u118 118),Z706⟩,⟨Z1751,(R Z5791 u38 38),Z1751,Z1751⟩,⟨(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60),(R Z6596 u118 118),(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60),(R (R (R (R Z2673 u20 20) u36 36) u50 50) u60 60)⟩,⟨Z3644,Z7228,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z88,Z3886,(R Z7355 u104 104),Z88⟩,⟨(R u86 Z1052 86),(R Z5156 u36 36),(R (R Z7831 u104 104) u116 116),(R u86 Z1052 86)⟩,⟨Z2040,Z6084,Z2040,Z2040⟩,⟨(R u124 Z3107 124),Z6726,(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R u86 Z285 86),Z4400,Z7573,(R u86 Z285 86)⟩,⟨(R u10 Z1296 10),(R (R (R Z5273 u20 20) u36 36) u84 84),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6288 u118 118),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3266 63),Z6873,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4867 u36 36),(R Z7664 u116 116),(R u15 Z518 15)⟩,⟨(R Z1497 u94 94),Z5655,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2492,(R (R Z6506 u94 94) u104 104),Z2492,Z2492⟩,⟨Z3495,(R Z7002 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5020 u36 36) u76 76),(R Z7734 u104 104),(R u79 Z745 79)⟩,⟨Z1799,Z5857,Z1799,Z1799⟩,⟨(R (R (R Z2778 u22 22) u38 38) u50 50),Z6627,(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R Z2778 u22 22) u38 38) u50 50)⟩,⟨Z3691,(R Z7244 u94 94),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4124 u20 20) u84 84),(R Z7416 u104 104),Z141⟩,⟨(R u88 Z1156 88),Z5187,(R (R Z7852 u116 116) u118 118),(R u88 Z1156 88)⟩,⟨(R Z2134 u106 106),Z6184,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3140 63),(R Z6790 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4680,Z7593,(R u79 Z328 79)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z5303 u20 20) u84 84),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2343,(R Z6342 u118 118),Z2343,Z2343⟩,⟨Z3318,(R Z6925 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u10 Z581 10),(R Z4907 u76 76),Z7681,(R u10 Z581 10)⟩,⟨(R Z1526 u22 22),(R (R Z5708 u36 36) u38 38),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2528 113),Z6538,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3559,Z7026,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z762 15),(R Z5050 u76 76),(R Z7756 u116 116),(R u15 Z762 15)⟩,⟨(R Z1868 u116 116),Z5982,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2859,(R Z6652 u104 104),Z2859,Z2859⟩,⟨Z3758,(R Z7265 u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3813,Z7295,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5103,(R Z7792 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R Z6023 u118 118),Z1920,Z1920⟩,⟨(R u113 Z2956 113),Z6688,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4209 u20 20) u84 84),(R Z7446 u104 104),(R u1 Z200 1)⟩,⟨Z1242,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1242,Z1242⟩,⟨(R u42 (R u10 Z2156 10) 42),Z6216,(R u42 (R u10 Z2156 10) 42),(R u42 (R u10 Z2156 10) 42)⟩,⟨Z3201,(R Z6830 u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u88 Z382 88),Z4765,(R (R Z7630 u116 116) u118 118),(R u88 Z382 88)⟩,⟨Z1390,Z5531,Z1390,Z1390⟩,⟨Z2383,(R Z6442 u118 118),Z2383,Z2383⟩,⟨Z3375,Z6970,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z7703 u94 94) u118 118),(R u79 Z659 79)⟩,⟨(R Z1655 u94 94),(R (R Z5760 u36 36) u38 38),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2598 49),Z6567,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3615,(R Z7195 u104 104),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7339,(R u1 Z41 1)⟩,⟨Z961,(R Z5138 u36 36),(R Z7819 u104 104),Z961⟩,⟨Z2001,Z6063,Z2001,Z2001⟩,⟨(R u63 Z3037 63),(R Z6711 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z249,(R (R Z4237 u20 20) u84 84),(R (R Z7471 u104 104) u116 116),Z249⟩,⟨Z1282,(R (R (R Z5258 u20 20) u36 36) u84 84),Z1282,Z1282⟩,⟨Z2240,(R Z6250 u94 94),Z2240,Z2240⟩,⟨(R u127 Z3252 127),(R Z6849 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4825,Z7647,(R u65 Z452 65)⟩,⟨Z1452,(R Z5558 u38 38),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6478,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3437,(R Z6988 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),(R (R Z5002 u36 36) u76 76),(R (R Z7720 u94 94) u116 116),(R (R Z720 u74 74) u94 94)⟩,⟨(R Z1760 u106 106),(R Z5803 u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2707 49),(R Z6603 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,Z7232,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4032,(R Z7360 u118 118),(R u1 Z92 1)⟩,⟨(R u86 Z1059 86),(R Z5161 u38 38),Z7836,(R u86 Z1059 86)⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z6092 u116 116),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u124 Z3116 124),Z6730,(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨(R u86 Z289 86),(R Z4480 u38 38),(R Z7578 u94 94),(R u86 Z289 86)⟩,⟨(R u10 Z1300 10),(R (R (R Z5279 u20 20) u38 38) u84 84),(R u10 Z1300 10),(R u10 Z1300 10)⟩,⟨Z2318,Z6302,Z2318,Z2318⟩,⟨(R u63 Z3273 63),(R (R Z6881 u116 116) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4873 u38 38),(R Z7668 u104 104),(R u79 Z550 79)⟩,⟨Z1504,(R Z5668 u36 36),Z1504,Z1504⟩,⟨(R Z2504 u104 104),(R Z6516 u94 94),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3501,(R Z7009 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5025 u38 38) u76 76),(R Z7741 u104 104),(R u79 Z749 79)⟩,⟨Z1812,Z5915,Z1812,Z1812⟩,⟨(R u63 Z2815 63),(R Z6634 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3697,Z7248,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4136,Z7425,(R Z163 u36 36)⟩,⟨(R u88 Z1162 88),(R (R Z5210 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u42 (R u10 Z2140 10) 42),(R Z6192 u94 94),(R u42 (R u10 Z2140 10) 42),(R u42 (R u10 Z2140 10) 42)⟩,⟨(R u127 Z3154 127),Z6810,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4737 u76 76),(R Z7603 u118 118),(R u79 Z340 79)⟩,⟨Z1341,(R (R Z5309 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2348,Z6404,Z2348,Z2348⟩,⟨Z3322,Z6937,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4911 u36 36) u76 76),(R Z7686 u116 116),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5716 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),(R Z6542 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3578,(R Z7032 u118 118),Z3578,Z3578⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5058 u20 20) u84 84),(R Z7760 u116 116),(R u15 Z766 15)⟩,⟨Z1887,Z5990,Z1887,Z1887⟩,⟨(R Z2883 u24 24),(R Z6662 u116 116),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3762,(R Z7272 u104 104),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3769,(R Z7277 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z788 79),(R (R (R Z5063 u20 20) u36 36) u84 84),Z7765,(R u79 Z788 79)⟩,⟨Z1897,Z6000,Z1897,Z1897⟩,⟨(R u49 Z2921 49),Z6670,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z174,Z4172,(R Z7431 u116 116),Z174⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5223 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R u42 (R u10 Z2145 10) 42),Z6200,(R u42 (R u10 Z2145 10) 42),(R u42 (R u10 Z2145 10) 42)⟩,⟨(R u127 Z3166 127),(R Z6818 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z349,(R Z4745 u76 76),(R Z7613 u104 104),Z349⟩,⟨Z1357,(R Z5465 u36 36),Z1357,Z1357⟩,⟨(R u42 Z2355 42),Z6414,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3327,(R Z6943 u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z632 15),(R Z4918 u76 76),(R Z7691 u94 94),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5731,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z6550,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3587,Z7176,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,Z7320,(R u65 Z28 65)⟩,⟨(R (R Z888 u20 20) u50 50),Z5110,(R (R Z7800 u104 104) u116 116),(R (R Z888 u20 20) u50 50)⟩,⟨Z1959,Z6034,Z1959,Z1959⟩,⟨(R (R Z2987 u50 50) u60 60),(R Z6696 u118 118),(R (R Z2987 u50 50) u60 60),(R (R Z2987 u50 50) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4214 u20 20) u36 36) u84 84),(R Z7451 u118 118),(R u65 Z221 65)⟩,⟨Z1259,(R (R Z5244 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2214,(R Z6223 u116 116),Z2214,Z2214⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z6836 u94 94) u116 116),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4773 u20 20) u84 84),(R Z7635 u94 94),(R Z401 u104 104)⟩,⟨Z1397,Z5539,Z1397,Z1397⟩,⟨Z2394,Z6454,Z2394,Z2394⟩,⟨Z3395,(R Z6975 u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u10 Z682 10),(R Z4968 u76 76),(R (R Z7709 u94 94) u116 116),(R u10 Z682 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5774 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6580,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,Z7218,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,(R (R Z7346 u94 94) u104 104),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5147,(R (R Z7824 u104 104) u116 116),(R Z967 u84 84)⟩,⟨Z2022,Z6072,Z2022,Z2022⟩,⟨(R u127 Z3056 127),Z6719,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4244 u20 20) u84 84),Z7485,(R (R Z272 u22 22) u38 38)⟩,⟨Z1288,(R (R Z5264 u20 20) u84 84),Z1288,Z1288⟩,⟨Z2249,(R Z6266 u104 104),Z2249,Z2249⟩,⟨(R u127 Z3257 127),(R Z6863 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u42 (R u10 Z474 10) 42),Z4855,(R Z7653 u104 104),(R u42 (R u10 Z474 10) 42)⟩,⟨Z1490,Z5581,Z1490,Z1490⟩,⟨Z2454,(R Z6488 u118 118),Z2454,Z2454⟩,⟨Z3464,(R Z6994 u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z732 15),(R Z5011 u76 76),(R Z7726 u94 94),(R u15 Z732 15)⟩,⟨(R Z1786 u36 36),(R Z5815 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),Z6614,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3670,Z7237,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4084 u36 36) u76 76),(R (R Z7381 u104 104) u118 118),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z5168,(R Z7844 u118 118),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2099,Z6099,Z2099,Z2099⟩,⟨(R u124 (R Z3122 u116 116) 124),Z6767,(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨Z300,(R Z4570 u36 36),(R (R Z7586 u94 94) u118 118),Z300⟩,⟨Z1306,(R (R Z5287 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2329,(R Z6322 u104 104),Z2329,Z2329⟩,⟨(R u127 Z3294 127),Z6907,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4891,Z7673,(R Z562 u76 76)⟩,⟨Z1513,(R Z5679 u38 38),Z1513,Z1513⟩,⟨(R u49 Z2519 49),(R (R Z6523 u94 94) u116 116),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3522,(R Z7017 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z754 79),(R Z5033 u76 76),(R Z7749 u104 104),(R u79 Z754 79)⟩,⟨Z1846,Z5962,Z1846,Z1846⟩,⟨(R u127 Z2841 127),(R Z6640 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3735,(R Z7255 u118 118),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3793,Z7283,(R u1 Z12 1)⟩,⟨(R Z810 u76 76),(R (R Z5068 u20 20) u84 84),(R Z7774 u118 118),(R Z810 u76 76)⟩,⟨Z1905,Z6012,Z1905,Z1905⟩,⟨(R u113 Z2940 113),(R Z6678 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4194 u20 20) u84 84),(R (R Z7437 u94 94) u104 104),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5227 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u42 (R u10 Z2149 10) 42),(R Z6206 u104 104),(R u42 (R u10 Z2149 10) 42),(R u42 (R u10 Z2149 10) 42)⟩,⟨Z3186,Z6823,Z3186,Z3186⟩⟩,⟨⟨Z364,Z4754,(R Z7617 u104 104),Z364⟩,⟨Z1369,Z5515,Z1369,Z1369⟩,⟨Z2364,(R Z6423 u104 104),Z2364,Z2364⟩,⟨Z3353,Z6962,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R (R Z7695 u94 94) u118 118),(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),Z5749,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2576 113),(R Z6559 u116 116),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3596,(R Z7185 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3832,(R Z7332 u94 94),(R u65 Z34 65)⟩,⟨(R Z914 u84 84),Z5116,(R Z7810 u118 118),(R Z914 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6040,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u124 Z3004 124),(R (R Z6702 u116 116) u118 118),(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4218 u20 20) u38 38) u84 84),(R Z7461 u104 104),(R u65 Z232 65)⟩,⟨Z1265,(R (R (R Z5249 u20 20) u38 38) u84 84),Z1265,Z1265⟩,⟨Z2224,Z6230,Z2224,Z2224⟩,⟨(R u63 Z3241 63),(R Z6841 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4780 u20 20) u84 84),(R (R Z7640 u94 94) u116 116),(R u1 Z420 1)⟩,⟨(R (R Z1420 u20 20) u60 60),(R Z5546 u36 36),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨Z2398,Z6462,Z2398,Z2398⟩,⟨Z3413,(R Z6980 u118 118),Z3413,Z3413⟩⟩,⟨⟨(R u10 Z690 10),(R Z4973 u76 76),(R (R Z7713 u94 94) u104 104),(R u10 Z690 10)⟩,⟨Z1712,(R Z5785 u36 36),Z1712,Z1712⟩,⟨(R (R (R Z2669 u20 20) u50 50) u60 60),(R Z6591 u116 116),(R (R (R Z2669 u20 20) u50 50) u60 60),(R (R (R Z2669 u20 20) u50 50) u60 60)⟩,⟨Z3639,(R Z7225 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,(R (R Z7351 u94 94) u118 118),(R u65 Z68 65)⟩,⟨(R Z1046 u22 22),(R Z5152 u36 36),(R (R Z7828 u104 104) u118 118),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),Z6078,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),Z6723,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z282,(R (R Z4252 u20 20) u84 84),Z7568,Z282⟩,⟨Z1293,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1293,Z1293⟩,⟨(R u124 Z2274 124),(R Z6282 u116 116),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u127 Z3261 127),(R (R Z6867 u104 104) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z512,(R Z4860 u36 36),Z7659,Z512⟩,⟨(R Z1494 u94 94),Z5639,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2477,(R Z6496 u94 94),Z2477,Z2477⟩,⟨Z3489,(R Z6998 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5016 u36 36) u76 76),(R (R (R Z7730 u94 94) u116 116) u118 118),(R u79 Z742 79)⟩,⟨Z1796,Z5834,Z1796,Z1796⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z6620 u116 116),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩,⟨Z3688,(R (R Z7241 u94 94) u104 104),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4121 u20 20) u84 84),(R Z7397 u118 118),(R u65 Z129 65)⟩,⟨Z1142,Z5179,(R (R Z7849 u116 116) u118 118),Z1142⟩,⟨(R Z2130 u106 106),Z6174,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3126 63),Z6783,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4606 u38 38),(R Z7590 u104 104),(R u15 Z309 15)⟩,⟨Z1318,(R (R Z5299 u20 20) u84 84),Z1318,Z1318⟩,⟨Z2339,Z6336,Z2339,Z2339⟩,⟨(R u127 Z3298 127),(R Z6915 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u10 Z576 10),Z4900,Z7678,(R u10 Z576 10)⟩,⟨(R Z1522 u22 22),Z5702,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2525 113),(R Z6532 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3542,(R Z7021 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z759 15),(R Z5044 u76 76),(R Z7753 u104 104),(R u15 Z759 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5970,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u127 Z2850 127),(R (R Z6647 u104 104) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3746,(R Z7262 u116 116),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3800,Z7289,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5088,(R (R Z7780 u104 104) u118 118),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z6019 u116 116),Z1912,Z1912⟩,⟨(R u113 Z2952 113),(R Z6683 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z194,(R (R Z4204 u20 20) u84 84),(R Z7443 u94 94),Z194⟩,⟨Z1236,(R (R Z5234 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u42 Z2153 42),Z6212,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3196,(R Z6827 u118 118),Z3196,Z3196⟩⟩,⟨⟨(R Z377 u24 24),(R Z4759 u38 38),Z7626,(R Z377 u24 24)⟩,⟨Z1381,(R Z5523 u38 38),Z1381,Z1381⟩,⟨Z2377,Z6436,Z2377,Z2377⟩,⟨Z3366,Z6967,Z3366,Z3366⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R Z7700 u94 94),(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),(R (R Z5756 u36 36) u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2595 49),(R Z6563 u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3604,(R Z7191 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R Z7336 u104 104),(R u1 Z38 1)⟩,⟨(R Z940 u20 20),Z5134,(R Z7816 u116 116),(R Z940 u20 20)⟩,⟨Z1978,Z6056,Z1978,Z1978⟩,⟨(R u63 Z3030 63),(R Z6707 u116 116),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4224 u20 20) u84 84),Z7467,(R u65 Z239 65)⟩,⟨Z1274,(R (R Z5254 u20 20) u84 84),Z1274,Z1274⟩,⟨Z2236,Z6244,Z2236,Z2236⟩,⟨(R u127 Z3249 127),(R Z6845 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4814,Z7644,(R u65 Z447 65)⟩,⟨(R u124 Z1433 124),(R Z5554 u38 38),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6472,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z6984 u94 94),Z3420,Z3420⟩⟩,⟨⟨Z712,(R Z4987 u76 76),(R (R Z7717 u94 94) u104 104),Z712⟩,⟨Z1754,(R Z5792 u38 38),Z1754,Z1754⟩,⟨Z2700,Z6598,Z2700,Z2700⟩,⟨Z3645,Z7229,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3980,Z7356,(R u1 Z89 1)⟩,⟨(R u86 Z1053 86),(R Z5157 u38 38),(R (R Z7832 u104 104) u118 118),(R u86 Z1053 86)⟩,⟨Z2050,Z6088,Z2050,Z2050⟩,⟨(R u124 Z3109 124),Z6727,(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨Z286,Z4404,(R Z7575 u116 116),Z286⟩,⟨Z1297,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1297,Z1297⟩,⟨Z2295,Z6290,Z2295,Z2295⟩,⟨(R u63 Z3267 63),(R Z6876 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4868 u38 38),(R Z7665 u118 118),(R u15 Z519 15)⟩,⟨Z1499,Z5659,Z1499,Z1499⟩,⟨Z2493,(R (R Z6507 u94 94) u104 104),Z2493,Z2493⟩,⟨Z3496,Z7005,Z3496,Z3496⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5021 u38 38) u76 76),Z7736,(R u79 Z746 79)⟩,⟨Z1800,Z5859,Z1800,Z1800⟩,⟨(R (R (R Z2779 u22 22) u38 38) u50 50),Z6628,(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z2779 u22 22) u38 38) u50 50)⟩,⟨Z3692,(R (R Z7245 u94 94) u116 116),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z146,Z4132,Z7422,Z146⟩,⟨(R u88 Z1158 88),Z5189,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2135,Z6186,Z2135,Z2135⟩,⟨(R u127 Z3151 127),Z6792,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4694,(R Z7594 u116 116),(R u79 Z331 79)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5304 u20 20) u84 84),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2344,(R Z6343 u118 118),Z2344,Z2344⟩,⟨Z3319,Z6931,Z3319,Z3319⟩⟩,⟨⟨Z585,(R Z4908 u76 76),(R Z7682 u116 116),Z585⟩,⟨Z1553,(R Z5709 u36 36),Z1553,Z1553⟩,⟨(R u113 Z2529 113),Z6539,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3560,Z7027,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z763 15),(R Z5051 u76 76),(R Z7757 u118 118),(R u15 Z763 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5984,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2860,Z6654,Z2860,Z2860⟩,⟨Z3759,Z7267,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3814,(R Z7296 u94 94),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5104,(R (R Z7794 u116 116) u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R Z6024 u118 118),Z1922,Z1922⟩,⟨(R u113 Z2958 113),(R Z6690 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4210 u20 20) u84 84),Z7447,(R u1 Z201 1)⟩,⟨Z1251,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1251,Z1251⟩,⟨Z2189,Z6218,Z2189,Z2189⟩,⟨Z3209,(R Z6831 u94 94),Z3209,Z3209⟩⟩,⟨⟨(R u88 Z385 88),Z4767,(R Z7631 u116 116),(R u88 Z385 88)⟩,⟨Z1392,(R Z5532 u36 36),Z1392,Z1392⟩,⟨Z2384,Z6446,Z2384,Z2384⟩,⟨Z3376,(R Z6971 u94 94),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z7704 u94 94),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5762 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2610 49),Z6568,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3616,Z7196,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7340 u116 116),(R u1 Z42 1)⟩,⟨Z963,(R Z5139 u38 38),(R (R Z7820 u104 104) u116 116),Z963⟩,⟨Z2002,Z6064,Z2002,Z2002⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6712 u118 118),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4238 u20 20) u84 84),(R (R Z7472 u104 104) u118 118),(R Z268 u22 22)⟩,⟨Z1283,(R (R (R Z5259 u20 20) u38 38) u84 84),Z1283,Z1283⟩,⟨Z2241,(R Z6252 u94 94),Z2241,Z2241⟩,⟨(R u127 Z3253 127),(R Z6854 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4838,(R Z7649 u116 116),(R Z455 u74 74)⟩,⟨Z1453,Z5563,Z1453,Z1453⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6480,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3446,(R (R Z6989 u94 94) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R Z721 u94 94),(R Z5004 u76 76),(R Z7722 u94 94),(R Z721 u94 94)⟩,⟨Z1761,(R Z5807 u38 38),Z1761,Z1761⟩,⟨(R u49 Z2719 49),Z6606,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,Z7233,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4053 u20 20) u76 76) u84 84),Z7361,(R u1 Z104 1)⟩,⟨Z1075,(R Z5162 u38 38),Z7839,Z1075⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z6094 u118 118),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u124 (R Z3118 u116 116) 124),Z6752,(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u86 Z290 86),Z4511,(R (R Z7581 u94 94) u104 104),(R u86 Z290 86)⟩,⟨(R u10 Z1302 10),(R (R (R Z5281 u20 20) u38 38) u84 84),(R u10 Z1302 10),(R u10 Z1302 10)⟩,⟨Z2319,(R Z6306 u94 94),Z2319,Z2319⟩,⟨(R u63 Z3274 63),(R Z6882 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4877,(R Z7669 u104 104),(R u79 Z551 79)⟩,⟨Z1506,(R Z5669 u36 36),Z1506,Z1506⟩,⟨(R Z2505 u104 104),(R Z6518 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3505,(R Z7013 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5026 u38 38) u76 76),Z7743,(R u79 Z750 79)⟩,⟨Z1813,Z5935,Z1813,Z1813⟩,⟨(R u63 Z2826 63),(R Z6635 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,Z7249,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4140,Z7426,(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 Z1165 88),(R (R Z5211 u20 20) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u42 Z2141 42),Z6194,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3162 127),(R Z6811 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4740 u76 76),Z7604,(R u79 Z341 79)⟩,⟨Z1343,(R (R Z5311 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u42 Z2349 42),(R Z6406 u94 94),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3323,Z6938,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4912 u38 38) u76 76),(R Z7687 u118 118),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5722 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),(R Z6543 u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3579,Z7033,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5059 u20 20) u84 84),(R Z7761 u118 118),(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),Z5992,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2884 u24 24),(R Z6663 u116 116),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3763,(R Z7273 u104 104),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34179 ok34179)
