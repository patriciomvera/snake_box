import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27408 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 127556503011396) (lf 57349)) (node (lf 88859811120682653817520134) (lf 1080977171206242382) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393167559) (lf 116559910174766) (lf 118211393167559) (lf 118211393167559)) (node (lf 8255283307) (lf 91262015537160) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476885643) (lf 3293523) (lf 1062970465587003472) (lf 11476885643)) (node (lf 130304812884109) (lf 113259361976336) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410819158163) (lf 954863184614424630) (lf 120410819158163) (lf 120410819158163)) (node (lf 8255348851) (lf 9395404812) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 119857237147676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 1080987069293920352) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445145505848) (lf 108857557303316) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282853224602) (lf 819749701120606252) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 68723839311901) (lf 1008898683561574440) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 891789698409218060) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 120952453791780) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3522871) (lf 15838576720) (lf 7158066364012550996100)) (node (lf 57727112241161) (lf 6862891436130552741904) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 1080963973643681844) (lf 1663051) (lf 1663051)) (node (lf 62129722712109) (lf 846767993437601800) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 702640716170477700) (lf 3375457) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1071961176664260750) (lf 900812294920142876) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 113262180548666) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 111060070252556) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642887) (lf 105564055560256) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 95668786282536) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 131955623329876) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 134148203937812) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1564833) (lf 1335348) (lf 1564833) (lf 1564833)) (node (lf 516151) (lf 100067101294636) (lf 516151) (lf 516151)) (node (lf 7315693637) (lf 115455096930340) (lf 7315693637) (lf 7315693637)) (node (lf 3440907) (lf 129753513033766) (lf 3440907) (lf 3440907)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 990889780731052082) (lf 2617319431)) (node (lf 58827831894059) (lf 774698304234946576) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535523139599) (lf 116561655005236) (lf 44535523139599) (lf 44535523139599)) (node (lf 1957999) (lf 655368) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3309929) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322978) (lf 819740897712701468) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134705007206611) (lf 117660629778496) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443654372) (lf 134148203511828) (lf 16443654372) (lf 16443654372))) (node (node (lf 10537361555) (lf 1080953530431176720) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 819747499480105000) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890928797) (lf 8043735292514105196622) (lf 123709890928797) (lf 123709890928797)) (node (lf 974959) (lf 11945787428) (lf 974959) (lf 974959))) (node (node (lf 6510092321) (lf 864793393975787578) (lf 6510092321) (lf 6510092321)) (node (lf 1153027620231151776) (lf 119858310889516) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 6912794663) (lf 945864779774967878) (lf 6912794663) (lf 6912794663)) (node (lf 3326229) (lf 11409227818) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1188972292462395396) (lf 3293515) (lf 9003002003250161090620) (lf 1188972292462395396)) (node (lf 8633913991695749628042) (lf 6863008529720864587792) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890756686) (lf 963886874261880884) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1974385) (lf 990895278289027080) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3178869) (lf 1543675923) (lf 1543675923)) (node (lf 64325524299813) (lf 837755300651417628) (lf 64325524299813) (lf 64325524299813)) (node (lf 118211661586583) (lf 13826064462) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 15838576660) (lf 16577781975) (lf 16577781975))) (node (node (lf 51131384569877) (lf 92362466721827) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 109962438082600) (lf 1548349) (lf 1548349)) (node (lf 53332555800657) (lf 1080981566635507798) (lf 53332555800657) (lf 53332555800657)) (node (lf 2105473) (lf 1062947375842476068) (lf 2105473) (lf 2105473))) (node (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 117111478853765) (lf 864786790262145070) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282196226605860028456) (lf 2416082952) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326245) (lf 12348751928) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3522863) (lf 13288276038) (lf 155659)) (node (lf 127005875364007) (lf 1080981569252753494) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023109831) (lf 131953073193006) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 101158828146696) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 3408215) (lf 9003002015344788996178) (lf 1155085)) (node (lf 1062952877763674252) (lf 131951059927056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8043744303020015894674) (lf 1080963974181027894) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986896947) (lf 9395535884) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981059645553156100) (lf 3539325) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 135802102669479) (lf 10469998620) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 131954818121840) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615707) (lf 1098989367538040852) (lf 8389615707) (lf 8389615707))) (node (node (lf 270363) (lf 927836092177694764) (lf 270363) (lf 270363)) (node (lf 68723570745373) (lf 95669054717996) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990887) (lf 778260) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 1099008059235991588) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3440955) (lf 15570108504) (lf 2483101701)) (node (lf 57728185999369) (lf 8855139796094808195088) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175328513094792527882) (lf 12482723892) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 68726792429613) (lf 801734195516096520) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 774704907479523460) (lf 3490145) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 32439284441139) (lf 8264898035527627112476) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672078421) (lf 927843786141843514) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415221) (lf 120955675049996) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12349341846) (lf 756694357259911184) (lf 12349341846) (lf 12349341846)) (node (lf 66524279119913) (lf 927833887449972776) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605909) (lf 123159664394326) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 765703198936973348) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1564827) (lf 123156241842228) (lf 1564827) (lf 1564827)) (node (lf 1564855) (lf 105564659515436) (lf 1564855) (lf 1564855)) (node (lf 6778560549) (lf 13153894463) (lf 6778560549) (lf 6778560549)) (node (lf 3293453) (lf 9002812839971183280166) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79187223900077411688054791) (lf 3293509) (lf 9003074055346641010738) (lf 79187223900077411688054791)) (node (lf 90068884532267569981440010) (lf 8264916043329066860560) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 131405532717255) (lf 13422788660) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584210991) (lf 15570108424) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842263877932630150) (lf 3244397) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638579237) (lf 10469408796) (lf 31339638579237) (lf 31339638579237)) (node (lf 120960574963908) (lf 12885884992) (lf 120960574963908) (lf 120960574963908)) (node (lf 2023543) (lf 1062942977795899412) (lf 2023543) (lf 2023543))) (node (node (lf 12550627475) (lf 774708756574732316) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550600218) (lf 8264979106917989695528) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 121510666338460) (lf 981897976518230094) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105595) (lf 13288128548) (lf 2105595) (lf 2105595))) (node (node (lf 15100813469) (lf 981886984287633466) (lf 15100813469) (lf 15100813469)) (node (lf 614467) (lf 11543740460) (lf 614467) (lf 614467)) (node (lf 15638257863) (lf 990907373118521426) (lf 15638257863) (lf 15638257863)) (node (lf 3490077) (lf 134151828045866) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2885787659) (lf 3457359) (lf 9002956971651933814852) (lf 2885787659)) (node (lf 59926403964965) (lf 819734305072136208) (lf 59926403964965) (lf 59926403964965)) (node (lf 50033618231379) (lf 117656066375732) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323242088) (lf 1062958370958917640) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3342709) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025198314593337364) (lf 7600923335263932383260) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 15034024032) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440393833) (lf 1044932977064558612) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85837127663781805736280076) (lf 837761900606865448) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 68723839311931) (lf 123156577386536) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471083827036192) (lf 76972189384712) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067521) (lf 103359462211620) (lf 8658067521) (lf 8658067521))) (node (node (lf 88253503491431971867082756) (lf 1638563) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 954873085387358340) (lf 1008901980485484590) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789388489) (lf 97859890479112) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326247) (lf 108864268189756) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3309875) (lf 13556711498) (lf 1204357)) (node (lf 8486322021408760414342) (lf 119857707188314) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 1008901982096457774) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 5369004040) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887652990688889487364) (lf 3277145) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 927820696397660176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1744981) (lf 7600923351756606799930) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 91268860657676) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 3473791) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 85770229448732) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439131) (lf 119860592590926) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255135803) (lf 129749620490260) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 1080958479508570156) (lf 221199) (lf 221199)) (node (lf 106115557073053) (lf 864785690750517292) (lf 106115557073053) (lf 106115557073053)) (node (lf 1990819) (lf 111057050353684) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 103365233573926) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 129757136912476) (lf 4630618117)) (node (lf 12349415590) (lf 6862945479326081286160) (lf 12349415590) (lf 12349415590)) (node (lf 120410416439435) (lf 1008908577555300404) (lf 120410416439435) (lf 120410416439435)) (node (lf 132507057873069) (lf 990885382684229640) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301739535) (lf 3228003) (lf 5301739535) (lf 5301739535)) (node (lf 92484965266054652776169490) (lf 6862963500321660567580) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327403610133) (lf 1080966173204283450) (lf 64327403610133) (lf 64327403610133)) (node (lf 66528306044981) (lf 8117414146134136815628) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269787) (lf 837759150552727568) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1080956277062271016) (lf 12953526455) (lf 12953526455)) (node (lf 53332555767837) (lf 123159932829786) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 846767993437601828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564815) (lf 12215148598) (lf 1564815) (lf 1564815)) (node (lf 11806492703664705601592) (lf 13423181868) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443613413) (lf 778328) (lf 16443613413) (lf 16443613413)) (node (lf 3457297) (lf 9002857875967457067046) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355901063) (lf 3227975) (lf 9002893916859104002108) (lf 13355901063)) (node (lf 102815948431499) (lf 837748699420852240) (lf 102815948431499) (lf 102815948431499)) (node (lf 999912930287337614) (lf 14630469684) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194343) (lf 882803388063301640) (lf 16175194343) (lf 16175194343))) (node (node (lf 18143082815497) (lf 3375473) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325524299827) (lf 1080949679992504348) (lf 64325524299827) (lf 64325524299827)) (node (lf 1761367) (lf 954868682172563520) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 13153894420) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698373275) (lf 864780749122306076) (lf 14698373275) (lf 14698373275)) (node (lf 103916399583387) (lf 8265006128515753967656) (lf 103916399583387) (lf 103916399583387)) (node (lf 778331) (lf 1080977168320561230) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 720932) (lf 2056439) (lf 2056439))) (node (node (lf 12953329809) (lf 102265521143866) (lf 12953329809) (lf 12953329809)) (node (lf 1663171) (lf 954857687324721196) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 127550328922200) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 11946033202) (lf 3473695) (lf 3473695)))) (node (node (node (lf 5033517067) (lf 3244369) (lf 9003074065242245660740) (lf 5033517067)) (node (lf 33538124849165) (lf 8264979093723850162192) (lf 33538124849165) (lf 33538124849165)) (node (lf 102158438020456222141603906) (lf 105565330604086) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141303419347177) (lf 120952453791752) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12013756563) (lf 3424633) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508519) (lf 13423050780) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526426882133) (lf 963886881912307796) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926621122649) (lf 103359462211604) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 121506572230797) (lf 981877088682983464) (lf 121506572230797) (lf 121506572230797)) (node (lf 33539064438813) (lf 7896161319033439420456) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564941984) (lf 111057050353672) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8657969249) (lf 1044942872669356068) (lf 8657969249) (lf 8657969249))) (node (node (lf 1368103) (lf 14362001443) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8855256906177794457646) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 108856348934152) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3244331) (lf 120958896275516) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 14093533264) (lf 1335431)) (node (lf 22542605918217) (lf 131952335093872) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490503876) (lf 12214255668) (lf 13490503876) (lf 13490503876)) (node (lf 15772246187) (lf 129749620129800) (lf 15772246187) (lf 15772246187))) (node (node (lf 95117487743109) (lf 3490139) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384971407) (lf 1080943083460100112) (lf 131403384971407) (lf 131403384971407)) (node (lf 48933972369429) (lf 13423296570) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 101164465455116) (lf 16577880275) (lf 16577880275))) (node (node (lf 1761431) (lf 92369916026920) (lf 1761431) (lf 1761431)) (node (lf 35737953558581) (lf 94569274638376) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191345281055680184474) (lf 13825441870) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1098993765584617492) (lf 16846250171) (lf 16846250171))) (node (node (lf 86441664369572614215221262) (lf 11678277678) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 103916332482716) (lf 963864884029063212) (lf 103916332482716) (lf 103916332482716)) (node (lf 7852597349) (lf 127550328922132) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 115459861659686) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3473729) (lf 134156257230956) (lf 13221601413)) (node (lf 15570763945) (lf 7895963147455695224848) (lf 15570763945) (lf 15570763945)) (node (lf 1053955576127045770) (lf 954868679756480564) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080994218402152620) (lf 12616957960) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9731956871) (lf 3424615) (lf 9731956871) (lf 9731956871)) (node (lf 102816619585683) (lf 774704906136551452) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327135043605) (lf 954873085050912832) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 5369004052) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 6107144219) (lf 954852740864573456) (lf 6107144219) (lf 6107144219)) (node (lf 1531963) (lf 100066832859176) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 15033401440) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056863) (lf 1098969576328445988) (lf 1056863) (lf 1056863))) (node (node (lf 4362346525) (lf 1008906383028650038) (lf 4362346525) (lf 4362346525)) (node (lf 106115557171361) (lf 109962706518060) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 16375513183) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 107763548586026) (lf 3178773) (lf 3178773)))) (node (node (node (lf 22541129293829) (lf 3162443) (lf 1098981670956695612) (lf 22541129293829)) (node (lf 6862972516324592599178) (lf 954842291477315600) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 62128917192783) (lf 1015860) (lf 62128917192783) (lf 62128917192783)) (node (lf 16040943791) (lf 1098976173398310920) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170764) (lf 3482023) (lf 87970662170764) (lf 87970662170764)) (node (lf 31339638464533) (lf 7084387479601361141788) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 8855446067257749012544) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 14093533204) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888187405) (lf 1008895937198424092) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224227824150620029098) (lf 963880282695057448) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827035) (lf 981902374564741206) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 16375513124) (lf 2023615) (lf 2023615))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 1459221259480481796) (lf 1008900882584829996) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642343) (lf 76968229961736) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195173) (lf 129754318340146) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11476770955) (lf 3162451) (lf 1098993765584617552) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 8265006115321614434320) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 102158438020456222074355730) (lf 1008916279908368438) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 140753663541484) (lf 1062977062656868360) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 29139004465171) (lf 3187075) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 109961632776220) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977364) (lf 1008923977697722454) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 66527500640313) (lf 945863679390810132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121508719763613) (lf 92367298560035) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738221977629) (lf 8265105207707556298792) (lf 35738221977629) (lf 35738221977629)) (node (lf 942183) (lf 129749620613128) (lf 942183) (lf 942183)) (node (lf 17248952513) (lf 127550328799268) (lf 17248952513) (lf 17248952513))) (node (node (lf 56628540203047) (lf 16107462768) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736550504854511682) (lf 7896071250339426730030) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1080992019110232232) (lf 120952453234696) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3375405) (lf 111063828348996) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 129755526299716) (lf 155653)) (node (lf 100617059377319) (lf 113260637421646) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 117659421818926) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 93461307228168) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624369291) (lf 3342675) (lf 1098999263142838352) (lf 13624369291)) (node (lf 103365704237196) (lf 116557896908816) (lf 103365704237196) (lf 103365704237196)) (node (lf 133604958691475) (lf 8043744286519220420662) (lf 133604958691475) (lf 133604958691475)) (node (lf 7852679251) (lf 76971719688204) (lf 7852679251) (lf 7852679251))) (node (node (lf 10182981059645553156114) (lf 3441021) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 101717107957911) (lf 123155772080156) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398278219) (lf 123158725066848) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 1062958370958917652) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615939724) (lf 837764099630121004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 33538661785629) (lf 1008898683830009896) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990885) (lf 76972190007308) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 134148203937828) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1089541) (lf 3178809) (lf 16375513168) (lf 1089541)) (node (lf 31338833158153) (lf 7084252365015470014480) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979639883) (lf 100063880069172) (lf 58829979639883) (lf 58829979639883)) (node (lf 68726792478765) (lf 91264834125832) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 774698310208405636) (lf 3408225) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664227982) (lf 92369446043676) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 46734814781461) (lf 116560715481146) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 9395896332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429905047) (lf 113260637044803) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 837761893560385576) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555817045) (lf 14228062292) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 1098999263142838292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1826977) (lf 548916) (lf 1826977) (lf 1826977)) (node (lf 516143) (lf 819749698234925100) (lf 516143) (lf 516143)) (node (lf 7315693605) (lf 6376063012) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 134151559610406) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 1098976173398556722) (lf 4764803079)) (node (lf 90068884532267570048622626) (lf 7084324422609508073488) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 100948774286038799349235726) (lf 117661166649396) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 7584211051) (lf 14093533192) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 3342697) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177395601554) (lf 837755296490618908) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 134704470319301) (lf 119859653066816) (lf 134704470319301) (lf 134704470319301)) (node (lf 16443654356) (lf 11140382740) (lf 16443654356) (lf 16443654356))) (node (node (lf 10537361547) (lf 89619862323216) (lf 10537361547) (lf 10537361547)) (node (lf 67623924949035) (lf 900822191330246696) (lf 67623924949035) (lf 67623924949035)) (node (lf 123160135155924) (lf 8265105228598277226574) (lf 123160135155924) (lf 123160135155924)) (node (lf 974943) (lf 12348489764) (lf 974943) (lf 974943))) (node (node (lf 1319069) (lf 12483584058) (lf 1319069) (lf 1319069)) (node (lf 1153027620231119008) (lf 123156845821996) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108203214782563847118569510) (lf 108858027212870) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391773) (lf 120957688315946) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188972292932182022) (lf 3342667) (lf 107758045757508) (lf 1188972292932182022)) (node (lf 1417261) (lf 7896026197850478526480) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076880) (lf 1008922871206674484) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 62129856946281) (lf 1044938474622779400) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3195253) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 837755300919853084) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164759) (lf 14228717652) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781943) (lf 16375513108) (lf 16577781943) (lf 16577781943))) (node (node (lf 51131384569869) (lf 92369915904040) (lf 51131384569869) (lf 51131384569869)) (node (lf 35738222026805) (lf 113260972589096) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095537232) (lf 1080987063925211232) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 8658067577) (lf 1098976173398310948) (lf 8658067577) (lf 8658067577))) (node (node (lf 1400995) (lf 1008911876090257472) (lf 1400995) (lf 1400995)) (node (lf 125907571875973) (lf 109962840145966) (lf 125907571875973) (lf 125907571875973)) (node (lf 132506789404873) (lf 91262015406088) (lf 132506789404873) (lf 132506789404873)) (node (lf 3162407) (lf 127555697705016) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 129755660517446) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 117658683899990) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489772093634) (lf 11677925422) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 103358119837704) (lf 16846266603) (lf 16846266603))) (node (node (lf 15944059559947) (lf 3424599) (lf 1098999263142838360) (lf 15944059559947)) (node (lf 129754989961356) (lf 9664659472) (lf 129754989961356) (lf 129754989961356)) (node (lf 8929188018558074372242) (lf 1080963974449463350) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8255332403) (lf 801717702841630732) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 3359103) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 7896134290838605381660) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 13422788728) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615675) (lf 115454224498708) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 963864889196724268) (lf 270359) (lf 270359)) (node (lf 106115557187757) (lf 8264925065921484406828) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892515) (lf 97862910623764) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 6936741474914936373286) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3473723) (lf 15838576728) (lf 4630585349)) (node (lf 10920724715757726105608) (lf 702640714760290320) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12175328519691862294538) (lf 927843783054671924) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314408036) (lf 891806189405683720) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 30240126951443) (lf 756690507358601244) (lf 30240126951443) (lf 30240126951443)) (node (lf 51133264076821) (lf 8043744288718243676218) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867109) (lf 127552744914956) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1507478) (lf 774708755769425936) (lf 1507478) (lf 1507478)) (node (lf 66524816023593) (lf 954855485616848936) (lf 66524816023593) (lf 66524816023593)) (node (lf 51133398294557) (lf 131955757547606) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 11140382756) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1237135) (lf 10939760692) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 7896071249239915102252) (lf 1564847) (lf 1564847)) (node (lf 15906709733) (lf 13154115652) (lf 15906709733) (lf 15906709733)) (node (lf 3326221) (lf 6936804525309719674918) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3342661) (lf 1044936275599687736) (lf 11208351879)) (node (lf 102816082665643) (lf 774698308798349328) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 13825065012) (lf 113813078204559) (lf 113813078204559)) (node (lf 7449927727) (lf 15838576648) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 64325255864371) (lf 954848888547082268) (lf 64325255864371) (lf 64325255864371)) (node (lf 134155184283858) (lf 12885917760) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121147507) (lf 11945787412) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111123) (lf 89620667072540) (lf 14698111123) (lf 14698111123)) (node (lf 103916399648939) (lf 900825489865179176) (lf 103916399648939) (lf 103916399648939)) (node (lf 123160135106716) (lf 981897976786665550) (lf 123160135106716) (lf 123160135106716)) (node (lf 2105591) (lf 13556596772) (lf 2105591) (lf 2105591))) (node (node (lf 1319057) (lf 1008908582051905594) (lf 1319057) (lf 1319057)) (node (lf 680003) (lf 7896161321232462676012) (lf 680003) (lf 680003)) (node (lf 15638257831) (lf 1044950569250971730) (lf 15638257831) (lf 15638257831)) (node (lf 3522845) (lf 101167015591986) (lf 3522845) (lf 3522845)))) (node (node (node (lf 5033271307) (lf 3490127) (lf 1098986069003272260) (lf 5033271307)) (node (lf 33538124898317) (lf 7084387473004291375120) (lf 33538124898317) (lf 33538124898317)) (node (lf 63228026216531) (lf 123153624596532) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242064) (lf 1098987168514752520) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 82814444134824463330082835) (lf 3252619) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1499191) (lf 8265006121918684200988) (lf 1499191) (lf 1499191)) (node (lf 1108007568553853078) (lf 16107765872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393817) (lf 1062947375842476052) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 85837127663780156267462668) (lf 864783498371137576) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 33539064504365) (lf 131952670539816) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345474209) (lf 4228022280) (lf 141302345474209) (lf 141302345474209)) (node (lf 8658034801) (lf 103359999082532) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274378863047984037892) (lf 1638595) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 95665833541678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 101158828015624) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424553) (lf 12617121852) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3326259) (lf 120959835799626) (lf 1335429)) (node (lf 8486322024707295297670) (lf 1080987066810892384) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8486466157489704943750) (lf 1008901982364893230) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 5905874952) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887652997285959254020) (lf 3342681) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11142328850567594819598) (lf 963849493148254224) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 8265006138411358617658) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 93467883945996) (lf 16846332147) (lf 16846332147))) (node (node (lf 1237139) (lf 3506559) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 774711498374479912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139083) (lf 123159127523406) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 134148203872276) (lf 16846315739) (lf 16846315739))) (node (node (lf 778267) (lf 94568939716652) (lf 778267) (lf 778267)) (node (lf 864795044787617948) (lf 109962705928236) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8929278100447367282850) (lf 115455096930324) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408135) (lf 107763280150566) (lf 3408135) (lf 3408135)))) (node (node (node (lf 2483200005) (lf 3375425) (lf 134155183489116) (lf 2483200005)) (node (lf 15570641062) (lf 7084306408210998558736) (lf 15570641062) (lf 15570641062)) (node (lf 129206509461643) (lf 102262903357492) (lf 129206509461643) (lf 129206509461643)) (node (lf 132507057823917) (lf 1062942977795899400) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3154239495) (lf 3260771) (lf 3154239495) (lf 3154239495)) (node (lf 92487031319406406334308386) (lf 7084324429206577840156) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327672045637) (lf 1080966173472718906) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528305913909) (lf 1098955282677694476) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1946378259) (lf 864780748316999696) (lf 1946378259) (lf 1946378259)) (node (lf 12416639145) (lf 92367298658344) (lf 12416639145) (lf 12416639145)) (node (lf 68725987057693) (lf 14630748250) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 91264834125860) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8191210140627507527822) (lf 927841589735833654) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 96718788228421268288241696) (lf 963880282963492908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676933) (lf 14764728412) (lf 15906676933) (lf 15906676933)) (node (lf 3490065) (lf 8707773021182350671910) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13356032135) (lf 3260743) (lf 103359999246396) (lf 13356032135)) (node (lf 129205167038635) (lf 864770297587728400) (lf 129205167038635) (lf 129205167038635)) (node (lf 1071978770998050958) (lf 15033172020) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16175194319) (lf 909824986230177800) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361882121) (lf 3408241) (lf 44531361882121) (lf 44531361882121)) (node (lf 29140480991253) (lf 85770228891676) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106587207) (lf 8043744292016778559552) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986896983) (lf 13288128532) (lf 7986896983) (lf 7986896983))) (node (node (lf 1286173) (lf 10940022812) (lf 1286173) (lf 1286173)) (node (lf 138001394393259) (lf 864783495485456424) (lf 138001394393259) (lf 138001394393259)) (node (lf 778327) (lf 1080977168588996686) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 14764703780) (lf 2056431) (lf 2056431))) (node (node (lf 15100813457) (lf 12885426211) (lf 15100813457) (lf 15100813457)) (node (lf 1728707) (lf 8265105209906579554348) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 129749620613208) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 11946098738) (lf 3490079) (lf 3490079)))) (node (node (node (lf 80396297311661228071944203) (lf 3260753) (lf 111056580640842) (lf 80396297311661228071944203)) (node (lf 59927477723173) (lf 8855274904083629555728) (lf 59927477723173) (lf 59927477723173)) (node (lf 102157552558725185994768402) (lf 7822284278442500816950) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1153054011731837160) (lf 129749620555784) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161240211) (lf 3449251) (lf 14161240211) (lf 14161240211)) (node (lf 65424767508503) (lf 954873082634993692) (lf 65424767508503) (lf 65424767508503)) (node (lf 66526963769431) (lf 1008922878186094676) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 103359999082516) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121508719730843) (lf 1008898686447255592) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723570860077) (lf 8265096200508301541416) (lf 68723570860077) (lf 68723570860077)) (node (lf 140752589668512) (lf 115455096930312) (lf 140752589668512) (lf 140752589668512)) (node (lf 8657969217) (lf 1062957271447273508) (lf 8657969217) (lf 8657969217))) (node (node (lf 30239724216359) (lf 14362632278) (lf 30239724216359) (lf 30239724216359)) (node (lf 56630687948871) (lf 102266258800686) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080992019110461608) (lf 111055640625160) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260715) (lf 127555966140476) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 720976) (lf 1204363)) (node (lf 57727112241189) (lf 10939760760) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556839325892) (lf 954863182198259764) (lf 127556839325892) (lf 127556839325892)) (node (lf 9224444023324234301610) (lf 134148203511816) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 3178845) (lf 95118293082253) (lf 95118293082253)) (node (lf 131403384938639) (lf 1080943083728535568) (lf 131403384938639) (lf 131403384938639)) (node (lf 51132995625029) (lf 1008916280176803898) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 103363488743436) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159251) (lf 94568939282476) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 774711502937882664) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675162) (lf 117661971955796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 120952453791764) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319067) (lf 102265520603188) (lf 1319067) (lf 1319067)) (node (lf 105565801250972) (lf 1008900880973856812) (lf 105565801250972) (lf 105565801250972)) (node (lf 7047258181) (lf 129749620613140) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 11140792358) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13154484357) (lf 3506497) (lf 846774592386596914) (lf 13154484357)) (node (lf 1400875) (lf 8264898028930557345808) (lf 1400875) (lf 1400875)) (node (lf 1053962173196812426) (lf 105561438289972) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131957302050988) (lf 13153894408) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 11745239183) (lf 3506535) (lf 11745239183) (lf 11745239183)) (node (lf 133603213631667) (lf 783712100559470620) (lf 133603213631667) (lf 133603213631667)) (node (lf 102762974726248130400632852) (lf 109964048695360) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676543674628493180980) (lf 5905874964) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959644179) (lf 963859940119330832) (lf 3959644179) (lf 3959644179)) (node (lf 33539064487979) (lf 7896026211044618059816) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709890978005) (lf 16107110512) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007735) (lf 11408850980) (lf 1007735) (lf 1007735))) (node (node (lf 6509830173) (lf 1080963977066709046) (lf 6509830173) (lf 6509830173)) (node (lf 141300197728441) (lf 113261241024556) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 909834883244310596) (lf 7047274535) (lf 7047274535)) (node (lf 3227925) (lf 108863060230186) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9740061023700435124228) (lf 3195211) (lf 9002956967253887303740) (lf 9740061023700435124228)) (node (lf 8633913991695816810658) (lf 963849490866274320) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 53331750412305) (lf 954876376337989684) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 101160438923272) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731948684) (lf 3506545) (lf 9731948684) (lf 9731948684)) (node (lf 64325255864357) (lf 900822190524940316) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 1008911877701107776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 720916) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521685) (lf 89620667629596) (lf 51129505521685) (lf 51129505521685)) (node (lf 9224227824150620029082) (lf 1008916278968844328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827031) (lf 981902374833176662) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 97861903990820) (lf 1958111) (lf 1958111))) (node (node (lf 319523) (lf 927847087293972544) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 1008900882853265452) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 9395339272) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227941) (lf 134152364916786) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13624254603) (lf 3195219) (lf 120952453791824) (lf 13624254603)) (node (lf 103915460059277) (lf 864770301345923088) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410953392339) (lf 116560447045686) (lf 120410953392339) (lf 120410953392339)) (node (lf 140753663541480) (lf 1099005860212703240) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 29139004465157) (lf 3219847) (lf 29139004465157) (lf 29139004465157)) (node (lf 93696104730989123407855654) (lf 113260167282716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691900407449987498068) (lf 117661166927958) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 113643749955258445950943320) (lf 107758045659156) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 121508719730829) (lf 92369916493864) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723839311925) (lf 963862687287787560) (lf 68723839311925) (lf 68723839311925)) (node (lf 942187) (lf 76972189450252) (lf 942187) (lf 942187)) (node (lf 17248821441) (lf 134148203872292) (lf 17248821441) (lf 17248821441))) (node (node (lf 56628003266567) (lf 1335420) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027664488512300269574) (lf 8855301942174068244526) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080992018976014504) (lf 127550328307720) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3391789) (lf 13153992772) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 134153572876356) (lf 90119)) (node (lf 127005338443943) (lf 1008922875703066708) (lf 127005338443943) (lf 127005338443943)) (node (lf 113812943986823) (lf 119858445107246) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 294920) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624500363) (lf 3424597) (lf 990907372917162066) (lf 13624500363)) (node (lf 129754989961386) (lf 117657408552976) (lf 129754989961386) (lf 129754989961386)) (node (lf 133605361377491) (lf 8265105215404137693238) (lf 133605361377491) (lf 133605361377491)) (node (lf 7852679219) (lf 1098955282677137420) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645083369476) (lf 3473789) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802102669491) (lf 131951865233436) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626206978123) (lf 123158725099616) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615731) (lf 111056580591636) (lf 8389615731) (lf 8389615731))) (node (node (lf 990895282651873420) (lf 864785697394393132) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 68723570810925) (lf 92367299215400) (lf 68723570810925) (lf 68723570810925)) (node (lf 1876131) (lf 6375637012) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 1062977062656868388) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 3359035) (lf 134154512400466) (lf 872488965)) (node (lf 57728185999397) (lf 85771570872336) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081278475) (lf 864793387331960884) (lf 50033081278475) (lf 50033081278475)) (node (lf 68727060930661) (lf 1044926379994693640) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 774704907479523466) (lf 3440993) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959233624260750) (lf 7822176177757792567324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 123157785346106) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 115458116829196) (lf 2007157) (lf 2007157))) (node (node (lf 12349341846) (lf 123156241842243) (lf 12349341846) (lf 12349341846)) (node (lf 35737953542185) (lf 109962437492776) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057755) (lf 14228095060) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 1099005860212703252) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1269911) (lf 113260637044788) (lf 1269911) (lf 1269911)) (node (lf 1581247) (lf 102266124582956) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 120952655151140) (lf 7852564549) (lf 7852564549)) (node (lf 3195149) (lf 6936777503711955402790) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2617434119) (lf 3227973) (lf 1098976173398622258) (lf 2617434119)) (node (lf 90068884478223274941366282) (lf 94567664025616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929465358) (lf 123158724870196) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211047) (lf 720904) (lf 7584211047) (lf 7584211047))) (node (node (lf 13892706439) (lf 3178861) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 864776894657495068) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 134705007206597) (lf 123158187999296) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706416615636) (lf 1062940778772611092) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12550643867) (lf 89619862355984) (lf 12550643867) (lf 12550643867)) (node (lf 94905178124558541550665770) (lf 102265856147496) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1008927827197329564) (lf 963883578008715342) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 909407) (lf 12616957988) (lf 909407) (lf 909407))) (node (node (lf 10805813393) (lf 927843788759089210) (lf 10805813393) (lf 10805813393)) (node (lf 565315) (lf 131952938975276) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 1044946171204460618) (lf 16040927463) (lf 16040927463)) (node (lf 3440925) (lf 127554758180906) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1188972292932182020) (lf 3359055) (lf 945863679793578052) (lf 1188972292932182020)) (node (lf 33538124898341) (lf 8264961079325340647440) (lf 33538124898341) (lf 33538124898341)) (node (lf 1513271052884099088) (lf 116556554731572) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 62129856946257) (lf 1062952873400696840) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5570207763) (lf 3277173) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 900825489059872796) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951430) (lf 14362935382) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 97861903990804) (lf 16577650871) (lf 16577650871))) (node (node (lf 85835946946058649289785356) (lf 92363473453096) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 35738222026797) (lf 116559507521576) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095537184) (lf 1080987064193646688) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067569) (lf 101160438923300) (lf 8658067569) (lf 8658067569))) (node (node (lf 1466531) (lf 105564055994432) (lf 1466531) (lf 1466531)) (node (lf 125908377182341) (lf 11677368366) (lf 125908377182341) (lf 125908377182341)) (node (lf 132506789404841) (lf 93461307097096) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211559) (lf 134152767569976) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 134153707094086) (lf 1106053)) (node (lf 8486322024707362447522) (lf 1008926174237950042) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 7896134315035445444742) (lf 11677958190) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 108856349065224) (lf 15906726091) (lf 15906726091))) (node (node (lf 15944059559941) (lf 3178841) (lf 9003074085033454960744) (lf 15944059559941)) (node (lf 1433647) (lf 9664692240) (lf 1433647) (lf 1433647)) (node (lf 8929206032956583854226) (lf 900825491073138746) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7718199347) (lf 76971182948364) (lf 7718199347) (lf 7718199347))) (node (node (lf 3691175955) (lf 3383707) (lf 3691175955) (lf 3691175955)) (node (lf 135801968418983) (lf 8043744272225569259548) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 116562057658446) (lf 121510733439179) (lf 121510733439179)) (node (lf 8255332443) (lf 5906235412) (lf 8255332443) (lf 8255332443))) (node (node (lf 778273) (lf 981879287706239020) (lf 778273) (lf 778273)) (node (lf 106115557187741) (lf 819749693805723692) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 101161445556244) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 8707628905994274553894) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 16375513176) (lf 1409392645)) (node (lf 10920940896786378440740) (lf 702640715028725776) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 99740291233317385788735498) (lf 954865381221548084) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13429734148749317144620) (lf 909820588183601160) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1140973575) (lf 3539297) (lf 1140973575) (lf 1140973575)) (node (lf 32439150206995) (lf 756690507627036700) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327403610181) (lf 8855401027962940342330) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12349341846) (lf 89619861766160) (lf 12349341846) (lf 12349341846)) (node (lf 11511308765289750364200) (lf 963862685005807656) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718605853) (lf 14362280022) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 801731996492808228) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1564823) (lf 837769597188259894) (lf 1564823) (lf 1564823)) (node (lf 1581121) (lf 864785694508711980) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 655423) (lf 16443580645) (lf 16443580645)) (node (lf 3375377) (lf 8560118003799113007142) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3162439) (lf 7748515319844572790844) (lf 13355835527)) (node (lf 96218878664843) (lf 774698309066784784) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532684431) (lf 14227767348) (lf 131405532684431) (lf 131405532684431)) (node (lf 7449731119) (lf 16375513096) (lf 7449731119) (lf 7449731119))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 963856087936040988) (lf 33538661834789) (lf 33538661834789)) (node (lf 134154714497220) (lf 927847084676726848) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121147495) (lf 12348489748) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627467) (lf 819744752848519196) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648923) (lf 105564391079976) (lf 103916399648923) (lf 103916399648923)) (node (lf 1826911) (lf 1008919574282502222) (lf 1826911) (lf 1826911)) (node (lf 2105583) (lf 655396) (lf 2105583) (lf 2105583))) (node (node (lf 1581217) (lf 1080966176089964602) (lf 1581217) (lf 1581217)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3359007) (lf 103366038880306) (lf 3359007) (lf 3359007)))) (node (node (node (lf 5033287691) (lf 3539279) (lf 9003002007648207601732) (lf 5033287691)) (node (lf 59927477723179) (lf 102264245534736) (lf 59927477723179) (lf 59927477723179)) (node (lf 50033618214931) (lf 131949717749812) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323209296) (lf 127550328799240) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013723795) (lf 3375481) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796967) (lf 864776898415689756) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 1638520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 1098976173398310932) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 85837127663781805736230924) (lf 11275624488) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504349) (lf 11275272232) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752589668572) (lf 6375505928) (lf 140752589668572) (lf 140752589668572)) (node (lf 8658034785) (lf 990895278289027108) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274414891845003001860) (lf 123158725419104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670170696942895236) (lf 100067235512366) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 103358119706632) (lf 128108474212521) (lf 128108474212521)) (node (lf 3506473) (lf 115461338054716) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 1138823) (lf 3375413) (lf 129755928952906) (lf 1138823)) (node (lf 1384489) (lf 123156242038880) (lf 1384489) (lf 1384489)) (node (lf 128106595147973) (lf 1080959576134516782) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846250187) (lf 120952453365768) (lf 16846250187) (lf 16846250187))) (node (node (lf 95117487743115) (lf 3359067) (lf 95117487743115) (lf 95117487743115)) (node (lf 96218744414351) (lf 1008885489422041104) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972369477) (lf 864793391090106426) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 765688907835981836) (lf 16443662547) (lf 16443662547))) (node (node (lf 1237127) (lf 3539327) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 7084324435803647606824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855819) (lf 131955220676686) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315707) (lf 115454627168276) (lf 16846315707) (lf 16846315707))) (node (node (lf 778263) (lf 107213927415852) (lf 778263) (lf 778263)) (node (lf 105565801365676) (lf 11543150636) (lf 105565801365676) (lf 105565801365676)) (node (lf 1876069) (lf 6376062996) (lf 1876069) (lf 1876069)) (node (lf 3457287) (lf 108862791794726) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 129757942218856) (lf 4630683653)) (node (lf 127555698237606) (lf 900812294114836496) (lf 127555698237606) (lf 127555698237606)) (node (lf 1053962173398212802) (lf 109964048203828) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131957302051044) (lf 11945787400) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301723143) (lf 3309923) (lf 5301723143) (lf 5301723143)) (node (lf 92487031301390908245950482) (lf 900814493943431196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51132995510293) (lf 102262903865402) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329300533) (lf 294932) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1946378251) (lf 10939924496) (lf 1946378251) (lf 1946378251)) (node (lf 12953526441) (lf 7084369471799921393704) (lf 12953526441) (lf 12953526441)) (node (lf 68725718556701) (lf 131956428636256) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 1044926379994693668) (lf 1056891) (lf 1056891))) (node (node (lf 1318945) (lf 963870386754863158) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705601568) (lf 1008916279237279788) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443547845) (lf 15570108511) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 1044926379995037734) (lf 3522833) (lf 3522833)))) (node (node (node (lf 891803995751956615) (lf 3293511) (lf 990895278289190972) (lf 891803995751956615)) (node (lf 129204227498123) (lf 109960826880016) (lf 129204227498123) (lf 129204227498123)) (node (lf 1071978770998018190) (lf 16107044916) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16175194287) (lf 97862440861704) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389081661512728588) (lf 3441009) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64324987412517) (lf 900819991501651996) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106587159) (lf 8265105220901695832128) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986896951) (lf 13556596756) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129237069845) (lf 927831143905607708) (lf 51129237069845) (lf 51129237069845)) (node (lf 102816351084699) (lf 864783495753891880) (lf 102816351084699) (lf 102816351084699)) (node (lf 778319) (lf 8265105231896812109908) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 15570108452) (lf 2056383) (lf 2056383))) (node (node (lf 15101075617) (lf 12886237248) (lf 15101075617) (lf 15101075617)) (node (lf 1459221260487139394) (lf 963864886311043116) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15503777959) (lf 1062970465587028060) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 120958225186866) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597722763) (lf 3293521) (lf 115454627168336) (lf 9597722763)) (node (lf 59926403915789) (lf 837748703581650960) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 864791192066850870) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153054011731837160) (lf 134148203937800) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161436819) (lf 3506553) (lf 14161436819) (lf 14161436819)) (node (lf 30239992635415) (lf 1008916278163537948) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 116561655300180) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306077753) (lf 1062952873400696852) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 103914654638221) (lf 1080956280485314600) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723570860061) (lf 954855488033030184) (lf 68723570860061) (lf 68723570860061)) (node (lf 942181) (lf 6376062984) (lf 942181) (lf 942181)) (node (lf 8657838145) (lf 1098986069003108388) (lf 8657838145) (lf 8657838145))) (node (node (lf 56628003282983) (lf 14631067738) (lf 56628003282983) (lf 56628003282983)) (node (lf 47834057990151) (lf 8264979110216524578862) (lf 47834057990151) (lf 47834057990151)) (node (lf 8855486620552901755048) (lf 5368872968) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309867) (lf 129754989428796) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335435) (lf 3424567) (lf 14764703824) (lf 1335435)) (node (lf 31338833174537) (lf 6198808649475800924176) (lf 31338833174537) (lf 31338833174537)) (node (lf 15570903238) (lf 963870381587218484) (lf 15570903238) (lf 15570903238)) (node (lf 1941613) (lf 11140382728) (lf 1941613) (lf 1941613))) (node (node (lf 95118293049477) (lf 3277149) (lf 95118293049477) (lf 95118293049477)) (node (lf 855780147877691534) (lf 79173159682064) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 64327672045651) (lf 109963646009402) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 107761535320076) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429642899) (lf 10939293748) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 783718697629237288) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029609626) (lf 119860995244116) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 127550328864788) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1319063) (lf 105564055535668) (lf 1319063) (lf 1319063)) (node (lf 532543) (lf 94566321913900) (lf 532543) (lf 532543)) (node (lf 7047258149) (lf 516132) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 120957419880486) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 8117414167024857743410) (lf 1006706695)) (node (lf 32438747504683) (lf 756683910288834576) (lf 32438747504683) (lf 32438747504683)) (node (lf 1695823) (lf 1638452) (lf 1695823) (lf 1695823)) (node (lf 130307833233580) (lf 13288128520) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 13892722831) (lf 3539303) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 95667980976156) (lf 133603213598867) (lf 133603213598867)) (node (lf 102762974726248130400518164) (lf 113262583201856) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676557187076642734132) (lf 127550328438804) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 6107127827) (lf 981874338628845584) (lf 6107127827) (lf 6107127827)) (node (lf 33539064422427) (lf 8264961092519480180776) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890977949) (lf 16107143280) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 909820588183601188) (lf 1007727) (lf 1007727))) (node (node (lf 4362346513) (lf 100066497855542) (lf 4362346513) (lf 4362346513)) (node (lf 869299194305118368) (lf 116559775957036) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 1044942872669577284) (lf 7986798663) (lf 7986798663)) (node (lf 3277077) (lf 111062083518506) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188959098322862084) (lf 3244363) (lf 1098981670956761148) (lf 1188959098322862084)) (node (lf 8633859947400709554314) (lf 1008885487811067920) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843434513) (lf 1008919572671742004) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040911023) (lf 1044936275599491080) (lf 16040911023) (lf 16040911023))) (node (node (lf 10738606222) (lf 3539313) (lf 10738606222) (lf 10738606222)) (node (lf 64325255864341) (lf 102265050841116) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 1008911877969543232) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577880279) (lf 14764703764) (lf 16577880279) (lf 16577880279))) (node (node (lf 33537050976269) (lf 89620667662364) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 1080973873006903336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827023) (lf 1008923972329013334) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 97862440861732) (lf 1958079) (lf 1958079))) (node (node (lf 352291) (lf 963875884313002048) (lf 352291) (lf 352291)) (node (lf 11953940565910645915652) (lf 94566322470956) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282160193960349040680) (lf 846753699786227720) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260709) (lf 107764488110136) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11476787339) (lf 3227987) (lf 127550328864848) (lf 11476787339)) (node (lf 130304812884139) (lf 864770301614358544) (lf 130304812884139) (lf 130304812884139)) (node (lf 133605092925651) (lf 123157516910646) (lf 133605092925651) (lf 133605092925651)) (node (lf 140753663525096) (lf 1099008059235991560) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 46732801187861) (lf 3375485) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 116558702215196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549304248956297302) (lf 1008926176720978010) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 113643749955258445950943288) (lf 990899676335603732) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 846764701413228684) (lf 92367298781224) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 35738221912093) (lf 963862687556223016) (lf 35738221912093) (lf 35738221912093)) (node (lf 106994141370981130044981282) (lf 76972189581324) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141303352131776) (lf 115454627168292) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 56628540137479) (lf 981897979403911246) (lf 56628540137479) (lf 56628540137479)) (node (lf 12027736546106338197510) (lf 13423198254) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1925227) (lf 129749619998728) (lf 1925227) (lf 1925227)) (node (lf 3457325) (lf 13154058308) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155655) (lf 3506479) (lf 13288210502) (lf 155655)) (node (lf 100617059360903) (lf 1008923975214694486) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 123156980039726) (lf 127008023060679) (lf 127008023060679)) (node (lf 7181262891) (lf 97859890610184) (lf 7181262891) (lf 7181262891))) (node (node (lf 7453250302387237781643) (lf 3490133) (lf 1098993765584666706) (lf 7453250302387237781643)) (node (lf 129753983303820) (lf 123154966773776) (lf 129753983303820) (lf 129753983303820)) (node (lf 8929206034056162730178) (lf 8855401025763917086774) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986896979) (lf 747674506507878412) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980840616371454885892) (lf 3506557) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 101717107859607) (lf 10469965852) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398212635) (lf 131954818089072) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615723) (lf 1062960569982205972) (lf 8389615723) (lf 8389615723))) (node (node (lf 990895282853224588) (lf 11544059948) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 68723570810909) (lf 783720896652492844) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925351) (lf 91265840758804) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 1099005860212703268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3391803) (lf 14764703832) (lf 1409359877)) (node (lf 57727112224777) (lf 8264843985735028801552) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063694914) (lf 109963645501492) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 68727060930605) (lf 11408850952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774704907278172292) (lf 3473761) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1466419) (lf 7895963154052764991516) (lf 1466419) (lf 1466419)) (node (lf 51133264076869) (lf 12483264570) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867123) (lf 9395961868) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1310870) (lf 734172510832263184) (lf 1310870) (lf 1310870)) (node (lf 66524816023605) (lf 11274715176) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555816989) (lf 119861129461846) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 1099008059235991572) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269903) (lf 119857706909748) (lf 1269903) (lf 1269903)) (node (lf 1564859) (lf 900825490133614636) (lf 1564859) (lf 1564859)) (node (lf 7852564517) (lf 127550328922148) (lf 7852564517) (lf 7852564517)) (node (lf 3244301) (lf 8707664934791293583398) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4765048839) (lf 3260741) (lf 9003056040948131495986) (lf 4765048839)) (node (lf 90068884532266470469812234) (lf 7895981161854204739600) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929432590) (lf 131954818023476) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211023) (lf 14764703752) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3195245) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 109961632186396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098999269653364932) (lf 131954281152576) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443539668) (lf 11408850964) (lf 16443539668) (lf 16443539668))) (node (node (lf 14698127515) (lf 756694358065217564) (lf 14698127515) (lf 14698127515)) (node (lf 94905178124558541550665754) (lf 7896044225443127574568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123160135155868) (lf 8265123242996786741326) (lf 123160135155868) (lf 123160135155868)) (node (lf 115457138689183988937637950) (lf 13153894436) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12953329821) (lf 963872585778118714) (lf 12953329821) (lf 12953329821)) (node (lf 581699) (lf 11543707692) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 115455096979538) (lf 16577798375) (lf 16577798375)) (node (lf 3473693) (lf 129753781469226) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1138699) (lf 3408207) (lf 8117513256112264724548) (lf 1138699)) (node (lf 24741897609229) (lf 8855256889685120040976) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1008923970718318644) (lf 1728595) (lf 1728595)) (node (lf 62129722695761) (lf 909835981346619400) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570256915) (lf 3309941) (lf 5570256915) (lf 5570256915)) (node (lf 93091568025198314593337380) (lf 105563585773596) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 999917328870719638) (lf 14631370842) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1112522164304265398) (lf 97862440861716) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85837127663781805736280084) (lf 819747502097350696) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026781) (lf 119858042454056) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471084095471648) (lf 131949717815408) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658067553) (lf 1044936275599491108) (lf 8658067553) (lf 8658067553))) (node (node (lf 29140078370853) (lf 105564056027200) (lf 29140078370853) (lf 29140078370853)) (node (lf 1026937276696404162) (lf 963865983540690990) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608430249) (lf 163848) (lf 128108608430249) (lf 128108608430249)) (node (lf 3309863) (lf 107764756545596) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3277107) (lf 13556645962) (lf 1138821)) (node (lf 8486285992611741450374) (lf 1080983768276009050) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486430125394151096454) (lf 8855401021365870575662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 111055640756232) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 3211609) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 927820696129224720) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8929206034056095482002) (lf 105565599039546) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111830139851395719213236274) (lf 6272640659568023879692) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5838659591) (lf 3408255) (lf 5838659591) (lf 5838659591)) (node (lf 7010591510958326464662) (lf 1080949680798302236) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139091) (lf 117661569302606) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255332411) (lf 120952453726228) (lf 8255332411) (lf 8255332411))) (node (node (lf 221207) (lf 1008900885470511148) (lf 221207) (lf 221207)) (node (lf 103916399599773) (lf 837764092583641132) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925283) (lf 108858027065364) (lf 1925283) (lf 1925283)) (node (lf 3326211) (lf 97867675353126) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3522875) (lf 127558113624156) (lf 2483134469)) (node (lf 128105521160359) (lf 756683905725431824) (lf 128105521160359) (lf 128105521160359)) (node (lf 129207314800843) (lf 963872580610506804) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590572) (lf 93464394285064) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154255887) (lf 3162467) (lf 3154255887) (lf 3154255887)) (node (lf 63225878437907) (lf 774704901304713244) (lf 63225878437907) (lf 63225878437907)) (node (lf 48933972254741) (lf 1008908579434659898) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867061) (lf 134149814779916) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1507488) (lf 819744752043212816) (lf 1507488) (lf 1507488)) (node (lf 106115288719529) (lf 1008898681950601256) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057749) (lf 14362312790) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 828753594659684388) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 864791194952532022) (lf 1826967) (lf 1826967)) (node (lf 11806208975238779568160) (lf 864785694777147436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638241477) (lf 778320) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 8560136018197622521894) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3211591) (lf 882808886963765308) (lf 11208417415)) (node (lf 129204361732267) (lf 95667175669776) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071978770998051014) (lf 14362001460) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194347) (lf 846774590507466760) (lf 16175194347) (lf 16175194347))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661834773) (lf 1008892084880834588) (lf 33538661834773) (lf 33538661834773)) (node (lf 134155184283844) (lf 8265096213702441074752) (lf 134155184283844) (lf 134155184283844)) (node (lf 8121147479) (lf 12616957972) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698111115) (lf 837759151358033948) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393267) (lf 7822284270745919422504) (lf 138001394393267) (lf 138001394393267)) (node (lf 794719) (lf 1008919574550937678) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 14093533220) (lf 2105535) (lf 2105535))) (node (node (lf 1843361) (lf 102265521111098) (lf 1843361) (lf 1843361)) (node (lf 1630403) (lf 954857687056285740) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 120952655151192) (lf 16040911015) (lf 16040911015)) (node (lf 3408159) (lf 107764085456946) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2885902347) (lf 3211601) (lf 8707908145663846449220) (lf 2885902347)) (node (lf 59926403964941) (lf 7896044212248988041232) (lf 59926403964941) (lf 59926403964941)) (node (lf 63227757748243) (lf 8855274924974350483510) (lf 63227757748243) (lf 63227757748243)) (node (lf 132507192107241) (lf 134148203872264) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 864776898684125212) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1638524) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440295481) (lf 882808885621522452) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103914386186381) (lf 963862690173468712) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860085) (lf 11275305000) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709958095008) (lf 6375637000) (lf 123709958095008) (lf 123709958095008)) (node (lf 8658034753) (lf 1044938474622779428) (lf 8658034753) (lf 8658034753))) (node (node (lf 88255274414894044026257412) (lf 13825761358) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276495052932) (lf 8264961095818015064110) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789159081) (lf 107756703088648) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162411) (lf 12617187388) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3424565) (lf 134153975529546) (lf 1204359)) (node (lf 31338833174565) (lf 123156242071648) (lf 31338833174565) (lf 31338833174565)) (node (lf 127556839325892) (lf 837769590141796404) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846250155) (lf 127550328438792) (lf 16846250155) (lf 16846250155))) (node (node (lf 95118293049483) (lf 3391835) (lf 95118293049483) (lf 95118293049483)) (node (lf 131403384971431) (lf 1008885489690476560) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610195) (lf 864793391358541882) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 97865930522636) (lf 16443662515) (lf 16443662515))) (node (node (lf 1499287) (lf 89619861889040) (lf 1499287) (lf 1499287)) (node (lf 1515577) (lf 900814494748737576) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 13825409102) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 990907372917112852) (lf 16846250203) (lf 16846250203))) (node (node (lf 778255) (lf 94568939749420) (lf 778255) (lf 778255)) (node (lf 105565801365660) (lf 954857684640104492) (lf 105565801365660) (lf 105565801365660)) (node (lf 7315726437) (lf 120952655151124) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 11140726822) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630814725) (lf 3440961) (lf 134155988795496) (lf 4630814725)) (node (lf 127555698237606) (lf 92368640737296) (lf 127555698237606) (lf 127555698237606)) (node (lf 981897982089117834) (lf 12885426228) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1080994218402152620) (lf 12348489736) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5301985295) (lf 3342691) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 94568469331996) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045589) (lf 13423345728) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329169461) (lf 97859890610196) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3959660571) (lf 927831143100301328) (lf 3959660571) (lf 3959660571)) (node (lf 105565532897448) (lf 900819992306958376) (lf 105565532897448) (lf 105565532897448)) (node (lf 12839492374438441861204) (lf 15033368672) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056879) (lf 1062940778772611108) (lf 1056879) (lf 1056879))) (node (node (lf 2214830097) (lf 981884785264377910) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 109962706485292) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 15838576735) (lf 1892455) (lf 1892455)) (node (lf 3490067) (lf 103365502009386) (lf 3490067) (lf 3490067)))) (node (node (node (lf 22541129293831) (lf 3342663) (lf 1044938474622943292) (lf 22541129293831)) (node (lf 129205167055019) (lf 9664102416) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092016033906830) (lf 983092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1062947375842476040) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389081661512728584) (lf 3457393) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 100066027552796) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426915254343) (lf 8265123235300205346880) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986798679) (lf 655380) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129237069837) (lf 981874339434151964) (lf 51129237069837) (lf 51129237069837)) (node (lf 7010609527555859234970) (lf 13423149096) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843423) (lf 8265123247394833252438) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 15838576676) (lf 2023663) (lf 2023663))) (node (node (lf 1335331) (lf 12885450816) (lf 1335331) (lf 1335331)) (node (lf 1459212463387459588) (lf 963864886579478572) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1908841) (lf 76967156219912) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 127555295051826) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10403029131) (lf 3342673) (lf 990907372917112912) (lf 10403029131)) (node (lf 59927477723149) (lf 105562780467216) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 13423263798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507124990184) (lf 1044956066809085960) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 945853788618670227) (lf 3539321) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 65424633258023) (lf 109961632743452) (lf 65424633258023) (lf 65424633258023)) (node (lf 12691900407449987498068) (lf 116561655332948) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528305946681) (lf 1098981670956531732) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121506840682637) (lf 92369916461096) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738221977645) (lf 954855488301465640) (lf 35738221977645) (lf 35738221977645)) (node (lf 876647) (lf 120952655151112) (lf 876647) (lf 876647)) (node (lf 17248952545) (lf 120952453726244) (lf 17248952545) (lf 17248952545))) (node (node (lf 56627600613383) (lf 15033720928) (lf 56627600613383) (lf 56627600613383)) (node (lf 56630687883271) (lf 105564793733166) (lf 56630687883271) (lf 56630687883271)) (node (lf 1049465172316979368) (lf 5905743880) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3326251) (lf 134153036005436) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335443) (lf 3506487) (lf 15570108496) (lf 1335443)) (node (lf 57728185999399) (lf 702640710196887568) (lf 57728185999399) (lf 57728185999399)) (node (lf 15570903236) (lf 1008906378532012084) (lf 15570903236) (lf 15570903236)) (node (lf 68727060930667) (lf 828753594659684360) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 6346382602072256233604) (lf 3318163) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1071961176664260774) (lf 756690502795198492) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 51132995624981) (lf 109963646042170) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 108861046964236) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159239) (lf 102265520676922) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 900815594260381736) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956382669815962) (lf 123159530176596) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 129749620555796) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1319055) (lf 426019) (lf 1319055) (lf 1319055)) (node (lf 516155) (lf 7084369473998944649260) (lf 516155) (lf 516155)) (node (lf 7852630117) (lf 111057050353700) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 127554489745446) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9002857882564526833714) (lf 1543577607)) (node (lf 32438747488267) (lf 756683910557270032) (lf 32438747488267) (lf 32438747488267)) (node (lf 44535523139655) (lf 113263120072756) (lf 44535523139655) (lf 44535523139655)) (node (lf 131957302001836) (lf 13556596744) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 11745222795) (lf 3211625) (lf 11745222795) (lf 11745222795)) (node (lf 837769598262853778) (lf 783712105391308828) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 121510330785989) (lf 116561118134336) (lf 121510330785989) (lf 121510330785989)) (node (lf 134706416615636) (lf 129749620129812) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 6107389979) (lf 1008895936393117712) (lf 6107389979) (lf 6107389979)) (node (lf 67624059232299) (lf 819747499211669544) (lf 67624059232299) (lf 67624059232299)) (node (lf 121510733455517) (lf 1015928) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007711) (lf 93463857414180) (lf 1007711) (lf 1007711))) (node (node (lf 6509830161) (lf 100066497888310) (lf 6509830161) (lf 6509830161)) (node (lf 9445602264933595545760) (lf 117659287601196) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798631) (lf 1062957271447494724) (lf 7986798631) (lf 7986798631)) (node (lf 3293461) (lf 11409162282) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9740061023700435124228) (lf 3260747) (lf 8560280145480326545468) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 79173159125008) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192721) (lf 113258019799092) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040714415) (lf 909830483788398600) (lf 16040714415) (lf 16040714415))) (node (node (lf 10738606220) (lf 3424627) (lf 10738606220) (lf 10738606220)) (node (lf 33538661720085) (lf 8264979100320919928860) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116164807) (lf 105561438748736) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 15570108436) (lf 16577880247) (lf 16577880247))) (node (node (lf 51129237020685) (lf 774711505823563816) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227823600260169882) (lf 109962438049832) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843297) (lf 1080981566367072342) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 1044932977064558628) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 417827) (lf 981890282822516800) (lf 417827) (lf 417827)) (node (lf 125908377215173) (lf 837765192095268910) (lf 125908377215173) (lf 125908377215173)) (node (lf 13282196222757368004648) (lf 990868890009567240) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309861) (lf 12348686392) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13624270987) (lf 3277139) (lf 134148203937872) (lf 13624270987)) (node (lf 130303739125901) (lf 13422952464) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605361361107) (lf 12214796342) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986913395) (lf 76968230027276) (lf 7986913395) (lf 7986913395))) (node (node (lf 10182836931262867980292) (lf 3391869) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 117658213859356) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248956297300) (lf 1080983770759037018) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 113643749955258445950812216) (lf 1098986069003108372) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 990879889489084556) (lf 94568939159596) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 68723839311917) (lf 8855446054063609479208) (lf 68723839311917) (lf 68723839311917)) (node (lf 1892581) (lf 9395757068) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 1098993765584617508) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1008919577168183374) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 113261375242286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449976939) (lf 134148203380744) (lf 7449976939) (lf 7449976939)) (node (lf 3359023) (lf 120959433146436) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p27408 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x474e07191b4a3a307341e051cfa2fe239a8e6c5b307dd472e02985d5082502fe06180bf00410f6e1e283daa393153c3ba8564a0cb3b747f8815d1d513bee77d8497096212b477c4efba0ca12942508efaa0cb3c5425c906489170f4c24551b1823246c28e3c13702cd47162529066a38716ac2fb51c1837622b40b387cb907e1f2a8dfc13f0e2211a428445698a9e15a25bcc4f509e22de28dec5cb0bed46ee328864f0b250c3e1d48117061d46e645288f191e623c26eecddd237205840b18dd6a37337e40ae8ddea36f172c2f94ddd9bda37740af8e60a0d73bfc835849920d141b6791906d094642228dac3c5006a04148bc83da89171a8424551b38286025c0be51b18ab61b8420384eaa0b73bdc82d84a320a140968028ee309464092094c1cf0251122e07a848a86b70e9c1ad47f790621fda8d7c5d30b9e1d7a8d6c24b06b10ad60ef82b484ef09dc74451ab87a6122a8d4c5b90086177c8d3c061234b23043cec89f0f39468e08b8312a18307842e5820c8fff43043ff51a1815e0a4a344c5bf0d120bdc2be82010f2222da1aec3a706b9467e30c808504bd46763b186af0e590a8e1d582a2a3370a7c8ccc65d0cb2164a1ebc3c507ad465e0ee8069048d15ce3bb8572a32b29fc578808f17610f0e3bd83c2a327166c1ed51638c0a07740349163048e42fc3d151918eca1cb28c7c11909d146361d386930d2e0d7a85ac3c90c0e42d48c3518b80620f728c4c19b034a049a8c3c1dd00e2091a8c2c6c30d2a13221eec5a107b9212644f8848a3070694096518181ca00cc17284a521aa437a8bfc89f0f7d45f60f2811501da08442c482c2a2f716c4360517990961f0641887c098eb175463a517781fa059a8bac4f50ac945ce3bd81d5078145c632483a3015e0a428b7c8ff1202234a1dac767073a07041bf83b4a2db1924313866aa2d71da41d951698a9e1dc422f8566a2cf07441e05165878a16841ec510b8b3e00a4885516380d243f28b0c5a30c0a077403490f7048a457e85f87d6a2bb1a1425880e3020a0ad48adc0df0f7141c63bd9070a2b312c4082480b80e2091206fc8f91015036e06f819f01b541c62ab81d50ae53dd67ba85a70b4641c27bacf730b3e3dd2097cf4704323e4a095c12b033a04ba8abc0f5091d0bf61d082fc8f331e644215123873a448a8aac02b07b1454e1e7804d018e104a8a8c30118e9453e03d8436a29b117c22c8a80a29720cc8a4c90d0ffd451e75a82191d854516451914392021f0a8a0c119025944fe3b8854f0c8e111c89ec66d21822192054cf4d1f2e086472040a5814a003c054420f83c2083a89dc07b087131d60f08c74a2730e941e151378b5a17ca89ac19101a944ce0e880dea26304e4285512f8c9219b2229c55d018e114a896c07b087544ae389847f0a3544a62d5860d0c71449e2a781c12246159c892c83b115322ac454512383820eda890c117039a0cc4096511f8e2204fc1a3511d874e1c64327875ea237155c2a08570a2331a8407a82c2a22f02ec0c3c1d101b106160c2819b030d43ee2be90fb0c5d44562ce81eca227170402383fea22308640f5805f221f1f643ccc8fb0f31443632a8678a2170764884c2e104e607ba883c1530a021522882c8c90fb5440e069866708c9440611381eaa1ff1c8431750fd804a034c04850fb918a23e445750f98e4212dc35d50f783b200bc13a81eea1eb180c31650f3839a04a23dec1c302511e2642387890f7a0402878c351036543be1ec862f21db2114464c8eb119143ae17090e78e461aea3f7d0e70fdd43a63c488e50d75439e47c8840a1cb169401a84b907b9438e338866f0ebd438625280e5020d437e2d382e503dd4376372812309d1436e08390d98fba435e46787bca1ab1f743c487bd02092166049885911f21e8a869c03907d543463298678a19f195415150cd8e02206448688eca19701e404f50c98aae15ca3c6c3d10f1919f62e5822f060e013c10846778cee1d3433e48e38c0618ba3c6c619010a10e23c2c5990f321e743c2878d11c6230435c85790bbd431e38c8358a18b15dc2ee48e1901623e447044538cbe114a150c3ab05411fa62ae84528f231e443f44855913e2152861c7470cda242c860c90d11a1213647c88588f031e044264f3d8c0a180c79e50bf91f21fba85ec84f10b542ee08c81b290ff1e2443f50b98bbe22fe3c288be901f1e24407484f8f0a213a85bc85d11d621f285ac42910c21fd2859c85911f223123f2c8fb0fc90a761d5829c90c31e3443047e391f21f8a411c7e311f2208a3f8c8eb0fe142c62dd85dea15f229c3d8c8d90f6118fe08e8121004118ee31f85810c75047e08f811b004142b608a811300410f061d283c0a15702bc06b50a98cf216ac33d4c7580a608425a9c38d038e0f0259fc825121a23f2363c39d07691b0e36385830d852cd659a832706320c9459f4b35966a31d418d8b52966b0c741948b34a14f3a4c13a8fc6a14b3a247ab826f1e75428e13a8eaea143070c84fc1170259060e0cf81a7030507ae0ec81eaa13b07842c482bb04251d3e3a78749028a0d6a84dcf4505aa3f3284ccceb19d2117c53f50978096013c0d950958666045c095509380720fba73fc495094e3c5a6eccdd9212600940148e7ea12737646f0802f1bad3766013802d00663762848c26d04e63cea847c1c10765) (q (ReplayFast.packedGroup 6 0x45160dd9144a447070c0bf52018e1642ac324823d11a2452441292010521488646d866ca43f054438d851ca43b100422a921b8eae13aa90cc1b9242f1dcc36352158f6620ea909c7750d8d45168ab914502d148463ba86c7241f44942b3520d81621112905c8bd0cd9482603d80a691bb20f446e5207a3f615a2902c1c90ae1480e05d80d8a40306441a451ff8c8e19b28fec56723f722a446d51f9849647de32a82a0a3eb197c15051f38c9a0a4a812cefb204947c62d783e6a3df035c8b6d16d0cd91f1e3d887c6a3db21fc42351d78e1214228b7d16f0e5d473639791c99176228a8dfd157235b42bc06b51a384423d521e1c3a5078546863fb87cca33722c445051938f161eda8c7c5c9230316ac2f9517d833222ca8bac0d50cd645b63da88dca2d7194c22a51638b4a475a8b0c6530ce5457620084eaa2b302c406b51559e8e16947ac513f8caa0a7a898c82f1159449e07a86a105894456396859f0e5d44462d88634a1df0f1487750ff8752468a344c1db0d1143e61d5919a83bf077c8ae50eb80524442835cefb20d5437e0139158a16b1db48ba50ab8eca45b2847c59f21f124562d390ea9227167c87f4911873a449a487c459227d24362a891be921709bc8b149018056464a47fc071216909de139827691f70e8c8d048f9875646b2479c11722f923ae1ce916a91cb07648c043dd878a0f7246fc27522c123661e291549017181c40548d78ef219e2467c551226122ae01990de913f076488a42b183be0ac20f4c1d903d10ede1ce83b685230e8c148424383ba090a123c1dd048d09260ee8248848b0774122442d879210b244cc1bd2155159e2a7856687f30f1c1fc43ff878e0ffa17fc3a105fd08060ed820083ff076c0ff429387460a4a147c3a3051d10a61e4842885f70e8417d4345873e0d120f6c1d903d907be0ec81ee856f077c15b42b383be0aca41fc39d211d0ece1ce83b287630e741d843af873a0eba1ecc3c507b10f561e283d488eb0f2c23a43fb878e0fea1fec3c707f911c61e5847088f30f2c23c4473879611ca285c5510a1511162aa84448f2b20fc3ca483d907e20f2417c83f105d208641f8820901320fc40447b5907e1ed20ccc8ab033103ae45580ea910f22ac44347c991561f22435c8ab10d520c645588988f6722ac3d9400b9062002a3f0c8310fc11eae41887aa8f3f20c43cf48139062204a3c5c89f0f1521d644f88748f53227c3d44881913e22023c7c8d90f1d22f646c88d690d32364434480591b220123fec8d90ff91a3e479868e915f23cc457488591e6221240bc8f3102d222e479888a9177240447f48979202225a413c901104d1fee48087fa916324344584793921a1e4a44ac90d112921964868864904b24344124819921a206245cc8cf11c92276467889c9123233c448487191d621c242ec8eb10b91e9e47587a6911f23ec447486f91f621ba3e8c8f90fa11dfe47c877e90f323e443c474792221d1a45bc9150e8d22d648787469167244c3a348b192161d1a347c8df0d1d170e45e85c2915f22e42e147d59176170a2bec8b30af91f4e458857c8fa322bc2be47cd916e15f23dbc8b50af906663e981988f431f440cc47958faa06623c9c7cd033103ae3db80ea80e71e8403940498f2601223c7c7950091002e3c7800a8f171e2c00547878f0e002a3c1c78300151dfe3bf800a8f8706ec2a78567114624043e1813702ce23fc385872d1142243441282d7068d44260ec859f22110d1e1cf834686930e7c1a445098aa2142226dc55309b513762a984dc8887155422144478aaa111a215c3c90855109e1e4842688ef0f2c23b45658a9e15922b1c54f0ac539fe2578e7ea30f0f348e64573838247222abc5570ae50f0e0ea83c2a1270f3484951698ab6463a8a8c5d522a1455e0df9168a2471dd4891514f8c0e461a89dc3d1229d44b63509156a2570f4489650e5878a439287bc5a321ed446e0e4911aa23f0e7c88f511387a244ea869c3c72225433e1e690d28ab3156489550c78756433a2aec3a7218d0a7e1d5829e854b0eac15244578aba115a12cc1e304b109760f1825c84b7078c12d43ed879a0fb21f5c3cd07d5145e2ac851687d30f341f443ef879a0fba1f3c3cd07cd10de1e88436886b0f4421a44518aba1142227c55d089d11562ae845486270ea4189431587520c52243c3d3090d0d7e1d3835e86b30e9c1ac4357874e0d5a108c1e1042108360f0820c84270784109425f83c6097a15fc1e5057d0b0e0f282c2891f0f4c247448987a61222105c1e1041510461e7841089db156c27644eb8ab613aa274c55b09d10c461d4831096a70e9c5a942c783ca0b1a160c1e505810b160f282c484c3078c1304413879e104a207c3cf081d102e1e7840a881b0f3c206443987a210e221dc3d1087512361e9848c89cb156c27244e78ab6139a1dfc3a5077d0ef61d283bc8ae3155c2b8451f8ab2147a28dc5590a3514662ac85188a3b156428e456f8aae15ba2b6c5570ad9472e1e791caa33f078c8cf50dd8ab6437288cc1e5223119f60f0867ca3d716b436051e98caa19ea8f3c04b041d1f3e3e78198a3cb45e41ed47bf913e1efc08251e38b5a17cc8f0c5890d811fae47987eaa3bf0464093481d91e62072470c8e10569477608b83370255476e0e18126a3b305140be51d78d7247561ed884911cd) (ReplayFast.packedGroup 6 0x213c3c1535d81c60b4c9ae53898d0a4dd29c3c8810fbd4e163bf879700c14e0e2ea805304254e0601982d926b94dfe306912aa6fb168c0f7910511c54dee00a80a087f316e41fc53798a1a44aa9bbc0710c0e10aa9bac6f309621ae29b9c5b5098a424a9b8c60d0c694dbe2d79092a6db4d8c048536b901222da9b4c697058130ce1b38c32a6cf2334049536580d2024a9b1c7a70fb54d8634a86c4a6bf2b14561836915a54d7608290d9113d4d6e2dc935980860ffa9aac03326a94d5e34680e908e94d5686a81eca6a707bc35c88b90fb906860d681a1024d4d46324866aa69f0dec475534d873e1c2c4584c8d991a30d41b48c26991b0dbc1bd8c8ca6970da408886db05520c6417e88eb103220ca9a4c773242b06f490a5347a4b607aa9a2c1e303c20a7a94bc69f252d4d0e385872ea5a3008405f92d083d300cc0f453418b6a433a99fc2a10546093c1028592a67b074c2ab533b833e1fa299cc7b902094cde3078634a53702dc94d4c97870e325a99ac74b0eae19d296fc5250e121d9c0dd927b070e4b7a1dec1cd07794cce01482230b4e0b6c998c061221e07b2997c04100560184996c79907ad4b863b392e0a65704dc3858346a6531b8c18a53278ece14942b3532587220f02959c1bf08b64aca991c6db02220bfa990c53302d14c7e40e8828a63b088c7aa531b8b520f6a98cd1c90e6538de71b8fe3044e3d0a31fc63f09d54c5e36882fea62b3aac13a8f54a6273a6413a8f42a3ff176c8ff53119ea240ac13a8ea6a61f1c2491b530d9eb2428c81c530b8d9e1bfa079c0f301de06ca984c47b09c94c1e0068015014d4646384852923214c160e485410add4c0e1d3814503654aee062865325754c060a2835c951f2a3c6b18a9908b63542547ca8f08be11746a64a8f952a116454752ff8cbe031c22a52db9e8a3a6c1338fb6a47b1054119523982224b6a0e2c1c52471484e0e092128ffb1c4491e47f9847a0d9413c87f90ffa452441c82910e6e1b1a97eca8b1a6e117c69d52fb837a45c43b9914910660eda951c08f1d1145de09c852b22ed17ee45892a28bf317e42bf85faa26b06dc3d987c922694be605881b708b649ec857d0af01a94abe3b881bf255d207e08886db0332207c17e42078186081c15147a18f42035297bc47b09d14bd60208200a5bb197c96e52f3853a4bc60d58314a5df1dec2b852ed8c2e097a975c7090e5d4b4e9698166a5c714bc971486990d2229a974c2a9223d4b9e09184eaa5cb14bc38592e3a32247248ab52e18aca4b7e8e4872ca46f1d9c91b52dd818e0a8a96dc6db05f9467e229919f23e94b6635b80fd1e4545d63b281b70c4e023c8ba52d78e921d3428e81a70fd14b5691f8168a5a71f2441647c38a661f0a968c24d05414b3e08c915ca59b069c28e4861888e11142dc886108554b2e10182a303560c4a964c47b21b94b1e09d8346a4eb0e2c93a51f5818e47d2962c7ab109504ce07c8132a58722fc421423783e2175c11b52c18392155a8c3c039230d4a661d39298a09f417477984b9209d4afe8e4856489ab20c409c87090332135428452bda28605a295dc40508a94ae620084169c4739b4708821b1c454ade44b88a2a56b1b1c0b487c910754ace05880d4a563496c1ed52af8c8e02c48ba52ada04209cc7a652ab838605f2954c65324dd49d693c824b0782066c0cf9274a54f1d4c92252738ef2459a0a1c13724e505060a0814300414a9608c84eaa4e70dd493947a18f621e82433c89710cd4a8e468866aa543070c8c4817ca51b1924057886d10ca1ed440488d125194a7e32480af1142229c8a487b1117a4a368b8928d01a923363d588cca53b1b743af529b8c9a111294cc71506b64a5e34d875ea52b071c949c77907814a463268290a51f070c0c0528d84de19aa945c5df0fb322fc3ec52898fae1a143e8486190c21eda943c03101254a1638c835ca50711ec28d875109d14a06057864922e948c61c09230a4ff1de48e846d9836e49ec1ba86d8a4fb02bc06a527b8a661d9c2b3527984961d243a6835d034e491293bc8a7117a1ec44509149015e192489788fb0442035a93ad2450ea60d72939c70b069142ee2ad90baa4e31da4936526f8ef219ea936c6c724d71cbc934c8bb1069499e11e8348a4cb1dec92047a58126177c45f87a4a42307049085207a40e19aa931c47b22d147363b891cd22ad498645f88c687d300e41f4525f83e208ca92ec3170255196614e82a30cb2097a92dc7e110954966057823d01aa45c492bd1490f59495605b8446a28b14cc8a252538ef24902928c71b0a3d49060e69240826704cc0b351458376117c0479157228a229c0c887b101a9493e3198592a22b147c28e847b0a9504960cf81ab0249137636d811109b91b663858137073e14cc3b381bb0a9e22844518825228622ec1a4834702ce05a4397872d222a01a4302868501c618b446290bf01be1f4412282b50db2192c458524d83960362925c45f2421492608b8310a41b191c9065247815e4856363921501a9491612582a0a48723743355241866a44e291fc7cb12113a5613a8e94a47b04fc285523b833e06ac0935239817a037291bd1cd0acd44d689a8168a46b172c10752338b660f9a918c7690d8d48be2e4844ea45b051c28e522b8c8e1112914c5d50821489e09c852d0e12142a912d1050c5d))) (q (q (ReplayFast.packedGroup 6 0xfdc7068e6705ca3b248738159016a0662024c0230b3e239c2fe868309220f2c0ee826f016601243e840b384de01a40ee80230b3e16342fe868307c21244008800d0fae22ac0598e06809301a40ee90bf232e012412240e78b1a17f434183e10922008c008800d0c1a186407480e71bc2386470180e50b3e09bc0ee806901671f4c7844049879621e43bf847708ea043c05981fb07ee447c413804881cf03a4153800d0022008c1f1849107c237ec30c860d0bfa1a0c1e581d90b4e1b5c40980e501ce1f5c3ee8d6d1ad637f46f290bf0fa222e413a891511be465c35d86b90c961c2c3b186cd116a15f6413834681d315f436b80e901ca37a236bc4910b4e0034008802307c60f846fd86830c1a186440987dd11721ae435d876303b217f41e587d70fa221e42c3847708ea15442688709082221fc36b8e2b09a638ba36bc6d703b201a446f877f0746192c08780b303f60fdc3c7874690ff38cc734806907ee1dfa409d0f703de099c719457d801a004401183e309220f846fd86190c1a161c2fe86830796378470c8e031c0e03942cf826f03ba01a43e98245051a384c7868475110621fc409800b0afa0ad40fd82eb04263802786c4d109a63c323e9c5870bfa0f2c3fa87f111021e2c3e9847509a20fdc7864dfb9bf63c4678882d505ae3782788cde905ca381a6fdc6190c1a16342c3868307960b1416183391bf6378470c8e0301ca0b740ee806927ea38243fa830111021e2c7008475008e1344786c4111c1937ee30c860d0b0e17f40ec82e50b4e0b6c6fe8de51bd609d49fa8301217e1fc46f187d70fa607ac2dd82150bee37ea784d19706720b12782c5c9081d39ce1388e729d93436c87b4e85887a10fc2078e0c9be310446f843e587ca379a6eec34b04bd0f961f28e4d1bba381273cc6f309ed38c62818d1c9bbb129434180e507c6008c0ec82e51cf2377487087b921ae21e43ee84771156098c133863d0c1e183471885031c59377673c83e30072057c6ee8e7b1c6239f613388e49cf7183c13e863c9cf30b940ec84a501ca008c73c88ab04c639ec8708153011e2a0c31d933d0a9539ee34187b910f211dc280863b0a924b042a14e7985ca129434180e51cf539de2c482109ce70b7c0ae90db03dd39ae3068438901f098c89443e587c60f9c011846707ca10547398e751cd612644074e7388ce129473b8e791ce6203c7344e7985ca129407290d49cef119c7098e0d101f134c9f68d1a87cb008c1f284a5101e385c70986f31a45203e252868301ca0b944078e7921ee1f5c3ef87dd10f245fc45c847721c2423c28081530a9239da407c80f1c9539ee3eb87df10f245fc23b910721c139c62c3820e9cdf186421d480f8b4e0b942528e7087cb0f9473a44798fb207aa1f2ce7b1cfa39bc33384990cee34821f1c0390b6a16cc1f183e50b5e338c006800f0022008c23c84a5093240b2048c06b012111e623c880f1e3911e623c8dff092e37da23cc5830b0216542bf8e851e3e3b2423c8ec11e12089c13a843903d610f43ef887522063c4a23cc5810b2a15fc9fe8479092e3c12783c543028e152a781c5430a963c060a3851e88f310ec21c822704ea07ac3eb8781087a4fdc2808879092e1a0c781847909a210447804f03892e0024113827503d61f7c3d490fd1e193b267938ebf1e0e1a0c1138ec9087610e43eb87df0a0210f43c088790f3a4fdc781841109a23c4423c80d3000e017a78fd3fb1e4e125c78f4ec9844e3b249cb8eeaa7f74fec76093fd892e3aea9fdc60300d6089c13a81eb0fae1f7c3ed884d0f52232421590fd012618bc280852902a615247874e859d0a125c7414ef58c06199c3164ec983d609c41338ef51d924fe61a582c49ce31a0c07290f70fae1f7c3ee887922fe22e423b90e126ea423c28081530a9239c29fbc5b900860ff2873c06b0c0610a2473c2e321ce0574473917f21c14fd6302826f232d4fce1808210a5eb16ec97a47e58cce17723c1c7e50f054fc618082c2a7df4f7c44150d5a1aa43da9f6c11909cd203e24c84971e491fce01b81ee8aeb00cc19d80e3048e1fcc85f880f0fae0adc2ba81eea7d7006c05353e98036028a95ac1b925694f9e07190d48f8b05a438088f10f891a36074868d08ed4f9641e88f6a7c71dbc1db53e18c3a0a129efc7c102094f7600a80a2a7b7004400d80a0a7b30f6c876862ca7af006c15f50e7894a1a0c87353d58b1a0b029e9c27503d5244e3028912a7a3140c2155105a20a18b29e7c093119a238a9e6d0bd08514f2e3fa87a926c94f2688781e8a78b0e9c1d593c4a78f1e641ed53c585160a0c3078260a343181c8d0914e8fdf1fbc1ec53c38f3e4eb29e0d0bf048d4efe2c3863ca77b161c31a53bb8b1a18d29dcd3510ffe23ea9dbc5b10d7d474e25c91d2a76b00cc1119330a767163436053b1874a0cda9d7c84907b94ac695881eca73f4e7c0f653ad808601829d5c2c1057e16249d4c01704254e9e03c8260a74b05ec14253a380d202429d0c1eb273f1f7c42483d8a71b010c9c6539d8c320214130539b91b24e66425879f00c14e5e01482d5113d4e569c681eaa7271e7403051cf8c0e10a286fc0e305ae4e248e790dea713166416b9388a7230ffc2bc8474a71f11d4429c87f10a54a2e2ce928b113d4e368878060a353166437991a8a717155405b8198909f) (ReplayFast.packedGroup 6 0x4e068dc8568a6eb05141ad40bb81760a729aec07901454d1e5e48ba506d22ea299fc6b70d662f72998c19b034e03628b1c03509721a148b151d385ae474a09fc13f07b100260048092a657038c73e42c78b0615fc18093f3002e0b1a2bac2cf0ae946861e491a0a5a34d149685325a3324cfa40fc553103d43be2d090ee9e4b06f479247e58b2e1f92124c76304914c3e292930ea64300cc9ae531d8c924ee297ac2d927694abe22e92aea5df06ec990520186e64802923c1bd248d4b6629a92d88f870dbc3e141df85ae077a84ec1bf2139244e2d489129e13149c7844e2f8b3a38ba973c02f27a5238616b88e0816b076405a52c58b42238a77ac5971de94b0e1d1938aa28b0e248a2524b837e492a905c5a9241544b6137912ca5831de489c4df1805237c2958c22125e907de08b81f6a4f70dd49955231837248c2936c1bb24f548a60e7914092030f14480480b83ba202a455c1d9115520fe3ba883ea41700dc1ec520983ca078c8fdc395073647360a2835ea31700e4904515b96c6116c5b4512d80d244a63028244a23f12bc1ed51078a1a10ea881c6e525cd44062e285c70ebd43de2d790cea1d714cc8e650e9838e4c92124c4f50491439e36882fca1c3092c21648698ace21a422350db839215ba86bc04d0365411e114931c888702c422d8442a087406c72280d31d4d3c961d7914b11f53b9677282d305ca410a772cf1305aa3b92774cf25208e0b947744f2585aa0b4c79250d5a52e0b12764c4f31d912b3e1b18367159d0ba615482e8a16b195c2c950af8ea61fa284ec0af08be42bc8ab49118eea2442847c0b108ba191c22341d583aa4bba489c03712253c7e03c825e9e3b191c36b4f0982723c22786c1bf08b64c9a784c1bb02d13b263b6930a9d0b22b441e91229cfb1a1415a4e7384fe028a734c4d326ad399e07182d323692dc65b884f316e5399634a848e9cbf1a5c9f84e538d2e1b02470c0e30d0a23849c44e4f83b222ac8af880a9c6716d48494e31844e167416c9381000e4ed2717c22703d938b601981049c5716342c1863c9c5300dc9584e1980f2097270ac79f10ad384e24d8e309c1f01049984e0d86020b02703c5b3219d1f2e3e588b691cf0f1425988e721da462a701c301041537ee02090ea9be7212c3d593a287fb10fc1fe4df18b3a44026f6c59d03d537ae0e08775076e44942b94de9a58a0f62699c5331a651a36283850522f9140e281868c8fe716a43f943fd808e17041fe4de590ba439a6f1d1b90e01216642c842a9bc3180c28184269bbb43a44234d6b8afe4efa4f8cc531592149c628491387b6496c3f948e784de244a472c58d091d237e9ef884a916b0ce41cb487f805a03941e584a30f12462a39bc4470e6e159a43ec34b07290e4e1a58392902700dc9a383da8fef02dc94847d38d9a159a0d7c88f1085068e0d781a3024d1f363b98647037a11743c7c6b9076d1b5e3b8845f22ae1b368fd866c8d771dcc1d846b9a41620e2325d2690e5914061e9912c89f70b940f644358c1a10d223ac7670e6510b638d815106b90fde14080a487cb1da4384926c87c7180c189c5a127b10ade02992288493153c29786ad216a07ee8dc86fe83ef0ccc189415981c61a1416b810522b60ada09fd2c30bb9043e37c821f0bbd01260248e0481d30c0484e82c2816716649ba40499c9a0f940598de700920b94248802321a901267268de711ca03a401180b31c9a169c1f284911bce39cc172804907c6003c131810f0b4e1f7c31e88131bba3992087c4910f7d03a601180b31c9a0f946f3804907c6003c472826304ea099c2d384911ce60b9434187bf0fbe2044074863d056e204c19c825e81d3393c72b8e7b1c51039e2e593f280930124059c0e51bcd01261f28e4d01ce16342fe868307c212440118011001a0f2c0248de11be607642d3806b01d21f5c0598f1105c20b6c16282c31bda37ac19c834b060237946f18267232e07ac8d087f503ee1e2a074c5870bfa0f2c43c87d10efe11d426883f71be102ce87b81ef1bfa099c3078de480930f9472685870d061244011804905ae02cc9f780e8816739341f2804905ae124401190d51c9a23941338e4b0c1e389a024c13f021e169c02480b301ce161c2fe868307c2124400683cb11061f3423a84d1082205641f98ce10cae113a0acc3e1001a161c26884111cd2183c73e8e2a827f008c087849105ca4f7a087c0490166039c2c385fd0d060f842488023002200341e58e191c1e381c307806b1c0603a4441887b10fa22043e087f70016223c42e810f1c2a384c786813f0f6e056470482dd020905662c685fd058a0b0c19c8301049207ec700413f9c26124409f8501020a0404358815309f6157c2a3413f8b0e17f42168e851c21043e03593d081d30f84248800d08ea3c3470940b383b2077470c860f1c0501262c6858707c2008c008800d08ce167c4738049016607647018e071c160d2c1638e1321ba3c344f840b38b3e17f434183cb01d202cc3e840e98092008c2cf88e70b1a00443eb80b51c06381c9fc8e0a816b09d445540b38092008c2cf88e701ce161c34183e1092200341e5887908ee11d42688411016602d43bf83f71c1a0b9486a40b580d6394c72f8e2d06963262059c551109a0e7c88f8711027e20b441880b30efe01ac707850b05ca057c76440b3821e)) (q (ReplayFast.packedGroup 6 0x3cc27d7c219044e3ebaa4fce4b1c0a09a4713549d9c8a3e6c10c8f509f6b40841348fbe99f313c467c4f339c8a3d4411390288fa71dc43e94b5996be2d6c2798b589c47388c7da8221044e3cca7dacf7904323ed27cac04300823e52a4dc5a303d952662d08f74a51340ac7e0902d20523a9c80493111ea23b6c7e9859703ba181401683c70b724a240f750919e9a09d47514fb7a1223eda7ddcf4904d23eea848d0911f8e09947ab4fb79f6e3fd41348f448d731dcc35c9218a92f149c68e482b905620143fb40f381e61222a4acf1709423bf2a49c773076d32163678c84a74316a49d054918ee619aa37acfe120521bd481652078ee2481aa47c1c10eea15a48929212a91b22f4334548b8ee619a272bc2671cad44c61e783cd083132d607a84cc96231c2409c852d0a11050e936913102852b8697b854686cf0d9c1b4838115c10d9e58883671969522623f854aa90f16c4729543fa86a50fa0fdc76d03f54e063578ec98eda13cc9c08ec8945b28b440dc81b14f9021e0d281ab010e42b22bec57d21cd52160e7909f8666427a417c39f0da20c7415488b7104220bca41d0e72903063c1a350758d5a13d429792e094d713cc83a4a23a7ca2e8a510c1e305050806023820090372884511837514d515f62be881a967f2cfc0a1436d86da0dbc57748c38f82230a91fc387247d514ea298ccaa8ff08e4183823294430da41c08a20a8fb1abc3b181bd064e4d3ca3dd3e5261551e616f8f12a8ef182431a5475838215a26f1c76d0d9e13cc6f154738802440aa38c111033151be458871d0df551b622f8cc690d31d9c4344a2d945a0dec1c08a1e945b28b41bc8a5e94c71b3c531545d802600740505441880a01529bdc00d26f5506e54a8a9d0a6628aaa03c7530eae506a95fc5eb0c6619da3aec533257d1d6e3ae875b01da501a66ec76f0765324e5758c9306ea3372654c36719513d862e684129d7f3afc16b8f60a7b31a5c16140bd817a114283dc76d0ede3362775c2d51dd541d63b793d8995f16bca204ae38b9a102a31fd43d0c7d2b7e1b1837906f62b8a06ec19d01b92b3e5678caf15be0e1c61850738d2e5172831c1e3050d384e839906320ea384c83d546b86b60982642c6d119094f4e9e98ac0983b1b3c60e546995760e045f54abf86f20dec55f4b0f86f20dec58754618eba1d4c3ad874d28c118463088438a8cf01dc03a81b29ebf3d7c51b46598eba1d6c14b82990cb143c63ae875b28aa5084878434d81e20d3415f5465809a103aa31c61304b951868d78212a8bf132426786950d81131e1e983cd098d5176a1d84cca8b7069c1af4acb8d5e1ab4565545983c607944ef93f713812cfe59f9342a47f1c242968139247d515e2928c50a8471abc3b69422a8ab184c12d54538a5a330aa28c62718b1513e18b8230a5e7078c0f081e525e545de1bc9176a89b0784118544b837e116c2b4544983720e0447593e50dfd48fe0b3923f23392ac65588aaf06ce2e3a558c37906c62ac206ec1ab01b9511e2f78676a88b11f42745423a8461592a21d34d0e160dd447e872c8b8b17142f952d3a4f60dd409b92d2a88317142f850b58cb642d237fc7630d5a1bfa559c387156550fea1e8592824313a42728121081d50f61e983cf09c9048e091831521ba50ee0f283d30d42164a4cac993132a164aa1cc327162550de1718f829ebb0b5c7ae40bb83c6078405d543588fa45a2a19c59308fa4372a18c1cf0aad50be1998212a85b1ab4396542b819206caa14c1bb1445509e08c91daa84b1acc3578b76a847229445188f111761bfc39d919c823b13ac08e84e4a84301f412e541f9a1633dc3598c48a83b34fc3598c58a837147c0d284eca8331adc62b54178d5e1ab459554158e160d1295fd2bf2685504e47888bb0d5e504a98cc34b04b54706603845b17fd456e3b685689f0f048c18a4f5f8abe456a774c76d0d5e3ba27adc7d10f2d136e08884da9dd314cc936838726313b968e085669d7b3ba475e8f5f1f0d386e7728f7b1d720b5c7ad405f80864d6c70a805e9bff37fc70d54138e561cec37f4475917611d27afc2d705ca3d7aa08c19b0a35503e29983812715047608e848ca81b069418a520f8eea483c41f540b8ee215a22b1c7710ac53af67748ebca813207417f46598cb206caa03c0f10365501685f9196a7a305440a4848ca72f4e5c0f553a38e9a49029d0c03727414e5e9cb87d6a19b4334991536383723c461c088ea9caf00bc9d1936303d537f66fe82d31cad396609c92d525d537fe7888dff05a639620b6d3d10a3905ae07e816b031205b2977c03303d51f2e2a787cb25dd12ee23384baa8070b9425c89128f871d9c3e15153a396454c14e5401881e030c14e53ff809e08429fec07b01454fee69086271a494fe63138cee9a5734ec2798d2aa7ef05441af53ef80a6083a9dfc04f277d4f7e3138b6e9c373c4470d53d987664f9438041fb8d5e07ec2b453d38da2092232cc1a70cb20a729e8c151028e0e62796c47b098d2e8e3b186af0dfd2e7e5cf8ba306322eb242ac2d71e59029e00680a68fcf1f9c42a90d2a77f0c1c10840a780ee05bc05353b9839e432232cc351010219629dac35104bd2e7e18e8327173d4e660209398a72f42fc405538b8ae6449441f4bd1972e2f443578bcea713006c04f4de39bc615a20fbc20303ed) (ReplayFast.packedGroup 6 0x21bc43a87e1118e230471785e10bba1abc2bb862a81d715542a7842708c221bc42d405780ae16bc2d98db10cee03ac6dc86f300ae14dc33385af1a0e15542a98d512922357a29bc5b31b6d13f637985530a9e13f227bc5530a9e39e2250c5550a9e4582231cce508f6339a1eac53d21b503ae02b85af1b69015e6d58db901d6015a159c87908e1065e2aa854f0cce1182075c59500e701cc6d840b585ca38ba039c5530a9e12b437983d5035e13da02bcdb90b0236d42d58db31082212c29b884d0fc2015c6bc8d6f084e00dca6a8d711ae64de46b480b51ad9015e421886f108221342c085950aaa153c01584a11b6e109c231846101a6015c6be8da126f2367a02bc841109a109c2ca802b0942160403980571e520b946bd8d9126f2364a039c02b10961f848848521108e22443e085950e86064c0c687390aa6153c03984b905ca22ac97a86270d7a47b427c87c480e7154c42087810aaa0fec015884b0f3e22bc9998061042a08646c388290aa61e042aa83fb0fc244240ec80df078a16543a287430e7e064c0ca807305aa1fcc134862106921f4415985c310420bfa039c5530f0215541fd884d084e165425083c51b1207643a28743032606540cb82690c4201cc3e8877f01d61f52457c5530f0215541fd81d90b2a00ac3cf83c50e8a1d0c9998061042a08644578d890c421f446c3c6851b1e36346c591511b0d47b625c82e500050ace34282d5056536ce2ca88d91af235bc01b91648a6f14dc25684b31b9d14de423889d1b6e36cc2a8854f0a6d3626905884b0fc222ac6c444a189420f6c8f684718aa2154c3418470a9ab15442a984a10d0653541ee45378e4214daa6ad1ed08e1534e27c8043111a1e041fd44738aa6153c24c84f908e621e444654d180ea01ec3f444278aaa1544301842687f315542a983f888e715442a980e508e5533e3bb856ca2c333ac6708ce90eee4582438c5550a9e21c2037d0bf00de091c09d877e8857180c21554cd8a660e0492554cb8ee2159a907c1c1241d4eee2d893bb22f5532653f8ce908b63382927c631249d531e307863c9cdf021473754bf80a652fa99dd33b0add53160e7856ea9871d3422a53e980224fa2a60c013003a028a84bd097042552fe2ea840ea2bf457c0f74b9397722e4c3578bb6a97b1b8427552ed86a64bb2a5bc5870b0217daa0fcbc7172a1abc5e4541da52e0b0267ad4b728325072620d41f283231043578cf4a6a7169c9a954198d5a5062a5dc27b01491a7634e86990ebd52e636e875f0d3a13b2a5bcd25189a1abc69154b58b660faa438d20b10e21182a59c5cb042121c64388844a9631a4c348875ea95f08bc8de547b837a1dbca3d83b6a95b06dc1c4808f02d147ce05b91f2a95719340f988faa953191c22e866aa93310048ae82fd83561152155c2ab05f95246200841ca88b1dc4a2254818ed6117ca2288a5114e23c445e86fb28cb1d043365445837e117c2b444e1803a10ea032c4e100a21042031c0650002018a8d1d1a30bf150963bd90e88d6f509435b543581a63aba64fcc8d193d2e168c4817e95c70adc151865f15c51ade62b8b750d6e2e129f7c1e105494e7e0de8f349ccb133c73284c8a6d706f43634c9f99760d8c64f50d98aaa0e8c326936b052507b601981ed01ff436407f51d58d2a121a8d1c2310b9617c27d7d1d523463eba973c58928c942368468fff206612e476e457d8afe161c31b404d882201343f4418b831606242be5243906e20cc40e882529020bf2666c7530e9219e2649c117062904263fb929b10d6201a081c77324860ec2001c1090006040a0b1c15f02c63b3a648c5b30c6917361e785cc95d32ba4648837519992b3e5678c92a23f009c88f4f858b523e1292dc61d2931495636e9444a0f71dac83d52178c9a4952717c0291c5d47f62d192e6a0d71b74a1a4cfb8baa4fba346c5510d1913562a884d499f303943df4cf199e233e468184ef19f531fe8358c7f23fa332263fc31f065631fa8fec32318e117362e685928acb1db42b250ed8c5643b41ea4df39be60f62853c6f50dee1be481b50a5a14a3eb485382671d5933e667884f519f133c66798cf509e633c28eacfaf239f12b42578ee2a21f069428d4f298b5200dc9cf4e879d0e09ac79446bd8b4a00d425c91d50d7942368468ee309663b42846c4b7096a4012844c2671c9d173e2e7820c9d2b1dc48fe866a9d1b3a341348e949d1b3a341378f3ea0d72db45a6832116713eb68528269214d3d9e81a8e4b044e3d5a79ad21711ba5242797c071239d3c5e24c84ab21113bee25884a9092e3c5a747c27104ca3a3a72ec0472325389677d8f8320d63bec24a8f7e9c3f072c09344a381ca128c8da4e178fe6496c9054e098052017488781ee9c03169c81c421f8b3a423210bcf2f042e385c700821f1c11085e70f8225042e389270fce1f1cb93cbe7978229043a088c79a4f2f9f5a3cbc1108f669f5b089c10c8fac9f0b16842cd8f84a0df16742d185a920dd529e2e7820ea94b40e425c8ee09c3f086c70f54a384364a2a8aad1550b4e16a480254a1800e46d29f5cfc104d240aa8d1d02d09723b6a7d7d0051ffa12c47684e1d9ede392470e8e049edf3dbc8d18f2a9edf089c10c8f9e9cc739241128e049c4300449f54e1d844e086c70e4e0b9ede398c705821b1c413dbe7d78f6f0442)))) (q (q (q (ReplayFast.packedGroup 6 0x15c0d8854d004601cca58854f032e0fb422783d1079a27dc0758846879b015c039819707f60fb4227842f0dc2008c2a783cd0b6a16b420b43fb80e6015c0cb882107db1d4426f844a832f06c40d5854d0ebe065c2008872832f13b428a844e80e7015c0d58757089a13aa02bc02300ae11c43ab8073023b1a548b440738eae50f432b849100460474200844900e616d41f680130b9901ce32980230aa2109c85a85b10b5a01cc0cb83fb19fd11c602b845508021e12213c5510a9e4ee450640739b7e374c2578d9a80af01cc3f48455080203ac02b4409a9621a54213405788aa102420087e9085e0f44011854d0a9e0f344f4859300ae109e34881ad09d10f361e886950a1a164c2b689f681d7008c2a785b50b6216b433980eb079a36f433393b91a010f3601185b50b6203ac2d6854f094233a4333856d1ba2143424a8dca81d736fc6e98495094e37342868dd480e7008c2a783cd00e616d42d680eb0a1a11242b6841719d10fee3338dbc80e7008c1e686950eae50f432b865b00e6164a075c0230b6a16b41fd81971b7636f433380ea832f065c2138dc51b3e199c4384197909a210442d886f032e482c6d343fb804616c46db43cd8eae20842748449108501ce2a78073033a43244fb40738eae45744f440578aee1d7c3f486dd085e164a011c3cd277201cc1e683fb0e96015c01185551a1a008c6dc85550c55118e18b922880af14ec97b819d0add008e1fd83cd00e6015c218802307ce14ec23d84ca80470fec21883cd00e6008c29d8f2c88631d343a59498880b16242c58409108d008e02b83cd0eee01cc6dc802307f61d34671849108c6113c200840907ce17c43a243fb8aa634b46dc83fb0d5a154c69743fb8aaa154c68783fb079a01cc02b8553080a14ec263856d0ade4b5c0cd819f085e156422a89f30b26100c67244058aa6346a1fdc3cd00e636e42a9874d0ada14ec2e143cd9b72154c2a7887311060f3420284011aba1acc63343cd879a220c43985530a9e0fec2028401099a3552202c873079a10621fdc3cd10e610641e9888310e601cc02b85530a9e10042018a071aaa11fc85a8593085e0fe691d87e8879b220c439807300ae154c2a783cd092e0fec1fc8401080a281c6aa848108fe0f8401090b5086203043f443f9879a154c2a78471140e3554240847f07c212fc85a86bd08aa10c41fc4471890a11ec502884687f7125c43980231b7215542a98473082a11c46ba8dc707f6370a238c5530a9e21cc01184971b7211cc20a85550c4221ec2388d7329a63702310c5530a9e125c44784f888e737446e584731b31125e6dc80731106118c4398023092e105422784510eae06ac8ae84fc892f37442588d9888c7118c310850d092e12c42528dc6892f365424b8d929123052c01048839b7215542a78d4f0aaa153c62e86af1a9921d683585928e8b1d146e848738a9e33a2423d0b5089e115421781ab297a164a421c1a5035642bc28f444b834e112c28f40738a9e01cc38b482189ce13940d5875708a91fce2a8854f0aa6355c3ab916880e70bf403987c522d10ece93583b28f8b1d2c9dc44e189c2164a039c07305fb154c2a88d2680e715543c28db90e8601cc20087c480e701cc0e7856f097e1062039c1cf21921d2c3a684eb05fa01ca3eac5550f8b154468840738aaa15440398d408f0b15446734745895a36f23a1c54f0e2f154469846bd889e11443a992cc8bc3054492845c39a5a34bc3568d1a80e715542a880728b2b501c22745778e261c5c2c945378ca61fa21fdc04308e2214c1fd44fd8aa613de2a78d2888c3020c21d42b38b8e1b742c940739a921ab46a5405f8072012603d80a0804736e40118667009215542a7846110e6224427e40499aea36e401185990a6e368a011cdb90b32015c0398db70092017c1f79187004635f46c18d7b1ad20b9411386f309621e14030800726a9017e6dc849100be148425f857709ee1d0c1594577892236546e384711106178415943f9818a008202fc4cb1b7212442ca84f7111a1e041fc86f3079a175c02b857700be36022bbc3cd0072433c20e85c30aee120423f847b0d7a101485a94d100411af62aa85531a8915de2aa855126fe15dc2b6874d267635222e1c5550aa2170c200847b13f9170e2a98a0a8b2b0f342eb80571b06433c02f841c809301cc6db80490bae36e42e186bd09220acc3a184f71b9e368c6ca84bf016a16546e347438922223444988790fc211c43a184bf1b2e02d46d247439b2602d46d042b3892235d46bb84f7097e22341598d728d7b175c0398db70092170c9198db90e7e15440c685530a9e1af46948d1b1a4e41c43108cc10a7a2bfc697838124e11af62aa84011a1a18ae68c86ad1a2d18866cb84b11b9d170e1e680571b7215542a9852100be48cc2318d1b29223432231c4a9096e365202fc5550aa2154c2a784cb00be118c4f98d291a1e349c2b6840308fe4b5c306859288c715542a8840108f6344202fc5510aa6118a024c5d700ae36e42a88553083a0fac1f380230922017c02485c30a42118c2654049809211c423988830bc3368c3f080b48b8715442a9854f19ca33a4673847b0a76372202fc5531ada36146c7822701a6017a2cad38708e101ce6d58db90b3201ca2bbc5550aa2154c2a78d570802351a29bc2270cce15542a7846110ee) (ReplayFast.packedGroup 6 0x195446b4867a456219c4674d1186ea4d0a683c653089d2c6e95992570fed0fa61f4817e962b2c54a1c8b1a9a03070c9814c3387021c5a56fc71715be30ca67fc1cd0ef20cc489c4cf98a6a2c0a3c2ccf905c21e1267cccf91d820b4475b4cf9859e0b8c7b14ae195c2152a673c27d073533761c791d899b30cc41874b43968604a45b04cd78376149c7724cd586d24d0a669d1150a8d333e29981bb246d32ae5b28b6f164e4b6455144758a663c441c084751069329e304860b0ebd320ea078a1c98bb519ca1548138afe4ef2203c5a91025048e20386e502452e967908ebb05aa3b9a5d1c74b22712dfe59784f516552cfe8cc85930c1e0a8256cc7670a662cfa308d2dd0c222b625bdc58127652d4697683bb0ebd2c363a682a095b31e3414f4a0b85b212bc44b4433818210ca503d06f1f0a3dcc2cb8f70940b117c3e149f3a09e27cc77784ad1ded27ce25784b120a127b627a84ef16f5278e28684cc9087163442143cf879e101ca194875879e101c43a49d9998a13d465f490d998a13cc66048eb806a0f62461c28b00f20a12460c74b0eae19ea457c49919f110ce21987e8912f16a47144893a036407c37990229123194c7b0488f8376149c2b3473788b602c439b48898aae067c3f4860d21a1220e0df915a90f7045c9ff4003a3ca000a13bc2771eae09c475648738dca3e1a438cfdb05a63b8a437d3cb27e9211e38c835e9087093c87c482f86de0aa4974931f2471043e2dd810e843b010410e446f80860f2c3c0877f08de4d6a414c3332705087610e80608f7713043dd48218876208473845138c2a144c21d48219cde47d421b48158b12160c2f847f38422430402582a08fab37c4113938c8f771a543dcc50d09191e163c282d305be40fa3c2cef7059a3bb23c1c4f10e011d1619a83bc8e8704dc1ba81688e7f14b472c4739a30a1b02394c4c50d851c5e9af8adf06da2b620fec0df03b61a1407187d10efe07f473e46cd8b12160c2fb455b8ab64a7235ec5830c691aae22e8f348363071c0d8468f899e441c2664675898a19762da83ee8c571dac41b883911e222f4a328700895312ac2548ee28c431aac31287288bff1da409c852d2569142e2b392b70a15170e16b8f588afb15f48c0412986de04a22cac32b22451546324854d8ee2511422f86cc8a531dc4a22845f253d14564ec89d5004113f6306843a89ef163c2c2863c89db13b45e48369174913b61bf8365194d131e0f190a5130d12862399062892f16ac2408634890b49a41d844818b0e16042f944778b1616142f944738b1e161431a44718b0e16042f8446783c64fba231c5af0b9210542fb41ff8f0607fa226c1f318e1112e2d1910523f9016e014805a82c71814317416182c63a040b08e9a884f2bf469285331a3d0d160ed8e5c85f71da419388eb106e504c41a42e981ca12943418476832b16cc9b84193807202820c5d0bf048904a618e82a90da21c2c3b186af084e205447688fd05d20b9c5d186fd0e5a1cac01984ab0b2e04a4414927b068e0d140c9813b0c0a09a4417866302021eec464862c82531abc385876305520c7421388fd0e56187439685210da223b437e85970bae20541748ba309560b9c0199243031623ac175881d05f6439c91c821b0b76042c0ca810d105e190433185ff089604a4224844d066a43ca226c1d90066333c66c89e319aa11343a5916925ee119c66b868f0a5a1f443dc8100889b187433a4449839e049a094c44903aa0cdc094444b895614cc08088c30bb911265bf8b510ef219d20c5c31d0552062a213c819104a520a20bc53303764b82205c72b0e7a19a2204d445224a524a202c52912190fb605787a087a7225c44442fd875619743af4197a37619ea02bc5c90815008e0cb802305fa015c1e985b50ade066c1f683fb8d2a130c35f43d3832e015c011853b0d850bf617e805780ae1f5217ec02305fa16b402b8555083e338217ec19700460bf434986950d8614ec1e942fd832e008c0e782fc87db146c3a4856c85fb15bc29d86be829f053c44841b187224a4a0cbc0570aaa153c689418da5aa1cb202bc18d00ae065c2188872832f154c27b818d8362065c0118553031a531429d86bf0b6a16b420f8ce4831b015c2188ced08c6008c02b81b108621dec352873f031a1ce4a6285210a7a2bc465b8cef07020fea0d8c2fd00ae15442188ce6832f015c1f6877b0362008c34b874b0d4a1cfc2a8818d0e72154c0cb8d5b19a63564a628521080a0fec18b83212492320a202c5510aa60d841c08369161a1d3c65543fb8e5a49a466e43ed8a9e1c5c0d8c3ed00ae1d2401186950362146c0d2874b0aa6153c2748d2887db015c3a480230d2a06c41e9c51b033615ba0d8c1b10a7641ac27e43d1a4d21b1a0d8c6c30045065e02b80230d2a1d2c8b4405780464ee40cb80570d2a1a440d883d1108613a21e8c0230d2a15343f984088363008c02b8695032e153420484491041015e0cb93b90046153c02b85b50b5a4ae46744057832e0fec1e893b900ae15342a781b1140a11ec410840113d90f461e983d1079e16520d8d0b5080a211c2bb8593085e1fa40d883ed0ebd0fee9dc8742879b15dc2c9842f0a3907a60f4803327cd065e9dc84fc81d70c84a24407382a21c6c1ad40578a9e154c9dc8d2900e61d0c02b819f219101ce02b819f2192)) (q (ReplayFast.packedGroup 6 0x1c0c4c9815106720dac18f85ff077e0c6c19b8faa8bff07940f18357028a05444b58971128e1da40dc873e851317fc1449270877f07940f18357028a252c0f181e506b21c0c1b583bf0c9627540dc92708c970544263c52d13e90efe0f0836b067205440f281e306b21c0c1ab81451f163e9479893e1063f26144af898d12920c7c29681b90bfe192c1f2802f05aa169c8af93f486d707940f184c70e661d144b3895f06d60d643a483be86d7131c39989670156258c3a2895f03e607940f0898306d625fc1548fa492c716142c784c724e61ccc31b883f12c5259e2c2858f098e49cc399863712cd264e0f281e103c60d641ab8751281925a64bf89930252260a4b3c1e31f6d258e0f18fb71301131e3a284c68d1b1abc7fb44c7898e25b434684db83c2136a144c61d01120a22263c5850b1e07840f184c70c6e3edc4af84db88ee3872263c779098e0efc4af44c789b6131a41fc1e503c2336226dc36b0156079400e81e103c6004c6ba835906ae027c3a881a509b60c5441f897b03e626fa41fc0ab107e0e240f9894c877f02ac2c881e50b0a07844cb81cd077e264c360897f06621abc4c081f31f523ec41668f3884830904344483f83ca078c4af838906e625a46ba89468db7086471c468d8ef243a45a744c784c600740099295013e3532233c08919f911162ed866c86d70dac4bf899b06e626aa1b5c36b06de0e144c1436b932e0dac4e8434383c2387219dc7710c8e45b495942f789ae24ea055c99905ee02ac05d8da508ce116c6d9894081570bdc6d58999015607940f081e301764d1414e89290eae1d343a981a703564bcc1af924112660704497833b128a24b45b98319241e1494297893925ee24f219dc93312620da44a240ab9b5626640f281e103c64d1414e87570ea6069c979835f015625a44b3833b12c50bd631b90a48157266405593450eae4bcc3a682f5248226ba1a0c4eb13690bd64cc934503c2078c05582f503ca1d4c14e81a706be27044ce833b85523f4217ad3a3268902ae17b854f1b5626646cc81e103c61dd41a084450676484c1a19345053a1d5c32080ab25e60bd44d9433b868207940f18fd106763efa222c4671b6625d422283691431111605881bf03c2078c9a2829d0eae19043a981a703564bcc4dd944f0eea0e7441f920f107614844358447088a0fc421084eb0a3a282450786db02221a321a0c99905ee0d040f281e103c64d1489f829d0ea6516c4e644679b3207840f1913f14010d063ba8d99068248449098343138a05444fe852514050d0e41c88bd107621ac323908f0cda0fc42eb841d13d10d066cc81e306c2119c4e283411306288414280890c3a4aba1a0c1e306824abc13682731e7d0d060f1826b04e23cfa17bc4c7133236644ff8dab12e636cc50986470aaa07940f081e301764d1414e893f1b4a1d5c3a687530156069c979835f1372272c17a924113c10bd61d081e503c2078c3b981bd1fa23efc7cb834106860bd417b917c9b6707840f1913e9b5726640f081e3227e26646cc80bb1b5636c46d2894108b628026d8c1e1015136ae4cc80bb098e078450980a91b4b131c4cc8d991b56369449f4dab898e26646cc845f08ba27fa6d3d24b2422369622c893691bb522c46e86ba9b4707940f191cc9b430da44c1446783ca078c1ab8359034e1d4c2334d9f8b2216143604d9b933a26ac1b4899a8d5706f43554d99818e197c23344c7933207840f180bb268a44fc3a68d99240a11cc6c19063098d36664cc80bb03c2078c89f8d9887a71b6c1e94d99a8ba11cc25084c69b07078c9d294c08c73163c2c2863903c653048524d4d83c64b6a39fc1e3050a0a0c30e80890e7d33f630e906296f341847b682d5207928f60f281e3071e353210bc477042d1cce0f1927308e60a120a8c1511b0507260e4854102fd1cc639987350e6128e651e8a3909e628ea5b8cb7916e12bd66828af50a5a33f26cbc5bb0b3a086c2ef4d958b52166c7aa4789806a1e226c9cedb09523b726c8c45f14891e263c483da8c971da432583b09b1f0dec5844d8d9c3a2d5a6c5d09b1fed36262e083449b0f0b549a9416182c241926c2c375187529e60dd81b9036e29e26c1c1e503c61c6c1af4b77837206dc4994b73925e24cc496894512624d2c49d4b4fa8ba2882552cb73154a2d3ca078b768f1f1dcc3c74d818b5618d26bec45f250135de3ba8d769af709ec9764d798162116c8d6944a99ab023c11e8e928ae71acc193947a88d300ac9cd440599aa47242b943d388d20f4c20244db9d1e3a1a234c46909b511b622f866a87e70fcc23691929aef3a14a3a4d75871a3532294c1bf0a5135ce195940e9ae30dd48e34d6f9cfe3bf424c90668d57191c355449389263be227fc1c3230605f20d7c4ff035e0f5a6b6c28b050e0e2c1304d698ee619b24f5d13113d535762f0854689ab0e7426a883b2461356e10c8e349ab3450c41a83ae82cf06e409c81669aaf1c243b4872c9aab01ac01785a904ce181c1ed93c11081354604792b49a9b05141ab4c3385c20b7c7904adf98662b7a6a5c0290b4644140f54d499fa60b4c76d48d98b422362100c5c10401351e30e8fac9a8b06fc22f8e949a831dac058845d0c8e176c8f74ba386120842188c1cd0662045c5d183108f8f1f1c7844d2f837e481a56cc37515b1349e3858cce919f) (ReplayFast.packedGroup 6 0x16f486c400b879201ac14483610156075c42b88510f56002c42e809302764ddc415926683130a241b080ab074607940f08937127e24ac498892d0aaa19343b3870b047a1fdc4038801100a22a443588270e8e485ca0a926705520624497856910e60bda09ec16505120d84055813d126e24fc49985550c9a1dd4a479213242220ec419852110d64a6c90b8421128a14bc2928939127a051c0a88519126211ec17b934c827b0ab44f38a17140602ac14483610eea491c909883b0f6622640128833229221ac908948f0c9a4a6c90b87f723e601ac09e850506d71e1c2ff413d80860f241448361242620f44198775037e153c05580af0746075c45b84d721a6215c428800b10ba4ddc09e87930216476a156c0ab06d627dc2a787670f22276c24289af0c9a0ab2431c1e103ca21cc4ee84f313c91e4614483612426484441d88330a4a21ac8a489ef0bff02ac0f0929b242e1fdc8f9937710c61e44054820086d70a241b080ab074617fc4f089ff0ed21554326924726d620ec419883510d6452445d929b0fee220c4e5838f1b4605444c78703141a09bc45892eb0a0e0daa441d34d0da228522ffc0ab05120d843b385ff24264844923883b106614943d9886b2292226401289ef0f0f4a6c90b87f729564ddc9e188628bff06fc14483610156276c2ff89c1071e05444c289df264e4c3c45088a722921ec43fb826f256517fe2ff89e4855b02ac1d181e503c221cc4ee89e509e61b3c8cd8882847f265c4b4898082cb50c44fc4045826e06dc2aa80ab015e0a241b083a303ae03543d087ad0f5e4524412886522861fdc8f9927b25361d0c0b2823f008a0ab429680fb0f0e21749bb467f815619342aa894b036e26ac144836107460e6c1cb899d04c60ce40a887692462269c41d8833106a1c2429683e5106221ac8a488b111761cb42cf9227242e1fdc2de867f1299257e119895e9b6b48044984db3815649f492c87b313a2236c8554991815618e44c889850c921e3a6d7c9fd024d36ae02890d69b4b1d9435783270e5649a435d4da1811e48526cdc14102fd3666042861904b9361e18486e69af703140104d75837e41d26b4c35f03660a548f3431b8a7e0c6a285c1390376142a6a6c45f037e46fa67ec0791ce5336630685b30b9210541f5800d001e104421d82b30aee438c0ca41c580f600e405181c523152dce000800702092d3e2d18dfa967f14ec2b8819d25ed1f9e3f3820095bf1a5426191aa94d7009c0304a23864e288c9a749eb93d62cfa421c9eb10850f364f583cc8aef27ac2bb42b393d60aca0a7c9eb029d065e4f58196828327ac0a04a3d93d6493a043c9eb010d28864f590b4943327ac9684a1393d64c92507c9eb233128264f591ba940327ac87c411f93d6047a4fec9eb215900864f580208b2727ac2c949f588624ee22e1c5c31e811a1601986851b0d21560f281e105ca21524e6c6491e4926fe49d893f038229aa4dbc4f3291d18ae2ed862a936b1d4c33d473383ca078419b8733133110163b484048ebb06ec3ae49678b06259a4d9c6491ad1256e1d68ade8f0b0d843c2440983821022155c10d0555196632c895a933348241444993837a524a32bc0791af510ce32b843292e3008c6d740bf93d60a3405580be8ebb1d9c3ae49678b1241ca4b1c317214d256e30990f0929b07748d0481f8742207a1b6c4b11e2d0d8e1b1836c8fff0314a2047cb837245da39fd1f522a51cce3a883148db73ed47a6468d83ca0784439898b131e16442c2858f0b1613cc4ca42659d26099474444f7a426452c149446d8c921dc48b887ff08d90a26144826303c613dc7db464b8d1a14cc325468d92ae14944ac464b8a5a2832270c7670f95121638187090e1651621b5c833229220ec1d180af037a23ec17c819884830d1c1208348863f1da4055924712690a261b581e503c60c7c1448997090a13841c08357028a2522242c2890b2216144bf86c10d1a3fda144c31f0512078411889fb06d6192c51e848506f6366a242c64b0ed20c5c0f182850c3a268434686db0e16121439546db947a270a346c1e52135192e18b86db0d1a26840f1828503ca426c9b1883511761da430e864b0e551a3636d894b0b221614360868d12b51b6e1bd83811295192e0f281e30e061c2c1ac89c2863f0c7c1b5899d13ce16442c289e50d821a322ffc12913390c7e1b5898514420dac4f3831f1266026c4a8838713390c7e1b589e7063e192c4e0431f8196288451e945c85130dac144831f13ce27042ff864b86de26722ffc36b0bfe25aa18fc96d05120c7c2ffc1e10aeb3e4436d8f4489c336844c243bf828e14fc911431f93f60da44e1431b828e4a3a144c28912f6264c4df81e503c60d5c0a2895d015607cc1b589e703c23e441bc89aa851307940f18357028a0dac144831b12a20dec4a5431b81560dac0f281e306ae0514144831b13260c7c0f98151070226144ef852d09c20a0c0a881e1077e3e742c2858f0c6a151c99e945c877f05440f281e103c63cdc7d38f8d077e3ecc30380710aea3b12270c36b070226140f193e0877f27ac2c885850b1e162c270431f935e0e044a6431b92d60e044a3428986d602ac144831b03e617fc4af428983ca078c1ab814506b21c0c4c98151135e26044db894d037214b4144431b83c23cc40f28fa503c63e2c1ab814506b2))) (q (q (ReplayFast.packedGroup 6 0x98c1c8823d02124d34847878709ae1f9a099c1330c4e18740558533213a022432486d70bae06fc3b8926d24ee0784831895e8267189c0558649015e1dc40848133244202ac0578649037e04cc403829322e2187c31286270ee2153c0f085d702a221b43da80d701aa08840208147046624620a8c0ab015e19240998807052645c430f86250c4e1dc42a783a303ae483484783c900e2011c0a88221028e4acc84e87ad0a4a1c7c45888610daa1b4c3f341518156201c8b8920d00e20f240578649052616ec2eb861f0c4a1dc42a783a303ae3534292871f06864ddc43088b310b61b2c85c4147905a0a241b080ab0746075c012822110de4d9438587a3116601bc12041338c3e189c0df88a90f6621ac99380d701aa0094906806b10b10426144895513b60e444c4401f8c4a189c32481bf015e1dc42a783a3107620cc45487b3229251142b380d701aa45c4149871f004a088403485bb003e22c2022c0ab0016192400c80af0ee2153c1448361074653349cf93491b4e523c90984f70c4e189438f883b106620e445887b3229222f42df889922e226cc012822100d2007e37687a48033002c00e8109008a24d400f8019002604cc28a41098016261c3308638808b002c022828902120e441c68987015627ec90089c282131984084813da8ba1282084c6610b0a00742c781e30026027c17a8948816f0a240558391071a36d449540458156002c3248109008a24dc49889450eca02dc496883f125e04a44a140b7826e02ac05b855505120d840f281e116ee24cc363883b10664b0c8a4934d02160a4c36482f9062a24ba022c109001606dc022808f1b6501160228986826702ac057864905120d8409940458016042409e89ef036e011450b926512f619840f0847714363dbc6a040458aaa06dc0558649074607940f08765028e054409b870b24ca24944d480450112418c30e931d295217ec46d86c92586042c17c8315137105967718ecb05aa3ad20a8d2651395051e33084db12d904f600f8019003a004c28a828900160d8405580af0c9204ce9cf8467269104264fd8109125a04240a980ab001619240579175130e0a241c5867f134904260058151015619240848133015e45d44c341338eca0a241b080ab127a24ac384852d0c4e45bc855410980161d940a883390156192414483610746098c1c58b77021224dc49e89330aaa02dc09c87090a5a0f9436388670c4a20ec419883110d6452445891d7242e1fdc2de8132821305442638339003e006400e801302121452099c6871299042605580af0eca1924144836103ae4e7c9a4936b0c3e022c046883b10661f243d9886b229204cc44c9171052601048cb87f50f160f1c8478922801705940058109028e06244fb8263015602bc1448361037e08f411f813d0716266c4e289d10c9a14cc93688691142228c8a4886522864a6c09992f923e6022c046891f0156075c023878b0fea453c3fb413d837e153c05580af05120d841d1892113b62704326815113be279c33f81390a4e49b43b38485027a4c3a11fc28906c248442998527047d08f61448361129e05441c5895d12a2192c9084189828e04240058165015606244c789cb12b2023c0a881b724fa283450b87af0272192c8a194ac831300740058013013e051c084828906c2078c0df81891292253c0a8895712ba351c9874189837e02ac0c4823d011e49f43d888a724da08fe4e88151142108f64c18151131906260df854f015602bc1448361074604e429381891312246c326899712fe49b43b3930f0e1204f643492df1142142c66b860311621ad409e4189837e0a241b080ab011e1f1c93e41478212002c0b2828906c202ac1d18927126e245c49f89310376155405b864d02a224f409c8527027624ac4a2892d24da1d9c987870910d24b7c450850b19ae18a431188b1027b1aa442a842501f603e42de83448277054449e852702720a241b0838b126625144968775241e4b7c16e8cd68213002c0b28109124e04ec49f41098212002c4fc8189047a0eb41318db1028e04f43e189fa847b0ce40058397051106260b289f6828f25449298946827b075c4d5891d0db104ee49687c31289042609d800b02ca0a241b080ab124e24dc49f892b037604dc11e81090fee10844038801115221ac9618827242e499c39a87030e22159c2b4893d0a4214c426c8517127211ec49d413b80160594055813b13fe263c4ac823d036e023c3fb925724f904ee00e800b0026027c09d80ab03c6255466a89888277261c055823d1636023c4a9400b93f60a2409e838d0722059400e80ab051a006406483610312002c4ff898f139626a411e87f71002209ca0a82a9107e26e2005c289071a0e440e383a502a607940f0800b138a08fc4e38873135a051c09d86d1139d051e38489c9028e42ea11fc289071a0e440a9800b138a164400f801d0b1e134411f813b0e061c244e48439245a3c0429f91aa847f1b3c4e7413b815619343b381bf0a9e0e8c45888b7116622843d6880910d63c349599159004a0daa005c9ef0e161d9c2a780ab074607940f0864d0016201c45987f7047a04ec4c58873047d04ee2c885850b1e162c3678994801702ac326870b0ece06fc2a780af074622a43d9886b1e1a512c95991592536485c0128043001604ec26b88b710120daa09dd0d307fe) (ReplayFast.packedGroup 6 0x39aa26dc32b09ea37aa1ebc8df07ad136636686c089af0e0490744c79a2e2a2c22d8d36894331142798c42890b0ff421f8de510a111de27a84f118cd11be63184f318c111b62c185f288cf13cc62b43ff80520864707436b8b4a474a1a2c79f14d50d0e70a82d4868300a498d8799063d0cee13a93a0863f00a4020821900c1039e11780e6861f006c12f42f98f3229aa17bc9ed17010bd62e4841285db134c16a885326ad000e01a8002820f00d4083917907ad0b5626990d2855b00cca514241838213cc3678a22847f08f469c8d310a5a2c0a11ec23d16121494580423d8a4e34ca009c01318b1085e10b8531292d085e580852315f907e63ce8a6a83af476c0524189801a4f72011c043004505460589290828f4afc50481970cf2179451e41339d7e0b9477540ab99f6440a011c4d301ca13e4446878110f24e4200fc5a509661c846ee83dc803316b47294013a8ae314a005c839117a1d94324845f299a4d4400f866c8003268400c8d9f0016000405589b103e625b2000c013286204cc2eb828906c207940f08873061e20fc08b8317062a1b240008933137e250a000c117107e07840f2830f1b3e000400982410ca6008c33c8147047e034c0a8414780320a241408732804700640098d9f03ca07843a58779004504ce00c80010026194c6cf81e503c219ec937874b0047324c11e4019802607844f485ef0465004e009801909b624a200cc1e10466004c4a08019062e0a241b08943066a24cc35d8839117a20dc47888331b3e002c10a876b015619242eb815111ba26cc0118333062e250c48b80ab0746075c49786d103f222c437e80630c021a043588f5a8033004ca2681e1042e24a2009c1e503c204cc00989bd061e0ccc26d89768027051c0f281e1003221cc08b830f062a0ccc3a5847706864ee4144836112d625bc4b98013136d00660a38d9f02660a241b080ab03c226bc4dd823d037a0c9c1d78839117a08cc00c85d71365051e099883f136104ce0998d9f0156002c0f98189028e0cd44b64189801607940c4424183ca386a099cd9f05d608f40f08151046608c418b80190bae367c099823f01a212844c8423f83ca04f67448e9705aa3aba099c133298100662c78019277253143a489991b0212846c1813c847b0cdc59a814683130bb47ed82db1e81002e0f281e1001505460f28dfe828f079409dcfe51e860b547e5413385120d84250808913aa0c7c4fd40d5837e0352084c7710cd901168208f7705a63c3a00cc9f9126a117c4fb401392ea24a422f897280173e3c79582d51f45000600589f9126a0004a1889ef08b627da005c001126a11744f740018156002c00c8045021200040df80af0ee219244368865251a20243da88d122e20a4c06b80d526a219b402080250c0a165c110862f2726232a000c00b008a04245018019037e02ac3b8854f0c924834847801302a2000474a92070a0a141c0a34001815606242118425079202bc0eb800122ae353484e8f1d1142009402185970b72225431790fb118a1c34037846f0a1100060558189037e149c282850700024acc09987b1114e502a000c3c9037e02ac05787710a9e19241448361074600042a8940b1af2165c4509277004a010c8a48825116221bc120829280030fc43b8854f015619241d181e503c2000433690c311b6234436484d725864524085813b052500062eb85970b720d0c47188c51196231c3c087a9117e4d942ef800109e60ffa0c4c425037e02bc3b8864922e22c6c403914911521ecc468888f01ae4d4433680250b2e4f3a0a8c019021206fc00587710a9e02ac0f18529253e159c282850702660224746814787e202ac32483a303ca078498e866b0bf6236c36484d72586042c09dc2f9062a0d02099c1bf015602bc3b8854f0c920e8c959833b0f421eb42eb84d9229222c41a1829305f21f9a009c10900160114501920d003206fc05580af0ee21924099880711b645c414993510cda16ec2eb859700264ddc00e885f10b614a494f889d117e159c1a1853909ea177a009c0ab015e19244038293211e011c8b8920d00e21dc446d93510cda165c1e48013003b058c85993768027054c05586490ee2236c33685970bae181440382930a9e0e8c0f2801d03ae004c131826f04d2027c4308e8b06861a2c34488b2826702ac50181bf015e1ecc06a80d70ee222a42b394450a9e0e8c906908f00d604cc26c84ef0332055c29c889b109a10ac9bb846c826702bc324813311a245248b8829326ee42f486941338c924d44336842b217a4d6a084c045128902de23d84e6808b002c00c87710a9e02ac324828906c20e8c0228937016e369ca47921303823cd429785250e3e20ec4198939127a22c443586c9242e0fc426b9309127502de0558933016e249c93688a7117a42ac495813b125a1f0c4984045801600643b880ab0c9219841448361015e06fc02281330cd6481c6be930f11b623443d9886b2292035c01281470212085426d41478156276c4318787135d042600c81bf00161dc40558045026635f405786490cd6236c3d980d7004a23448a4886b01123a54299828906c24c3c90386610b0a163c0f181470c6e42942af80ab02121a343c38980828f06fc3b880ab026635f405786490cd6236c3d980d7004a23448a4886b1d2a14cc1448361261e481c98e855f0a9e)) (q (ReplayFast.packedGroup 6 0x2d341948cc8937b2c9c1928c3693770a1c4dc82609107127c441906893730a1c1a5828a936f0c9c18e8c70936b164427449b384a20d7a15ec289057a0d724d8c0f10365233666486af1995024604888cd21e926be2798d1e935b2c9c1bd8b6e93572c9c5b78b39168a04a45b649a982324a943ac85be934f30f46768c9919de04a463b49a5967a2e0c5978b8102522d224c7c98f15ed0ece3b483b29343304c5f78c1117d204a45fa485b90b634124cec5770d450af612982bd06b5266e6c28c2486c70d8c64b499992b64e2a4c0c2891301265e4ad8c8d19751e8e2c887a2932b4e0c119499188f61462493ca09124d14462888cd3099d263e56d8af902522b524c6caf71a161f0c64e498b930a2d5a4c4ccef19321f0c5784987810209823c1c6cf0f0526167238f9d04323d4a4c1c095013226064fe8e1e90e341b443891c5093525fe2af897e8a1f152c28784cc92ff109c2978531161125ee71581968dc31b84284495f973a257c5c8495992b22acc5d7475d86ea1d7217dc37b05f51d6e3ad82be92ef1a5407b4975822e049a2e7c6550b9d25ce1948325175925be1a782c092db17a42c9496b869e16f24b4c1f317190c96192832b18ad257e1c08aae92bb2ee41c08ab492b30dec1bc8ab892af12e4252904c90e721cc4ab8bd909e22f4a4abc95709de2f52439cbcf10e62f32233cb9b08ce2e624abc4f510e713cc5e540ab815621ca4aac41d12a70144093479384323e420d4c1a90f2525467b68e61044e417a295c26b158a0dfc569437186e22b121b2c36506fa2b0a1acc35d02921c341ac4511899e13340b985110a8d085e10b8d311a3e14ac58145078a0e38da35fc58f0d7d2536672894d19d916fe2df94bd0b25253e266854284cf3abc7ac82671f9125362798ce8929734945528cbf15fa348c6b98d1e88270e9c0d9412f825e38ea028c0510232104a1fec60707f912ce2d084b30e4243b21fec071087e4f341fe4949878e36224a3c3090a1525166748cef15e214cc6749211196d250e67686af19dd171e7a28ff3044e38e2276c5c70dcd0dce13184ed191e0dcc66543839d9e0b947fb4271a05609cc7a8426b86ee0e0c1c28aee84cb4b6c132827104d63cea4a0c2771e8a3a6c13a8ff4927f182c31e423d847a2bd249ec59b0b2e400a49dc0351d6924e66728cef187a32dc676824119d124de2d18e00926b073496049338dc6492232bc5ab0c790bf62e385cb05fa195c89f4931835619f4151492f81024ed2496d2f1218d24ae1a582c10b1a3c7a494c6e30629249e30d8592924b020412f4923a912151a436c86d0a160c141af4921a37a4ca248fc76b0e0124763b687631ac916962d285a924b63e2238cc35f0e2a1c6248dc5ad0b1e1b0222bc07b08ad072e2c78591099903760e580dd024d246670c86da90d31724a5e450b874e14242858868922f1c541af46378b6217fc31b48e38e364fda46fc58f22f523768ef86e6918f08e411988290835216e64d8c7910b6311245fc7491369227619a812a85ef2dc417b489b809e082a44cd3a9058503ae36880ea912b16740f6488f8dc61422446c04b0421148e2918210910712d424d4871893612e4836486d8c1621a638a85928dc3156c370859290cf14cc56441fb8da20c740fd46cb974a1b2c7ae8f8290c7163412f485f89723aca42ec45b197909260df8d750e76092242dc1291a0521668cf91ca8e331c642c946e38dc61b7c2c94857866a08e242ac60f0b25032603e80c890a717fc31e409f80ee027a428c5d31745041e25a8106861b068429c830d0bfe164a3e5c8510f962b92428c37f06fa2be241fc17702e206ca415c22f236d0d16257911f0f12212c0038344904f0b649aa480189720b9444b47e78b6618f215ec2bd0b251cce39990588bf727f42fd40a38072028a281d0b70a051f2e1c48cba827f166c09f47c786024e0a3dac52304251e462dc80a28e4f1c843938ff6831b04e4384818c8b871e442e143fb8b6a0fea16ec2d905ba3d623d7c9fd0f791eb65cf8b8d17220c8462b47a5a12240820a7c14f0a351e8e2bb85168f331d2c3ab86788f271d5428e479185ca21c23c5cfbb20151e1e7a98fc304d240c227dc5a7006613ea250c4a118ad1aa636886a88ebf3a8c7a682671f7d1cce1728ef08e230b9482e470d8a720b0a36cc5770a391b566a48f5085ab134c0728683271e0b52369c2df05c23b8a365cba505ca0b4c82246c7976e2ecc2798bb48d6b16ac9b846b19c0e036a08dc11b01ed1aa60f9832321991a862d989ea8d3b0d2c89344f98a6a13e2346c6ad0a6a1cc2027c04f009606ca345c0f50d424fc2344c227112d1a1e2cc90b08d0316a4733467f85ae4caa24dc67f09363c642598ef88937126c24e8efe8cff5254791466b810206ca20bc70b06ea105a325cbb127f233aa30acf59206e089c7264437887210dc30a851a8347068c6b44639834636aa314c1a319b1188e0d1941c8c03068c62e45ff8346329a2fdc1a31a01177e0d18b5085fb068c17e40f3834603ca2dfc1a3297116f60d190d48b73068ca33459183461a722c7c1a32961162e0d190968b0b068c880453983464a5a294c1a32531148e0d191ae8a2b068c871450b83464472284c1a30ebd06ce0d181b28a0f411c73142f785ee2dd227cc763285913de0dc83791ab21f2a0e2c07b038a) (ReplayFast.packedGroup 6 0x40923d7cb431ef60b8c75c460195e625120bbc973162905c60bb81710c0113fe3d784fe8c37183432b451f8aee147a18ccc1b0c360c9c18c8c809837186c639831d19a1177602085bb0bb92b164bf8cf91a7116fe2df8b168c37315c61c8321183514a6294861b1589320e74d8feb01a638e202ac9fd00a931de37190fe8ae72e545e38a45177e2ea42b98bbc983332dc6718a7f19da33942b98c3c8f5f027404b87ae936f33244db8c368cd701f43354ac58a5231da4aec01127111f2e3e5895c80af015c2088015018a13f43f443d3983230a46278c5107a6316251fc7e917b203142084a3b9fee3fd43908ff088af01d422b485f90be3a0a344ce411e9a407c3448ffa94633a040698ed6943b28ec50e8a3f0eba28c2042c085158928ce5198a3b190628fa189c605062526b64d68b4c997701fc0d94c8f97862eec22d8a4486e70dcc9a34c61a8be31846474ca9a6f6083a2eed1a70bb9329e2dc80a0936b44ec493486990d2164c15989b4993f168c88281ee993b195450b425584aa02825a2c91704f60d6a30dc2530b2511f65938b4515462dbc3e18b6884ab01ec12a861a88ef11f4266404d809a015a237cc5708ee11ba576c45b18c50d9e1b38aec8a0f141c5ab4c9b95fa023c54145cd8b5e0fba2dfca35011e2a8208ec1190dc216fc3ab811d0b992cb65968c5709e62cba4b9c32512e62e42237c46f18ad325e22a80c5246932567a68e4104463f7a647c0b70a8d197e2d791b6854b197c1524c8d8dc6142a63cc0e305610a9606382a498ef4a142c94c61899a133c26f8ae08fe7172c3f94c5d80220faa1ebc00707ad310e015805c987733ec20c485990b233ea608c1e706892fd68258e5b044e3d922e9c0dd14a90ece39e83b289cf437463a84e509ce174c9ff42cb85963d025f7c88305892fa69ef8b6a97b328842274bd5a9260edc83d8d6295db2bb464a837519bd2eae7648baa892739fc6b784ab09252bce6778cb707022bc223ac47515e52f4e6468c9f18912d0e17094788e671ccc7b44ae994ee117465e4a918bfe360240dcae908b6206a22ccb4308b22a5c22e8d4e88b3116422f8a90979f3df475d84a51f050ab637982ac979b0e046544bcb997e34941bd8c4c97732edc61b8ac9070231623c2c7851b152ede5db8ccb070e2b9a5dbc3791b1d2bb61b38aec976b197c7b04bb38efa17fa5d3ce6f08a505f60d2817c8d0b1a1480d4ba582ea05bc0d94b718afe47825a1ca9b1aca116c6a94b37880e3b424d8cb711d69220e07689b090e32cdc5a18b5e893721c424d84b711052cf61438b3d05152dd6883858d0f7123967698b7520191a3e26684cf0d1e14344724413a7b21a5c078c0f101da104c1604ba385ca3d4216ec2dd1e863b341728fe4891f0b7c2474b8d9e923d3c7348f40970b42941a58940891f0b4c7e6442f8d1e13342c6842f091d2e0e7a28b81880e3f9a5bbc4af092a3b62572c6c320591b1634b86c493c7278c2674ab3945e2cc422f8b2e95132a245724ab195622aca544d14d1512116c68a4b6396c62dac22e8a3685bb0b7475a82db1dc52dd61728f4896e30b8c7ac44799b2e167423c4af995f23d525a8cffb1e9a408ca018ed696934cdc1414b3d84960e5a1c1c3831e890e261c4837d18752ce649184cc966b26e41624b1b9dae0b948114af99dbe0b9481b4af798aa295c22f8c5282cb170c0b245bfa43616fa2fac5f51b012bd639e927092bb25745d3488f8752223a562c61115892bbe4898eb51e82458c7ac4209849e0822558c037156117d62c385810be92b965438d1308ba34d256dc145130d1a1676b8f4d20463f44258868495ab2f146c88bc2958b39bc039939c88db16242364ab99a3e2a0c22f8d2092c70a0c3078d80895312a46c984b120651bd64b186f51fc61bcc7f24ab594421152559ce9d005a3b42558c0311d112a965b58a3708be2da250dcb5719da176c6754a17840e286250acb050bb62c1a509cd2316ca176c6904a119ff23b447a38fb91c9e4012104c2090b251af62c686bc941b33ec2ea873e94073b7c7aa82d31fad05f60ce817c8d4302ec3504a0186fa36822b9c4f10ae527ae05d89ea92b351445ca436586ca2ac2135c26b12b10d961bb836493ff18343f3492b84f624aa421c58110852226327888892cf16344b349fb8176284a4fcc0bb140125be34f896e923b1dac48e46cb806e4c6a05dc0bb0001123628684bf0b0210ec00d858309191356365928883ff14b426a41db83b607fa2efc3a50bbd01be0ee806e93ef1dac8ff486f86fa354223ac1bb08e9048e09191028e6f06fc39b426f84de21ba310c76b0c4122263bb8888889709d422549ef83862e124f6ca7710ba33124f4cf5f16d10ab62dd82ac889b2fdc2268b4c87fb40247e0901b20220ff47cd49e79992332c3568cbe84e309c47f749e588b6378a4f0cf47200609d474e49df9d6a3b8413a8e8093bb2f1c5e184f3177d0af67a88e171ff905260a482bc93b7347c686845b15050f5e01a83d693ab3d247a58f2b1e9a0ff479d49d19da23d1c1698fce924f03740008926939f243466449cb9ffa3b6c7a894032059272626684cf0a7e123a4e3d0051e8e0b9476849c5a00a3f3c7a386851da125de34b89769387238c1cb4989987a262467449c1897e152a490c9210bed26f64de89bf937e0c9c1928b6c937f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1af49b88bd915111b7e19b917b0dbe31ca471cd01066d1ad69f8858927e515ae0b28af68a930dac7ac4511860a0d3c284440da002101c7aa43879ea6101c7ff424d874e0afa05fc24d017d0da61c582c085c72e8c76d41d187761df206dc379070d031e04a938281871b4460e4095a3ea025204dcae30186031c206409599f252fc2bf940080fb074403e809b01b501f60e88095050201f40008d810c1e0b8a04ac1d100fa3604305860f2602025424b8b7b045e509413183690a82133a1b4c6b51f5e0da2239c4c126c107469dd807d012a125c11781d1050245cc1318bb90d69074603e8497066a01f424b821504c607442678cf5122d074603e8095092e08bc2d593710d7a11cc13e82630a2215ac10a83970672152424881d08a9315244718333162914469dc809485673d647d182191c99026615992a4812b14444b98099012a0a044c0497392e6342c288497380fa144413f82811b021af49ed849716f60ccc161855d0f0a2bdc4b98fea8a2301f4288849692c7034c744485ba93a2872288c3350a210a261448a948f271af42768a908d6b3d1471c87931a051446288849700f914469dd80db0a210b8e0e186b5151d07468aa82e319ee306c0e88f2b1e8e4cbc7024511800211cc13e807d0b564dc428881c3151d14466c0860b0b564dc435e877d072e0e9c548833309da14442a5921f19ea085c819447392c601f214ecd2b1a69015602a802083a3101c2398e568173295470e407d817241c405c807d050244cc0e8841f2131074605c8335066201f41c8838b06c2187420f829d10b607444c7898d1dd234242ed901e853b31246228ac71a4e309a144ca2b153a1f0c53a4187830e2cba05fc0bf0539061e5958b33282e14bc819407d851202e44d6807d012a02644fe818683a32d845af8b2516b63ba4550418783a2049a03ec0b9135a1af419881d1162a445c8b387490506061c998860f00fa51aa4d6c263083e4eec84c873315ee2d424cac32f132923ce79589131f250b8e7dc84071e750b4616882e305ae40ea168cee705a23bca3baca950d572a5c532812914e10eae52f8a5d143e2b6452840b9a77623cc14083ab0d56107c3ba89ad017236324d6c333146a08ca355c8f3083e26b45868d8d10260d84355820c961b107c4d686bd10260ccc1198c3d0426005c161816494ab0c040b249ad875623cc13e8a5491e72c3447982631c3a26b46814b0d91e608ca4e6ccf5205923ce4e683ab039e098c20f8c3d161a1e144798126961b06840e7833327061f544098bd316962bca4e6c9cd075625d60e78975066d27361d589cd04fe29569dc923b161927361998d4705051aae18b81f10602059452a8c47186a27345f141d3880e381206ccc4b18aa295c3558c368173074c06c80b9094128d60e981a114692d2e0a2858a963f204c6544a35a66233ca3bac1d3240511ce0698e3a875711cc13f80db08e608ec18b841f0756334451a87751c3928d65a58b5d146a4bec58f4cd1883e0eac119877583e2187453f8ce919d632dc84c8bfd0eea4c721d5cd4908e6092c1d5841f0c1e09f440991111b1a4efc14b8cdf066e0c246684d4988e608cc1018d478496107c4d34d338f0a30f2698cf472002089c71d4cd799ae0cda668c77d0a1233442674d2f9e0e4aac2a549af9a4626bc68d4d179ffa101c7a84d15813a2d524c1c30127550b3e167848f1e8111ce23989831a170a041448d05813a025c5aac1c31b5d260e2398281130608cc20f8b549a0727cc5c1498388e6107c579881305020a244c1937b1a06084c199820e8e7f283439f942e8fab3d1471c80290fa920a641482328fab3d147f98e390faa3fa2681d1f515123faa680c6e318e50316228844f018a529a67cd1f5297e27e4973829c99ef3a242038e9c9903080c1194c1b9e9a3fec7518fbf1aaa403a250c813041d11d67e68ecf1fce0dac7fb447384c6187418b828308e6128410a833304661b0c23a93830836310448bcf59200a3ebc20344758d8648ec92682a108ea509c20f8c41213233c483f44758ea61b0c8c4839706be4464812841f188211d2239c03b050648ec9269189034211cc18b84a1066608cc20f8cf71902245c0e18cf2922f0e5c4718917047a45ec0b28c1a990348ec8c491f505421d4c1af8397038627bc29f8435190133dea4391190999128614182632476462419b811723b60e5c2508e1d083e2d5a250c3370602245c1af917b0ea60a8467d80ab1396059420d84a099e7204c2c54cdf98822f4c7fb4cd99e9a407c1138e4099af048c17b4cd59ea640bc1138e46933745a43ac84e892b73e4471c932f1fcd1c5e2738d8686c7266c38b895b06c52d565ab8af31c15266e4ad899b0e2d0e1e1c38b54879f31d41e791ca951f00ec64048b38c9222ca22cc4590d5e2a3a669c91d0ece1dc46b340c1818235ea668d1db0a1e151a65cc04b08a9324e22a80c109f911d66798cb908ea33da640c087024d31ce6498336983731146238a55186a117c4884b7f883e463c20c4b43802e4fca1b4cd25197e0da46514b31a1ba0cda274c11909d21b863a586e0963b176c89746e18ea21d5c3704b158586044c0934ab396fe2acc5988b2f145e2c743248d2e87db0e8c1f6497398b22b241ba8c288f5f1d443ab87590dc11186306846081e303c416147338f5e1cca4a2c7852232) (ReplayFast.packedGroup 6 0xf8493f918922d2238c19b805302361cfa06dc88f2761036659c854a8107146c0a7851701064aec21c40ab838e49fc14481b5038e18c4319800101b209fc9bd93db025646240d0923b23ee02ac2f186710cde48d429485bd11c502ae0e3863101b209fc91d91f7036a18cc095833701564624a188289117e107420f835d141a017c1b18e1d0a6e27a47f540d9838e50c414481b5030e18c431980010256068419b86e301b2178c338866f147a14e42c8846f099503660da812b066e0c5c8c481c728620a240c386310c660004141841d083e21d41f0811b1c3a26b406c8a3905a2036c641411b879e33ec8a8865302350b4659689ac8237285c08d820885134a8404bc097013a00045aa41b5830e071c1318001146a06d413f8d0507c217bc1198239014201d48fb807727b64dec84a88290426162416183570d3d06d651a81c70bde061c9509431212a462445f81b5097e44641ad83631906191452b82d116f215843ba41b5838e17bc20e812b28624a840c384cb0a8e06d48708828836b061c2658521038e18cc00086310bde107443a812b062e48ec0d0909528624a8430e8363190610141448403057e220c0da86a30d5612841b18999284629f2351ca69152629ec54e934b14e9100e0e385ef117e230400086a305a228f420184c70d5612862798a8485131284144440598ae1014388ca5d09e6296a34fc3630fa9191682a84a12835120e61b920f18a511be2a389231339050604e80970282008408dc48302350eae519901c830f071c3188633000250c41d5927f0c8a461c1f7812b001e0cdc9e28d2f24761b8c08b89ef030e178c338866f10d2145451e846f0d3e1e120c3c337083a1c44507818708de254405591f906c51c463c2871122a2387466b446f941e11bc8134645838e50c431886330c3a00048c481a1083e178c338866f147a14a48e885910a7213a481287850c8907960f289328757071ca1886330c3a17bc929841f083a461c1f7812b2312425491d828310520044955823b0caa49141b182bf19061e141d54a35838e28ae2f7841e8c8b11bc3224405880a29720c3c18718ad19163228a0f98a631342978c588c8b191463140c9852a03224f5c2f5083125ae22d84f31a1d08a65fa82291cda089470842298452088c7bc489388062ad242ac4c5276d1c563ce800700c110165298a5f080a2942322cc65185a101461c40238932008a31ac635287d184e38a8b4488c31d2432243f38abe334a1e5c61308c10e9e0f18854861b0f2c1f942d78ec651ba0fec2d703f9068e1d381a2831b14b40c641e583ca0c323d7c37b1b4907fe0dc81fe8c8b1d4c4b546438c8619143e84733845e107a152cba7054913f6a368a76838f071c31d437191263e8a1b2c365184a0dc45c84461853250821e0c461197613f2150ca0f0541071e1e089eb010e071c8d980011a2a4a8231ac74b0f5d0f065158497078227ac03e85b3032a18d4a3b860f05064f6c9bd80390142286403a8b1f0fd22a243998e23164d27ae1de89ea94571d144f549fb837e50a21e0c1cf13d61dec1e049eb810e04aa4b9c2030461048e44182be8157048c88187c701551c463888c33286e3aea23ecaa508f9040e39e81028f472ba466343a9a8a62b9a0d4c58903521e8a1acc60b074e15741ac83a9060a17fa423c4f509e234a2388cef30e223daa421cc5309e6313a3c9c2e51c091a1651584b7093a3c2a254cd5d072d128682990570de64162156c68520360c0415644718952364c81684b7204d021e0438337022e0ea4238827d00fa16cc8c481270386073c31a8397146a0c144234471810e125c0438337022e11c42248a6488e3021c03e833706021e1408b865f04c6112457b868481b32aa455584f3154d021e03e8195010e01f42d9863501b211c411940d9810e128413e807d0b6651dc35e863506c20ccc30e923d0466113c0d088430f261df40e78b1502ca0362421d189284e4fb41cb9119108d128603e85b30c6a183c2508e0705051286043807d0b6618d430786bd28ee0ccc30e8a8f230e48f48c4844f250a0b043c2898f12e603649828bb8810f01f404385b307d6003419988130d7a084c91d89fa810f01f40ca822f094201f41f089eb04fa0a040008263010e1124538841d10860a3441449eb845e000403e85b3151e461c91d8d0500be29c420e88290baa472c83589ea94e308bc1998453105229c2547c2830c1e324403e40c588a633ec0624a71889e1144025946083bf077c7e8498f9dae408c7a682e5204639047a6898f1f2d0b46168905c94cb387455282ad2035224e76182e51e550ab676b90231e9a407c7cb82e505591a164498684946b2ecc31a484395123efc76b90231e9a393c80744a180fa16cc30e8a3514ca0ea408b84491086128470e86350efa17fc18281651566315a250c07d0b660fbc00684a0908701f42d98a65000229c4421863494e30a3403e85b307de045c224800f230e0c040b28af7169209f48fa8fbf1cd6403c76b90231d4642247a64a65946a0cda52ac1cf23bd12965159077094a3c3a51ac07d0b660fbc0068233066651dc31a88130c1e084c91d82a09467391c0698ea894573c4c83c849f2105287678d908b094a42124d6d0431465263e2d383fe85db3fa47c88fed05da3f324c6cf97200e3f441769018930350d481149738002)) (q (ReplayFast.packedGroup 6 0xe0e1c186d3136125462d984671c5645ec1d391fb0f09251e02794b29267186c095492d89fa3312493c0830515248ea1384ec92331dbc37e48e380820864421417f9e3e24bc0bf4169805e00a46ed40cf8322033c0b448dd84ca058455b48bf82ca30f244cc5830afe2d0c9f8489381524344a64488981ba01422abcf411ab63e3a202c7770aae42a444484050cf522464f5841e861f42945c2830f057d218e15f82c10036218a447cb8712d22c4a441c605048d21d60188de9250d21b614388c304a20e5a433c9190f49216e80284071eb1216606e8a368ae314ec23d8b3f0ae21d44a0845098a120c1431148518bde50c4678484380524e5240dd3831972084a3eacceb14fe117467047b59fae38d41138f408283069c0a047939d6a3b7c1138de68eeb3a246ed82271d551d7602788508e772fa458c4727a94a400a392c5db1ea91c8e67a930c8c2f0e44145425984ba096430b93748613142418487b48a533ebc7a88edb205a0b9429446858afe160c44c44a58d0a1292078c30101e10206181808103651c4e68987f7180d1c4669f86271a751b8e23884268dbf1c9439390388d3340c439190328ba3278c73744df89be174434c86e68c6f0d2c09145a58e761bf22bac4f1173115a68dc891e8a7f0e6c6c54501a8324cfc5ce4133826641247c482d31e4d0d562d28f74862b189c556408181020d544318bee84d709ac18a447f83e6307a23acf451fce15d444b442d9d9e3d147f386811f990e2662c886718a500ae015932d18850d9603e863a86bf310c01593c6862b0e244af42f58ea21d2431b4257930a2c9a12ac3012181094e1d29331222e226a104c9b927aa26ea0f1c78506b60d920d1c1a507360e5c1af81e304a227f20bcd003112e3d5a0b9c6d114c505060d580f701810366129828480a3186ca2380d90dbe0cdc88186e528e646c4a188051099d036606c861b0dc61b7c19b81172862133426786610cee1e6466685e3028208241cd839502e605e429f8501034624b2104d1db04121404893943b04ae10b2104c785172a0e2423a4141899a124461d8315196a259c280912713c605044e480a482832e144ee856881b31b7c19b8117099a186c388874d0282036491d91db248a0e5a06cc61b0dbe1e6408b841923b633ec1cb831513720d2c06c41418002186c26686df066e1c443a686770bd21e64a1884cf04aa49e4103912718e60a2c142820908fe05042a342558c3619dc2f485e3199a1e6408b84cd0516106467d83152476476ca1d82f504a91c4633b85e90bc61e6433c910d0c9e50ec386cc3b18e51b8e2f4841e8dbf186c3bc867721a2178c0e6868f92a610622b4cab1202240ac1f18ffc8a1f1e6495244778aea256a17ac00d001e004417a868f0a6d10be3b3856881b319dc2f485e3199a13349ed937b01b211dc23d84011369036633b84cf05ea224486894d1085e1ddc2f185e901b10d9e36f8acf06ce28b4279845b179a2c2a06cc0d90a8e143c49346df90362b3a06dcffb01b6406a355cd951e8e167480046a38de6401444b8f588d3f3d447948ffc859b0b34765452b9bce1e4c7264389871214aa30dc61b030d195e61184dd18d1123e767848f1e8919168f988fb15010936126870c8c3728ac0a2405180a2153e8ed8ae08a533ff444b8f5086ff0dfc65f4437886e146228bca2f1652116c59744e98f0a128662d8aed14b10a7e8fb888d053d05165bf8145092f020c1acc5b11c561b020e3cb9d17362abc3ae8b8e828b020c000841f0b56178c338866f038e0d64198839b028a0e521acc083083e178c20c8337039a48ec24b41c78832107c3378671010650c4000927f066e045c0e386570c1e18341ac927f2476049c4c78537038627a41b18574838f19bc33885e30b56071c4a38858828b051473d886c892f049c028861b0a6d10160ce8868838f16ac9df81c7034221a20e3c1a10c1e17fc18487f2830f020c31d40db895e3b5a041c12b010601f46488b7b038d020e06d85ef0472036c2f7808304fa10740c3882885ef1c4462b42d1847e0eaa0f2c54f0aa615546a1411b83ca31da06dc12b01060b4408d84970236000431880db0002046c2f18a3d0cde19c431885ab01060a0413e861d05ed0f3e62b89a109e62f9a17bc5e3286200041e7840507160cc43f982f6880b0e5c6468336879f178c00086350bc650c400081a1231214e438c839706621fcc1e781650807210c62b42f78a9600040d09189079e164427482f7130a08fc389851a879f410c42d435da776021a08dc08302360b461c88337022e476a08dc11b2776046c0e3c083010e0eec0e68331074a01f464886bd102623742ff411b810609f400086330c62071c08d42ad89422a1a0e3c6c316e2394c20e8875141a1b7c0e6926f0ca625520c3d23b23ed046e000811b066e020c1cb827d0c6622fca188263231248ec1af83010576387451e889313d20ab208dd26f0ca2194c0e6895481573d347f582df1dad020e04193bb0155020e0958187023617bc46080ab22f61a548b480010c62046c2f788bf015645ec51584c50d2a0f8404181c704650a261b18ff0838f2dc420e805323961cfc7378a70836b068446f411b800202ac318811b01b716c48f586710cde1a4c06d891a8237046c0c3c6c30155046e31880ab0b6200048bd8b711ca61a54348841d083e) (ReplayFast.packedGroup 6 0x51459244e38ef20e9406e861b01061f9c7158d6b0bfe0264373414596be2d840a286af16a60e2c05285bf1d5d02e667f92530cde138c93f893501720e2c06e8083028b21c459240b98c9e037431e85b3028a02e2271ccff24a6173c49a8e2309bf50c425ac6530c9e0374a64861b01061f9a253c77919fe494c70e85cf0cf50cbe06e8a7e817303741b084a707220e2c05c832f0786262484c94c9009a4aa2197c32f134d02e66778c990e1630f45788a7f0c3a2d5c25a8ceb0bea43ac67483c3277602e44d344b599fe269a253cbb119de38ac2538b57187a079c8bd8f590d5e33b2253d2530c75126e72480d3203d120e01480331be9113e3338d4a8823104421ac7730ed234f2208ccc70eca332a202c36d14390f3602085a1044211a210ec5590799043e08791a504390ff62ce8667218a112a1fcc59d11c50f2e1648fda8783037430d43a78086213c9ad4367814a3a6a185c18511b90c160c28ab685db28ec36f8698857b3e4471c80411c723fd47f382af8b4211a2141c0dd014909fe38782af258d07ce6928d1d194631ec4178d1a812f037404b41e383c612d4257902683c73b6c2538edc8303070c8c481808397037457b41c780724ff20d6c1c301ba00046828cdc835343d403593668137026c97f4171889e0f2c228414797422e240f98b18805f00bc13a936d23f9046e3a583050499021695388f8809b50c4337867100ae0374000811b028e18c42f785ab009a02141f581ad001e10e4090d23b08a9021633786710342015c06e80010236051c2c785910bde40940e58ce2809b015c09580850cde19c40d080dd0002046c0a3859102420c5c2f285ef0b56013468394c902e206a48c4851e83531484a64858f0a72151c87481a91c0e0a0c70d8361090506a60e5854282e319bc33881a100ae0374000811b028e163c2c881210bde16ac26581a8810b19bc33881a100ae0374000811b028e163c29c85910c620484095822f0bca17bc2d5827d04fe02140268d07286253240e381710996078a0e3c51f034e0a8c2f0898682e34a842a3411b8242015c08d85e5034219c42d581c710a5048602b812b045e046c2f285ef034219c433785ab01ba000417681210b22164c1d38a3d13f218342ff84df09c6341c0b8943129920d9a0b8c18902e20292090d3ed01ba00042d580570bca04842c9860d0cde17bc15e83eb001a0fe478242bd8342037400085ab00ae179409085930c161834176830b28621334781412185da19bc06e800100ae17940d085ef0ce216ac2c6858f0ab61b7415e8577024206b4202894e85db533c33780dd0002015c2f281a1025608bc08d85ef0ce216ac17685910b2618342ff84df1a0e5324185898e86cf1d7c5d8430b8cde19c446f42ed8cde068433882ed11be132a176c66f00ae06842f786710b5648cc35f849b19c506a60d481e3a466214470941c79c561b9a0c1cc930869046e08d818301ba000433780570bca17bc0d085ab127e18f471585150c1a183c3728a3f286217bc06e94c90dca17bc06e901b0d8e1d7c08b87bd0149046e0c180570bca19c433785ab01ba0004318811a83070ccc02b4099823207340934057a862015c06e812b0c36105404185ab0c7a183468381830cde026473d87f3034224fc28a8e2b09da19c49f689231382071c11f847b0d7e1b8a0e3d01d130a27a20c1c09901ba015c0418cff022e476c1cd40998306183c06e8057010602640958671034217fc2c682ed07fa0d9c182855d06161054881860b0bc619bc30e94312312476c1e089511236078c29f81c686cf0374041892328620d9a1fec0dd20e24a541b3c0a513822372176c057013210549f680570bc6037404c812b0306163433881a10bfe183c373830506160bb442a878501060f045ca42ed8306183c06e8057010602640958671034217fc2f1858d0dce0c142ae830b0e2e10543068d07299e0f041fe8873092203744c682ed19fe476c1b343c18106075c13242bd8dc213920c1c0dd0b56015c041863c8133015c06e893280af0684338866f0b560374000862908221d4404c85c9147a15dc2c8916900ad02660d086290c62104413180990ce219bc2d580dd000218740c19071057a0d8413e82810e061154227819f03560f04434857716e225344e542bd8ce247420c1c1a10c5218c42088263013219c433785ab01ba0004a1882bd0306144c22a844f03564dfc434871b17a621d2289d4c91ff63fac7a68cef196e0dec70b4183813218a40d08631082250c415e86710cde16ac06e80010306532480d89a91299060e0d086710cde16ac06e800108aa113c0cf81ab00fe0f0443485130e36060c4cb8875929a3fba15ec63104c60684338866f0b560374000861d06c209f4140870308aa06ac4348cef196e33a46728ced129a090415e47038e0653247518f4d1ff63efc2d4806919de33a466788748c5316aca5b863c813350c404c44118ce216ac2c285f68133381c04c90430822527442c44118b5646f204cc0dd0cde16ac2088099237a2d6491d8629015102662d580dd000252dc04c462988aa5322208c5c9238506b62e485ab07d648cc0068f05082249540d581ad0c521fa23d3c59d07af089c021884286eb0374041402b87ae00aa001c4af0005024e03487f10f4e23249fa809306ea058a414c8290471254e3a5877918e5))) (q (q (ReplayFast.packedGroup 6 0x315c12e83ef1b5e150488d81c900f2060426ac74923f5097600783e10072097485284d50aea2e5a318cee31fb612641698f7e8c53021c31d4623812e27ba2ffd0db284e17fa305d1dd23b517fe2ff83ad0a82037460c45ffa0e232da079d23b01e517862a086c28bbf175c70e41f383e63132291c04f0a45174e31d902a83d30b4c0f4449d8b4648940f5436d893a0db477d8ee2893b0db450e8ee3093a3c522dece2f00524e320d0c30112dd05160d081448a130684284408183420202184c1a1061116e60d08636824706840914511834214422d5c1a1107d0bd60d082f48b1706845d245858342246a291c1a10a4515f60d0889a809f068402745558342188a079c1a101e514e60d085bc8a2b06842dc44eb8342162a1ebc1a10b090a6e0d0853884a7068428a41b3834206ca0a6d2f708f6443a098c0831c0d03c675a8ed31dbe379c25b83d6819b0374a6440a7866a029c58c804523c6507c15940a7814e08bc2e5814d008a44dc198888d077211b40788dff1729029e0d0814d045e0ee405385cb008a44dc1988253148a251c0988ba1074222348608c75178a19f42eb8bc708da12040788b950ed624bc09e87f323ea034406980cd0eae19045dd84eb0cda15545df947111b5029e0d0814d0cfa08bc1dd83b9014e0c045ca816501ba02940c48ba5246a0a6c48d414d877208bc0a68331014f0684a5980a7128d05360a6822f06a301342be414d834219f411783b9214a196433585df029a0d4449280450901142e2d58d36817f003c05f40bb8c6218cc32a80bb0496491489f81a7040a164c285869b0e31173e0db81b90b7f037453b403b87c200ea05fc01b017d16ae69c8c7d194a04a462945a5a3d2013488644d78a66135a2c8c38b0e89163e67a86c31dc5159606e85ef01064cd22adcb7b0b250c164a0816106091566329811c8aa7020c4ff41c59c0e020c0e24543a8d22f8228ec677151103de07b851d23a914fe0d087908a3f011419b451ba70643748e54171a5fe36640b845178ca64bfc64b43fd87fa1f648fe45138de63b8a276c5a10fde202a273c0dd148911e6379847889cb03748ca43a5874a1caa271cc9b17790d5e1d188b2810b092c1ab81a7010913860d08039194d12de2d1859d2069035605780d4894f003400a8dae8943169c16cc2e505b112362d183fe890717bc8f841db815a076a23fc0c108a1119e75680d3204104060208a6b0de64694233400980120402237c4e71419119e110868688c313cc2b2440592ae416a1b6c40506da12dc24f9086888b03743ea9431299110e63bc811c80bb034c012879f0f56017400290fc8807120c75c80271c210fd6a0488028527192414943cf8ed611121d2c7350b490d7e3e181ae861b123425f83ef001e00445ba42fd81ba323a03fc07f018210e216cc03309f64d5438a87de84470b64111935485ef03749bd42cf8fbe00cc17288ae829b1d643ae40578bde015a08dc757023503260a689b28097012c06442a18eaa118214fc0dd19f9082e108858903c215fc150820a84f7070406e89fa84bf0fd4186425ba2462f5212bc995047107962ea873e83630d841674147895e1684a50835e823b19ec061c04d0cf102e66228c3f08b6174a04fc28b04d5011605c80450ced01464d284f316762df40948b46808b026467f927f0ef2494c49a804500a20e2c0d8811d013e09ec12d80890bae02e41b0831720e2315c06e81470186190433c40c398ae030c12b855303c9096e32a82fd053d095e6178acd18ce0e7c385813709c1079662b876303ca2c8c60b8c3117be13cc35441e598ae1d8c061839f0e164d343a388ed100a1c0459682f7079e13cc23f88fa828f31ac5998c2318d21db427986a9221a2faa08ecc570bae0c5c9298779074a037435291eb0d86246c83586410caa194ca1881e5018604745698c6b14be317c63481b713c904763b186fd11da45249a68bdf1646305c52894ab1855027e02881b124fe0e2c02280b924a61de467f80dd000219e488687990ca2193c2e7809f286217a45048d6d00360afc237838904ad027e67f925301721de433c85cf008a0374a188893164901460228c3d028e011405c92530ef233fc06e943102fe430402884630cf21e6486892a50c9e219c28b8403293901460bf85e9028e24d405c8779039a0e9406e867921a23334327825b00a2000408e8419001a005408a863904ba476c04f90a484b7011406e943101721de4868814702fe19e432788670d863ebc250417f926a073432a8931024d051e05c88cf008a49fc1b08935062e2e7406e8a4118ae50c45cd82490172494c67f90c1111e23cc7cd84630a1e119a0a2c25b04be24c4335411d823a2242022c0b90ef219e40a2865121a2073434781470d86124405c87790cf2037400081450bd2282434b8695277233fc92985cf0c9e3334868927f039a118c39491890a36011411f90e916a605fc36a898d191e27a42b0878b293e079c8a380231e9d01164c289e90089051e3bc8cff017219e493f81cd02ca051c1c5923b0eb5051e67f925301721de433c85cf2772059432790d1039a037491d898f0eb62d4c052830f191d051692986cd23d633fc92980b924fe1de433c85cf221a03740b2837105820b0c1a58b530716257485281468173013425380b924a61de493f8cff126a0e9406e88df09c6) (ReplayFast.packedGroup 6 0x83446783368c2312c416c405380a6039a256ce531fa10b6e7a68fdf05b6406c2568c95112d181e7a68607163517de44c91b68be317c47204229845217dc76b46079e9a0b4c2e4c0191fa1148e2e485228bef3f7c7a68ffb1416406a2f8d3ad200d17be01e803f0bd917ae13d8a7915d517961ba8522844316ec11087e524c23bd22f0c67d0255053629d814c8ba7161c2c08522894b0f5c291430585160c121a1c03327920182023c047068629aa16ac4b105a909ce84084a504e516664f48d07154909ce82a90771eee420c3418273122a23a43f0910b115637e21e5c2db079515e6a1880dd030d148e2fb800d0be1028601c80a5014204c446143498b5e32bc91785f082bf0a3441440098f5245fc0af800883f304dc0cc882d0691001e9aa87df000e07e205fc0bf0c21113e11383fc84d3181c1138269089d0d9e1cd87cb01ba46541b3434d92de0d34291450fa1ee26e227dd071151113be3bb80dd000225ec33b4235801a08d226ed2bd0bc1116e06e843914ed108606e80830817003433b409981322bfc2058b0308422b9c583850f1611108602283c2881750c41e1c09915fe2c1c58283c309e613c45788b0315fa2c248388ae7298a148429d840b0e122c021e1cb0707862a8c50a8b050842026457f86cf123e23d447b88a9107a13bc57380dd144a15e48388b0287870f0c5738b0701322bfc367845b160609ec2798ac914462c2222dc42107862b9c583876f01ba28940de83b7106a22ec04c8aff290a2b5c22d84f115fa2c245648bb90d5e5314290853b1aae2c0222dc09915fe1084583876f01ba28940de83b7106e23c4578888b0d9e1c0426e85d708870fc420e442188862b9c58383c315460ca4564409995e2026421043c388b62c1c9298335039a450457f86cf160a1dac1e180dd144a06fc22f84f309f62adc5848ac9077a49040fd838b0e961d3456b8add25961c2c1ab8abc89f7494c27d8b088787494c5838335039a450457f8b0501ba2894454857907862c0a2bcc4f32889102e1d6842115fe102c581850f84822b22205c0dd144a06f41d6850f292620d445d8bb90815143e19583211546521456b440ba33a2b221d2c765081623c41d286fd120a1d04a46440b8eca2354481840a89f72c1431382630ba5116e9328b02888713ec5834421960e2b9c27d84210ede037451281bd076e20ec4548a551606046495286c908b613d457e80b708862c1411f915688b7037451281bd0ede0edc41b88f10e02175c210841c888750c458181190256049c91d9189062e0734573845b1222110c4bf445b81ba289408c845b243a2bea221d43102321484941823e88432c1c3b780dd144a06f41db883b10d622a452a8b0307e2100457d944b08861cdc27a84210a422bf48c48991047d13ee1938ac889df037451283ad0ee6120e5dc936a88f713142da83e710aa020c715444b935e211c69684ef1a6d103e35e885485b3166416c410184420402059c6f300660b9427d928b0fba15e445c80b287d70034119439381ba2a92138c20b1c3908f60f18ed109563ff2006c5eb009a0854929800d047a12441f58ffd1ea2101c44b826327d64c4413886d5072605eca2f43eb801a17ac2f7804d219e04ac117902b1c8a3d448219311169e3e6a11ec00d0d862732006c5ef286200340e1812702322532006c47b090601342f785eb2862179406e80010cc2085486783e707d6253484a923b001a004408c906b0c6a103c36082c30bfa1e6411e853702ca4bdc5708e6f13e2112c8184483809a143c2f79431129911eea1885ef129a046409381c308f617942f580dd000218d45bd8c6088f7494c2f7804d042a33c408c8127038604ac11786c308f63ebc1318c4110b511ee1cd826b057908f624192530bde24e402685ef284e41ac8f5823d097e1e648b4423d9ea6132c23d823c8ca338ec4718f928a7340e41348fc88a230934288853884c312b498640818102104a00dc01b05720982162cc5d058918e606e8001141118de75a8ee104e63b3a26dcb19177a2f1c5d484db178518ce7ec8f5705a63b821abc97106ad0fb64b883ec8c6325c48be42d792e20b5a2ffc971288517b64b887a08bc325c43e7419992e206622c4c9710f2915d64b888b6891f25c445842cd806e24ec7a34037806e00cc76841b1891e06c41668eb48ae7059418082dc8ae3013c108454181ba29220c8ca01032221ba24ac4951fd9112e30e844b214a352c6ef453d81ba289a0a6c5710e961d240a643f58b360f6a16cc22705b10f4e3458e1c84bb00c48b241f387ea23ea0c0c95918a903ce079818104ba07261c8860a81e7060412e838f03865214a13812b231248ec18b8123012e07244f786c30a7a03cc67a81f31dc63f6c1e982d30c622f3a1e9cc57189e13c41e943d58386037400091b31b5d03fe01980ff03dd09760c08097030203742ff9431030e0a2a0c0c18102560796224811720e20cda0c0c0dd0bfe50c40c391db24ca04640c085ed03ca531498285e121261c8c2b941e58bfe10642ff818123b6046493280dd2862061c20a94c5260a1b0c7d78c4d070605941ca817b170a15ca0c0d1db02320454a42812b04660604109825d239607941ea8ba684bb10742ff41818bfe476c08c8233083e0694932948501ba50c40c381c3000215fc2c385890baa08145b88b1502ca)) (q (ReplayFast.packedGroup 6 0x25dc50c80390859012e026807900962ec203cc04d0096003403c8463006a50c417e8653024101e606e8079014a013402585d7014e222414f94310a9501e694a91db022e003419b404b92823edc131804b1c32195449880dd03ad012e7db8941001a0374327861904b201e433e8679018a1de4025830f0c6e098c052935d02a61d3c2d5803906e63f347f38ff101c6041a12cc64f0cf21de413189411f6e00642e98587001a0374187818926ba4fcc01c88891f5e34941bf847480f3098c4a08fb700f2037415a825901490ad691d90c6814f0e148f586910d2600343668b7b00320e44053800d0d9a098c02282b4814f029c022800d18e630ec3058b3c814f47ac3488693001a1b345bd8019014e0ad6639839b066e47ec0e1892f056a30ea1c8c30f051625045ca4385870a015c2d8873886cb015c1b243858b6211cc02b8365009a0d9446083c1205250c48b4894c86fb3fbc24a8fe680a32db40288b2c843f168c10f436f887a140c6f0435da7f62ef215dc13709b909c618b84fe81b30aec06c82b083670854138411f81e63312060c47f018201ec08f81b286b313cc98591b908c10d2606e8001094d0c3e0d8801907050bee1c8817d8386049c1ea809d02f90bb6544803485a3033401a42a59726245a00fc4b30af6007a14fc2ed1791035622f80d484f3003428b426d8ed62c7212fc263061d096e1e383a6841f0a0431d409384da024a0efc3ad04b5033e0db80ce838b473c42f411d8e9204720cbd2ff18ea0a920cac711178d061e57a8f34830b11ac12f413180ae186a065c37d011e09e2041cac5084d015e098943100ae020c098804d0dea06540658035098e0d7467641318262065406585b30c76061c40983490bca286c24d8eaa8107020c9dd413180ae065406580350b66071409880a50072028c0a080750c7614dc02684c706b21bd202bc057032e4eea0b0c161030a0f0a0cbc0570107020c0ca80cb092d020e0ca80cb08f616cc1f390cf009a533c0414057832a16cc17d805707ce433c02694310107410c168894c80af0bec18b81950196000401a85b30c3a015c041857906ba131c647836f011200e4051829f031201d47158d6b096a18f4350819724de47044f680af037a4f8c3fc8833229210740ef83eb03e21f1c8f984d50aba32820efc20f03bd0dbe17d8057083a0bec1ae857900ae23040ca80cb006a410c1b7844b13b611c408c854e86df065417d904306ba15e402b803506de0b46460926322d2509c25f82d086df032c26391cb12d638741f58b6886bb15e40ca80cb0106015c00085b30ca619ec218863d0aa610cc29b80a3033e410c22583e11b5d0bee0ca80cb006a061c84c90710c510ab61568a8a832b03741b7835d05f600d40418a370faa17d40ca80c51c390dbe17d863a86bb0bec31d834986920dd43584349806a020c84c87d520e206541a4835d04710bee1b782fb08420cba17dc4e706de003406e80350b66187452b8a8d09de18f41c28a870c12116c1da8a8b106a22ec17d436f81ba0dbc041832e86df037452b8a8d146e139c0f3835901ba3d643578a8a85f7070417d86af0ac21cc21a8c28d2469074e0e98e3a86873d6481c90051d5e185419d42f59e66345a165d099006904ee09d83cb05963d6216dc0dd124d0ad6183829503650ac62f1896c84530874732409f86c2027a05ec0bd000211fa10dc5111c3507e691a94a70ce5052e0de814a83c3037428e41df9c3a27a20ecd0991a0e53220aec4910cba11c20a5c76907a2355a0a0d30507dd03fe38582a906de0d1a07bc50117a103be1698de681b720548f540ab8ae60dc2054c19f2985011e5ec84510d2a1a5c0a0403583be408c01a85b51ca63d340548047203e077c81180350b6a3b5c80d8dad1fa2038c16980ab1f2e07840778e4119b2036c7178895093216f43eb87df2032401c85f80df0f3a424c34a85d519f631d453580631d46164c14682eb000a00fc01e81b7011e05742fe824505620ad438781f881df124406dcf4d008e407c76b8cd9264102ae7e88ed705a6011c80f80330436227c3ef879d063e3902054cf4d01520854023901f03be408c01a85b51dae406c3628fd1264212641fd901881530854023901f03be408c01a85b51dae12447a693210959011e023925d1fbd011e01a81df20463b5c80d86071e9a390420181d9008e118c80383c7008602a432f85e10032037402685171fa2408407185a3015607bc07f8e090fae1f7c3bf917f011638b475184ab26e64072055c03504c64ab436d87a51fd6012c01c858b219502a601a8e41008e118c80380431dae3d343038f97015212341a1902104c60d42023d01b1dae00d472081df20463d3430385b5042a08bc0068f9700820d0c18f848d04c61e5c8108781101e0bd4055900721a6011c26890190d2a130c56f88550916121c0a580ef01ed02ae91e8522806b3b5c7fd803501b6406c72082db203e107c480859b1e9a1a2466c822910960d141a086810156101c3cf81531f2e3f4413185f106020e641a580c685b73b5c06d8ffb03be408c7a686810b91077e76b8f4d05ca169c0ef8ffb05b612c4054836b09463f4434590188963077c7fd8ed71e9a0b9480d84b1112d0b6e0ef82db1ff5077e0958e410d4a263c80d8ed71e9a184480f80330b9608bc32f804d041a0bac18081de841b) (ReplayFast.packedGroup 6 0x20ac0ce87ff039a070c0cd80dd000201344bb8021060a21b41cd40478022070c0cf86c301ba16b402380490d2a132420a81a68093000451080490fd1011e2d680dd00021b0c1f084c90d2a011c2ad4127966e3ad2023c055024d00462d680550d860374000804700220f848ef91890452049e2f391e2808f1b0c0d1812701ba00042d681a50356044c08c89fd00f61fa432d8229082a011a0d1c3490b5a1b0c06e8001009a366c0eb85e706660cd409391df231248ec209811304521054090875303460c120ebc05523c506d602a91e30b0a0cd43be41a780be1142064c91927ca4f8a02ac019008a0034305800d0b5a011419b81171242014c8f586c320d603740008b7b12521a4c34a943107360e5c0649189231a184c1258c3b00aa1ca421b823f07560ab4813418397562eb20bfc6d50d3d05260de81b91451026e323809a81b3191c89e922a819b37bc1698e50817716b48d140b98c92026e3b5866c810f03749ed40838b96003443d407d8e6a1cf4336407384c627140b28aee809b021c04d807d06ca0134a6385b3078202ec01a80f3019901361b280b9010616cc04d8e2b06ca013431c8d6b0c7a0ccc06c808701ba0004026881b247a01ca041c17f0292026c715917b0782020c4a1826682ff026c715917b078205fc026408381060e0a0bfc215054905261e08c3c810f05241e080868293026c1b2804d07d60814715923b0d410366026807d284e0d941f591cb001a107205dc60f1b32508429b409b86ea021e05c836480fb02ec026809b06c9013606c814900fa01340e780dd0ade41c420780868293036431d41319d6a089c76f40d9817215e402640bb81ba04c2026c03501ba04c406e909901b2037484c804d01ba02ec84c411b8cfe1ed2052c5af082a148a04ec0350a5628c4069898105ca3a22041c16505ba083c14080dd27d20fdc08d82a102ea094c71582c3060614fc01c83c1013901fe0a480a501062f2c03f838f19ea1b0c7fb407f99463494626812b00fe348c094833318f5020e2c7812b062e052465f8083037a313404c8379075e20dc40e883b10d605fc03f812b066631ec0418317014a338c15391192472346c8b493ed0aca0fc42008d21211e34320bfcc4d0d86170a0a4c89d00fd04fe11b88fa814b313406e8ce300fe04fc690800d014a04c433b40a5814a052468f807f027e348401a80dd13b6194c21c8cbf177a0ddc9098837103a070c11a9141213e07c468d8c7b06324c8a052cbbd027e348401a80dd0292276c3298439197e0ddc68f80a509c625fc1cd854b1d61052609f94311a4104fe330835d0c761b0c67a9038820f07c42ef408381ba2a0a03fc035010601fca1880dd0ab2276a041c03501064ee403fc03500fe020c3bd81068107037455c407f8eee037468f8779197e2a0c0de807f16ca348c2ca883b1152338c04189db1a4a1d2c967844b1a3651f462640838ec235dc2b3844b284e020a083cd251a4232fc03f80dd1506284c3e68d0d0e96348c3b781bd076e20e445e883711e220f41ce877d01e602641c08035298a338c29092cf1a361b3c37e80c5076619a2062c6650e3a15d205dc67706ea02e433b83750a0d02e6026809d817202ec04e804516ae2bcc2e340b981b202ec04e804504fa02e43a68777006a03345ab91f51c3a33ec06284550306069c0cf857d0602270a05cc0b90ca619ea05cc0b90069036605d804506cd02ee04e80a7808a182a04ec09b038603cc01a80cd096a0fac09091df056d026e0068333008a02743a68777006a2bcc04d80a719ce0fac06381210199026e04e87770e9a0ccc06e80010b621b0c5b88b7b0c6a0b4404d881b07d5027604e81b509be00d204ec09d006a194c05cd3b90199029e7fb8e391fe63b3c620849105b23d1204ec00d06660854022866101ba000457988bf0aaa4464126829b0022005ca5a9025013a02ec51e93db0b6e029c1a7830907d5029e5588ff3027e3f9a04ec39b1fee38e476784a11e8902160f1823d1ffd001e2d18007293501fe5b2832b1a4501e63e292a480e716042c6860d17b101560068cfb04f1014e0269431001a015436691eb00960a1414580530ba64e9c0398463070633ec01a80b90ca6235c0d68faf15e611d2039c03500e6003402a86cd23d6012c142828b01ba43dc2e881d880e71e64666800d00aa012c142828b00a6174c9d388c301ba00040398079252a027419b8c73006a17ec15c807f03b101e62a5805300960a2c1428055199a01cc0068083131501ce00686cd23d6174c9d394af113209e43c2835b00e602e456d93d1042e15141394055809605f4022879900960a2c029800d01ba01540508c3b11120064639405580f2152c02a4079801a011419b879900960a14145805301ba00049ce805f01b21c3202ac6c30bd2178c029804b01ba000400691890db2085c02a8cfb00f10156145841900721b0c46180dd00021e6431f8d07199a011401a923b23120cdc36c8217010a0154244830106da13a2042c149051101e64c28caa80a7195449891db01ba012c026828b01420214025804d221a49e40bf807908320d8c4f9923b218e014c2164085856a52bc026804b221a49e400682c71a6601e602685ad001a136406e8001009619542f185850ef200640428931001a0a2c142824f0562254c361820d0922081c8ed918906c6)))) (q (q (q (ReplayFast.packedGroup 6 0xa0c02680371eae167c3528e051d6a009c1588f3b0c0a007413182f700ee3cac038806700f63d2c0378f4f017e039434190f7082a25247a4406f8792381479580411d6a009c30281dd0506098c04482051e8e02140374071850600dc70282f704c600741588f3b1d6a01dc79580410d4a009c0268f570c0a0774043808903263d1c04283c5017e03747a5807100df0f8c1ee809910822134070877f1ea23cbc07c8147036e01bc276845d07d903769bc858d296e120444487b8817f3d1c1e286a51c0a0214795804d1eae167c30281dd1d6a098c7a7868301ba1fd43db81f510163d2c05f84cd180103767a38e05004e4eba03bc5d7009a3d5c3028521062e07c491a80e7296608b41468f4105d61fb433f88311022203444087f1101609141218f4b0ffa019c41082e90a1a3d3a01bc01d0506098c158808705ee01dc01b819301be03746f39147020a04c206fc615020a0aca06ec07504c622ac3eb80df01ba0814082949d059e3e6410c8e42820b00e491a94b3193a197a06ece1d03660bac180811a806f0bdc043828304c6007403b8036810b451c09784b9056500de7d780371c7614ac48940379f5e02140268937044e052401b87df22fe0b340e98d31025e041407380e31f9d02166f381d31da101de00893731e6638746988e5f0f6a01dc257879280ef074c0778912803b0a0c13182b1010e0bdc1b0804d00ee021402f81930072019c03a815d003a03740088e330986387425b81b308de397c175830701e20c243da803307720b4c0f787d701be22d463c40dd809a24dc04c81551c8e392c6f3852b006603720aac04d126e089c01482190292055477080dd1db9055649b815b01ba3f0c66a898520260554819415ba0723f1c7b390151f4205561a88e4e81bb07bc3eb884d01ba1c842968fc926ee405a06ec1ef0fb623249be81631f7900760268f571ea6381479d8eb51e963cf40ee80270792026403f815b02aa03747ac859f0e4200743178505118a42fc42680e111060914797843d25861934403882d06ba07f41a340dd804e3cec0ee8f510022130c70e8f5508de3d3c7a480e509a6096a042c04d010a0b3406e82071eae3d4479d8f470c0a026403f90ef0626133c29980110e4a06ba103c085040e34c400882f5899e01fa103c085040e3ccca4e8913002215cca59420783a6379c489820705a614ac71a801107a5074e11389130292004470e8e5f1405052610f8af901ce059206ec0851ffe3d4c7238cd5130a0d0400894b30156244a03bc28304c6022403b8085070e0214093809916ca21640e981b702aa133c264801105ea1aac593814901ba0d947a385ef08d10d9600886ab080e238c4e8868b1f2503766d484071b3901de14182630562013402f8193007201dc0ae80dd01322d941b284c30a322d9c2968b6e86cb0d948158f511db63f04816860500661c8424e4365806a05262b094c516d1037601c815d0506098c04382f7009a3b747a990311c8e168c0f48fd50d6a238c7ce40a981ba0522000c0010151064e06e819286c703744964271800209c2060c0010181076606e81d886bb0374322435b81ba17aa0e3c0dd038d0d3e06e85988633037427d430b81ba11f2184c0dd09c105ce06e81728607037456a42ef81ba13f2176c0dd0f450b66000899a8597037422c42c781ba14fa0c4c0dd03110b0e06e89e8857b03745b140a381ba028a15cc0dd26b90ade0008dae856b037453c42b181ba52ea156c0dd27d10a9606e8a4c85430374520429f81ba290a14ec0dd14950a6e06e8a7285270374530428981ba29d2140c0dd14dd09f606e8a4e84e70374540426781ba291a12cc0dd14ad094e06e8a1e84a3037454c424f81ba299a126c0dd153508f606e8a6c846b0374546419d81ba0672114cb7109d5066e1cf819a844b0df45c141358b3a0894413406d845204d403684dc8453180c21584290272110426e421f856614ac172914680cb14541f490cf05a2132c2bf806508ad087606e82ca821f0094087421781ba4bf2107c49900fd08362d48c11000508260d3843121a1081e264849300fd038601f80e10efd081625f936e83c716d472941d7834e19da0dac1a7081506ae05785750c62202417788fa823b1d4c08e41a7809a04aa0d2c0dd1511068e2d3821e833f0824143825127ad06762b58034833704dc0cc418b880a3b3a018c0311be505fe3569190829f2afc2a141038f5e0dec081401b80362cd208acf57207240d40598ee08143037405040db8fae18140c540a98aee053a02fc0dd00bd027e59e839a80ab15b4054856e809302bc6a64037806e07ba023c04d0516012a000c0dd000100ee0cc88070525006636880c88023012402380550b5a00ec2e280110d8613148f5906b00320cd4199821501ba0c5c35285d706c214840bf89cf053a0ab492581bd1a6e3214064404980aa16b401d85c500221b0c8c484c50922006419a875306b610b41b9817d06c5011e01d874d277100ee01d80110b5a0154415804d23c647ac3618b7b036a085419a906b098a1124079853b2476045444887e9225610ec04f886d07360af201dc05501b5004602a80db00aa037400894c505d9008606e82ec80231b0c06e8001009a16b4008819b033e070c0e6804703ae179c10e802114421fa4737828707360c2a010c0470d86004401d85ad00aa) (ReplayFast.packedGroup 6 0x21ac3c1908f19820fc403c40bf8a9a502c3a08568817b001c09540b38e821e3a053c76d06b100b60d38616801300b400440a3834e078204ac09501e6182c00681cb0069025601a81c3069200440b280e7061e03cc0d391db0c16045c003800d012a027410b86af046901ce1438073033d02560088e4d20723e8c7ac85a311c61234851853912560c3a044c90b1f91021e02281b50c1500ee1d182f105e600ea01cc2b504f600e41ad4085a13e1eb2041c2fb014101ee0d3879924c501d615f82c1002e39da039c12305321552037c3a3015e1622033c20903ae019ca18800d02560c5c0228011247645ac23188890c16152c846894a80cf04ac039806700de107a039d431089501be008888880cf48ec033916a80bb034c02e887708c9019e05281d680cb073419a9140807306f429e4033973642745c340078072075c0038033007200dc20f4039800e00dc008817b211a0bd201bc00702de05ec0ba804d007200dc2eb801121ee4dbc2d784150996050401a8065001a333403382c3039206240e382b9058e0bf40b680830f0e004c0a489d480cf003428f804d0182434413c80f512a5019601a819d034a03d40609118806f001c0bd8623000e03cc01b404f9dbe144c76d4037806e001c0ba8039058e51fc15c823300ca013420e9383006a47d40f0403780ce00dc02783930069013e003816f02f605d470e804f0c46387401c80a305720b1c03a83070365019e053800680cb00e4003816f02f605d49a08037043a0b443298065056d00de0798006806703cc10e4007810e001c014803321ee433c119858327e24d0445f40338506098c026803700ce00cc7ab90351c961e9c8054033800e0ccc01b800700de00cc042823305ee01c65b8821280df001c01b8233010e0bdc037808500e100ce0038283006e08540b2803280cf00a4003803704660ac419980c6806f001c141804d00220d54117821504c6019a014c007042a0a0c131804d00520044117803706aa019e03380111d6a3d1c7ac8e051e56439402082f880cf3ebc021c4070ca100de0038029045e003400882150506098c1588087009a017c01c80a5006a275405e8319126e0e5c19c80371c4e38fc71e843f11fd00de7ca88428067098c7d78529081a1a8c0394029800e085414182630562021c17b804d0052017c0c9803900ce00cc1198071006e3f647708f57205607a408a937302b900de17b808705620a0c003805f0326019c019823300e200e410a8263009a00dc03d80891e763d547028f4b1ea23d040ee80270792038c86f93851eb2010c9b98e3309863d240ae8f531e9e0dbc28d4089896e4bba03dc05f0506098c15887db119201ec14182630326019c3eb90bf11060ce420e8257072d00de02f8eb51d8e3b5476f8de704d200d2019c21504c60134146803700663ad46f38ec71dbe036c6f8403380663cec7aa8f4b225242fc4628ef5006900ce25b803303d61f5c3ed90bf119244a403dcfbd1f8a3bd47df40379f8e3b847ab9015096e00cc9cb4029800e0854158804d00520a348fa823300f602148018633006d021614682b123ea0a0c003823300f60b3410a8263010a022479d8eb51e8213b47a591130b021634360854881130ac41418263000e08549d080858d560b347a38fb91c7607ac30287d7217e0914002884280f70a0c1668007042a098c158808700de4fc43458e5f0b1a40948898a11080e3cec2768f4a80e303a44c1406f842a0a0c1318087009a400c7ab84070e4e397c11940379dc205e4257902a8053231c003401d9112152a003c28304c6021c01b806f000e007403d804d096e0b340f587df109200a4038841b1cbe2a840788b2501fa1b2c4e8407b806e0a0c0378007003a0ac403d8cfb083e025203dc26300e3013425b865100e201de6f38ec307f23b7a038c407095e39144718f9a805314a47d7840d0d9638ec7688611200900760378007006e007414182b1010e0bdc02f8193007219d403a807100f6098c03b8de71dc63b0c76d8edf005211e203bc04d04c601dc01a81d716d602147cd9011205608848144085896e045447186671f3d01ee1058cfb23ea327415e803480ef393472480b31c8901c6003801d007219d403780370506098c0388b250a562be43d388e480e31074003c037000e017c87b8415006a07941a74007806e0a0c131806f009a004449b82cd03d61f7c42480711f5e1b2c71d801104c6013449b82cd03d61f7c4248faf0d96271c003900280e301346f38ee111b23b42037c03705620bdc75a806f00223d640388f4700ee3cac073836b1e8101de7a38e05008200447ac82f921c901c6141808705ee017c87b8415020a2752037c2831c0a3ad401382b11e7600dc00e80891eaa01bc01c86751ea23d6408090df23523cac7a091511e9101be7028f4700de12bc7a8406f9e8e01347ab8f550b2e18146ce852104c60d844808f5110961e7c42090bf068a29ac0318005007a00fc0db82bb048d00de00e828304c60ac404382f7009a00dc7ab8e051e763ad4013806f1eb200449b986ab1c3a3d547a88f470d6a447c2578f411082211407190bf10f223248da878900e23d2c3dd846f171901c61f1914f1dea4b142ed835e80df00dc75a82b1010e0bdc0378e1d00e2064c7a3836b0d6a3d02038cf551c3a01d40d982eb06023d044708f5080df)) (q (ReplayFast.packedGroup 6 0x3449694037834e000a00ec01d005e0b740268f59070605948028faf1c9a0d0c30a8407068200da017c01d200a0e0c16e8f59005e085402680030676001c757402f85ba01347ac838302ca00748028faf1c9a00bc1a0930d006f14e4055892a805f003c00e8faf1eb20b740b29005080e17dc10f401d808e0e0c16e8f59009a007401a802f006e3aba017cf590706059472680d3005e085410f857300ea0ce41a58088805f47f401787df000a1e7402d4047a06e05941c182dd1eb201340018037261a3abc01a804d001e199c1fe8bc5042a38744dc8020805715cc0b28383066e0eec1a64021860201d200fc00f043900560078020800704ac00a90351eae007c00887272072400c7258ee100063ab4872884b0f82500c172802b011e47b2001c12b002a40d47ab8e4b1dc2007c80180112072200410c8fa12806098c17283552056000c1b581531fb24c1c0734015803e24f48018ee11c9623ac42587e1002a40e405a8f56802b175c7b38f57003e24f48018ee111d6212c3f0812b1c96009c9d0889f04c618cc34b8015008e397c7108153041a40aa023cee1003e24f480188eb10961e7c02c4015803e04ac7258b85002a38347d04045970a383200fcee11eae007c172863303c640e200fcf57003a3d9c81a8ee11c96009c44f87df22fe1e7400f9039205629ac0318b73095640c49b98466803f3d5c7258ee1003a40d4308902a803b003c770812b002240e417289370b5e392c1ff882b1f410056020893d08d2400a007c1d72862007c022812b008e030c32785a500ce00d400e804b002206d402981a705fa0b0c852930d28aa518c98c8339001e00542e681f90922155c6ec815913bd011e00e812b00961de404a839a808b007c08e80350b5e011c05284a50eee076200fc1d7003a04ac008804b06c201ac0368045010e007a036c01d00a6069c9888bb0803f00745d881a7036a007402380530132173c0958317001a0ebc41a87fb073a0d545588661214a2784986823b07b22d5c1978ced09ca210495180cb0de23a8442681e7003e21bc0c8818f00d901ae09581b50022069c029888900fe423429080452862136c988826113c10076131812b062e011c02981a70cc20114006828b003a0d847258e3f1bb63814301806b02d2168c64f862d0352024446288cb0b9e213442483af085210ac41d843d016213dc3d980d707ba10fc71d81d71c7a1054222401d808a06d400e860b01310076095831700a6069c1458361008a00342e783af106645240a9828704762cf400e809b00ce0cba00ec12b062e0d8400685cf075e20cc8a48153036a037400e8b5700a62ff4a1880af051e180410c8962803b04ac18b8361001a173c1d788332292054c023805300ce50c438984d70a66028c5198011003a152c25f84a881bb30340a88cef00ce3462023c12b03ae011c32980dd014a048206ec04700ce50c404380111f5e338c4f18547099d011e0958045008e02540eb4047808a069c3c68053050e075c1cd8046803b50c400e40ad815a035a029c12b000e014c0eb40d984c60a0a063cbaf0d5e060a060c39b04d638e204dc27d0fee09ca03dc17d014101e637580c480d300fc020931680b3392c7ab831f1f4100360348cc11992003403f89e709e22b92006c00d018201a46608cc90d9e0034a188cc700de16fc02c807918e231fc0cb811117ee113432481f280f3003408b844880b3332c6618709001a03cc1d4806f169a50c46638cc90bb6104404c85cf00d233044e985bf197a0bb40588d410c8e03641e780590846109446d88d3106221ac45d8b11088e18840c2406f80de50c4006406f801a157c037811f013101be65b806f199201a4660807f09e2332c29a89e702a61d8c00686c3290a39d463889b7013601e2037c5cf02a6331c6648ccb0ec601a466086cf042a00344eb85bf186e2ee4466948518e226dc1d081110182330c1d481390e1248fc0c6807b0e5e03e407d808b074a240c48389090bb220740cc806f03b64c5a060c53b298901ee3b187090a5a1cb448188fd11e2123c33186fc80d32954006c12b196e00343058099137a33146648b4d0b7e03040df8069198224346f185d71e6501a600680c70a3e01ec61b85bf198a32dc06092c900d101ee00689bd186e33146648cb70b7e03040df807f13b21acc06e8ec9114a330444294271fc20264598853101fa12ea006ccc9001a031c2df8cc5196e03044ec890d023230dc8ed809900f601a666588cd25be330a006c0dd018e00342df8cc5196e03040df806917ee33244608ccb03ee037a06ec0dd196d01a665b80c7042a019c65e85bf198a03040df89d313ae229445088a7103a452443287b10fee47cc90b9159256601a402085c1004a4e14030879702561e043f1831726b208046648c370d9e0aaa06fcc7103f630da06ec5bf198a03040df842f1995024e8b888fb0b76010404940db821a4e12063c3630069024e3028069004a01849c287970f3642fc3e8809304fe220a060c85d00ce0bba04dc4f10922279c6658099261623d447688ef177230dc3618887103222ec34680fd1cea12f41e6932280f3332c664849113ce03cc04c8535286210442df807905da034c4fa8cc10f0623d43e48c37177205aa03cd43100f232f44fa8cc109e23f8483e801120fd01e62088cc70b7e026c46a88db11e2) (ReplayFast.packedGroup 6 0xbec3a2833507160094324803b100e236c47d8237017100ee02b8c5311520e248ab4025819e314c0128057011e2aec5ef85330075004e07a8012819f033c00980cf0712039c07ac3bf017a0c6a073ca0f019f015c6299157115a20f40678c3724ba264a071c0251899033e62c803305f60264019927518a6015c1468025011e30a401dd157114622ec8a188a1104a06fc3b887431a2235c40a1927b011a038c89687bf0fe900ce0a38036804b001401280331626314c150849100ae315c27a85db01ee5202019c005004a0a840678ab70066124402b8c5300760d849258c37071a2e7407b92e5171d00ee01d8745186d00ee629803300ae001401282a122ae22b441e80cf156e0eb44c9831721421eb2012cc53004a039c61b803300ae023c488803b2421009606780e7186e314c019805704a6009455d808f0382532c456883d13260c5c62b832506422a7c4b98ac081cf0094067849100ae314c17d8253157606fc93a8ac318ae2b4c565870b25c60d841de831706624f4a012c02500671244507402580ae033c0478c5301ea30dc0e08911242200cc012825300770d841384025a99622848a488a90c923a543e98771213a012493b917111f60094137833d067e0d5c01d86ef065a208c958403398a6015c0478c370382532c45091490c920a3474a87d30b2e244418b8005054205dc019804911f6043c07340f598a6015c3b8808f18ae13d42b188a7117a03d40a3935081eb015c0478c5718a613d42b188a7117a09b44509149019e069c17d8253153e45c411d80e7050a0c5c1b0824915a5033e0678c5681cf192409f855081b3092c14240cf8922054c2a58c530a62314c27a9026815b10f400a408f84b2048404780a5a0e230da03cd231107a0e043b9839d0a5a0f9403c814a811f315c0798773075a117462c8c3d189602645dc89f52462313c41b883b106a23c43e488bb011e01fc05294c50a4214ec06781ff18a1029661e8c5718b203cc04c845d189627d46279231106e23c43678833034e0e7400186670cca0b5a047c6cf0d1a506427886670df500ee32480af074600ec0d540818c9214cc36b402b82b2001600280bd034e098c7db802b000604ac91d808f038602040d88146811f069c06c89408057098c0d38383028e000a002c1a7000605440b4808f00562784002930d2622000c37b9313066a0cc407c825f02620dac4ef408f800a4c349888003262a1bcc0a8402b800a4c34988800302d20734047931502561bcc19a8c5716da00ac70e408f82d20734002930d214a4c44001808f04c616bc05286f726260cd41dd80f501f2039c0a2835307ad02960b49121014a16bc0e68005214a023c62b812502c20cd45b681e70159049609285b9027505a6047826302d20e6c0b5c095025505a6002930d214a4c44001808f04c64c543798c5710fa0592047c1a7128100161318005128209942d894c6800b069c095801113be000c04782750009023e852826316f624bc3618b7113be000c744808f02d6488c39484c102d227820b5c01104c60e6c19a81cd066215c470e831502b9023e5b8801104c6054c047839b066a07341988571046a3874313815c82d321fc7a741319e8209d474b40ad9e563a2401a90a50006098c0b88f49090a1e347a5401b80360a1a034c069015902ee0988034801f003c05d4163801e33aa054c00f01510586007882a82bb003c5b5415b801e06520acc00f17890556007843482a3003c3884149801e468a0a3c00f03010506007830a8273003c39d4135801e2052098c00f060504be00781d08243003c0e5411d801e0b2a08dc00f07e5045600781de821b003c50d4105801e478a080c00f161d03f6007846c81f7003c48e40f9801e120207ac00f0b8903a6007821681cf003c2f940e1801e17e206fc00f0ef903760078ad081a7003c61040d1801e0a6a065c00f1961030e0078bfa816b003c60740ab801e32b2051c00f190d02860078c14813f003c128409b801e093a048c00f049902260078c6e810f003c6364075801e357a036c00f17e101ae0078d6280c7003c6444059801e302202bc00f18a901160078d608087003c6b2403f801e322a01ec00f1965009e0078d66804701345038e1d008500167538eab1bb600140228e9100d604043cf8eaf1096240474e802307f63a92002c027000a04aa013ceab095e3a7402b80030b2e376c0138e1d1d22177402c8034800b3aac2578e9d00ae000c2cb84991d4a12ac754830d1d42376c6bf868b1d121dd474b80e305a638bc0f687d70fbe1f6c426879d119229ac0318005007a00fc0db842b027213742f682771de901167558ddb008a3a9474487751c624c8474c868b1d2d01160728ea71d56376c7448775026a18449908e991d5e069c74b80230d2e011467b406b9c3a3a440208a6a804701b47548ea700d6376c03a8eab082a00d474f8561004501d60368ea91d4e00d4007856100b2531469a406b80da3aa424f80e51bb6015c0018e890b46088c74c801100d63aaa036c4c5041e3a9a035c5d7001e4d0402b812b043a05840ea8975046627bc8c48333039e027c1144067a6e6011e007812b000e0284023804d000605f40c0405b85ca007202cc05700a7199c001404b801e069c3258002808f001c1c1403184ba2114464884b0f56210485f859f11ce00c49fa936502c6))) (q (q (ReplayFast.packedGroup 6 0x8e0028031002604ac01583830046380c00b8e5e806304ac0158031006608cc0088333009500ce24880130d160c0434286c5006500c60028215002600ac203803105be3b42018c005170100ae015812b002200140188e530d8622642488022806300ac09580110d2e08cc72f83011c1a03b41a58e530d0a47d4224841f05a100ae05e82cd0256013401e8005005608540028013009a0a9c001805b003a14ac7408031228e3b1c1a58020805700ac203403d938e004a015c1c506761c9a013c2cd138e3ebc1ed402586763a0200fc3af0d7602a2005c01f0056001400c8025004e509c0e180f3002602140058baf054a2f6c5ee8bd709e61022005d42701e6002c14f8541053a0904133400b81e6024ca13803d06f6002a01ec11f08be00f2005c0f326d6002c5e1403d823e2eb40df80c6804f007c0128005156e0304135839b004e01bc00c802b000a48c441991490c92069c0018625007a23ec273403d91c63d12013c005179100960d38080803f069c00f889d0101007e8388019003e00942c891210a150096890801300ca164417d80990376009402480af00aa009c01e8045007e04dc154831d103d01560dd8055019601d4031813701fe04440cd882c80ab14cc0dd86af00aa02ac044831d014d01563578129082e13cc0514049813e026c048812901a1009617d8591039a026489092410ec2004c03283350c92012411a802501d2448411a853324821d8400980650b221abc0b985ff047900960dd802505120a04149831d270101260dd83a3015e117c05c88a90f66455c06a8157025a042c0cc401f85f60264838801f16d200645b6885900aa05743248263015e117c5b7853324da00946a2909d0092228430f808d008201848a48797280a0a4202ac1bb02ba192442c80af08be23ec40188072292207445487b311a2511493680d501ae042437c86ed12fa25e45a0808b011a0bfc03480da803f0cc417d83bd0716050200cc01f1642015c9328bf700aa02640dc8c0d00b21dcc02a83ad00ae053c0098c0b064e0ec441b881d003e2c84357948517da00642eb8a551806497c991405780ae301a02ac0f300aa015c6094055838603cc002801f164201545c5909f035a268202bcc0d00ab09f4605805500ae04ac03c845f037e0c5c00986af1d9201b4a138bf880db1abc22f81bf0ece0e749f184091222040c04388330e3e1bb403640798186004c12094270169015602a805780ae0262036c663091d015e02c8057003e2c84a66806e80af004c02b8a0517e6007c59091450b222e2202bc533037e0284357801f1642019405a80a7063a4484036401f842a007a025c9450025007e03d801f164209f403c8099036e01ec6038c0b0162300402c85db08be015c6f18c03023202745ff9473009502c602c85db04fa117c27a8057017d012e02c8b211816176c02581cd00f6301c13e845f00f202640db8bed0646378c8ef8c02813b09f402c80b11e3a243c29383f1016e301203dd071009501e60258055800a0bec5c4404b97fa003402a8c0d00f202649188839117a20f40d3800300b21dcc13e81bd073a2c8403d8bff13ea00d4601866718160cac367804a80f711744fb8c0a80f303cc02ac059001a09f46068c07299a026422f925d122214bc2928c0101ea3012025c0c501910056a628014805f04ac02a802f000e01ea017c055002216bc0b0809d034e0a1c145801300220154131804b034e1054001802f0a5623940b283710b3e0b8c34e8dfb00f1027604e801280f33d3c16a8eb480ab015400280ba80ab0014273907102d602cc0258035034e000c20a815b000a056422e8bbb000a2adc0de815900aa27d41419043177e2f24278807900fe14ec5e040b3a0e20032025c04b0166003e008800e816716bc0a481350b5e02cc00982c502c902ce02680130a1e0592052c01302ca0da41c1409381f6055408d8cda811f068c0f5408781660322040c139000501f61698e5480af0ca4009403b82b6176c09c40339c4a1b4c0c540258f86004e00980a518ae015c62c803b0066009404c808f187a09640098381246220ec41a883910d622ec45e807f189e267c4d1853509f205fc34689f5226a312c39e87050e0e01f4312808b0162218201dc03300ae3164047876f004a30f41ce83ad04b2004c6278bb9013227d40a692191896314441986470e1214b40a586b90dd2123a019cc59004a026400994c504b200cc02b9231107620c43e489a3133e20cc1c0808f09221b3c3b781bd073a004c290853b030e44d46288625011a1c240a58b1102ce123c35380e50c864ce2019c6cf004a004c019808700fe037427880eb2892034c192948502b900ce12c925d132620dc478803300fe1b3c27886fe8067096492e8993106e23c4445808f09a21dbc61e801318ca13c43c1862b0bae2ccca4284430cad0096079801384b2009461b8c5300ae004ca668c588027004c0678025186e314c02b877115762b4c0058482802749740718025186e015c0478c5300262442012cc59004a314c0df80570ee2023c00281a7000618940738649006600ec299926d0102427402488a124ee4524412896512c2024a019c2fb006500ee02b80e70c9200946298771011e2a7c01d880711b623ec083866c81cf033c5f24025804a315a05cc649100e236c47d82370cd900960198057011e) (ReplayFast.packedGroup 5 0x4f46ff805d0435006601f860b002b007c1198733083a057c00c805f00ce013c00a401986ea006200fc013001a007c00383750006002402380350cce040200fc975001a0dd413182db06c2000c004803d003e00d4333883702ba1fac70e81f1009202b402e400b851a002a00dc28d0035006659e801880b32ed400c4057a5ba006202ac2a30031013e2298018801300247aa404b80123d1a024c0090455011e0048f44808b0024702403f80123d0a01ec0091d1100c60048f80804b002479540238406006200bc2e70013069c09580090062004a004c0130006002409c80230012005c012838b062226aa012c03d000e009201ec00902ba0c5c0068007050e08ec42c92fb0032005c0b2872913de2cf2019c1331d7a199c70d4031807a004400b80310f6a089c0774025804a00c2004c2150026002411c802f006600149d04033802e3f3c1648fdc8013004c0048031802e05940088a02804b00141668ded0fbe21242ce801713a2000c19d80251bb5002600480130047005c0d84009800e001410a8009059a37b43ef8849009a004c01f80330062008c1fa833b095e375a01fc005042a00241668ded0fbe2124009859d009a009600b89d100061b5488f80248013001c009803d00120b4c6f3804d00063a04227803480131ca400282151bb237b43ef8017000a3f4c74b8ecb1faa12ac004403d802e0592019c017019900c600b8dfc8047005c03e8df6802f04ac01181e3002e00c401983b90776004c0028023005e14ac57c8df10fbe0cc43ce834d063e0dc2018c017004600bc42b4017802e078c01140178026005c011802f0a562be402d8227009e2db200bc031004600bc11c8233007a00fc72f82ad1cbe005c1809369009a0364038403f808e008a01ec031004600bc11c804d007a16d436284c5060900f60198031804600bc11c81e3000e008c0178239002608cc180804d042a00146ec808f0fae42fc01f839500620ce401e403f804600bc11c8233060201344dc81a1033e0a1c14b8509052a16e40e7812e807b000c02d8ec727ea3a02018c34b10c500ae1cb81c30245008e0158005002604ac026803d0022008c10a8e1d0b8e454416f80f0804704ac026803d0022281c0098005005600fc0118031162e454420d4023807e04ac026803d0022281c0098023005603640108030807f04ac01e80110026008c0158c812232001411282df1db63b445bb8126807b00ac019c3830025008e015812b0026008c00883828047004c095804d0006168c0158023006600c6002803105be01da018c0051c72238c7c840238062004c095802b0046004412a800508ee0b8480282b3080d)) (q (ReplayFast.packedGroup 4 0x4c000860b0015000610a8001001a00bc001400d834e001400b800d0011002e00a8bb7008d00060028013042a00fc1188011004600040054019800200ea00bc00102b10056000839a802300045cf400f80022f22003cbc70003000400380e1021a0022001c04d045e012c0128003008a01041574007802200040078011000e004a008c0010012069c0b1800d80a600d2003c1a7000600bc02585a1042a0b74117800c800304ac0008007066a004407e83310149001e0008095000200bc0088007042a08bc1ba8355002600361668045004e4e64012400780260004187800100220dd40098337022e112401c80fd01f205942b980070052006a003c361054e0c5c0068115106e205c00b8057107222f4008802f1f5e48ec02a864100fe0d840088317005e175c267852102aa0474907866d00d61abc02140018256005419a8007002600043618382800f004c000801507161b0c00e81650d6e008470e4001883e00540008007010500061f083df002600541ba828b07760ee41c5802d06620cd41a4807302ca0fec3948b7116f60b642b68211000208fc70e80510061005600a8013137e0c5c11c4015807e005400c9427066608cc00980f301be070c1ba8263083a0d248ed817d035a48ec20f809702be472c02c8623022600ac394843d0066) (ReplayFast.packedGroup 1 0x1000a003a000c005006e000c0008013000e0064357801d020a0022000c89d0001000e00280168003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27408 : (runProg 6 (evenMask 217) (s27408,get4 s27408 0) p27408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h74 h76 h82 h88 h90 h102 h104 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27408 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R (R Z7528 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z941,Z4638,Z941,Z941⟩,⟨Z1796,(R (R Z5474 u38 38) u102 102),Z1796,Z1796⟩,⟨(R u49 Z2705 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3704,(R Z7828 u104 104),(R u65 Z237 65)⟩,⟨Z1122,(R (R Z4868 u38 38) u102 102),Z1122,Z1122⟩,⟨Z2116,(R Z5636 u124 124),Z2116,Z2116⟩,⟨(R u49 Z2917 49),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z481 u12 12),Z3875,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1369,(R (R Z5160 u38 38) u102 102),Z1369,Z1369⟩,⟨Z2295,(R Z5783 u36 36),Z2295,Z2295⟩,⟨Z3096,(R (R Z7140 u74 74) u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z720 u74 74),Z4262,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1516,(R Z5308 u124 124),Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6067,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,(R (R Z7283 u82 82) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3579,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u65 Z34 65)⟩,⟨Z980,Z4756,Z980,Z980⟩,⟨Z1871,(R Z5518 u90 90),Z1871,Z1871⟩,⟨Z2757,(R Z6768 u68 68),Z2757,Z2757⟩⟩,⟨⟨(R Z295 u102 102),Z3758,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1179 u88 88),(R Z5063 u36 36),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2144,(R (R Z5672 u38 38) u102 102),Z2144,Z2144⟩,⟨(R u113 Z2958 113),(R (R Z6951 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3931,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,(R (R Z5213 u38 38) u102 102),Z1401,Z1401⟩,⟨Z2348,(R (R Z5799 u38 38) u102 102),Z2348,Z2348⟩,⟨Z3194,(R (R Z7166 u74 74) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5343 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6211 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3365,(R (R Z7318 u24 24) u88 88),Z3365,Z3365⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R Z7614 u104 104),(R u1 Z91 1)⟩,⟨Z1038,(R Z4785 u90 90),Z1038,Z1038⟩,⟨Z1981,(R (R Z5544 u36 36) u90 90),Z1981,Z1981⟩,⟨Z2806,(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z341 79),Z3799,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R Z5102 u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2168,(R (R Z5719 u38 38) u102 102),Z2168,Z2168⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R Z7052 u74 74) u82 82),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4038,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1464,(R Z5246 u126 126),Z1464,Z1464⟩,⟨Z2387,Z5818,Z2387,Z2387⟩,⟨(R u63 Z3241 63),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z768 15),Z4470,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1656 u88 88),(R (R Z5385 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2610 49),Z6579,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3420,(R (R (R Z7406 u24 24) u88 88) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3668,Z7729,(R (R Z165 u12 12) u36 36)⟩,⟨Z1075,Z4826,Z1075,Z1075⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z5566 u90 90),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2859,(R Z6835 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z408 1),Z3842,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1306,(R Z5136 u124 124),Z1306,Z1306⟩,⟨Z2230,(R (R (R Z5753 u36 36) u38 38) u102 102),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z690,(R Z4197 u90 90),Z690,Z690⟩,⟨Z1500,(R (R Z5276 u36 36) u126 126),Z1500,Z1500⟩,⟨Z2465,(R Z5861 u126 126),Z2465,Z2465⟩,⟨Z3264,(R Z7225 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4538,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1753,(R Z5420 u90 90),Z1753,Z1753⟩,⟨(R Z2673 u36 36),(R (R (R Z6731 u68 68) u74 74) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3496,(R (R (R Z7507 u24 24) u88 88) u108 108),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3543,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u1 Z12 1)⟩,⟨Z961,Z4682,Z961,Z961⟩,⟨Z1808,(R (R Z5478 u38 38) u102 102),Z1808,Z1808⟩,⟨(R u113 Z2727 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z247,Z3718,Z7839,Z247⟩,⟨(R Z1127 u82 82),(R (R Z4873 u38 38) u102 102),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2131,(R Z5650 u124 124),Z2131,Z2131⟩,⟨(R u49 Z2927 49),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3879,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1376,(R (R (R Z5164 u38 38) u102 102) u126 126),Z1376,Z1376⟩,⟨Z2318,(R (R Z5787 u36 36) u126 126),Z2318,Z2318⟩,⟨(R u63 Z3127 63),(R Z7151 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4282,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1520,(R (R Z5318 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2531 113),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3324,(R Z7292 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z990,Z4765,Z990,Z990⟩,⟨(R Z1894 u38 38),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2771,(R Z6780 u68 68),Z2771,Z2771⟩⟩,⟨⟨(R Z299 u102 102),Z3762,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1236,Z5069,Z1236,Z1236⟩,⟨Z2148,(R Z5686 u126 126),Z2148,Z2148⟩,⟨Z2972,(R (R Z6955 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3982,(R (R u76 (R Z614 u74 74) 76) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1409,(R Z5227 u90 90),Z1409,Z1409⟩,⟨Z2354,(R (R Z5803 u38 38) u102 102),Z2354,Z2354⟩,⟨Z3198,(R Z7173 u82 82),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z749 79),(R Z4406 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5364 u38 38) u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2551 49),(R (R Z6361 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3378,Z7331,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z113,Z3639,Z7632,Z113⟩,⟨Z1049,Z4795,Z1049,Z1049⟩,⟨Z2015,(R (R (R Z5550 u36 36) u90 90) u126 126),Z2015,Z2015⟩,⟨(R u63 Z2815 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z349,Z3813,Z349,Z349⟩,⟨Z1290,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1290,Z1290⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R (R Z5723 u38 38) u102 102) u124 124),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z3018,(R Z7080 u74 74),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z656 79),Z4126,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1471,Z5254,Z1471,Z1471⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5830 u124 124),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3248 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4494,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5389 u38 38) u102 102) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2623 113),Z6659,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3456,(R (R Z7410 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3684,Z7758,(R u1 Z200 1)⟩,⟨Z1083,(R Z4836 u124 124),Z1083,Z1083⟩,⟨Z2084,(R (R Z5576 u90 90) u126 126),Z2084,Z2084⟩,⟨(R Z2881 u24 24),(R Z6854 u68 68),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3849,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1311,Z5140,Z1311,Z1311⟩,⟨(R Z2238 u108 108),(R (R (R Z5757 u36 36) u38 38) u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3073,(R Z7104 u74 74),Z3073,Z3073⟩⟩,⟨⟨Z695,Z4206,Z695,Z695⟩,⟨Z1504,(R (R Z5281 u38 38) u102 102),Z1504,Z1504⟩,⟨Z2479,(R Z5955 u68 68),Z2479,Z2479⟩,⟨(R u63 Z3268 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z885,(R (R (R Z4554 u36 36) u38 38) u102 102),Z885,Z885⟩,⟨(R Z1760 u102 102),(R Z5427 u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2685,(R (R Z6735 u68 68) u74 74),Z2685,Z2685⟩,⟨Z3506,(R (R Z7513 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3560,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z967,(R Z4706 u126 126),Z967,Z967⟩,⟨Z1815,(R Z5504 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2738 113),(R (R (R Z6757 u68 68) u82 82) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R Z270 u38 38),Z3729,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),(R Z4882 u126 126),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2136,Z5655,Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3884,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R (R Z5192 u124 124) u126 126),Z1390,Z1390⟩,⟨Z2328,(R (R Z5791 u38 38) u102 102),Z2328,Z2328⟩,⟨(R u63 Z3140 63),(R (R Z7156 u74 74) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4302,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1540,(R Z5329 u90 90),Z1540,Z1540⟩,⟨(R u113 Z2538 113),(R Z6139 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R (R Z7309 u24 24) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7562 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),Z4772,(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1912,(R Z5528 u90 90),Z1912,Z1912⟩,⟨Z2783,(R Z6789 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u15 Z309 15),Z3769,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1256,Z5076,Z1256,Z1256⟩,⟨Z2152,(R Z5705 u124 124),Z2152,Z2152⟩,⟨Z2980,Z6988,Z2980,Z2980⟩⟩,⟨⟨Z618,Z4002,Z618,Z618⟩,⟨(R u76 Z1426 76),(R Z5232 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2361,(R (R Z5807 u38 38) u102 102),Z2361,Z2361⟩,⟨Z3202,(R Z7177 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4434 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1628 u24 24),(R (R (R Z5373 u36 36) u38 38) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2572 113),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3395,Z7352,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3645,Z7696,(R u65 Z129 65)⟩,⟨Z1057,(R Z4814 u90 90),Z1057,Z1057⟩,⟨(R Z2025 u104 104),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2837 127),(R Z6808 u68 68),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z364,Z3826,Z364,Z364⟩,⟨Z1295,(R Z5112 u90 90),Z1295,Z1295⟩,⟨Z2189,(R Z5736 u124 124),Z2189,Z2189⟩,⟨(R u63 Z3025 63),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4146,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1481,Z5264,Z1481,Z1481⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5835 u124 124),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4510 u126 126),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5402 u126 126),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6679 u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,(R (R (R Z7494 u24 24) u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3691,Z7768,(R u1 Z213 1)⟩,⟨Z1093,Z4845,Z1093,Z1093⟩,⟨Z2104,(R (R Z5599 u38 38) u102 102),Z2104,Z2104⟩,⟨Z2896,(R (R Z6874 u68 68) u108 108),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1350,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1350,Z1350⟩,⟨Z2245,(R Z5768 u36 36),Z2245,Z2245⟩,⟨Z3083,(R (R Z7121 u74 74) u104 104),Z3083,Z3083⟩⟩,⟨⟨Z706,Z4234,Z706,Z706⟩,⟨Z1508,Z5292,Z1508,Z1508⟩,⟨(R Z2503 u108 108),(R Z5999 u68 68),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3272 63),(R Z7254 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z917,(R (R Z4597 u38 38) u102 102),Z917,Z917⟩,⟨Z1765,Z5440,Z1765,Z1765⟩,⟨(R Z2694 u124 124),(R (R Z6739 u68 68) u74 74),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3521,(R (R Z7518 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u65 Z26 65)⟩,⟨Z973,(R Z4726 u126 126),Z973,Z973⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z5512 u38 38) u90 90) u102 102),(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u113 Z2745 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z285,Z3739,Z285,Z285⟩,⟨Z1171,(R Z4901 u124 124),Z1171,Z1171⟩,⟨Z2140,(R (R (R Z5663 u36 36) u38 38) u102 102),Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3907,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R (R Z5199 u38 38) u102 102),Z1395,Z1395⟩,⟨Z2343,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z7162 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4334 u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1551 u90 90) u126 126),(R Z5334 u90 90),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u49 Z2543 49),(R Z6159 u74 74),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3352,(R (R Z7314 u24 24) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3617,(R (R Z7566 u24 24) u88 88),(R u65 Z68 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4778,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1920 u102 102),(R Z5535 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2802 u102 102),(R (R (R Z6795 u24 24) u68 68) u88 88),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u79 Z331 79),Z3787,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1273,(R Z5087 u126 126),Z1273,Z1273⟩,⟨Z2156,(R Z5710 u36 36),Z2156,Z2156⟩,⟨Z2989,(R (R (R Z7046 u74 74) u82 82) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z622 15),Z4022,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1447,(R (R Z5238 u38 38) u102 102),Z1447,Z1447⟩,⟨(R Z2373 u38 38),(R (R (R Z5813 u38 38) u102 102) u126 126),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3235 63),(R Z7187 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4454,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1644,(R (R Z5381 u36 36) u126 126),Z1644,Z1644⟩,⟨(R u49 Z2597 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,(R (R Z7401 u24 24) u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z153,Z3661,(R Z7717 u104 104),Z153⟩,⟨Z1070,(R Z4819 u90 90),Z1070,Z1070⟩,⟨Z2038,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2038,Z2038⟩,⟨(R u127 Z2847 127),(R Z6817 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3830,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1302,Z5127,Z1302,Z1302⟩,⟨Z2198,Z5747,Z2198,Z2198⟩,⟨(R u63 Z3036 63),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z682,Z4174,Z682,Z682⟩,⟨Z1495,(R Z5271 u36 36),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5855 u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4520 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5413 u124 124),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2652,(R (R Z6714 u68 68) u82 82),Z2652,Z2652⟩,⟨Z3489,(R (R Z7499 u24 24) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3697,(R Z7822 u104 104),(R u65 Z226 65)⟩,⟨(R Z1100 u24 24),Z4855,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2109,(R Z5613 u36 36),Z2109,Z2109⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6881 u68 68),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z465,Z3866,Z465,Z465⟩,⟨Z1361,(R (R Z5156 u36 36) u126 126),Z1361,Z1361⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5775 u36 36),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3091,(R Z7131 u74 74),Z3091,Z3091⟩⟩,⟨⟨Z713,(R Z4249 u126 126),Z713,Z713⟩,⟨Z1512,Z5299,Z1512,Z1512⟩,⟨(R u49 Z2515 49),(R Z6023 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3299 127),(R (R Z7275 u82 82) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z935,(R (R Z4610 u38 38) u102 102),Z935,Z935⟩,⟨(R Z1786 u36 36),Z5458,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2698 u124 124),(R (R Z6744 u68 68) u74 74),(R Z2698 u124 124),(R Z2698 u124 124)⟩,⟨Z3527,(R (R Z7523 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,(R (R Z7529 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z948,(R Z4646 u126 126),Z948,Z948⟩,⟨Z1797,(R (R Z5475 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3706,(R Z7829 u104 104),(R u65 Z238 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z4869 u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2119,Z5638,Z2119,Z2119⟩,⟨(R u49 Z2920 49),(R (R Z6896 u74 74) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z482 u12 12),Z3876,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨Z1370,(R (R Z5161 u38 38) u102 102),Z1370,Z1370⟩,⟨Z2300,(R (R Z5784 u36 36) u124 124),Z2300,Z2300⟩,⟨Z3124,(R Z7143 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z721,Z4266,Z721,Z721⟩,⟨Z1517,(R Z5309 u126 126),Z1517,Z1517⟩,⟨(R u113 Z2527 113),(R Z6083 u108 108),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,(R (R Z7286 u82 82) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z35,Z3581,(R (R (R Z7551 u24 24) u88 88) u104 104),Z35⟩,⟨Z984,Z4757,Z984,Z984⟩,⟨Z1885,(R (R Z5520 u90 90) u126 126),Z1885,Z1885⟩,⟨Z2762,(R (R Z6772 u68 68) u104 104),Z2762,Z2762⟩⟩,⟨⟨(R Z296 u102 102),Z3759,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1180 u88 88),(R (R Z5064 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2145,(R (R Z5673 u38 38) u102 102),Z2145,Z2145⟩,⟨Z2961,(R (R (R Z6952 u24 24) u88 88) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z557 79),Z3943,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,(R Z5223 u90 90),Z1403,Z1403⟩,⟨Z2349,(R (R (R Z5800 u38 38) u102 102) u124 124),Z2349,Z2349⟩,⟨Z3195,(R Z7169 u74 74),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4387 u38 38) u90 90) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5350 u124 124),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z6215 u82 82) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3372,(R (R Z7319 u24 24) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R Z7617 u104 104),(R u1 Z92 1)⟩,⟨Z1045,Z4788,Z1045,Z1045⟩,⟨Z1999,(R (R Z5545 u36 36) u90 90),Z1999,Z1999⟩,⟨(R u63 Z2808 63),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3800,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z5103 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2170,(R (R Z5720 u38 38) u102 102),Z2170,Z2170⟩,⟨(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z7054 u24 24) u74 74) u88 88),(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z3014 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4042 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1465,(R Z5248 u36 36),Z1465,Z1465⟩,⟨(R (R Z2395 u102 102) u126 126),Z5824,(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3242 63),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4478 u38 38) u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1657 u88 88),(R (R Z5386 u38 38) u102 102),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2619,(R Z6583 u108 108),Z2619,Z2619⟩,⟨Z3452,(R (R Z7407 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3670,(R (R Z7749 u104 104) u108 108),(R (R Z166 u12 12) u36 36)⟩,⟨Z1076,Z4832,Z1076,Z1076⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z5568 u90 90),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2860,(R Z6836 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z414 1),Z3843,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R Z5137 u126 126),Z1307,Z1307⟩,⟨Z2231,(R (R (R Z5754 u36 36) u38 38) u102 102),Z2231,Z2231⟩,⟨(R u127 Z3062 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z691,(R Z4198 u90 90),Z691,Z691⟩,⟨Z1501,(R (R Z5277 u38 38) u102 102),Z1501,Z1501⟩,⟨Z2475,(R Z5869 u124 124),Z2475,Z2475⟩,⟨(R u63 Z3265 63),(R Z7226 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4539,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1754,(R (R Z5421 u36 36) u90 90),Z1754,Z1754⟩,⟨Z2679,(R (R Z6732 u68 68) u74 74),Z2679,Z2679⟩,⟨Z3498,(R (R Z7509 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,(R (R Z7537 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z964,(R Z4686 u124 124),Z964,Z964⟩,⟨Z1812,(R (R (R Z5479 u38 38) u102 102) u124 124),Z1812,Z1812⟩,⟨(R u113 Z2731 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z249,Z3719,(R Z7845 u108 108),Z249⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R (R Z4874 u38 38) u102 102) u124 124),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2133,(R Z5651 u126 126),Z2133,Z2133⟩,⟨(R u49 Z2930 49),(R Z6904 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨Z1377,Z5166,Z1377,Z1377⟩,⟨Z2319,(R (R (R Z5788 u36 36) u124 124) u126 126),Z2319,Z2319⟩,⟨(R u63 Z3128 63),(R (R Z7152 u74 74) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4290,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1528,Z5323,Z1528,Z1528⟩,⟨(R u113 Z2533 113),(R Z6119 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,Z7296,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3594,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u1 Z39 1)⟩,⟨(R Z991 u24 24),(R Z4766 u124 124),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨(R Z1896 u38 38),(R Z5524 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2774 u38 38),(R Z6784 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨Z1238,(R Z5071 u124 124),Z1238,Z1238⟩,⟨Z2149,Z5693,Z2149,Z2149⟩,⟨Z2976,(R (R Z6956 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),Z3986,(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨Z1412,(R Z5228 u90 90),Z1412,Z1412⟩,⟨Z2355,(R (R Z5804 u38 38) u102 102),Z2355,Z2355⟩,⟨Z3199,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4418 u90 90) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5367,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3380,Z7332,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3641,(R Z7670 u104 104),(R u65 Z126 65)⟩,⟨Z1051,(R Z4797 u124 124),Z1051,Z1051⟩,⟨Z2016,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2016,Z2016⟩,⟨(R u63 Z2824 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨Z1292,(R Z5108 u90 90),Z1292,Z1292⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R (R Z5724 u38 38) u102 102) u126 126),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R u63 Z3019 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4134 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1478,(R Z5258 u36 36),Z1478,Z1478⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5831 u126 126),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3249 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4498,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5397,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2624 113),Z6663,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3458,(R (R Z7489 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3686,(R Z7762 u108 108),(R u1 Z201 1)⟩,⟨Z1084,Z4838,Z1084,Z1084⟩,⟨Z2095,(R (R Z5583 u90 90) u126 126),Z2095,Z2095⟩,⟨(R Z2883 u24 24),(R Z6855 u68 68),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z429,Z3854,Z429,Z429⟩,⟨Z1341,Z5144,Z1341,Z1341⟩,⟨(R Z2240 u108 108),(R (R (R Z5758 u36 36) u38 38) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3074,(R Z7105 u74 74),Z3074,Z3074⟩⟩,⟨⟨Z696,Z4210,Z696,Z696⟩,⟨Z1505,(R (R Z5282 u38 38) u102 102),Z1505,Z1505⟩,⟨Z2496,(R (R Z5957 u68 68) u74 74),Z2496,Z2496⟩,⟨(R u63 Z3269 63),(R (R Z7243 u82 82) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z887,(R (R (R Z4556 u36 36) u38 38) u102 102),Z887,Z887⟩,⟨(R Z1761 u102 102),(R (R Z5430 u90 90) u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2686,(R (R Z6736 u68 68) u74 74),Z2686,Z2686⟩,⟨Z3510,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3561,(R (R Z7542 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z969,Z4710,Z969,Z969⟩,⟨Z1817,(R Z5505 u126 126),Z1817,Z1817⟩,⟨(R u113 Z2739 113),(R (R (R Z6759 u68 68) u82 82) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3732,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1154 u24 24),(R Z4892 u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,Z5659,Z2137,Z2137⟩,⟨(R u113 Z2943 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3885,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R Z5194 u90 90),Z1392,Z1392⟩,⟨Z2329,(R (R Z5792 u38 38) u102 102),Z2329,Z2329⟩,⟨(R u127 Z3162 127),(R (R Z7157 u74 74) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4306 u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1547 u90 90),(R (R Z5330 u36 36) u90 90),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2540 113),(R Z6147 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3342,(R (R Z7310 u24 24) u88 88),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3614,(R (R Z7563 u24 24) u88 88),(R u1 Z43 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),Z4773,(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1913,(R (R Z5531 u90 90) u126 126),Z1913,Z1913⟩,⟨Z2792,(R Z6791 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u15 Z317 15),Z3771,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1257,Z5077,Z1257,Z1257⟩,⟨Z2153,(R Z5706 u126 126),Z2153,Z2153⟩,⟨Z2981,(R Z7030 u108 108),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z619 15),Z4006,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u76 Z1428 76),(R (R Z5234 u90 90) u126 126),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2364,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2364,Z2364⟩,⟨Z3203,(R (R Z7181 u82 82) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z757 79),Z4438,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1629,(R Z5376 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2573 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3397,Z7375,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3647,(R (R Z7713 u104 104) u108 108),(R u65 Z130 65)⟩,⟨Z1058,(R Z4815 u90 90),Z1058,Z1058⟩,⟨(R Z2027 u104 104),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2840 127),(R Z6810 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z366,Z3827,Z366,Z366⟩,⟨Z1296,(R (R Z5114 u90 90) u126 126),Z1296,Z1296⟩,⟨Z2191,Z5738,Z2191,Z2191⟩,⟨(R u63 Z3030 63),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z671,(R (R Z4154 u38 38) u102 102),Z671,Z671⟩,⟨Z1482,(R Z5266 u124 124),Z1482,Z1482⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5836 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4517 u38 38) u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5404,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2635 113),(R Z6683 u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,(R (R (R Z7496 u24 24) u88 88) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z218,Z3692,(R (R Z7798 u104 104) u108 108),Z218⟩,⟨Z1094,Z4846,Z1094,Z1094⟩,⟨Z2105,Z5601,Z2105,Z2105⟩,⟨(R Z2906 u104 104),(R (R Z6876 u68 68) u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1351,(R Z5150 u36 36),Z1351,Z1351⟩,⟨Z2248,(R Z5770 u36 36),Z2248,Z2248⟩,⟨Z3085,(R (R Z7123 u74 74) u108 108),Z3085,Z3085⟩⟩,⟨⟨Z707,Z4238,Z707,Z707⟩,⟨Z1509,Z5294,Z1509,Z1509⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6007 u68 68),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3273 63),(R Z7255 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z922,(R (R Z4598 u38 38) u102 102),Z922,Z922⟩,⟨Z1782,(R (R Z5445 u38 38) u102 102),Z1782,Z1782⟩,⟨(R Z2695 u124 124),(R (R Z6740 u68 68) u74 74),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3522,(R (R Z7519 u24 24) u88 88),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u65 Z28 65)⟩,⟨Z974,(R (R Z4730 u124 124) u126 126),Z974,Z974⟩,⟨(R (R Z1868 u68 68) u108 108),(R Z5514 u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2750,(R (R Z6763 u68 68) u82 82),Z2750,Z2750⟩⟩,⟨⟨Z287,Z3742,Z287,Z287⟩,⟨Z1174,(R Z4902 u126 126),Z1174,Z1174⟩,⟨Z2141,(R Z5668 u36 36),Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3911,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,(R Z5206 u124 124),Z1396,Z1396⟩,⟨Z2344,(R (R Z5796 u38 38) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R (R Z7163 u74 74) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4374 u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5336 u90 90),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u49 Z2544 49),(R Z6163 u74 74),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3353,(R (R (R Z7315 u24 24) u88 88) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z3618,(R Z7583 u108 108),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1023,Z4780,Z1023,Z1023⟩,⟨(R Z1922 u102 102),(R (R Z5541 u90 90) u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R Z2803 u102 102) u126 126),(R (R (R Z6796 u24 24) u68 68) u88 88),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z334 79),Z3791,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1274,(R Z5088 u90 90),Z1274,Z1274⟩,⟨Z2159,(R (R Z5716 u36 36) u126 126),Z2159,Z2159⟩,⟨Z2990,(R (R (R Z7048 u74 74) u82 82) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z630 15),Z4026,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1452,Z5241,Z1452,Z1452⟩,⟨Z2375,(R (R (R Z5814 u38 38) u102 102) u124 124),Z2375,Z2375⟩,⟨(R u63 Z3237 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4458,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1645,(R (R Z5382 u38 38) u102 102),Z1645,Z1645⟩,⟨(R u49 Z2598 49),Z6539,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3415,(R (R Z7402 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3663,Z7722,(R Z162 u12 12)⟩,⟨Z1071,(R Z4820 u90 90),Z1071,Z1071⟩,⟨Z2039,(R Z5559 u90 90),Z2039,Z2039⟩,⟨(R u127 Z2849 127),(R (R Z6822 u68 68) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3831,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1303,(R Z5128 u36 36),Z1303,Z1303⟩,⟨Z2212,(R Z5748 u124 124),Z2212,Z2212⟩,⟨(R u63 Z3037 63),(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z684,(R Z4182 u124 124),Z684,Z684⟩,⟨Z1496,(R Z5273 u36 36),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5856 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4522,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1736 u36 36),(R Z5414 u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2665,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2665,Z2665⟩,⟨Z3491,(R (R Z7500 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3699,(R (R Z7823 u104 104) u108 108),(R u65 Z227 65)⟩,⟨Z1110,(R Z4857 u124 124),Z1110,Z1110⟩,⟨Z2110,(R (R Z5618 u38 38) u102 102),Z2110,Z2110⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6882 u68 68),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z476,Z3868,Z476,Z476⟩,⟨Z1363,(R (R Z5157 u38 38) u102 102),Z1363,Z1363⟩,⟨(R Z2265 u12 12),(R (R Z5777 u36 36) u124 124),(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3092,(R (R Z7132 u74 74) u108 108),Z3092,Z3092⟩⟩,⟨⟨Z717,(R Z4250 u126 126),Z717,Z717⟩,⟨Z1513,(R Z5301 u124 124),Z1513,Z1513⟩,⟨(R u49 Z2518 49),(R Z6031 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3300 127),(R (R Z7277 u82 82) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z936,(R (R (R Z4618 u38 38) u102 102) u126 126),Z936,Z936⟩,⟨(R Z1787 u36 36),Z5461,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2699 u124 124),(R (R Z6745 u68 68) u74 74),(R Z2699 u124 124),(R Z2699 u124 124)⟩,⟨Z3528,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,(R (R Z7530 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z950,Z4658,Z950,Z950⟩,⟨Z1798,(R (R Z5476 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u49 Z2707 49),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,(R Z7833 u108 108),(R u65 Z239 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4870 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2121,Z5639,Z2121,Z2121⟩,⟨(R u49 Z2921 49),(R Z6900 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3877,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1371,(R (R Z5162 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2303,(R (R Z5785 u36 36) u126 126),Z2303,Z2303⟩,⟨(R u63 Z3125 63),(R (R Z7147 u74 74) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z722 u74 74),Z4270,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1518,(R (R Z5312 u124 124) u126 126),Z1518,Z1518⟩,⟨(R u113 Z2529 113),(R (R Z6103 u74 74) u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,(R Z7290 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3589,(R (R Z7556 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z985,(R (R Z4759 u38 38) u102 102),Z985,Z985⟩,⟨Z1886,(R Z5521 u90 90),Z1886,Z1886⟩,⟨Z2764,(R Z6776 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R Z297 u102 102),Z3760,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1181,Z5066,Z1181,Z1181⟩,⟨Z2146,(R (R Z5676 u38 38) u102 102),Z2146,Z2146⟩,⟨Z2965,(R (R Z6953 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),Z3959,(R u76 (R (R Z612 u68 68) u74 74) 76),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨Z1405,(R (R Z5225 u36 36) u90 90),Z1405,Z1405⟩,⟨Z2351,(R (R (R Z5801 u38 38) u102 102) u126 126),Z2351,Z2351⟩,⟨Z3196,(R Z7171 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z747 79),(R Z4390 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5354 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6219 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3373,Z7321,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3635,(R Z7626 u108 108),(R u1 Z102 1)⟩,⟨Z1046,(R (R Z4790 u38 38) u102 102),Z1046,Z1046⟩,⟨Z2001,(R (R Z5547 u36 36) u90 90),Z2001,Z2001⟩,⟨(R u63 Z2811 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3810,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z5104 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2179,(R (R Z5721 u38 38) u102 102),Z2179,Z2179⟩,⟨(R (R Z3016 u90 90) u126 126),(R Z7066 u74 74),(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4046 u126 126),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1469,(R (R Z5249 u38 38) u102 102),Z1469,Z1469⟩,⟨(R Z2397 u126 126),(R Z5826 u124 124),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u63 Z3244 63),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4482,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5387 u38 38) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2621 113),Z6619,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3454,(R (R Z7408 u24 24) u88 88),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3680,(R Z7754 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨Z1081,Z4834,Z1081,Z1081⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5571 u90 90) u126 126),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2862,(R Z6837 u68 68),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,(R Z5138 u36 36),Z1308,Z1308⟩,⟨(R Z2236 u108 108),(R (R (R Z5755 u36 36) u38 38) u102 102),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z7100 u74 74) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z692,(R Z4199 u90 90),Z692,Z692⟩,⟨Z1502,(R (R Z5278 u38 38) u102 102),Z1502,Z1502⟩,⟨Z2477,(R Z5870 u126 126),Z2477,Z2477⟩,⟨(R u63 Z3266 63),(R (R Z7231 u82 82) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4546 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1758,(R (R (R Z5422 u38 38) u90 90) u102 102),Z1758,Z1758⟩,⟨Z2680,(R (R Z6733 u68 68) u74 74),Z2680,Z2680⟩,⟨Z3500,(R (R Z7511 u24 24) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R (R Z7538 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z965,Z4694,Z965,Z965⟩,⟨Z1813,(R (R (R Z5480 u38 38) u102 102) u126 126),Z1813,Z1813⟩,⟨(R u113 Z2732 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z258,Z3725,Z7852,Z258⟩,⟨Z1129,(R (R (R Z4875 u38 38) u102 102) u126 126),Z1129,Z1129⟩,⟨Z2134,(R Z5653 u36 36),Z2134,Z2134⟩,⟨(R u49 Z2932 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z524 15),Z3881,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1382,Z5178,Z1382,Z1382⟩,⟨Z2326,(R (R Z5789 u38 38) u102 102),Z2326,Z2326⟩,⟨(R u63 Z3136 63),(R (R (R Z7153 u74 74) u104 104) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4294,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1529,(R Z5327 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2534 113),(R Z6123 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,Z7305,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R Z992 u24 24),(R Z4767 u126 126),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1897,(R Z5525 u90 90),Z1897,Z1897⟩,⟨(R Z2776 u38 38),(R Z6785 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u15 Z305 15),Z3764,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1241,(R Z5072 u126 126),Z1241,Z1241⟩,⟨Z2150,Z5695,Z2150,Z2150⟩,⟨Z2977,(R (R Z6957 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z3994 u90 90),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R Z1418 u12 12),(R Z5229 u90 90),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2358,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2358,Z2358⟩,⟨Z3200,(R Z7175 u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z752 79),Z4422,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1606,(R Z5371 u124 124),Z1606,Z1606⟩,⟨(R u113 Z2569 113),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3392,Z7340,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3642,Z7691,(R u65 Z127 65)⟩,⟨Z1052,(R Z4798 u126 126),Z1052,Z1052⟩,⟨Z2022,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2022,Z2022⟩,⟨(R u63 Z2826 63),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨Z1293,(R Z5109 u90 90),Z1293,Z1293⟩,⟨(R (R Z2186 u74 74) u108 108),(R Z5731 u126 126),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨(R u63 Z3023 63),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4138,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1479,(R (R Z5259 u38 38) u102 102),Z1479,Z1479⟩,⟨Z2401,(R Z5833 u124 124),Z2401,Z2401⟩,⟨(R u127 Z3250 127),(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4502,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5399,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3460,(R (R Z7490 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3688,Z7765,(R u1 Z207 1)⟩,⟨Z1085,(R (R Z4840 u38 38) u102 102),Z1085,Z1085⟩,⟨Z2096,(R (R Z5585 u90 90) u126 126),Z2096,Z2096⟩,⟨(R Z2884 u24 24),(R (R Z6866 u68 68) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1343,(R Z5146 u124 124),Z1343,Z1343⟩,⟨Z2241,(R (R (R (R Z5759 u36 36) u38 38) u102 102) u124 124),Z2241,Z2241⟩,⟨Z3079,(R Z7106 u74 74),Z3079,Z3079⟩⟩,⟨⟨Z697,(R (R Z4218 u38 38) u102 102),Z697,Z697⟩,⟨Z1506,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1506,Z1506⟩,⟨(R (R Z2501 u104 104) u108 108),(R (R Z5959 u68 68) u74 74),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3270 63),(R Z7244 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z888,(R Z4574 u36 36),Z888,Z888⟩,⟨Z1762,(R (R Z5434 u38 38) u102 102),Z1762,Z1762⟩,⟨Z2689,(R (R Z6737 u68 68) u74 74),Z2689,Z2689⟩,⟨Z3514,(R (R Z7516 u24 24) u88 88),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3563,(R (R Z7544 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z970,(R Z4714 u124 124),Z970,Z970⟩,⟨Z1847,(R Z5506 u124 124),Z1847,Z1847⟩,⟨(R u113 Z2743 113),(R (R Z6760 u68 68) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z276,Z3733,Z276,Z276⟩,⟨Z1167,(R Z4899 u124 124),Z1167,Z1167⟩,⟨Z2138,(R Z5661 u124 124),Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R Z6939 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3886,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,Z5197,Z1393,Z1393⟩,⟨Z2338,(R (R Z5793 u38 38) u102 102),Z2338,Z2338⟩,⟨(R u127 Z3163 127),(R (R Z7158 u74 74) u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4308 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R (R Z5331 u38 38) u90 90) u102 102),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2541,(R (R Z6151 u74 74) u108 108),Z2541,Z2541⟩,⟨Z3345,(R (R Z7311 u24 24) u88 88),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7564 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R (R Z1020 u68 68) u82 82),(R Z4774 u36 36),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨(R Z1918 u102 102),(R (R Z5532 u36 36) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2800 u102 102) u126 126),(R (R (R Z6793 u24 24) u68 68) u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨(R u15 Z318 15),Z3773,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1259,(R Z5078 u36 36),Z1259,Z1259⟩,⟨Z2154,(R (R Z5707 u124 124) u126 126),Z2154,Z2154⟩,⟨Z2983,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2983,Z2983⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4014 u38 38) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u76 Z1437 76),Z5236,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2367,(R (R Z5811 u38 38) u102 102),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z7185 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z758,Z4446,Z758,Z758⟩,⟨(R Z1630 u24 24),(R Z5378 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2575 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,(R Z7380 u104 104),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3649,(R Z7714 u104 104),(R Z139 u68 68)⟩,⟨Z1059,(R (R Z4816 u36 36) u90 90),Z1059,Z1059⟩,⟨(R Z2028 u104 104),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2841 127),(R (R Z6813 u68 68) u108 108),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3828,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1297,(R Z5117 u36 36),Z1297,Z1297⟩,⟨Z2193,Z5739,Z2193,Z2193⟩,⟨(R u63 Z3031 63),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z678,Z4158,Z678,Z678⟩,⟨Z1490,(R Z5267 u126 126),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5839,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4518 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5406 u124 124),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2636 113),Z6695,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,(R (R Z7497 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3694,(R (R Z7818 u104 104) u108 108),(R u65 Z221 65)⟩,⟨Z1095,(R Z4847 u124 124),Z1095,Z1095⟩,⟨Z2107,(R Z5606 u124 124),Z2107,Z2107⟩,⟨(R Z2907 u88 88),(R (R Z6877 u68 68) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z3863,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1355,(R Z5153 u36 36),Z1355,Z1355⟩,⟨Z2254,(R (R Z5772 u36 36) u124 124),Z2254,Z2254⟩,⟨Z3086,(R Z7126 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z711,Z4242,Z711,Z711⟩,⟨Z1510,(R Z5296 u124 124),Z1510,Z1510⟩,⟨(R u49 Z2511 49),(R (R Z6011 u68 68) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3274 63),(R Z7256 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z924,(R (R Z4602 u38 38) u102 102),Z924,Z924⟩,⟨Z1783,Z5450,Z1783,Z1783⟩,⟨Z2696,(R (R (R Z6741 u68 68) u74 74) u104 104),Z2696,Z2696⟩,⟨Z3524,(R (R Z7520 u24 24) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3575,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u65 Z29 65)⟩,⟨Z978,Z4751,Z978,Z978⟩,⟨(R (R (R Z1869 u68 68) u104 104) u108 108),(R Z5515 u90 90),(R (R (R Z1869 u68 68) u104 104) u108 108),(R (R (R Z1869 u68 68) u104 104) u108 108)⟩,⟨Z2753,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2753,Z2753⟩⟩,⟨⟨Z290,Z3746,Z290,Z290⟩,⟨(R Z1176 u88 88),(R (R Z4903 u124 124) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2142,(R (R Z5670 u36 36) u124 124),Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z551 79),(R Z3919 u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1398,(R Z5208 u90 90),Z1398,Z1398⟩,⟨Z2345,(R (R Z5797 u38 38) u102 102),Z2345,Z2345⟩,⟨Z3182,(R (R Z7164 u74 74) u108 108),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z743 79),(R Z4378 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5339 u90 90) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2545 49),(R (R (R Z6177 u24 24) u82 82) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3357,(R (R Z7316 u24 24) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,Z7584,(R u1 Z89 1)⟩,⟨Z1025,(R Z4782 u124 124),Z1025,Z1025⟩,⟨Z1977,(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),Z1977,Z1977⟩,⟨(R (R Z2804 u102 102) u126 126),(R (R (R Z6797 u24 24) u68 68) u88 88),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z335 79),Z3792,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,(R (R Z5093 u38 38) u102 102),Z1280,Z1280⟩,⟨Z2162,(R (R Z5717 u38 38) u102 102),Z2162,Z2162⟩,⟨Z2991,(R (R Z7050 u74 74) u82 82),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z631 15),Z4030,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1455,Z5243,Z1455,Z1455⟩,⟨Z2378,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R Z7194 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4462 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1653 u88 88),(R (R Z5383 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),Z6559,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3417,(R (R Z7403 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3665,(R Z7726 u108 108),(R (R Z163 u12 12) u36 36)⟩,⟨Z1072,(R Z4822 u90 90),Z1072,Z1072⟩,⟨Z2040,(R Z5562 u90 90),Z2040,Z2040⟩,⟨(R u127 Z2850 127),(R Z6826 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z3832,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1304,(R (R Z5129 u38 38) u102 102),Z1304,Z1304⟩,⟨Z2214,(R Z5749 u126 126),Z2214,Z2214⟩,⟨(R u127 Z3056 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z688,(R Z4186 u126 126),Z688,Z688⟩,⟨Z1497,(R Z5274 u36 36),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5858 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4530,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z5417 u124 124) u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2670 u36 36),(R Z6720 u68 68),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3493,(R (R Z7502 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3701,(R (R Z7824 u104 104) u108 108),(R u65 Z232 65)⟩,⟨Z1111,(R Z4858 u126 126),Z1111,Z1111⟩,⟨Z2112,(R (R Z5621 u38 38) u102 102),Z2112,Z2112⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6883 u68 68),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z478,Z3873,Z478,Z478⟩,⟨Z1364,(R (R Z5158 u38 38) u102 102),Z1364,Z1364⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5779 u36 36),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3093,(R Z7133 u74 74),Z3093,Z3093⟩⟩,⟨⟨(R Z718 u74 74),(R Z4251 u126 126),(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1514,(R Z5302 u126 126),Z1514,Z1514⟩,⟨(R u49 Z2524 49),(R Z6035 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7278 u82 82) u108 108),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨Z937,Z4630,Z937,Z937⟩,⟨(R Z1788 u36 36),(R (R (R Z5464 u36 36) u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2700,(R (R Z6746 u68 68) u74 74),Z2700,Z2700⟩,⟨Z3531,(R (R (R Z7526 u24 24) u88 88) u108 108),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3542,(R (R (R Z7532 u24 24) u88 88) u104 104),(R u1 Z9 1)⟩,⟨Z960,Z4678,Z960,Z960⟩,⟨Z1799,(R (R Z5477 u38 38) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2719 49),(R (R Z6751 u68 68) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z244,Z3713,(R Z7836 u108 108),Z244⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4872 u38 38) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2130,Z5640,Z2130,Z2130⟩,⟨(R u49 Z2926 49),(R Z6901 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z484,Z3878,Z484,Z484⟩,⟨Z1375,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1375,Z1375⟩,⟨Z2304,(R (R Z5786 u36 36) u124 124),Z2304,Z2304⟩,⟨(R u63 Z3126 63),(R Z7150 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z723 u74 74),(R (R Z4278 u38 38) u102 102),(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1519,(R Z5313 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2530 113),(R Z6107 u74 74),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,(R Z7291 u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3591,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u1 Z37 1)⟩,⟨Z986,Z4764,Z986,Z986⟩,⟨(R Z1892 u38 38),(R (R Z5522 u36 36) u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2768,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z298 u102 102),Z3761,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1235,Z5067,Z1235,Z1235⟩,⟨Z2147,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2147,Z2147⟩,⟨Z2966,(R (R (R Z6954 u24 24) u88 88) u108 108),Z2966,Z2966⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),Z3978,(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨Z1407,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1407,Z1407⟩,⟨Z2352,(R (R Z5802 u38 38) u102 102),Z2352,Z2352⟩,⟨Z3197,(R Z7172 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),(R Z4402 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5363 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6223 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3375,Z7330,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3637,Z7631,(R u1 Z104 1)⟩,⟨Z1048,Z4793,Z1048,Z1048⟩,⟨Z2002,(R (R Z5548 u36 36) u90 90),Z2002,Z2002⟩,⟨(R u63 Z2814 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3811,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R (R Z5105 u36 36) u90 90),Z1287,Z1287⟩,⟨(R Z2183 u108 108),(R (R Z5722 u38 38) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z7068 u24 24) u74 74) u88 88),(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z3017 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u79 Z648 79),Z4122,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1470,Z5252,Z1470,Z1470⟩,⟨(R (R Z2398 u102 102) u126 126),Z5828,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3247 63),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4490,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5388 u38 38) u102 102) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2622 113),(R Z6655 u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3455,(R (R Z7409 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z194,Z3682,Z7755,Z194⟩,⟨Z1082,Z4835,Z1082,Z1082⟩,⟨Z2083,(R Z5573 u90 90),Z2083,Z2083⟩,⟨Z2871,(R Z6848 u68 68),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z424 1),Z3848,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1310,(R (R Z5139 u38 38) u102 102),Z1310,Z1310⟩,⟨(R Z2237 u108 108),(R (R (R Z5756 u36 36) u38 38) u102 102),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3068 u124 124),(R (R Z7102 u74 74) u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z694,Z4202,Z694,Z694⟩,⟨Z1503,(R (R Z5280 u38 38) u102 102),Z1503,Z1503⟩,⟨Z2478,(R (R Z5872 u124 124) u126 126),Z2478,Z2478⟩,⟨(R u63 Z3267 63),(R Z7235 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z875,(R Z4550 u126 126),Z875,Z875⟩,⟨(R Z1759 u102 102),(R Z5425 u90 90),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2683,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),Z2683,Z2683⟩,⟨Z3505,(R (R Z7512 u24 24) u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3559,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u65 Z20 65)⟩,⟨Z966,Z4698,Z966,Z966⟩,⟨Z1814,Z5496,Z1814,Z1814⟩,⟨(R u113 Z2733 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z261,Z3726,Z261,Z261⟩,⟨(R Z1150 u24 24),(R Z4881 u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2135,(R (R Z5654 u38 38) u102 102),Z2135,Z2135⟩,⟨Z2935,Z6917,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z530 15),Z3882,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1388,(R Z5191 u126 126),Z1388,Z1388⟩,⟨Z2327,(R (R Z5790 u38 38) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3137 63),(R (R Z7154 u74 74) u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4298,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1534,(R Z5328 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2536 113),(R Z6135 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3327,(R (R Z7307 u24 24) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R (R Z7561 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1005,(R Z4770 u90 90),Z1005,Z1005⟩,⟨Z1911,(R Z5526 u90 90),Z1911,Z1911⟩,⟨(R Z2778 u38 38),(R (R Z6788 u68 68) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3765,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1254,(R Z5074 u90 90),Z1254,Z1254⟩,⟨Z2151,(R Z5704 u126 126),Z2151,Z2151⟩,⟨Z2978,(R (R Z6958 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),Z3998,(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨Z1425,(R Z5231 u90 90),Z1425,Z1425⟩,⟨Z2360,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2360,Z2360⟩,⟨Z3201,(R Z7176 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),Z4426,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1627 u24 24),(R Z5372 u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2570 113),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3393,Z7350,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3644,(R Z7692 u108 108),(R u65 Z128 65)⟩,⟨Z1053,(R (R Z4804 u38 38) u102 102),Z1053,Z1053⟩,⟨(R Z2024 u104 104),(R (R (R Z5553 u38 38) u90 90) u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2834 127),(R Z6807 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨Z1294,(R Z5111 u90 90),Z1294,Z1294⟩,⟨(R (R Z2188 u74 74) u108 108),Z5734,(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4142,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1480,Z5261,Z1480,Z1480⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5834 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4506 u124 124),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5401 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2633 113),(R Z6675 u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3462,(R (R Z7491 u24 24) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3690,Z7766,(R u1 Z211 1)⟩,⟨Z1086,Z4843,Z1086,Z1086⟩,⟨Z2099,Z5595,Z2099,Z2099⟩,⟨Z2886,(R (R Z6868 u68 68) u104 104),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z447 65),Z3859,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1349,(R Z5147 u126 126),Z1349,Z1349⟩,⟨Z2243,(R (R (R (R Z5760 u36 36) u38 38) u102 102) u126 126),Z2243,Z2243⟩,⟨Z3080,(R Z7118 u74 74),Z3080,Z3080⟩⟩,⟨⟨Z705,Z4230,Z705,Z705⟩,⟨Z1507,(R (R (R Z5284 u38 38) u102 102) u126 126),Z1507,Z1507⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z5963 u68 68) u82 82),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3271 63),(R Z7245 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z889,(R (R Z4590 u38 38) u102 102),Z889,Z889⟩,⟨(R Z1763 u102 102),Z5439,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2692,(R (R Z6738 u68 68) u74 74),Z2692,Z2692⟩,⟨Z3517,(R (R (R Z7517 u24 24) u88 88) u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3566,(R (R Z7545 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z972,(R Z4718 u126 126),Z972,Z972⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5509 u90 90),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u113 Z2744 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z281,Z3735,Z281,Z281⟩,⟨Z1168,(R Z4900 u126 126),Z1168,Z1168⟩,⟨Z2139,(R Z5662 u126 126),Z2139,Z2139⟩,⟨(R u113 Z2947 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3895,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5198 u36 36),Z1394,Z1394⟩,⟨Z2342,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2342,Z2342⟩,⟨(R u127 Z3164 127),(R Z7159 u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4310 u126 126),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5333 u90 90),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2542 49),(R Z6155 u74 74),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3351,(R (R (R Z7313 u24 24) u88 88) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3616,(R (R Z7565 u24 24) u88 88),(R u1 Z45 1)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4775 u38 38) u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1919 u102 102),(R (R (R Z5533 u38 38) u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2801 u126 126),(R (R (R Z6794 u24 24) u68 68) u88 88),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1260,(R (R Z5079 u38 38) u102 102),Z1260,Z1260⟩,⟨Z2155,(R (R (R Z5708 u36 36) u38 38) u102 102),Z2155,Z2155⟩,⟨Z2984,(R (R Z7040 u74 74) u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z621 15),Z4018,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5237 u36 36),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R Z2369 u38 38),(R (R (R Z5812 u38 38) u102 102) u124 124),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3234 63),(R Z7186 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4450,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),(R (R Z5380 u36 36) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R Z6395 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3408,(R (R Z7400 u24 24) u88 88),Z3408,Z3408⟩⟩⟩,⟨⟨⟨Z147,Z3651,(R Z7715 u104 104),Z147⟩,⟨Z1064,(R (R (R Z4817 u38 38) u90 90) u102 102),Z1064,Z1064⟩,⟨Z2029,(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),Z2029,Z2029⟩,⟨(R u127 Z2846 127),(R Z6816 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3829,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1298,(R (R Z5118 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2197,Z5743,Z2197,Z2197⟩,⟨(R u63 Z3035 63),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z680,Z4170,Z680,Z680⟩,⟨Z1494,(R (R (R Z5268 u36 36) u38 38) u102 102),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5853,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z811,(R (R Z4519 u38 38) u102 102),Z811,Z811⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5407 u126 126),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2647,(R (R Z6713 u68 68) u74 74),Z2647,Z2647⟩,⟨Z3488,(R (R Z7498 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3696,(R Z7819 u104 104),(R u65 Z225 65)⟩,⟨Z1096,(R (R Z4850 u38 38) u102 102),Z1096,Z1096⟩,⟨Z2108,(R (R (R Z5608 u36 36) u38 38) u102 102),Z2108,Z2108⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6878 u68 68),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R Z455 u74 74),Z3864,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1356,(R (R Z5155 u36 36) u124 124),Z1356,Z1356⟩,⟨(R Z2263 u36 36),(R (R Z5773 u36 36) u126 126),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3087,(R Z7127 u74 74),Z3087,Z3087⟩⟩,⟨⟨Z712,(R Z4246 u124 124),Z712,Z712⟩,⟨Z1511,(R Z5297 u126 126),Z1511,Z1511⟩,⟨(R u49 Z2514 49),(R Z6015 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3298 127),(R (R Z7274 u82 82) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z927,(R (R Z4606 u38 38) u102 102),Z927,Z927⟩,⟨Z1785,(R (R Z5455 u38 38) u102 102),Z1785,Z1785⟩,⟨(R Z2697 u124 124),(R (R (R Z6743 u68 68) u74 74) u108 108),(R Z2697 u124 124),(R Z2697 u124 124)⟩,⟨Z3525,(R (R Z7521 u24 24) u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3578,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u65 Z31 65)⟩,⟨Z979,(R Z4754 u90 90),Z979,Z979⟩,⟨(R (R (R Z1870 u68 68) u104 104) u108 108),(R Z5517 u90 90),(R (R (R Z1870 u68 68) u104 104) u108 108),(R (R (R Z1870 u68 68) u104 104) u108 108)⟩,⟨Z2755,(R Z6767 u68 68),Z2755,Z2755⟩⟩,⟨⟨Z294,Z3756,Z294,Z294⟩,⟨(R Z1177 u88 88),(R Z5059 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2143,(R (R Z5671 u36 36) u126 126),Z2143,Z2143⟩,⟨(R u113 Z2956 113),(R (R Z6950 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3927,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,(R Z5212 u36 36),Z1399,Z1399⟩,⟨Z2347,(R (R Z5798 u38 38) u102 102),Z2347,Z2347⟩,⟨Z3185,(R (R Z7165 u74 74) u108 108),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4385 u38 38) u90 90) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5341,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6203 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3359,(R (R Z7317 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7587,(R u1 Z90 1)⟩,⟨Z1037,(R Z4783 u126 126),Z1037,Z1037⟩,⟨Z1978,(R (R Z5543 u36 36) u90 90),Z1978,Z1978⟩,⟨(R (R Z2805 u102 102) u126 126),(R (R (R Z6798 u24 24) u68 68) u88 88),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u79 Z340 79),Z3794,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R Z5101 u126 126),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2167,(R (R Z5718 u38 38) u102 102),Z2167,Z2167⟩,⟨(R (R Z3012 u124 124) u126 126),(R (R Z7051 u74 74) u82 82),(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4034,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1456,(R Z5245 u124 124),Z1456,Z1456⟩,⟨Z2381,(R (R (R (R Z5816 u38 38) u102 102) u124 124) u126 126),Z2381,Z2381⟩,⟨(R u63 Z3239 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4466 u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1655,(R (R Z5384 u38 38) u102 102),Z1655,Z1655⟩,⟨(R u49 Z2609 49),Z6563,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3418,(R (R (R Z7404 u24 24) u88 88) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3666,Z7727,(R Z164 u36 36)⟩,⟨Z1074,(R (R Z4825 u90 90) u126 126),Z1074,Z1074⟩,⟨Z2050,(R (R Z5565 u90 90) u126 126),Z2050,Z2050⟩,⟨(R u127 Z2852 127),(R Z6831 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z3837,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1305,Z5134,Z1305,Z1305⟩,⟨Z2229,(R (R Z5752 u124 124) u126 126),Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z689,Z4190,Z689,Z689⟩,⟨Z1499,(R (R Z5275 u36 36) u124 124),Z1499,Z1499⟩,⟨Z2454,(R Z5860 u124 124),Z2454,Z2454⟩,⟨(R u127 Z3263 127),(R Z7224 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4534,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1752,(R Z5419 u90 90),Z1752,Z1752⟩,⟨(R Z2671 u36 36),(R Z6727 u68 68),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3495,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3703,(R (R Z7826 u104 104) u108 108),(R u65 Z233 65)⟩,⟨Z1112,(R (R (R Z4859 u36 36) u38 38) u102 102),Z1112,Z1112⟩,⟨Z2115,(R (R (R Z5623 u38 38) u102 102) u124 124),Z2115,Z2115⟩,⟨(R u49 Z2914 49),(R (R Z6884 u74 74) u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z480 u12 12),Z3874,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1366,(R (R Z5159 u38 38) u102 102),Z1366,Z1366⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5780 u36 36),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3094,(R Z7136 u74 74),Z3094,Z3094⟩⟩,⟨⟨(R Z719 u74 74),(R Z4258 u90 90),(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1515,Z5307,Z1515,Z1515⟩,⟨(R u113 Z2525 113),(R (R Z6045 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,(R Z7282 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z940,Z4634,Z940,Z940⟩,⟨(R Z1789 u36 36),(R (R Z5473 u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2701 49),(R (R Z6747 u68 68) u74 74),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3536,(R (R Z7527 u24 24) u88 88),Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27408 ok27408)
