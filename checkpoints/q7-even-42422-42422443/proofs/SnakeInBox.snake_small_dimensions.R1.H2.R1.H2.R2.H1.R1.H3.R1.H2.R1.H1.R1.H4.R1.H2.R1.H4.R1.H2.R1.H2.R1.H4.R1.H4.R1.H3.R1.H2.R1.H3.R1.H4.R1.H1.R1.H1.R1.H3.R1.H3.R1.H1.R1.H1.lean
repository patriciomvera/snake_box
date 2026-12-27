import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s32069 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490077) (lf 115462277578826) (lf 155653)) (node (lf 51129505521677) (lf 109960827043856) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564859) (lf 1044940126306500620) (lf 1564859) (lf 1564859)) (node (lf 134155989721284) (lf 9002776796880513089548) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 9740205143286557491204) (lf 3260747) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953329821) (lf 138548935098396) (lf 12953329821) (lf 12953329821)) (node (lf 15638012103) (lf 860288695038050342) (lf 15638012103) (lf 15638012103)) (node (lf 202318730371182) (lf 846777894947979284) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 13892706439) (lf 3408255) (lf 13892706439) (lf 13892706439)) (node (lf 11745419407) (lf 131953610063926) (lf 11745419407) (lf 11745419407)) (node (lf 47834460741651) (lf 945863680263340100) (lf 47834460741651) (lf 47834460741651)) (node (lf 13872528070710259515448) (lf 13288128548) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85772108734596) (lf 1135014320695902262) (lf 85772108734596) (lf 85772108734596)) (node (lf 9076653869361651925142) (lf 16912449620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 138003407855819) (lf 747672307484622856) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 134152364916786) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1597579) (lf 3326247) (lf 1597579) (lf 1597579)) (node (lf 121506840682645) (lf 95667712540696) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 828743701672427540) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1098981672567603212) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2885787659) (lf 3490135) (lf 2885787659) (lf 2885787659)) (node (lf 10847144912193109418018) (lf 138550143057966) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 58829979639883) (lf 1004410480452206634) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662547) (lf 8117450179329202356244) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731940489) (lf 9664225296) (lf 9731940489) (lf 9731940489)) (node (lf 32439284441139) (lf 113262583201856) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 14966898758) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 101166210285606) (lf 2056315) (lf 2056315))) (node (node (lf 7896026202252887867526) (lf 1597516) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526455) (lf 860264503768612872) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556749) (lf 8560117987306438590472) (lf 68725718556749) (lf 68725718556749)) (node (lf 8658067521) (lf 9003002001051137835064) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 270351) (lf 105563317338136) (lf 270351) (lf 270351)) (node (lf 125357748953282) (lf 1044916484390510612) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712081641) (lf 134149814779916) (lf 16712081641) (lf 16712081641))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 1908921) (lf 12885426228) (lf 1908921) (lf 1908921)) (node (lf 51132458688525) (lf 1044932977064927282) (lf 51132458688525) (lf 51132458688525)) (node (lf 112434528969722038816768052) (lf 9003001981259928535060) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10403094675) (lf 13087506460) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273685835922) (lf 8043744296414825070664) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134471) (lf 1099000918718709842) (lf 14430134471) (lf 14430134471)) (node (lf 68727732084829) (lf 7748461266753439596586) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 10268893321) (lf 14362894422) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751532957909018) (lf 945860934235734024) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827023) (lf 115457848393736) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 14094401618) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 1269903) (lf 10469408796) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 122608834625572) (lf 118211393151111) (lf 118211393151111)) (node (lf 7584211023) (lf 91269397528596) (lf 7584211023) (lf 7584211023))) (node (node (lf 79174300680324) (lf 3424633) (lf 79174300680324) (lf 79174300680324)) (node (lf 1053937981793255562) (lf 102266795671606) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 12819300408) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130803) (lf 990893079265738788) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801155093) (lf 119859854393396) (lf 46732801155093) (lf 46732801155093)) (node (lf 30239992635415) (lf 14630469708) (lf 30239992635415) (lf 30239992635415)) (node (lf 136353804779672) (lf 630578717038575624) (lf 136353804779672) (lf 136353804779672)) (node (lf 1153060609606975676) (lf 882808893003563058) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959644179) (lf 702640710196887568) (lf 3959644179) (lf 3959644179)) (node (lf 106115557187741) (lf 860278797688422412) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990891) (lf 9002677717688710758412) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 115461874925636) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 134153975529546) (lf 77978150488493595035746308)) (node (lf 10478164982626875818004) (lf 1116971880478769168) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1441187619047669792) (lf 14966423564) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 7047274567) (lf 97865930522636) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 3359055) (lf 10268778631) (lf 10268778631)) (node (lf 1335331) (lf 11677368366) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 891817740720455718) (lf 15638012101) (lf 15638012101)) (node (lf 1974511) (lf 101165002326036) (lf 1974511) (lf 1974511))) (node (node (lf 9346855575561) (lf 3539327) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 900822185156345914) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 1044942878508122180) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905775554745) (lf 990907372917112868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (node (lf 35737953558581) (lf 138552827412566) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675210) (lf 990866690986508296) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056431) (lf 7305793459875714990136) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1089541) (lf 3359023) (lf 1089541) (lf 1089541)) (node (lf 103914386137229) (lf 900803493190074392) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 882786897200971796) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 8560172032700990390284) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033385995) (lf 3318163) (lf 5033385995) (lf 5033385995)) (node (lf 11745419399) (lf 900819985864507444) (lf 11745419399) (lf 11745419399)) (node (lf 99739700883462732043010058) (lf 11409285162) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846315731) (lf 8117459186528457113620) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 819744752580083736) (lf 10805715081) (lf 10805715081)) (node (lf 32439284424723) (lf 119859653066816) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045637) (lf 13556768842) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255135803) (lf 9002893904764476096550) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143619751945) (lf 13825761358) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711622839) (lf 666607518017028104) (lf 16711622839) (lf 16711622839)) (node (lf 139103053766813) (lf 990895281242079240) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050873) (lf 909834889485434948) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 13221666949) (lf 13221666949)) (node (lf 778267) (lf 109961363914776) (lf 778267) (lf 778267)) (node (lf 125357547602052) (lf 14966489108) (lf 125357547602052) (lf 125357547602052)) (node (lf 7449960523) (lf 103364025417748) (lf 7449960523) (lf 7449960523))) (node (node (lf 42333143932939) (lf 3457393) (lf 42333143932939) (lf 42333143932939)) (node (lf 1400875) (lf 13422362676) (lf 1400875) (lf 1400875)) (node (lf 1495245658989821964) (lf 1098983324385181746) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 139104933028069) (lf 11140382756) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14161207443) (lf 927848737299611694) (lf 14161207443) (lf 14161207443)) (node (lf 29140480991253) (lf 136352864600136) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430036119) (lf 14764728412) (lf 14430036119) (lf 14430036119)) (node (lf 14020102025499227619420) (lf 12617859114) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10805780629) (lf 1135026963804553306) (lf 10805780629) (lf 10805780629)) (node (lf 138001394393267) (lf 1044940126038065160) (lf 138001394393267) (lf 138001394393267)) (node (lf 942183) (lf 9003001974662858768392) (lf 942183) (lf 942183)) (node (lf 3326211) (lf 1098999267974873180) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3547567) (lf 13355901063) (lf 13355901063)) (node (lf 1564823) (lf 900805692481929244) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 122609640030244) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194343) (lf 8560054943508725055508) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 164929563033612) (lf 105565330604086) (lf 164929563033612) (lf 164929563033612)) (node (lf 13893181585) (lf 1099000916973879352) (lf 13893181585) (lf 13893181585)) (node (lf 16577880279) (lf 111063291478052) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980732527781374738436) (lf 1597492) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104730989123407757334) (lf 1135043453861691468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 8559919828922833928200) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 12617924658) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 85771570872336) (lf 10537361547) (lf 10537361547)) (node (lf 105565801365660) (lf 1004403881369075724) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990819) (lf 828739301008506892) (lf 1990819) (lf 1990819)) (node (lf 3195157) (lf 9003002007648207601732) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 9003056058540317540434) (lf 1335429)) (node (lf 86322065875085) (lf 119856431841296) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953559225) (lf 860278798225293332) (lf 12953559225) (lf 12953559225)) (node (lf 16577798375) (lf 7305739392490930634764) (lf 16577798375) (lf 16577798375))) (node (node (lf 10268778629) (lf 3162451) (lf 10268778629) (lf 10268778629)) (node (lf 1368227) (lf 900815588086579246) (lf 1368227) (lf 1368227)) (node (lf 1908937) (lf 1044940128051331110) (lf 1908937) (lf 1908937)) (node (lf 1990771) (lf 945859285773598740) (lf 1990771) (lf 1990771))) (node (node (lf 1224996691971784712) (lf 878301992559493136) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1433745) (lf 12482936890) (lf 1433745) (lf 1433745)) (node (lf 133605361344659) (lf 14966882372) (lf 133605361344659) (lf 133605361344659)) (node (lf 17249018101) (lf 1098999263142838308) (lf 17249018101) (lf 17249018101))) (node (node (lf 10268893319) (lf 13087801408) (lf 10268893319) (lf 10268893319)) (node (lf 66524816023607) (lf 138555109113976) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 6272640657369000624136) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 107764488110136) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 4630585349) (lf 4630585349)) (node (lf 6936696433977169445004) (lf 7084369463003828371480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 909832138022010900) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 108861046964236) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3228003) (lf 11476770955) (lf 11476770955)) (node (lf 15503515783) (lf 1135007169977434164) (lf 15503515783) (lf 15503515783)) (node (lf 120410416439435) (lf 882810542271004722) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727597867123) (lf 111060607123476) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1543675923) (lf 13087473688) (lf 1543675923) (lf 1543675923)) (node (lf 92487031301390908245950482) (lf 109956800544840) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12544308438262509879364) (lf 990907373118521426) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980598971) (lf 9002956955159259398182) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 688163) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 136902151184537) (lf 860278797419986952) (lf 136902151184537) (lf 136902151184537)) (node (lf 138553297944732) (lf 8117450172732132589576) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018049) (lf 13154877508) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3391803) (lf 2617319431) (lf 2617319431)) (node (lf 778255) (lf 113259898847256) (lf 778255) (lf 778255)) (node (lf 98531217821735768226848834) (lf 122606686879780) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 945837291111481364) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167521805) (lf 3178869) (lf 5167521805) (lf 5167521805)) (node (lf 7181131819) (lf 13825065012) (lf 7181131819) (lf 7181131819)) (node (lf 12322920488879339945998) (lf 882806688410271800) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 136355885498596) (lf 103366038798372) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7748434236364146507923) (lf 1135014320159031342) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 1117005965339246668) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 15570821224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245789) (lf 120957688315946) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12416458905) (lf 16644333688) (lf 12416458905) (lf 12416458905)) (node (lf 138001260109995) (lf 14966390792) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925349) (lf 666609713080860684) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 108864805060676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13745036271623) (lf 3293509) (lf 13745036271623) (lf 13745036271623)) (node (lf 2214830105) (lf 85767544733724) (lf 2214830105) (lf 2214830105)) (node (lf 40136939708425) (lf 127550328922148) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943791) (lf 846774596413046804) (lf 16040943791) (lf 16040943791))) (node (node (lf 5301739535) (lf 3391869) (lf 5301739535) (lf 5301739535)) (node (lf 1433647) (lf 100061195894838) (lf 1433647) (lf 1433647)) (node (lf 13826064528) (lf 122609640898642) (lf 13826064528) (lf 13826064528)) (node (lf 16577650871) (lf 134153036005412) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840616371656237060) (lf 878304194132918326) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107859607) (lf 131955220676686) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626072694811) (lf 6567707497755597504520) (lf 67626072694811) (lf 67626072694811)) (node (lf 1007727) (lf 9002893911361545863218) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 79169937899536) (lf 14698111123) (lf 14698111123)) (node (lf 138551150198940) (lf 1004410478438940684) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 990868890009763852) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 111063962566726) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3326245) (lf 134155988795496) (lf 1335431)) (node (lf 121506572230797) (lf 7379400274593406222360) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526433) (lf 860285395295158292) (lf 12953526433) (lf 12953526433)) (node (lf 16040911015) (lf 882808890453426188) (lf 16040911015) (lf 16040911015))) (node (node (lf 13490069641) (lf 3342675) (lf 13490069641) (lf 13490069641)) (node (lf 10773348927598900822020) (lf 113261375242286) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1663051) (lf 1098983323579875366) (lf 1663051) (lf 1663051)) (node (lf 8255332435) (lf 1098981673104474132) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956873) (lf 981874338628845584) (lf 9731956873) (lf 9731956873)) (node (lf 1974465) (lf 109964048269376) (lf 1974465) (lf 1974465)) (node (lf 1089990970752647314) (lf 1004418178912763974) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 17249018089) (lf 7231889380094826070054) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429642899) (lf 13086916684) (lf 14429642899) (lf 14429642899)) (node (lf 66524279119897) (lf 105014501302310) (lf 66524279119897) (lf 66524279119897)) (node (lf 51133398294557) (lf 97865662087176) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445859000902036996286) (lf 8117513249515194957880) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483200005) (lf 3375413) (lf 2483200005) (lf 2483200005)) (node (lf 8117414155484147122316) (lf 7084387477402337886232) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97926681079912863791333380) (lf 990896931314827284) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136905372803303) (lf 9002956940865608237068) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3178857) (lf 11476885643) (lf 11476885643)) (node (lf 1908903) (lf 12482723892) (lf 1908903) (lf 1908903)) (node (lf 1053962173196812426) (lf 945860937054306354) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528305913909) (lf 115458653700116) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 3422773267) (lf 107212853313564) (lf 3422773267) (lf 3422773267)) (node (lf 837769598262853778) (lf 927851480038883400) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 47834326425623) (lf 14094426194) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250171) (lf 7231925411090868355114) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 138549404860500) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 32439015923739) (lf 122608164077576) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 108860778528776) (lf 778327) (lf 778327)) (node (lf 3187075) (lf 13289095238) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4765048839) (lf 3522875) (lf 4765048839) (lf 4765048839)) (node (lf 1319055) (lf 136349643374616) (lf 1319055) (lf 1319055)) (node (lf 98531217821735768159698950) (lf 14966816804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498567338) (lf 1098959680723779604) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 86321394720907) (lf 3342709) (lf 86321394720907) (lf 86321394720907)) (node (lf 129205167055019) (lf 14630469684) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893197967) (lf 945860937456959544) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 990889780730806308) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122323) (lf 109964249595956) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 136347495596108) (lf 1499191) (lf 1499191)) (node (lf 16711753881) (lf 16376127604) (lf 16711753881) (lf 16711753881)) (node (lf 141304224719037) (lf 846777896961245234) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1946378259) (lf 5756068777307456864272) (lf 1946378259) (lf 1946378259)) (node (lf 9224227824150620029098) (lf 666609717040283660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925351) (lf 7748299120674179547148) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 111063828348996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 40133852274697) (lf 3293511) (lf 40133852274697) (lf 40133852274697)) (node (lf 4362346521) (lf 117658213859356) (lf 4362346521) (lf 4362346521)) (node (lf 13490512069) (lf 1826852) (lf 13490512069) (lf 13490512069)) (node (lf 8855513644349823500462) (lf 8117369114535909539860) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892722831) (lf 3506557) (lf 13892722831) (lf 13892722831)) (node (lf 11142328850567594819598) (lf 12214501430) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16107765904) (lf 134155385405556) (lf 16107765904) (lf 16107765904)) (node (lf 70926621122665) (lf 1044942872669356068) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 702645114753925252) (lf 107214598209590) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968418967) (lf 14630469716) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139091) (lf 8117233999950018412552) (lf 138003542139091) (lf 138003542139091)) (node (lf 909407) (lf 9002956961756329164850) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 100065222246416) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516155) (lf 945860934504169484) (lf 516155) (lf 516155)) (node (lf 6778560549) (lf 846767998806310924) (lf 6778560549) (lf 6778560549)) (node (lf 3375389) (lf 127556637229126) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155655) (lf 3522845) (lf 120959835799626) (lf 155655)) (node (lf 51129237020685) (lf 9150485859658302554128) (lf 51129237020685) (lf 51129237020685)) (node (lf 1564855) (lf 1044912086343999500) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 6789203536828359393292) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143287027277828) (lf 3293515) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 10805780625) (lf 819750793317351470) (lf 10805780625) (lf 10805780625)) (node (lf 13490512009) (lf 105015978278950) (lf 13490512009) (lf 13490512009)) (node (lf 1657395039200723048) (lf 7231952420594004721684) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892968591) (lf 3441023) (lf 13892968591) (lf 13892968591)) (node (lf 16040452263) (lf 136351656640566) (lf 16040452263) (lf 16040452263)) (node (lf 50033483997203) (lf 1004418178778546244) (lf 50033483997203) (lf 50033483997203)) (node (lf 13872528070710259417144) (lf 1098987168514752548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1237015) (lf 864793393975787578) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 119861129461846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 120410684874907) (lf 801715503818375176) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 990895284463304760) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1335443) (lf 3375405) (lf 1335443) (lf 1335443)) (node (lf 103914654638221) (lf 819738698689445912) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 1004403881905946644) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 7305793435686459179020) (lf 1908841) (lf 1908841))) (node (node (lf 5033271307) (lf 3391835) (lf 5033271307) (lf 5033271307)) (node (lf 10847144907794593103878) (lf 9298276001523035996206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081278475) (lf 990896932791222314) (lf 50033081278475) (lf 50033081278475)) (node (lf 16443662515) (lf 8560172037099036901396) (lf 16443662515) (lf 16443662515))) (node (node (lf 10805715085) (lf 13087408144) (lf 10805715085) (lf 10805715085)) (node (lf 30240126951443) (lf 12885590080) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135158341) (lf 1099000917913403462) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615707) (lf 12617826342) (lf 8389615707) (lf 8389615707))) (node (node (lf 1253401) (lf 138551552344140) (lf 1253401) (lf 1253401)) (node (lf 106115288719513) (lf 630578720997998600) (lf 106115288719513) (lf 106115288719513)) (node (lf 51132995575837) (lf 101164197019656) (lf 51132995575837) (lf 51132995575837)) (node (lf 8658034801) (lf 127555697705016) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 13221568645) (lf 13221568645)) (node (lf 778273) (lf 9150449835259330035736) (lf 778273) (lf 778273)) (node (lf 109964384813188) (lf 9932627988) (lf 109964384813188) (lf 109964384813188)) (node (lf 16712016073) (lf 765693303332306964) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140957195) (lf 3375473) (lf 1140957195) (lf 1140957195)) (node (lf 1908873) (lf 1116998268757737524) (lf 1908873) (lf 1908873)) (node (lf 51132458639373) (lf 12819251250) (lf 51132458639373) (lf 51132458639373)) (node (lf 112434676543674628493180980) (lf 127553281785876) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013707411) (lf 1135014318951071772) (lf 12013707411) (lf 12013707411)) (node (lf 31339638579237) (lf 117661166649416) (lf 31339638579237) (lf 31339638579237)) (node (lf 16577650899) (lf 1044956072647655516) (lf 16577650899) (lf 16577650899)) (node (lf 70926889558109) (lf 101166478721066) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 12416393367) (lf 1135024766928781398) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 1004418174752014344) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 843877) (lf 9002956938666584981512) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 1098993770416734290) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3473729) (lf 11208351879) (lf 11208351879)) (node (lf 1564827) (lf 100066027552796) (lf 1564827) (lf 1564827)) (node (lf 8486466157489772093634) (lf 122609103093796) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584210991) (lf 9002758786880050085908) (lf 7584210991) (lf 7584210991))) (node (node (lf 85771571798154) (lf 3449251) (lf 85771571798154) (lf 85771571798154)) (node (lf 1053944578863022218) (lf 7379562420672666271798) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 12348809272) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130791) (lf 12348489764) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190509573) (lf 426019) (lf 46731190509573) (lf 46731190509573)) (node (lf 65424633258023) (lf 16107044940) (lf 65424633258023) (lf 65424633258023)) (node (lf 136353804779672) (lf 846753704886501384) (lf 136353804779672) (lf 136353804779672)) (node (lf 1153060609606779068) (lf 909830490767835186) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107389979) (lf 7084252365015470014480) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472891) (lf 860280996711710732) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925315) (lf 747674506507878412) (lf 1925315) (lf 1925315)) (node (lf 3490065) (lf 9002956971651933814852) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3473695) (lf 8560280157574954451026) (lf 1106053)) (node (lf 10478164982626875817996) (lf 113259361976336) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1441222253865320504) (lf 1098983321835044876) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7047274535) (lf 9002812825677532119052) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490004103) (lf 3408207) (lf 13490004103) (lf 13490004103)) (node (lf 303139) (lf 100067235512366) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 945860936248999974) (lf 13490495625) (lf 13490495625)) (node (lf 17248952553) (lf 9002839851673342902292) (lf 17248952553) (lf 17248952553))) (node (node (lf 18143082815497) (lf 1335363) (lf 18143082815497) (lf 18143082815497)) (node (lf 131403384971407) (lf 102260219150394) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 1044942872669577284) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130793) (lf 14093533220) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838659603) (lf 1135014320964337722) (lf 5838659603) (lf 5838659603)) (node (lf 31339772813337) (lf 138553095848026) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 1044909887320260616) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056415) (lf 7748515317645549535288) (lf 2056415) (lf 2056415)))) (node (node (node (lf 872488965) (lf 3408175) (lf 872488965) (lf 872488965)) (node (lf 121506572181645) (lf 83567984410648) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 1004410478975811604) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 107761535320076) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5033517067) (lf 3514795) (lf 5033517067) (lf 5033517067)) (node (lf 15503581351) (lf 100061195714612) (lf 15503581351) (lf 15503581351)) (node (lf 99740291233316286277107722) (lf 14966669354) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846315699) (lf 8560181044298291658772) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187977) (lf 864780748853870616) (lf 1187977) (lf 1187977)) (node (lf 63225878470707) (lf 131954281152576) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995510293) (lf 14966931530) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 8117459196424061763622) (lf 16980599027) (lf 16980599027))) (node (node (lf 31338296188949) (lf 13825065027) (lf 31338296188949) (lf 31338296188949)) (node (lf 136901614297241) (lf 1004384089891045384) (lf 136901614297241) (lf 136901614297241)) (node (lf 16913244378) (lf 1044938476770623496) (lf 16913244378) (lf 16913244378)) (node (lf 17249050865) (lf 945863686504464452) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 882786900221427845) (lf 3211577) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 188431) (lf 83568521478168) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 1098983322371915796) (lf 1630279) (lf 1630279)) (node (lf 8255266891) (lf 882786895388770324) (lf 8255266891) (lf 8255266891))) (node (node (lf 1140957189) (lf 3482023) (lf 1140957189) (lf 1140957189)) (node (lf 3959808043) (lf 5637767220) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 1099000916571226162) (lf 1695823) (lf 1695823)) (node (lf 1135043461982863588) (lf 801734195516096548) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013756563) (lf 107214061338670) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412517) (lf 138551887888456) (lf 64324987412517) (lf 64324987412517)) (node (lf 16577650839) (lf 14967079004) (lf 16577650839) (lf 16577650839)) (node (lf 1711438235534573660) (lf 107763548586026) (lf 1711438235534573660) (lf 1711438235534573660))) (node (node (lf 10268876937) (lf 1135026965952036954) (lf 10268876937) (lf 10268876937)) (node (lf 103916399583387) (lf 1044909887320743944) (lf 103916399583387) (lf 103916399583387)) (node (lf 942187) (lf 127552476479496) (lf 942187) (lf 942187)) (node (lf 3350935) (lf 15570796648) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3178821) (lf 13356032135) (lf 13356032135)) (node (lf 1826967) (lf 900805693018800156) (lf 1826967) (lf 1826967)) (node (lf 8486466157489704943750) (lf 120952655151140) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194319) (lf 93468420816916) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140973579) (lf 3187075) (lf 1140973579) (lf 1140973579)) (node (lf 20133003300) (lf 9150449851752004452406) (lf 20133003300) (lf 20133003300)) (node (lf 16174932113) (lf 107764756766788) (lf 16174932113) (lf 16174932113)) (node (lf 16577880247) (lf 120958896275492) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371656237074) (lf 131954482479156) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 101717107957927) (lf 13825114190) (lf 101717107957927) (lf 101717107957927)) (node (lf 67626206978123) (lf 76974940848136) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 1098981675117740082) (lf 1056879) (lf 1056879))) (node (node (lf 12550643867) (lf 95667175669776) (lf 12550643867) (lf 12550643867)) (node (lf 138551351550138) (lf 105015978065932) (lf 138551351550138) (lf 138551351550138)) (node (lf 8929278100447367282850) (lf 103363488546828) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 127556503011396) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 134154512400466) (lf 1597573)) (node (lf 103914386186389) (lf 131951059927056) (lf 103914386186389) (lf 103914386186389)) (node (lf 141300197728441) (lf 747678908379611156) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257863) (lf 8560117989505461846028) (lf 15638257863) (lf 15638257863))) (node (node (lf 13490004101) (lf 3195219) (lf 13490004101) (lf 13490004101)) (node (lf 1400995) (lf 109962840309806) (lf 1400995) (lf 1400995)) (node (lf 1646729) (lf 1044926379995160614) (lf 1646729) (lf 1646729)) (node (lf 7852679251) (lf 990895282047385620) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971768328) (lf 878304191582781456) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 1974447) (lf 131953878499386) (lf 1974447) (lf 1974447)) (node (lf 1089990970954113218) (lf 1098986074036666436) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956283577) (lf 15570108452) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282175639) (lf 1116998271643877440) (lf 12282175639) (lf 12282175639)) (node (lf 66524279136281) (lf 105012756471820) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 6567806576947399835656) (lf 1810525) (lf 1810525)) (node (lf 2023615) (lf 9002893914660080746552) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1409392645) (lf 3522863) (lf 1409392645) (lf 1409392645)) (node (lf 8117288054694580748428) (lf 819738700165857304) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 46734412161093) (lf 1004413777510744084) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196222757368004680) (lf 111060070252556) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13624254603) (lf 3260771) (lf 13624254603) (lf 13624254603)) (node (lf 8486322024707295297670) (lf 864793387331960884) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 882803389875388466) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68727329415221) (lf 9002920916466635718676) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1812111379) (lf 1116982327987077144) (lf 1812111379) (lf 1812111379)) (node (lf 92487031319405306755432466) (lf 981894675969966152) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 12544308438262509764628) (lf 1004423677276291154) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16846315739) (lf 9003001991155533185062) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 1335380) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 860280996443275272) (lf 16711622809) (lf 16711622809)) (node (lf 16913244316) (lf 107761266884616) (lf 16913244316) (lf 16913244316)) (node (lf 17248952513) (lf 1098986073835339844) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4764803079) (lf 3440955) (lf 4764803079) (lf 4764803079)) (node (lf 86441664369572614215221262) (lf 10201235480) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 98530627489893313900199942) (lf 122607492284452) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 990873288056274964) (lf 16846250187) (lf 16846250187))) (node (node (lf 1946263557) (lf 3195253) (lf 1946263557) (lf 1946263557)) (node (lf 32438747488267) (lf 119852807913524) (lf 32438747488267) (lf 32438747488267)) (node (lf 12322920488879339913230) (lf 1004410481391730744) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 138554908754148) (lf 882803388063301668) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1220629) (lf 107214597963828) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 117653516222540) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711868617) (lf 15570108511) (lf 16711868617) (lf 16711868617)) (node (lf 139105067245757) (lf 9003001993354556440618) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12416393353) (lf 16644595832) (lf 12416393353) (lf 12416393353)) (node (lf 138001260109979) (lf 1098983321566609416) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990885) (lf 6124985642184786214924) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 9002902928456405270596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 40133315338247) (lf 3342661) (lf 40133315338247) (lf 40133315338247)) (node (lf 2214830097) (lf 10469605404) (lf 2214830097) (lf 2214830097)) (node (lf 57729259986953) (lf 516132) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911055) (lf 7231925398996240449556) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301985295) (lf 3416479) (lf 5301985295) (lf 5301985295)) (node (lf 11142112669538808283150) (lf 12214435894) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 131955221397648) (lf 1564860) (lf 131955221397648) (lf 131955221397648)) (node (lf 9150697582724241866934) (lf 891820483057057828) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657363) (lf 864791194952532022) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802102669463) (lf 136353267253326) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961242) (lf 7231790284410349322248) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007711) (lf 108863597101106) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 79170474770448) (lf 12550627467) (lf 12550627467)) (node (lf 138551351550108) (lf 891817738975625228) (lf 138551351550108) (lf 138551351550108)) (node (lf 7047258149) (lf 1044912086343516172) (lf 7047258149) (lf 7047258149)) (node (lf 3490073) (lf 8560280150977884684358) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1597575) (lf 3162407) (lf 1597575) (lf 1597575)) (node (lf 121508719730843) (lf 702645109854011416) (lf 121508719730843) (lf 121508719730843)) (node (lf 17248559289) (lf 801722103908155412) (lf 17248559289) (lf 17248559289)) (node (lf 16577781959) (lf 945859285236727820) (lf 16577781959) (lf 16577781959))) (node (node (lf 13490135177) (lf 3490133) (lf 13490135177) (lf 13490135177)) (node (lf 1368103) (lf 11677630510) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 1099000915765919782) (lf 50033081294923) (lf 50033081294923)) (node (lf 7718199347) (lf 7305793440084505690132) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187983) (lf 981891930814890000) (lf 1187983) (lf 1187983)) (node (lf 1974417) (lf 9150485886046581620800) (lf 1974417) (lf 1974417)) (node (lf 8929206034056095482002) (lf 990900782491205702) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17249018041) (lf 7305676356389798494246) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282159239) (lf 117660831105100) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 122608700391487) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725718605901) (lf 9002812823478508863496) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105473) (lf 115461069619256) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 8117414157133615890572) (lf 837753099212242968) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 97926681115941660810297348) (lf 990873288258060308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016103) (lf 120955675049996) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624369291) (lf 3211625) (lf 13624369291) (lf 13624369291)) (node (lf 12416508041) (lf 900825483422728244) (lf 12416508041) (lf 12416508041)) (node (lf 8634058124478159274122) (lf 1004418177570586674) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727329169461) (lf 9002956945263654748180) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5570256915) (lf 107212853379100) (lf 5570256915) (lf 5570256915)) (node (lf 1089973376620322978) (lf 963880277192114248) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248672326) (lf 14093639762) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846119099) (lf 7305712387385840779306) (lf 16846119099) (lf 16846119099))) (node (node (lf 84122774184073) (lf 138551552344148) (lf 84122774184073) (lf 84122774184073)) (node (lf 67623924949035) (lf 882810539452432392) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 9002902895471056437256) (lf 778319) (lf 778319)) (node (lf 3195139) (lf 13557530698) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 1564833) (lf 138548666662936) (lf 1564833) (lf 1564833)) (node (lf 118211393167559) (lf 107764957872164) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 129204361715851) (lf 16107044916) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714439) (lf 1004418177973239864) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 1044932977064558628) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 5637570595) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772796967) (lf 138546787287116) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644751560) (lf 16375513183) (lf 16644751560) (lf 16644751560)) (node (lf 141304224522429) (lf 8117396152626348228658) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1946378251) (lf 684626311687372816) (lf 1946378251) (lf 1946378251)) (node (lf 9224227824150620029082) (lf 105012755988492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990887) (lf 8117234002149041668108) (lf 1990887) (lf 1990887)) (node (lf 3375377) (lf 9002920942854914785348) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9739988966106397196292) (lf 3342663) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4362346513) (lf 119857237147676) (lf 4362346513) (lf 4362346513)) (node (lf 128106595147973) (lf 134155384815652) (lf 128106595147973) (lf 128106595147973)) (node (lf 1974385) (lf 8560090972305744085012) (lf 1974385) (lf 1974385))) (node (node (lf 11745222795) (lf 3539325) (lf 11745222795) (lf 11745222795)) (node (lf 11745452199) (lf 1116992771199762486) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1004411581708681284) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 13153894436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85772108734610) (lf 12215148598) (lf 85772108734610) (lf 85772108734610)) (node (lf 135801968320663) (lf 1117012562409111636) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439131) (lf 8559955857719852957704) (lf 121510733439131) (lf 121510733439131)) (node (lf 115457138689183988937637950) (lf 9003001997752602951730) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 102264245534736) (lf 1286173) (lf 1286173)) (node (lf 516151) (lf 945832893937762316) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 91268860657676) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 9003056051943247773766) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155659) (lf 3359007) (lf 9003002010946742485066) (lf 155659)) (node (lf 10477894764999764770828) (lf 79170474967056) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1564847) (lf 12818939916) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 846774595876175884) (lf 7449944167) (lf 7449944167))) (node (node (lf 84122371432583) (lf 3391821) (lf 84122371432583) (lf 84122371432583)) (node (lf 12953329817) (lf 864786790262145070) (lf 12953329817) (lf 12953329817)) (node (lf 128106595147913) (lf 882810541465698342) (lf 128106595147913) (lf 128106595147913)) (node (lf 202318730371176) (lf 7748461254658811691028) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16040452239) (lf 138550679928886) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020456222141603906) (lf 990899676537126980) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136905775554793) (lf 13556596772) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910035) (lf 102265520750650) (lf 1677910035) (lf 1677910035)) (node (lf 9076653868811560468630) (lf 131955757547606) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003407855771) (lf 882780298319003656) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105535) (lf 12617973816) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1597587) (lf 3391789) (lf 1597587) (lf 1597587)) (node (lf 121506840682637) (lf 837753097467363352) (lf 121506840682637) (lf 121506840682637)) (node (lf 614467) (lf 122608164175892) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 7748515293456293724172) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 2885804043) (lf 3490139) (lf 2885804043) (lf 2885804043)) (node (lf 10847144912192639614982) (lf 837769590141796404) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829174300683) (lf 1044940128319766570) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577880275) (lf 107762072190996) (lf 16577880275) (lf 16577880275))) (node (node (lf 10805715085) (lf 1134996725959720976) (lf 10805715085) (lf 10805715085)) (node (lf 63225610018867) (lf 1116998268757901376) (lf 63225610018867) (lf 63225610018867)) (node (lf 46734814781461) (lf 1044946171204460618) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615675) (lf 7748515307749944885286) (lf 8389615675) (lf 8389615675))) (node (node (lf 13745439023113) (lf 113262784577614) (lf 13745439023113) (lf 13745439023113)) (node (lf 136902151184567) (lf 1004379691844468744) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725718556701) (lf 882808890184990728) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658034753) (lf 134152767569976) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 10000375941) (lf 10000375941)) (node (lf 221207) (lf 900803493458673688) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 12819005460) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150666052579048063176) (lf 801722100888141844) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 42332338626571) (lf 3408241) (lf 42332338626571) (lf 42332338626571)) (node (lf 15637880969) (lf 1135012667535654964) (lf 15637880969) (lf 15637880969)) (node (lf 12249052438445024641036) (lf 11946156082) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 112434676557187076642734132) (lf 9003056024455457079316) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14161191059) (lf 107214061076526) (lf 14161191059) (lf 14161191059)) (node (lf 31339638579221) (lf 119860189937736) (lf 31339638579221) (lf 31339638579221)) (node (lf 14430134423) (lf 1044956066809110620) (lf 14430134423) (lf 14430134423)) (node (lf 14020102025499227619420) (lf 9002839863767970807850) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 88520954912905) (lf 14631067738) (lf 88520954912905) (lf 88520954912905)) (node (lf 103916399648939) (lf 990896930509520904) (lf 103916399648939) (lf 103916399648939)) (node (lf 942181) (lf 8560280116893024223240) (lf 942181) (lf 942181)) (node (lf 3293443) (lf 1044956072446328924) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 1826971) (lf 102265050841116) (lf 1826971) (lf 1826971)) (node (lf 7896134315035445444742) (lf 115461539381284) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449731119) (lf 6567806583544469602324) (lf 7449731119) (lf 7449731119))) (node (node (lf 85771370446980) (lf 3473785) (lf 85771370446980) (lf 85771370446980)) (node (lf 8633913991695749628042) (lf 864791189114060854) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 14966784056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130775) (lf 1098979471933243428) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801187861) (lf 1335348) (lf 46732801187861) (lf 46732801187861)) (node (lf 65424633159703) (lf 16643981388) (lf 65424633159703) (lf 65424633159703)) (node (lf 16644636824) (lf 7231754255613330292744) (lf 16644636824) (lf 16644636824)) (node (lf 1139548161054572732) (lf 990895284060651570) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85232590957988797898440714) (lf 7379400270195359711248) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 139100906021021) (lf 860285394758287372) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 765688905285795852) (lf 1925283) (lf 1925283)) (node (lf 3522833) (lf 8560280149878373056580) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 9003002015344788996178) (lf 1138821)) (node (lf 10478164980977407000588) (lf 9664364560) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11806492703664705568800) (lf 81370236092436) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 846777894411108364) (lf 6912794663) (lf 6912794663))) (node (node (lf 84122371432581) (lf 3440975) (lf 84122371432581) (lf 84122371432581)) (node (lf 319523) (lf 102266258800686) (lf 319523) (lf 319523)) (node (lf 15638012101) (lf 1004418176765280294) (lf 15638012101) (lf 15638012101)) (node (lf 1974505) (lf 882808890990297108) (lf 1974505) (lf 1974505))) (node (node (lf 1224988445433233416) (lf 878297594512916496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 8781505959233624260750) (lf 12482871354) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 13154902084) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130745) (lf 1098993765584617508) (lf 16712130745) (lf 16712130745))) (node (node (lf 5838921751) (lf 900825489529700416) (lf 5838921751) (lf 5838921751)) (node (lf 66524279136309) (lf 136355548954736) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956933029675162) (lf 9127100424) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056383) (lf 8117450199120411656248) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1409359877) (lf 3440943) (lf 1409359877) (lf 1409359877)) (node (lf 121508719730837) (lf 10200973336) (lf 121508719730837) (lf 121508719730837)) (node (lf 1663171) (lf 891817739512496148) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205487820872) (lf 9002893890470824935436) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9597722763) (lf 3162467) (lf 9597722763) (lf 9597722763)) (node (lf 12282290311) (lf 12214255668) (lf 12282290311) (lf 12282290311)) (node (lf 99740291233317385788735498) (lf 1098983323848310826) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319057) (lf 10200834072) (lf 1319057) (lf 1319057)) (node (lf 63225878437907) (lf 136352327729216) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327672045589) (lf 1099000918181838922) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599019) (lf 108862791794726) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759285257) (lf 13826023502) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953526425) (lf 74773166325768) (lf 12953526425) (lf 12953526425)) (node (lf 14832844956) (lf 12617580552) (lf 14832844956) (lf 14832844956)) (node (lf 17249050817) (lf 990899682778251332) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1105927) (lf 3277113) (lf 1105927) (lf 1105927)) (node (lf 778263) (lf 10201169944) (lf 778263) (lf 778263)) (node (lf 47834058006599) (lf 1099000914557960212) (lf 47834058006599) (lf 47834058006599)) (node (lf 7181262891) (lf 891794094777729044) (lf 7181262891) (lf 7181262891))) (node (node (lf 1946296333) (lf 3506545) (lf 1946296333) (lf 1946296333)) (node (lf 3154468875) (lf 622644) (lf 3154468875) (lf 3154468875)) (node (lf 61028197556295) (lf 105015978426424) (lf 61028197556295) (lf 61028197556295)) (node (lf 1135043461982863588) (lf 1098971775351734308) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161240211) (lf 11678277678) (lf 14161240211) (lf 14161240211)) (node (lf 64324987412501) (lf 981897974504865868) (lf 64324987412501) (lf 64324987412501)) (node (lf 118211661586583) (lf 1098999268176199772) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756252) (lf 108863060230186) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 12416393365) (lf 16107462768) (lf 12416393365) (lf 12416393365)) (node (lf 138001394393259) (lf 12818907144) (lf 138001394393259) (lf 138001394393259)) (node (lf 106994141370981130044981282) (lf 9003056017858387312648) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 16376103028) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3195205) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564815) (lf 8043681221830785957916) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 122610311200804) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 9002776801278559600660) (lf 16175194287) (lf 16175194287))) (node (node (lf 1140973575) (lf 3219847) (lf 1140973575) (lf 1140973575)) (node (lf 20133003276) (lf 109963377180726) (lf 20133003276) (lf 20133003276)) (node (lf 16174882961) (lf 122608701374532) (lf 16174882961) (lf 16174882961)) (node (lf 16577781975) (lf 127555966140452) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840614172431630340) (lf 138549404860468) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717107957911) (lf 117661569302606) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133398212635) (lf 9002641686692668473352) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 8117450195821876772914) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 819734300642934800) (lf 14698127515) (lf 14698127515)) (node (lf 1135012671898730652) (lf 122608164110348) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1876069) (lf 882782497342259212) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 9003056050843736145988) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 127558113624156) (lf 1138823)) (node (lf 121506572230805) (lf 136349106503696) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953559201) (lf 1004393986301149204) (lf 12953559201) (lf 12953559201)) (node (lf 15638257831) (lf 101164465455116) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268844169) (lf 3277139) (lf 10268844169) (lf 10268844169)) (node (lf 1466531) (lf 11677564974) (lf 1466531) (lf 1466531)) (node (lf 15638012041) (lf 11140849702) (lf 15638012041) (lf 15638012041)) (node (lf 7852679219) (lf 1044938477575929876) (lf 7852679219) (lf 7852679219))) (node (node (lf 79724190736521) (lf 900827137522073616) (lf 79724190736521) (lf 79724190736521)) (node (lf 16174817455) (lf 136351925076026) (lf 16174817455) (lf 16174817455)) (node (lf 981902380672499858) (lf 1099000917779185732) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712114409) (lf 1099005860212703268) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429659287) (lf 109962102210632) (lf 14429659287) (lf 14429659287)) (node (lf 35737953542169) (lf 122605479125012) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398294605) (lf 93467615510536) (lf 51133398294605) (lf 51133398294605)) (node (lf 1958111) (lf 8560181064089500958776) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2483134469) (lf 3162419) (lf 2483134469) (lf 2483134469)) (node (lf 8117414157133615939732) (lf 100065759117336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042086981) (lf 945860935041040404) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044872) (lf 8117513225325939146764) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 11476787339) (lf 3309923) (lf 11476787339) (lf 11476787339)) (node (lf 1515687) (lf 900822184887795764) (lf 1515687) (lf 1515687)) (node (lf 981897982089117834) (lf 1004410480989077554) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 68727597867093) (lf 8117513229723985657876) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 107212853116956) (lf 3422724115) (lf 3422724115)) (node (lf 102816619585683) (lf 13422395464) (lf 102816619585683) (lf 102816619585683)) (node (lf 1761367) (lf 1044950575089516626) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 127554489745446) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 688195) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1116998273120780440) (lf 801715506838388744) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 9002893888271801679880) (lf 1826911) (lf 1826911)) (node (lf 1157563659344281792) (lf 990900782289879110) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2617368583) (lf 3473723) (lf 2617368583) (lf 2617368583)) (node (lf 1319067) (lf 119856968712216) (lf 1319067) (lf 1319067)) (node (lf 98531217785703672605851654) (lf 122607894986788) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 1044916484390027284) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167620109) (lf 3277173) (lf 5167620109) (lf 5167620109)) (node (lf 58827831894059) (lf 688180) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893198023) (lf 1004411580903374904) (lf 13893198023) (lf 13893198023)) (node (lf 138555110105316) (lf 891810587452260388) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 29138736029715) (lf 102265520603188) (lf 29138736029715) (lf 29138736029715)) (node (lf 64324987297813) (lf 119852807913548) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430052505) (lf 15571083368) (lf 14430052505) (lf 14430052505)) (node (lf 139105067049149) (lf 127554758180906) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6789122479188201341064) (lf 16912769148) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001260044443) (lf 1099000913752653832) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876163) (lf 846758103201513484) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7748542345840383574084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 40133852209159) (lf 3162439) (lf 40133852209159) (lf 40133852209159)) (node (lf 4362346525) (lf 113260167282716) (lf 4362346525) (lf 4362346525)) (node (lf 57729259970569) (lf 1564708) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 7305712375291212873748) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 3441021) (lf 9731956875) (lf 9731956875)) (node (lf 11142328850567594852390) (lf 1116992771199696950) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16107815056) (lf 1540191) (lf 16107815056) (lf 16107815056)) (node (lf 2039929) (lf 945863679390810148) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 900819991971561526) (lf 86321931657349) (lf 86321931657349)) (node (lf 100617327796375) (lf 9298276019115222040654) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357895706) (lf 7305577260705321746440) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974959) (lf 9002902918560800620594) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 9664102416) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 891789698409218060) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 9395535884) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 120959567364166) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 88521223348365) (lf 85772107743256) (lf 88521223348365) (lf 88521223348365)) (node (lf 9445602264933595545760) (lf 1004400583371014164) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16577781927) (lf 1044938477039058956) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 30239724199943) (lf 131953073193006) (lf 30239724199943) (lf 30239724199943)) (node (lf 58829174317131) (lf 860285396771553322) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577896691) (lf 7453367392674450538516) (lf 16577896691) (lf 16577896691))) (node (node (lf 88520417976457) (lf 9663963152) (lf 88520417976457) (lf 88520417976457)) (node (lf 131954281660560) (lf 12885524544) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995625029) (lf 13289119814) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712016057) (lf 93469628776486) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429642887) (lf 119859854393420) (lf 14429642887) (lf 14429642887)) (node (lf 11511308769138242404404) (lf 107764958093380) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 51133398229021) (lf 7231952413996934955016) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067577) (lf 9002956965054864048184) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630814725) (lf 3424565) (lf 4630814725) (lf 4630814725)) (node (lf 270363) (lf 102264782405656) (lf 270363) (lf 270363)) (node (lf 97926681115943859833552900) (lf 1004423673115541524) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803301) (lf 9003001976861882023948) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624500363) (lf 3309929) (lf 13624500363) (lf 13624500363)) (node (lf 15637733513) (lf 105558217064500) (lf 15637733513) (lf 15637733513)) (node (lf 51132458688581) (lf 990896933328093234) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434676557187077582389332) (lf 8560280123490093989908) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5570453523) (lf 10469269532) (lf 5570453523) (lf 5570453523)) (node (lf 1089971177395601554) (lf 981894675970031688) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248672278) (lf 14966997074) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298289549712696230074) (lf 8117369126630537445418) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715094462613) (lf 981902379597906006) (lf 101715094462613) (lf 101715094462613)) (node (lf 11584834533905444192282) (lf 1004410478170505224) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1827035) (lf 111059801817096) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 1098989372370223178) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 1826977) (lf 95667980976156) (lf 1826977) (lf 1826977)) (node (lf 127007486189767) (lf 107758515421220) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211051) (lf 7305658332095684329492) (lf 7584211051) (lf 7584211051))) (node (node (lf 702640716170477700) (lf 3375481) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837765199679471754) (lf 16643981364) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893165199) (lf 990896933730746424) (lf 13893165199) (lf 13893165199)) (node (lf 7986798679) (lf 11945787428) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 10939433012) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772796951) (lf 981902372551442508) (lf 31339772796951) (lf 31339772796951)) (node (lf 14362935448) (lf 16376389748) (lf 14362935448) (lf 14362935448)) (node (lf 139104664395965) (lf 101167015591986) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3959660571) (lf 684626313834856464) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 76972189581324) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892547) (lf 8559955859918876213260) (lf 1892547) (lf 1892547)) (node (lf 3408145) (lf 8117513256112264724548) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760533807327459983364) (lf 3162443) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10805813401) (lf 131951865233436) (lf 10805813401) (lf 10805813401)) (node (lf 1646791) (lf 860285396503117862) (lf 1646791) (lf 1646791)) (node (lf 1657395039200723048) (lf 97866467393556) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 11745452175) (lf 117659958689846) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 1004413780731969604) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926621024313) (lf 1098986069003108388) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 83572884127876) (lf 13087719478) (lf 83572884127876) (lf 83572884127876)) (node (lf 7010591510958326464662) (lf 16107044948) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 81372987424776) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105595) (lf 127555295051826) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 105562780467216) (lf 15944730714125) (lf 15944730714125)) (node (lf 516143) (lf 1004418175020449804) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 6567806579146423091212) (lf 15638241477) (lf 15638241477)) (node (lf 3440925) (lf 134153707094086) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 286739) (lf 3408159) (lf 127556905664586) (lf 286739)) (node (lf 85837127537679366701088780) (lf 9664299024) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581121) (lf 9396019212) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 8117369110137863028748) (lf 7986815079) (lf 7986815079))) (node (node (lf 9731907719) (lf 3490125) (lf 9731907719) (lf 9731907719)) (node (lf 864779649611399312) (lf 95663149187118) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1646789) (lf 1004410480183771174) (lf 1646789) (lf 1646789)) (node (lf 16175194345) (lf 8117396136133673811988) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 105565599039546) (lf 96218744414351) (lf 96218744414351)) (node (lf 102157552558725185994768402) (lf 1004423676336767044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130805) (lf 1098989367538040868) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691192343) (lf 12483584058) (lf 3691192343) (lf 3691192343)) (node (lf 1515577) (lf 136353804124246) (lf 1515577) (lf 1515577)) (node (lf 138003407790235) (lf 891787497707962376) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056439) (lf 1098981675520393272) (lf 2056439) (lf 2056439)))) (node (node (node (lf 7158066364012550996100) (lf 3457325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 121508719763613) (lf 864774695634239512) (lf 121508719763613) (lf 121508719763613)) (node (lf 680003) (lf 882810540257738772) (lf 680003) (lf 680003)) (node (lf 62129454243913) (lf 8117450174931155845132) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 5033287691) (lf 3539291) (lf 5033287691) (lf 5033287691)) (node (lf 12282355879) (lf 864791188308672564) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385855918146) (lf 12819185706) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577880243) (lf 9002893894868871446548) (lf 16577880243) (lf 16577880243))) (node (node (lf 1187981) (lf 1135014318145765392) (lf 1187981) (lf 1187981)) (node (lf 63225475784723) (lf 117660629778496) (lf 63225475784723) (lf 63225475784723)) (node (lf 64327135158293) (lf 13557555274) (lf 64327135158293) (lf 64327135158293)) (node (lf 8255332411) (lf 107763280150566) (lf 8255332411) (lf 8255332411))) (node (node (lf 31337759301653) (lf 13825064995) (lf 31337759301653) (lf 31337759301653)) (node (lf 12416639129) (lf 860268901815189512) (lf 12416639129) (lf 12416639129)) (node (lf 68725718491165) (lf 891816089439748104) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 891820490975920196) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 13221601413) (lf 13221601413)) (node (lf 221199) (lf 900803493995544600) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 9932890132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1925227) (lf 828743699055018004) (lf 1925227) (lf 1925227))) (node (node (lf 1946263563) (lf 3441009) (lf 1946263563) (lf 1946263563)) (node (lf 127555698213000) (lf 109956800512052) (lf 127555698213000) (lf 127555698213000)) (node (lf 1495237412451287052) (lf 14966734898) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 139104933028083) (lf 134150351650836) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 878301994572759086) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864371) (lf 131954818023496) (lf 64325255864371) (lf 64325255864371)) (node (lf 16577650887) (lf 14765514844) (lf 16577650887) (lf 16577650887)) (node (lf 1711438235534573684) (lf 945859287249993770) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 101715631349909) (lf 14631329882) (lf 101715631349909) (lf 101715631349909)) (node (lf 103916399648923) (lf 990866691188293640) (lf 103916399648923) (lf 103916399648923)) (node (lf 876647) (lf 120955406614536) (lf 876647) (lf 876647)) (node (lf 3318163) (lf 14765490268) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 1237135) (lf 105563585773596) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 115455096930340) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194347) (lf 6789167512429386874900) (lf 16175194347) (lf 16175194347))) (node (node (lf 85771571798148) (lf 3506553) (lf 85771571798148) (lf 85771571798148)) (node (lf 2885984269) (lf 864791189650931766) (lf 2885984269) (lf 2885984269)) (node (lf 16174932169) (lf 1098983324787834936) (lf 16174932169) (lf 16174932169)) (node (lf 16712130743) (lf 107764756545572) (lf 16712130743) (lf 16712130743))) (node (node (lf 83417800140907063963435012) (lf 548916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 16912449612) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 7305541231908302716936) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 1044938479589195826) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10537361555) (lf 702640712344371216) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472861) (lf 860288693293219852) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990851) (lf 801717702841630732) (lf 1990851) (lf 1990851)) (node (lf 3178773) (lf 120959433146436) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 127557442535506) (lf 1204357)) (node (lf 10478164982626875768844) (lf 117657408552976) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1441222253865320480) (lf 122605478903828) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16040927463) (lf 7231952416195958210572) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731907717) (lf 3490127) (lf 9731907717) (lf 9731907717)) (node (lf 417827) (lf 105564793733166) (lf 417827) (lf 417827)) (node (lf 13490495625) (lf 990896932522786854) (lf 13490495625) (lf 13490495625)) (node (lf 2105585) (lf 909830488754569236) (lf 2105585) (lf 2105585))) (node (node (lf 1224996691971784716) (lf 107212047810576) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 1581231) (lf 113262180548666) (lf 1581231) (lf 1581231)) (node (lf 120410953375891) (lf 13154115652) (lf 120410953375891) (lf 120410953375891)) (node (lf 141303956283625) (lf 14764703780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10268893331) (lf 12886237248) (lf 10268893331) (lf 10268893331)) (node (lf 35737953558553) (lf 138554572243056) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1098953083654012936) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023663) (lf 8560172056890246201400) (lf 2023663) (lf 2023663)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 121508719730829) (lf 1116976278525083672) (lf 121508719730829) (lf 121508719730829)) (node (lf 1728707) (lf 1004411578487455764) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 8560181039900245147660) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3195235) (lf 10403029131) (lf 10403029131)) (node (lf 15503646887) (lf 1116992771199516724) (lf 15503646887) (lf 15503646887)) (node (lf 129207314800843) (lf 122608164421682) (lf 129207314800843) (lf 129207314800843)) (node (lf 2007157) (lf 9002902902068126203924) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 10201096216) (lf 1204243) (lf 1204243)) (node (lf 92484965266054652776169490) (lf 138551351017536) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135043605) (lf 990907379560972370) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599003) (lf 115459861659686) (lf 16980599003) (lf 16980599003))) (node (node (lf 84626873552489231146975240) (lf 117660831105108) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711688377) (lf 122604673597448) (lf 16711688377) (lf 16711688377)) (node (lf 138553297944732) (lf 7748515291257270468616) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018097) (lf 1044942878306795588) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1543577607) (lf 3359035) (lf 1543577607) (lf 1543577607)) (node (lf 516111) (lf 1116976278525280280) (lf 516111) (lf 516111)) (node (lf 47833655336967) (lf 105014500835364) (lf 47833655336967) (lf 47833655336967)) (node (lf 16040943819) (lf 909808493555646484) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 3539313) (lf 42333143965709) (lf 42333143965709)) (node (lf 7181033515) (lf 138546787221556) (lf 7181033515) (lf 7181033515)) (node (lf 43435743043599) (lf 122608164470840) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110105330) (lf 828760191729549348) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 14161436819) (lf 13087653934) (lf 14161436819) (lf 14161436819)) (node (lf 31339638464533) (lf 13825065036) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1099000919389798492) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711438235534524508) (lf 115460130095146) (lf 1711438235534524508) (lf 1711438235534524508))) (node (node (lf 10805780617) (lf 16107724912) (lf 10805780617) (lf 10805780617)) (node (lf 102816351084699) (lf 9127583752) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892581) (lf 134149546344456) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8117459212916736180292) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 8191210140627507527822) (lf 109961632350236) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57729259987013) (lf 127556167467044) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943823) (lf 6789203541226405904404) (lf 16040943823) (lf 16040943823))) (node (node (lf 3154255887) (lf 3375485) (lf 3154255887) (lf 3154255887)) (node (lf 20132954124) (lf 9150485880549023481910) (lf 20132954124) (lf 20132954124)) (node (lf 16107815112) (lf 122609104027722) (lf 16107815112) (lf 16107815112)) (node (lf 16577781943) (lf 1540132) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 138551552344116) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 119860592590926) (lf 135802102669491) (lf 135802102669491)) (node (lf 67626072694859) (lf 666607514057605128) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 107764085456946) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 864770297587728400) (lf 12550627475) (lf 12550627475)) (node (lf 1135012671898730652) (lf 882810539720867852) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852597349) (lf 891789696731217932) (lf 7852597349) (lf 7852597349)) (node (lf 3326229) (lf 134153572876356) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 134155183489116) (lf 1204359)) (node (lf 103914386186381) (lf 138548129792016) (lf 103914386186381) (lf 103914386186381)) (node (lf 17248559293) (lf 860280997248581652) (lf 17248559293) (lf 17248559293)) (node (lf 16040911047) (lf 9002839847275296391180) (lf 16040911047) (lf 16040911047))) (node (node (lf 110511187435657) (lf 3293523) (lf 110511187435657) (lf 110511187435657)) (node (lf 6778429477) (lf 1116988373153185838) (lf 6778429477) (lf 6778429477)) (node (lf 15638012041) (lf 14966636582) (lf 15638012041) (lf 15638012041)) (node (lf 7986896947) (lf 12617678868) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956877) (lf 107212048072720) (lf 9731956877) (lf 9731956877)) (node (lf 1581201) (lf 138550948364346) (lf 1581201) (lf 1581201)) (node (lf 1089988771729391762) (lf 945864786217418822) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114361) (lf 16375513124) (lf 16712114361) (lf 16712114361))) (node (node (lf 12282159251) (lf 13423370312) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023605) (lf 14965792804) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605909) (lf 8117369107938839773192) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 111063023042616) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4630618117) (lf 3309875) (lf 4630618117) (lf 4630618117)) (node (lf 8117414157133615939724) (lf 9150404799263056248856) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 46734412128261) (lf 1004418175557320724) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282196226605860028488) (lf 115458116829196) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13624270987) (lf 3342691) (lf 13624270987) (lf 13624270987)) (node (lf 1368201) (lf 102260219002932) (lf 1368201) (lf 1368201)) (node (lf 1053955576127045770) (lf 1004413779524010034) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727597867061) (lf 8560235087493820203028) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 878301993364799516) (lf 5570207763) (lf 5570207763)) (node (lf 133603213631667) (lf 1080973869248512072) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426781003847) (lf 1044950569250971730) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846250203) (lf 134151559610406) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 1597524) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1531963) (lf 1004403881100640264) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 8117459179931387346952) (lf 778331) (lf 778331)) (node (lf 3162371) (lf 1044943977818423366) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764917767) (lf 3506491) (lf 4764917767) (lf 4764917767)) (node (lf 1319063) (lf 131951596797976) (lf 1319063) (lf 1319063)) (node (lf 98531217821732469624815622) (lf 12819333156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 9932406804) (lf 15772246187) (lf 15772246187))) (node (node (lf 81000833945388945089052676) (lf 3309941) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102816082649227) (lf 14362001460) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714443) (lf 909828286174543928) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 909824986230177828) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 107214866432052) (lf 29139004465171) (lf 29139004465171)) (node (lf 11363716797751741530132) (lf 688204) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711868569) (lf 1099005865245966440) (lf 16711868569) (lf 16711868569)) (node (lf 141304224719069) (lf 134151828045866) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1269787) (lf 16913031292) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 860268902083624972) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876131) (lf 7231790286609372577804) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 8117477227315245695044) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3211591) (lf 13745036271621) (lf 13745036271621)) (node (lf 2214797329) (lf 10469670940) (lf 2214797329) (lf 2214797329)) (node (lf 13490512069) (lf 778276) (lf 13490512069) (lf 13490512069)) (node (lf 16040714415) (lf 7748434233061047418900) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956871) (lf 3473789) (lf 9731956871) (lf 9731956871)) (node (lf 11142328850567594852366) (lf 113261912113206) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131955221397648) (lf 1827004) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528440393833) (lf 990899676335603748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 702645114753925252) (lf 900827140072210486) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 135801968418983) (lf 14362001492) (lf 135801968418983) (lf 135801968418983)) (node (lf 121510733439179) (lf 7748299118475156291592) (lf 121510733439179) (lf 121510733439179)) (node (lf 974943) (lf 115460666966066) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 7896026197850478526480) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 909832137485139980) (lf 532543) (lf 532543)) (node (lf 7852564517) (lf 1098955282677268492) (lf 7852564517) (lf 7852564517)) (node (lf 3244315) (lf 9003002008747719229510) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1335435) (lf 3309863) (lf 1335435) (lf 1335435)) (node (lf 103914654638229) (lf 783709901536215064) (lf 103914654638229) (lf 103914654638229)) (node (lf 1597507) (lf 860288693830090772) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 12617613324) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3424599) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 136351119769646) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979623499) (lf 860288695306485802) (lf 58829979623499) (lf 58829979623499)) (node (lf 16846332147) (lf 7748515297854340235284) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940489) (lf 10939924496) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 1116998268757835840) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 13288333382) (lf 64327672045651) (lf 64327672045651)) (node (lf 9445854497302812360888) (lf 97867675353126) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14429905047) (lf 1335372) (lf 14429905047) (lf 14429905047)) (node (lf 11511308765289750364184) (lf 127556167467103) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 68725718605853) (lf 7305739390291907379208) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 120958627840056) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9463472261) (lf 3506485) (lf 9463472261) (lf 9463472261)) (node (lf 270359) (lf 864774696439644184) (lf 270359) (lf 270359)) (node (lf 125907571875973) (lf 1044940126843371540) (lf 125907571875973) (lf 125907571875973)) (node (lf 16712016101) (lf 127552744914956) (lf 16712016101) (lf 16712016101))) (node (node (lf 7453250302387237781643) (lf 3342697) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515657) (lf 105558753935412) (lf 1515657) (lf 1515657)) (node (lf 42336231399437) (lf 990889780932476978) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676557187077582389300) (lf 120956211920916) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10134659219) (lf 10940022812) (lf 10134659219) (lf 10134659219)) (node (lf 1089973376418857106) (lf 13422461000) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12618104422856248573974) (lf 1098993770618060882) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2072701) (lf 9002812842170206535722) (lf 2072701) (lf 2072701))) (node (node (lf 10268893333) (lf 14362632278) (lf 10268893333) (lf 10268893333)) (node (lf 11585104751532957909034) (lf 1004413776705437704) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827031) (lf 8117513223126915891208) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 990907379359645778) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 1269911) (lf 900805692213329948) (lf 1269911) (lf 1269911)) (node (lf 127008023109831) (lf 122608700391460) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584211047) (lf 7748380189865518874644) (lf 7584211047) (lf 7584211047))) (node (node (lf 702640716170477700) (lf 3408249) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1053944579064422562) (lf 16912449588) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714383) (lf 1044936275599810616) (lf 16040714383) (lf 16040714383)) (node (lf 7986667575) (lf 103366441500708) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 117660831105076) (lf 29138736029701) (lf 29138736029701)) (node (lf 65424767508531) (lf 14362001484) (lf 65424767508531) (lf 65424767508531)) (node (lf 16644751512) (lf 5460866824533992112136) (lf 16644751512) (lf 16644751512)) (node (lf 1153060609606975708) (lf 9002839868166017318962) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107144219) (lf 83572547584016) (lf 6107144219) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 122604942032908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892515) (lf 81373255860236) (lf 1892515) (lf 1892515)) (node (lf 3440913) (lf 8560235113882099269700) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9740205138888510980100) (lf 3244363) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10805813393) (lf 136349911810076) (lf 10805813393) (lf 10805813393)) (node (lf 13490512009) (lf 801731999512805414) (lf 13490512009) (lf 13490512009)) (node (lf 202317723713640) (lf 9002812830075578630164) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 16040452267) (lf 119858981978166) (lf 16040452267) (lf 16040452267)) (node (lf 63227757764691) (lf 945863686705791044) (lf 63227757764691) (lf 63227757764691)) (node (lf 13872528070710259515496) (lf 1044943972181000228) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85771907383428) (lf 1116992774085738550) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653869361651925158) (lf 16643981396) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 9002677715489687502856) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105591) (lf 9003056040948131495986) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 900799095412162576) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 990896930777956364) (lf 1581247) (lf 1581247)) (node (lf 16443547845) (lf 7231889365801174908940) (lf 16443547845) (lf 16443547845)) (node (lf 3473693) (lf 8117513259410799607882) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p32069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xce219ec2950679146e217851a8a2b10bc28a4469885611a22a8c5bf0aa10df6201837c8703100c1c04341852a0d0219dc29506750cfe14a833e85cb0a4c172446b885611aa233c42b08cd118e215846288cb10ac23244b7885a12da25cc42d097114662178518883b0ffc20e45918b7a16422c6c5bd0b19162e2de858a8b1f16f42c75033885a40ca88bc42b222d397e1d58e5ea1e710bc87950d78526435a84ac295212941de2019076a25b0124822512b845a05ea3f8c8e30fe144a61238204900f201c1295127842609ba892c03b0875432e865843a914322ac450484591c62112891c06304dd44860f58230a23f1b0488ec43b0fda235a731c1351e51396e72d8e62a2370bf405a82e0a2331a2c46b46158c3a185438f511780d6187c2354f2581fe03ec013443b884210ea72fc4030dce064c1c04517885e145a72dce5b1cbe14bc7924e5b8a4e148c72d511583ba0822889c5271fb9444629785271fbd200e4348802a21f078c39484fd0ae5025e04b910d85060752885c0cd2146081a874d0e91dea392c2908ef6888f010c22351098b7e156a883c6690cce17aa882c40303260df2470c8e311c1440e17d82dea2033b047f4852520193cc63bf87870ebd3ca6210803b02da432c21d45178d5a145a731ce631e6214947944fc3989a35042928d149c373a647e185251f65145e0a785169bab386c6ea85251c31417e022905e87b710041ed50ff84aa097c0ea50fd8aaa144a87dc25d04d6075287cd0ef04fa097c11a50f7828a146287ac5bf0abd43ce2de85bf0a2543c630e86190f310cc61478330a1df09f40ea50ed885e051428b4fbf8a4a3efa875c73107b543a68748e510a3a394a874c52b0a4a3c2284cc7ab2131439e3d6841ca1cb10bc28b50e38c12014c31990e18102437e45e87d591521f5282cc42b0902184c2334829a0b220a286ec0ef05f10f7620083dca1b7100439883dca1b307ac11b50d78cae02f417150d58f3a1adc3a450d38be218ca868c6750ce217aa867c9ff019a29a2719ca15019a29fa561ce3b1c6612f47154aaf88ea17c421d4aa789ae12ea517ca31145e2b0c553839b155d2b0e1c78393158528be5188a2f14460e445134871898212fc7f347ed915221c2345c8a90fd91a1e34586870f3143363ae86cea19721cc3f7c85b0fdd36fe6df852d0a42370a6dfcdbf0a4e372239ec5d90bb61cf2864c1650411431e3d68762a18b198c1fe80ef05ed430e3cf87230b361d2c34090c191e223cc46250bf8cc61a0285ec7a1081942ee85387a90f3142e621585c10b7e11aa41ac8eb106942de77d85f71fdd42d60a7851a86cf0fec1b350b38f9e21b2858c031087142be05984b4a15b07b40f484b4a1572174854c8ff10511fee47987faa14f1cb439585ea81cf193c33c40e381c6003407350a5816612da851c247021d428639785a90ec5427e0ef8574a13b02cc25c509b8e52078c1e050998cce1e6284bc5bd08021cec3cc44458092111284ac6ad029e0cf211dc69d0bd61b8c36842398472095411d50938be60a62848c60d00b2115a847c07f211b204c3e7c8ed0f9d422e0a19089808a08a40bf508780a6068c0405085824e0382841c28b102221ac45c829908761ae431950818e621e6283fc7ab0ebd41f63dc886aa0f300fc83c507b81ba084410e826ea0f3047c07050778de2067c1c05071815e41c243ec87d11d621aa83ac87d11d62042839c021001a111a838c015001a02b4090809d038a06ec137506f8bea00ec297843c8893179c2e98448a0db1aac39d833ea0d7149c09b816ea0d3109c34981370a15419e40a87eb91821faa387c7050e1e1e62832c0470889418e0c486d9036e1c0c830c7f31156239a0c0c72f0b1905ee0c0800f02f5417e05880dca0bb1c2c38c8798a0a310b48285055a0aa071c0bb5055a09e09bc0de8176a0a3195c05e84b6a09f050409f826e9037415440d4821820e414482788208ecf170433b84e48ecb1d943be8766a06f0a5481b4821806200bc0168e4b0052039c1148ee68f971f2c410505b903e21e64548878888710a4221505991fe230a43ac8eb10f91ee63dc8874a0af21d482ac8eb1171414e00e817ea0a300ac01780311bda413e21480290887121c2214895832a09ba3e1c7c3112941363048454917718cc3dec7bd117521de3de8876a09710a422150498852111a823c42908912076476881c891317f421484890889411621485ff0891220e0a1817e8f8f1f1c44150438f461c02820c8eb10351f8646587e0a07f09fc06d8232a07b06640ce8026a077066c0cb8026a07306440c7802695d71cbc0f6858c948703bc088424f849e091c39283c30e9628de42788ff11dd103e1fb840e8dab02d417e82e4811f050c19e4087810e023c01346cf8daa174c3674a31946e290c1cc838d1461290e51b8aeb0716290a51bc39707120e5451b503782861a8c19e503584ae097c11b503383d207b425c50319f2e12fc7c8502f8f0a1e0c10a822104dd40b6148801b0bba0aca815c5290a3a3e72814ce1f09863f1a811c2910bb60cdc1595021a0464082813ce051bd60d2c7105023a0463bc41a18f6aa04b1e143be81eb07b5408e1a383511da1408676f8f5906963e1a80fc06300ce09ba80ec04502fd406e80d901d005600bc6e8501da03635bc01a8d5ea03700b401980391ac1) (ReplayFast.packedGroup 6 0x446c1ee51e38e52478a851c2730fc62004851520d807e0372900d20103e20ce2905c0510549482603c81b6a4034254900833aa40f1954171520582b609c410452038e461d2a836c33f20da1ab42c652018d5616328ffc78720da0e028fec041013947ee190909aa3f3050c19c51f791aa20aa8fac84911f947ce13b91bca2930b2c8a451f1885e10b42c551e3859643148f183c2a3df0b2c86251ed8dbe0d9a8f5c1f50b1d47a600b8176a30b1e7c13980cd0fc922368c2888ca3cf07c413751e59006082a8f1c851105547860e6817aa3bf1ef445641e183c20f028eec63323b71ef443651d98f1a1d8a8ebc041213e009a8eac0432095474e3f888610819474630d8468a39f072c0bd51cd8ba21784368515d85c20b7432b915ca397437447f51c985920f728e3c5fb0da14716207820b2387200443251c181e2043a8dfd17b087546f633080f10fc9021e0f381e9010d46ee0f381e9004d46e60c381b6a36f07b411b51b58d4243b28d9c375067946c63f088089117228c44551af83d6436a8d6c77f0f0e1d8a8d5c7a1231546a644484d08dd31ba43cc51a78936469633284d08d4f1a9c3cc51a38cca0bda8d0c633233f1ef4409519da06613928cdc65505c9466639c83dca32f03bc33187e4a217442c087519581de043a8c9c2c9218922562df8894a3231e848c7c40f0e96463646a885e8ae7216c2b9518b84f603448b0518982ea05cc013518785960f0a459c8b3230b227c29f518380f204428c0c0cd22f145fe023904aa2fb1fc43ef517b903221ca8bcc0ef0596043c8629177a1521f6a8bac26703a945ce394849b0ae945c607984d2a2df09cc06680ef0cc61e7c3f2516d8e7616428b5c7e1021d45a636f818d0a7d459e0c98380a2cb03bc8b05163808a037a8b0c40f2282043a8afd1370d0145760fb858e900f1fec4034803900623ea8adc1e30e520f0a8acc1e30ae9455e19a837ca2ab064c1c150a3a146082a8a9d141081d45463d0840ea29f151c00a8468a29b07b42c7514b8c3e11a2887c72511fe198c16588c32152213c88782f6a2931c943a5824f11de42a417b47f583ee1cec2c746858fea229a33fc6850ed619fa8a3c275228b1e9c20751438e961dc434051418fc6219289fc40f05de209c431513d91921a0a89dc1dd041544e6397858ea26f219c467513581aa0bba88fc7f310c9443e12383c2a21722243ed51038cca0be287ec7c310dd438e3918572a1bb43043a550bd913e14f2858c1890365427e02d805d04dd42663e2880aa127209c177508384a622d23f2c10f0d021f94467507b8bea447a826c0f102212abe0a786ad067d2a9e005801702fd290e2fa9082921309cc8854907808a41ea482c42d154d240e21790fc920311cc87148ff8f3e42fa479c5b7221d23c60188aae91db1cb484c48eb8522440a471c3fd21b9236e1fb90bc9197108485848ab8b6e427a454c423209922961459092865f0a3c19742f787fa0bda256c425095921a613d8a4288a3108c22844578846115a1b4c3fb06d10a9614682a485430a3415042a3851a0a8a17cc3fd05f10bce1fe82f2877f0fe41df42f587fa0bd214cc28b05310cce1478332881b0fdc206440b87ee102a204c3f7081110e62108438887b108421e4509884e1422229c42308a51156211845488b3108c22c4505884e1412286c4270a19141e21385068aeb16dc2ba44d18b761342402c8691009219e434886690b321a442c484990d22122419c86910651fd643487f48fcb21a43f242539156094a44dc8ab113520064558800910f22ac443488f9156223a42dc8ab11491f8e45587e28fe722ac3f9400990b6002240cc85b10311f5e42d87d68f8b22a43e248979152225a464c8cb119120be465882e904f232c413483d91c620f244fc8e3113d235647988f0914723cc451488591e62212428c8f310a120ee479883a904b23cc41248b191fe22c23e4c8ff0f91222647f8888909f23fc427484191fe2102460c8c111a92136460884c83cb236c0f2487f91b621fa3ecc8db0fb1212e476884a901f23ac40747b791d61eda448c8eb11211dee482877a91fb24243bd48b792021dea45ac9070ef522ce481877a916323f43bd45cd91661732457c8b10b9922b645785cc901f22b42e6480d916e1732405c8b50b99094e40682529013202c1294805901e094a3fbc80904a51f26402825283cb1fdc0f240098f9200223e2c7c500111f063e080088f7f1efc00447bb8f7600223dbc7b7001144ce0249046877b0fe41de43c187f20f021e1c3f9078515ce2db85728a7716e429d453d8b7214f229fc5b90a7d134e2dd84d28953109425444ab884a12aa253c425094d142e213850aa2370a4c88d44478852111a0c0c5bd0301439e1ff90e6a1d7100487550f7885e43da856c42d215942be21690aea16b1ab485a509d885a4272837c42120dd41b614a906ca1370fe484d50a5885a4292848c423212111162148444a0cb10a48325131808e411a575c5a915d544be0248442861b101418644e58b82139216ec29305b90b8614982e085bf0a4c16f45898b7a1622220c429088112ee21684ba896b10b425a44b3885a12ca047c295011d0dfe201837e8707100c1c1438588060e12289c42f0a250f7e20083de87b310041ec43d788020f5a159c29105650b8e14982e28dab0a4c36a4339852a)) (q (ReplayFast.packedGroup 6 0x49fe017860908e6014c20183ff0f9a204445c8081114a18cc0d183990dea0ed4670527da4f6349c25f8c11180949ee200840524f3195c05e82e4a4e7121c9395277a4ca142293ac02f06962292939c1a7248a101420185cf0566002c82551dfa3be18ca938ca4f24d349a457a526f801e411a936c7b710220a62935c5d9096d49a61c78393163d46862f991a11149499e43b87ba97c304d41a48be0a4cb225c40b52638806101492fc61f00d60aca92ec039069e06b45f0525b8bb200541595259813a005406f525790320a6292ac6f50ac9494e34684ee88a3182422852518aee4272922c487088148462a0913b80c211a288cc5410ab93266117840107fe32463ae83ee991f17fc8984c8b90621f8c0884c85891a320e2fe844099031004201814f0d5a0d02244c049091131f620283ff0d1a0c72627c83311f93046200840523612ec60b691190d812ad611483e895071a8c19d4a2588020ffc1f441a7989e495c63e81a7069230441a18c810696326434bc40307fe0734194c7170769069e0d382c1034e495c63e840307fe32442f98a25190a00f44528817102a204c34587d50fda23043de8a83065211d45d881d3076a1bd438b8c990d2a1b04297852318221a5c64543298802100c1ff843b08722aec5548ab5065244ec64c852f0a52304464791e1045a320a89dc38708060ffc357871715ba0ed43d286db0346074c0e6870117623044473808302ce14ac400827b019e44ea644c22b20392a0e642840307fe11b464483b50346026c5d8808100a62a0a644cc910dea2a14541c47d191128960d38a83144a11b464885f3034e100c1ff802f114a205c40987d50f7a484437a83b503464912908c46d0c66182490852458102014c908c477191146c605882dc97c305b483388a497331bd41da4a25834e2894541c2bf176128960d383ff08062a0c1da8c910be6495c63e802f114a204440a87b911821bd45cc8c8b192228942ae4b9988020ffc34d84410bfe326436086bf0a4e147c39f8c831822494c6474a839922069c0d183b303a62ec401788a51022205c3dc868b150632642ff86cf0da241243508049008e322c6088be1026e059c1018c830eba323a541cc910766074c5d881a3039a304492a816d0a4e322c2ad8a258a6a15046448a1f88e61824223c05308ad069e64081a7143e32145128add1506324416386fb013632642ff8446950712345414ab3807205b4552d067053128965128643150717f4134825b24a128963c287930e3e0d741634a1f834e068c134825b0bf200f414c881710261a2c3de8a1f1822075492a809b012a02240b6852f1932289437a85570e2a3244541867b09f12a16237860921a52a0e31b862f08de180c2348c88944b287c608803d0bf20a6440b868b034e068c92a816d0a5e32642958a24944f10141ff831c943f00f42fc8299102220d40d38c8124ae31f41ff9211143e326438a85fb15ba1b4434886a1191604f41988391157e1474512cc8f219a320a50fc1a724ae31f42fc803d0532204440b87ed03962ec490887d5106a068c6408a1f08da11c4644868d0c2628942ab8469009a01ec08384f8944b184c56e86450ba61a541ff8a23191604f4291833107222afa511c54121d9287e01e85f908764914291804d00a6322c64489ef8a8212044f6c61308d1069e640840307fe28bc92c8715034d1a5e020848f828a05f20d3c40307fe3204517925924ba1bd492b8c7d19220b1c2f988a51022205c40988350d161ef492d81a718210d762ff81ab891e111a0d3d25500de100c1ff8a2f0dea2e6420083f5080a04ac0d38a271446289450f89db02ce0d74077827b022207748d841a788020fd42018405034e06ac4f7838f154a2a0c19889ed0b921c9c34b80ef022218bc3ed86630f4e22c24f7c40107ea10141ff8a85156627bc07781110fb642a43e483b905e5496e020817d002e496c642925f24c304ac04e525f88da120c86986091911496e020925aa4bb00a4017803d1762321492dc5ff091e412292cc40307fe320451787850f261c7c92c8029007a122464252599902326420183ff145e495c63e86950bee1bd414c881511821afc39f840107fe0fac64152578802100c1ff833b067242548fc86a3025e322c6088c990a4e0d5401c85f70532205c40a868b118205b492b81a30dea0ed45178c80a4af1004201833b0d221a8c3608c98a4ab1004201812f026a0ce463e5253845a0fb2928d04924a201240ea52518bfa111a927c6a121ed49361fc87251161492e420885ca4931e9c8b0c27b22c11a9e35586a6a48f1c943a551a581e64692922c02f0bee0d44921c0812483423414c40f583ee1cec2c6408d81ea03dc013408583d2079c0468085004d48fe8a0840ca47b1c941e0523b8dbe06341b4523983121b6429e5237908a214a91ac5f9087548ce3308680a4630e4c0c386db06d148be0cf8550a45b1b64380522b83ce08c2801cac310e2400a0a4c14d029209ba914c4e509dd122e24591d4a44f09e43d083950819463e3d087230b36463a912c40103d609ba911c1eb07b946ce81191b2a4430a9c18651ed831a47b290fc2cb22b5487632282c6a437087c8275219a3f2408290bc3c3081e214442f51af87ca46ba8acc72922b148560f590eaa4271a8c3685211839a072c16350c983be1664864520f84c2) (ReplayFast.packedGroup 6 0x41043458a2503f608bc0b38d4d03460ca40d3860b19ba2e9c1ad8bc5054a00fc02680591a36047c241809c982f09d48e24bb3824e038a342cc1108020ffc60b852b0a5e328c62b8cac85ab30442fc803d08420b5464e8c17069204d464f8be10532068c40b868b0fda05bc21d88f103f611b43428bb2993f304464e8ca519b2327c60882c11949336609a83490bf200f414c88170d160b0c0b681ad17650a76169829c99630d2c1a48c4a853b17e401e8421051a0a7493642d5988a330c2fc803d06920a6421082d4954b2a940b74c27827a309a16ac2d51021315e1178c90984f1a6c28542d5834e0a342008403080a2aac55b8a8706560b5214fc1a7051a1004202829f053a20343db8647013e0b925e4c7170d9d2f0643388e897771bd43194b9f8f4a2e7638088e910ce1032569c7a5081902962b48ad280ab0a34052805500112e4e2e8928a8d0b048492c40a7814e2f6c200840307fe0cec3518c5707d61e34200878507fe0fa4117875e8aeb07ec83543f5a0820a8a053c31f014e17e42fb8cb0814f1a1495e83f5177615d45ce83f5257a1a145dd857517ae32045fc8525026e2e4c01e83550d260a640538817102a1a2c4608cfe8aeb32046228bc11a6a15d41aa8525026e2e7c01e8299014e205c34587ed02da05bc21d81a3035a07ec2369259179115d62ba8d56978332045e085250a5e15d469f4bc1807a32041608c2706aa0a6440b868b0fda10ec23680e303f641ac0b88cd9034606b45e0803f013a418e00a80e0984f00f48318c270532205c345816f03f6038a92cc03f24b134260078ce7803a037a613c40108060d3c19d86a319cd2f4e00e800f01c12eee95e8bbb024e2f5a5ddc1a71776041c1fa803d0d0a32041a78299102e205434587d511824b0c6138d0917a6149408f8bc097a7069c01e8107069e0a6440b87d525861a2c5e95063825e4a925e9c34f007a047c640840108062f045e981370d4605bc1a081fb25813426640852f023e2f0409b869319ff05b4360840307fe0e4c1cd8ae6984f069c01e8107069e0a6440b87d5258630041618ba097770fd401e92bd0d0a32040938b9317f22f5c0538b9d8aea302a053c355014d15d6200840315050fd695e868519020c7c6848b9d19fe309c01c92bf18fa4b145dd80a785321a4c2938137084e069c14683f51022205c40a88910d162304284850b20d605b436086c30db20624391859f03be09c43ce870320c6239c028885b04a61edc05385749777041c01c8bef1776069a962c31f19612eee14c88170faa4b0c08f8bbaa58701440d6807aa57f0d5465852bd8802100c8fc42d5853e0b5440752bba4ae2362954c1a724c30a6c1634d178d1a191260fc05101011a16200840323f21a12455c6fb0d811a166868c810802100c3428c3517ae22ac2918d16974f069c311829b00de0b1a455c03d0842069c305840307fe22ac5d3805108ea23c4435887310da41043eb88190f7a0a9404088a521a60e340d186f5076a307a455c401080622ac68bca83189522ae6408c35007a069c305840108061a4c68b92a90672005c455843b10da1ef495d8630915700fc23681211155345e01f803d114a205c40a87ed118210ec360846d08de1bec6168c1f02420184455c1d301391a16686803d0842069c3058c81051a100420192bf114a204440b88150d161fb446092610a5e41bc478843b08da11bc95e86851782345c01f812100c202740d181d302da336409786fb06821a443604685912204dc349906b02da203c284850b0d821b0c1388189093e1c8c2ce88ab0df61a140db52bd9122069c1468bf917422fcc09b869300c2203c284850b0a6a127c23284d517ed498601e88a5102e1fb434584211902100420192bd17f2302c09b85250d4623c421d816d06822e8423681a3001e005c93052bd807a2294640840108064af45418d3ea57b205c3458401080604dc292816f03f64af41a092c1801e007409380dea57f1004201835506764af63518d58a57719ec20283ff023e0c7295cc127144d4ade40c88a4895715a425552b588e64a4a959c07f21be18c2958d2b1006200ac5f752b1977600dc5d0527b97c649ec5fb52af8c1218c2956c05f252d4aae35090e4a5530d441aa8c1e956b0a648bd8438834f069c15c8ab4a54f1c5432252a5826e10042018c8106821a8c69f52a3a16610ea950c22b01bd4a7e1a88298a4e700c421d90b300fd496e2008403080a31be16f925b05b92ad69398ab518b731bc2f985f118b531be68485f918dd2ad69398ab5034d4a7623a90d2a5371004201814306814a6609092978082072c249809ca0c341840d952958cf618c2731c52f1cc54a1601e928505314a4e0298080a523068c2af528f8df62b72946c039035a490a945c5e10d994a260d18b98a50f002c00b817ca33f467c317528590261ef4542527fa37e0a6255acab524fd4a0e02981ad010149fe66184010806101419d83390bb6344e00b82b2996310042018d13150632c255acd51156a0adc5e64ab5a4c6347455a8c74a4fb17641594ab59a1a49f42398ab5119549f6017860908e6014c20283ff10e621b43eb87bd00fe18c4083867b06392ad693e802f0c1211cc0298ca724fe1ee422b8535156a205c40987d50f7a0204319928183461bd42af4ab588020ffc45282e7069230146228ab519e5))) (q (q (ReplayFast.packedGroup 6 0x2fde43687bd10e61f5c43587b90c120324029863123e601fa5f5c06108c92f8e39d81f707b92f86035914a974f1eac8404ba1874e0e0a4add1db0c6123660a490e491af016415144ab81461304255489790a20f0241bc2e71b291f9e3f3834b069a35ba3f3cd7106aa360a3e5c61308cd173619f85758bc20b8a2b7c41107d50a7627d8593053910fe3978588853b16242b484c116a901d632b84b880ab011c02180490bfe10fc2fe805500160034007802900ea149c720800b001a003c01480750a4e0a7478b43338cf613ba14ec00b001a003c01480750a4e17442f68137005200341738fcd1eae0b8c1db83c51f021a6c1a4829d066501d603a8ec28a1315940ff87af0f3101d603a8d7c83fb07440e1826e80eb174c2e885ed0b9e377c03a81fc893f16ac0f685b2893b16ac2d9844f83da16420ffc5650dca15720fecec71cae3ac40fe84b71022132c3dc80c909aa3ab203ac42701463b1c72b8693051607f4408883500ea193473581ff1cfa0d2c09e83330f6e0edc02882e505f639820ffc33f078a3a5a03ac1fd102a23044088875106a147c75f828b0d26311c62180a3084e203c30386050c12182c7568467099612b42b385030ade1edc02785ab0e7e07fc73e80751d2d07fe1a583310d7e1bec37c91f506d107f60fe92751cf90156014800f001a002c5f580551afa07fc6ef424f8c16014415141ff8ba617442f685cf084e3b1c72b8693051607fc756847300a62cc412787cd01a201fa127c6090f72203c064849d099612dc75841ff88d214d40ff81fd1cf907fe349813d24ee49d20fec2e71d2e39ac1e2833e82db1cfc2d540758b5616b41f2833e80ab17442f685cf0052003c006800b17c201546c68d6b06aa01d495b889880eb0d541458693026e109c284850b0a6a159c23484b91b7236f430480a30ad22f8c6e3844f1662127c2e687eb0aea16b202ac693026e174c2f685cf0fce01d45d385ed00a90326304847300a6115202ac693026e109c63b8c731dba0d34064833106661f2c46b86c30d821e7439286f50dee2e8444c87ef20d605b40ff81fd040606943a588f511f22114129824f00aa1bec1b447cb8d2604dc345889702da2fdc28440c98d2620dc41a889711a21b0437a8ba080eb173c2f68c310d2604dc2e985d100ea0d4c19e80c910f62264284850b0a6a159c23484b91e021824239805308aa2cc424d8f0481930d643e58c2d1d920dac7714075826e109c06488d711b21a2c03a40c98bda1a4c09b84270d821bd45d088990fde01d6835816d187201d4565895b0192002261cc0d516612e86349813717421422618c693026e2e9e1aa8ba68fcf1a4c09b87e717f230c45d3c2991022205c40a88910d1623045d34c3197f230c434981371132142429a84691bde11cc5634c3197f204dc3f787cb02da06b46f4833d06b20dac6f18c2d8c16482a5fcc3551be91f9e3f3834d06aa379a3f3c693026e2fe40b687e70fd21fac44887cf102a1424452853508d24ad46f74bf983461a4c09b8bf91122234492a86c097c32f847204c198c1211cc3194be1826e174c2f68029001e109c78b8dcf051649747d28be11f020cf419f8fcd06b20dac1e28f371eae182c02880a1054a2ffe40e87ba97c304dc014869b06922f8414c81a3102222445fcc5090a6a15725fbc53517e7068c2ae4beb9d8640642e885ed0b9e00a47898dcb1c7e0d545f58693026e00a4006800b0a12142c29a856708d212e47fc900700a6028c5f14beba4ae22625f1c35505161a4c09b84270f6e00243f388d111322e9e0b686c10a12068c5d34bd791322f163f7816c974f14d437a8560974314d42ad4ab78de248ba543c5d10b9e13542338a25802a12da342c035005e3592052cbe5014a0d0c34242a1a1fa10f214ec2a1053102965f58a2517fe17e401e81a7014a49ec14e8bf90d421a5c5118be717e60d6c306805905320a9440e8812853b147409e829c814b2ffc3c682630932163c9278bf90a3a0292512c40107fe08b464846858d2e2f9a197c6a10aee43da195c5f9007a0a6214fc29f1a190b562fb869505320cc4150c83510210a7e6798c75014e069c01e85f905aa2f945eb8349026a0a845f1829f17ce0d6c14c8811208220d419885c90d221a6c1528bf9009a014402c8ba117e6100420284830a8211a487285d9003a0b9214fc29f0a5614bc5ff82d318150a7e0538be505422f8c09a83490bf200f42108401080610145558ab7150e0cac14c881110320a7a150c13506920a8414ec1a70802100c2028aab156e0a7454342a1826a0d242fc803d0a4a14ac2978bf917fe302c35082a117ce0b4e38b90cc8543069c1ad82991022410441a887506620cbc2e585c905420a94169804d00a201645d08bf30906150423285130996159c2bb84ad17ed0b5620083ff05aa1a1460c852b0a5e32f462b8cc88d0b0b545d386850a5614a428e8c3f189630b461a468585aa1a145d38bc50a4a14bc5128d4d1a8634bc616c5fb0d421c543684a25845e28925e2cc3f187232646588c4b0a4630d42fc803d034e0a645e288110b8e180c3068875185a12042a0846308d2132c00b85150ace15dc61880ab09592e9e5d38c44978b17e401e8421034e0a3434a834b0a460a6461a8811101e191c326925118612e9e2fc803d08060ffc1a481350a5614bc14c8811102e) (ReplayFast.packedGroup 6 0x1bd466e462f90261ef42f987c30b8218cc317846d0cf64a2a66ec5bf190f157c04d855a851f16fc38b828e894b14c401c81590ade1f0c2df85bd0b8233746438d1506aa149c681851521e604bc00e86910bc212ec67e84a5177a0aec68a87830f22188c38f928f19a5337629880390be605640a9856f0f8616fc2de85c10a5e3f0c21790b50a2a43cc665812f003a1a442f08349097634b494286f50abe156c252809b17a912962f9828b0846014c14c88110f721edc40784a5019114c60ac853118be14bc63d45318a62312c63444ff99b6054c5e190fb09fd14c60ac852518bd13fe87a81ad0dea24020acc56f09fe174c87985ff1a9e44f4245815889ff06ac2b785bf0b7a490c89891db02b3054c0ac8bc30a4e3ab45ea415982a6406c697843102b231a42938ead18f5056602984730b26108c3e1828b0be6337494989010f9a1f5c3e786f50f7222fc40980c908ae18c414c86d90f460d541a781590e021edc473889b0a6213fc40784a51a5a43346774cdd8be61f0c0d181610532204c3de8cdd0c65490e0a992431d5a353e92e8d4f0a4e34ca92ec52d0a423502921c5bf0b7a476e9378514a29700b49414c998f0616fc3c890fb193115be2df85c10add30c601c8c309ae314946f74d21845205ea68cc1531d5932ae2df85c108f2118a3f4c7cf0fd132362df85c1191a445c68c4ca58b7e054c87d855e994308a40714c998e3e157a648d0410f99310e0a18c3d808a05f260ac03d24fd2e6e028863310360a8a5cac0b105c12dee38b8200969b333c1a18cae91a71f5c43d48bb88fa156a459c02f00a2490a440c12709e9133e11584ce90170e548e981b28fa334ac2b48d3c8f8f476c8694007800e31e23e1c5bf0b82182c304856e8e8700740bb4007800e355c37c4741863a0ad418646f985ce32aa37bc14302ed192e92e886c8c9311d44654607820e11b4278456f9a42445c64b4007800e31242b78cf68c0b08b42de85388adf16f46b8456b9ae23162250c60b0c61115609584f0853b16fc147c49303a6158a02bc5bd18861d742d540079aaa0a740038c3d186615bc6268c3d1856015c6268c3d185614a4260914a80af181c29485ef006e32f443788c110d61ee42128b950b7e16d42de85690ad630dc21790b5183a0a3c34a86050dee1be44078649094222d4450864b0a7614f4237805708a9192e2df85c116d9181e2df85c10c16182460a9117185d181634a86c10696303a2b7c4c10b7e16f42e09081186e15a4243856f185e2d745a6844d166515be2df85c119311336648846489571e0c2df8791221249b42ae4007853a49ec0034201839a43d2003cc731a7a0a746a58007098614745ab413b8b7e170465240d7839a3152003cc731aaa16fc67e8d151a0617bc349851f0ade1bd437d8cd3039a158c249813b000e035c62f40078ad2109425588810f8e1f0c40580070a1504ee2df85c10c161824643911719f5035e2da8b9b0c92355437b86f90c961dec46485c7006a11b428f86930bde2ef406b88930f7a1a0431840d78c9216d432588b5114211b42b484c1014616f42e085050a16000c0c5813b0a7e035c2668b6e81af080408587d101ad15be68a8c731a06147c3498d550bde2e6c2da8b7b256a32d462f828b0c0a171c3268ca10ade22ec469456f8d7a1b0439f835119da334c1e2856e8c0b147c2b486930bde109425588810f8e23043e1880b0d7a141428586050c0e18243a08743031622ca95ac51f0d26309c44888d10d820d2c62f4b7b9a2a31cc681851f0ad2355405187830f2211b45bd871f256e33ec2398bbd0576321c1468059257a32d495a803518bd4af602081cd01820974132814302ee08dc95e83a906714af61e28ca105ce317a95bcc731a06028c2df85c1222e118c2328c870bb60134030828d177a00ac95a8cb50752023a95ac425184e04f43e04b7b8b7a2dea64dc5bf0b82326c88b8d22a51704ac27b527b8f061e4424391a3221249b60e6871e853b49b48968d4b1a561e2c93d829d25154a962de859916c14a2e6258d3c853b147414e527b8982312c2de8d030ad22d8293bc5bf0396124c2ae527585f60aca756c35d1d5a468a936cc33187a312c61b8569098216f45b04c278ad2309a92ec7bd0c59495e0a1833e8fa31f4403f4c43991e097413285bd225a310a92ac0590c1a1152917c5bf0ab9482e2df846d0ab947d62e08487024e13c23e0c7c30f81468e2df91a2a17316fc2de851521e6005c2ed90b8a3e713c48e2c31b09dd468e243855ca29716f45aa513d8f161e0c2de85ab0b5a08bc3b050818b7e16f428a90f30893003c2244eada1f61c5c24391089bdf12fc21e4d838b7e16f42e084b5096600742f0851a978b2f144394d71845a16b26abc5bd0b8202f432b84ba9a9b050c6a1c6a3067d14e63ae85ae899f16f42d644cd8a7214dc26784cd210534d62de85aa9a5f16f42e084b5096600342e890469a3746343a34cff878a0faa66ec6f521e933662df85bd187133261e283e8997b130c21e4cb1828605f2656c0f3234532962418bea99471e2c3c1822d225a1d823ecc1370d2642623e8c7d90fa1327e3d3840a993b44f44314c9988ca118c648c00b0b9e41225fbc8730fae2fdc9494c738b7e16f461f4c57834643d2625c6a121e5310e11885ac987f051428a4c39885e42d2618c3550531)) (q (ReplayFast.packedGroup 6 0x4c862d086bb0e9d4c4635b931089a7113436f84d2a5eb1e7435a92f4899310cc264531f8b52453298ed0610e014c6606a815b26314c6e1e282dea633169c0dc88030e9d4c5e00e801702094c560cf8384a6272fbc6a7847304193c560c6853c9db7164c0dc4e4d874a1c7a5f7cbef1c9a3b6c78a48d380a6287c3dfc8d300fd083610687bea6231d1c3b787009db70d341aa8edaa61f0f8c19f488d90f2235a269c88d09a54c3613f8d2ca6171fec0dc53098866168c7134e75803a07a473a5307830e0d9a982c07f26071f3c3dd53018b1e16240f890e4a5ff447c68c52fd91aa237a72ac595165139365f78e549a9f353c7264369908a0da2779c47508e63bca920d24100f54bee01e843ca5f3413c0d052f78db60e4c38152f58b421d3a979c14b04dd40c68188e14a5e3183422c52ef83ee07bc28c52ed833e0e0a975c01701394ba601780351ad54b9e71f8d6b08e638c2972cdcb1fd611c47fc52e38f121e0496bc3e50ec5235e30688d6a3cb401c71f84bf1fd5366e0a592d68fcf052428c420f83be4794901420d8fce35fc1a48d9a8373083411e820e836b06e411f81b4a5c3091410452df8696382296ec84506cd4b6e420923aa4973c4c6c684751df53c0e7d18da308ea3e4276ac34d1c8539367818e4d069a3b52782cefb1bea12fc7824dcd83ee0f7a6ddcf051df612f47874083a166020a6c7c0510f95206e305824f103618c23dfc7e71b1d13463d28279249507962068bc10e05057e6dd8dcd08de36d2054c6b70f3a03c42dd82770e02239c46e87f3111e094c92688b1036606dc268813301521c8c0ad815f00e207943df52d980d2152423452d7878e0cfa3fec83d0ff94b563f8884511c20d9c0d9834d0e0142463ce86b70e01339e0228ce690f3207c43c9090a54b0034952527380a649ca925d23124961032969c02d1b094b462398f00a59f08bc0714fd188e611d47e852cda1be01fa673c22919ce05da965c24f1cc14b26153838297430a9c5d052c78e2e15923e5c031258d121624280610f954b1e03f90b311954b160f583daa587238446352bf8fda192295ec3090cf14ade25f8e1ea56b02c407052a5802a0272947cfef201212fc720528d806211d4028824f192201fa945c27f04614a1626b90a492b7256c21c528381720b8293fc30905bd49ee0f381509487108452148d998962362482c64f120922ae2f788aa814b029c0524d71807635c216ac34b05a949de1a7928ca367019c8d9526f8f3e1d3a8b2c27b22c9331e01c8cc69bdf00dc6f745398be214e25d3c401174d32f601b8cbca34f03cc8d3517383c645ca921c27b232939ee2fc92428337066c73d526d8b464a925d0c19317411a1601e8684a4bb09d48a848f1884223c2575c5bd15d5490e01e8438a3cf0fac1f991db83d60f7a324c5f10c9146fe2bb84b8a27b08b40bf5133a09e05fa85ac041039605f2308c60f0c221e621b3c6db06cd422e00e800f024a089406f508783da16327bfc06908c93dd612f825704653abe30b84669d5b01941374e7b855a0e0a73ac17d0465353e6a7834b06923aba6a7ce7506aa3dd25f7cbef1efe0d5473d4bef86960d2476240a5814a2fba699c6a7067d34b62e080f904dd346613c81b29a0f0a44215861f214d33f613a827b04f2276267bca9f01de2852636c4fd0b323ad262bc32106ad2ff632b80bd0b5212e25fbc66f0bd52e5e3cf8680954b03c433084d291d302ec2bf84b88fdf02c417146cd8f021e243af46998b7a479a317c281083916d61c8838f14b115c61aa834d18a514e623791248a6f170409384f6851f04dc559415982b205bc68841a98d461b320d2c039154905be68c85ff226631220b4c5590da105660b481a50c5e188c0ac800717d905662b7846f0be2056401d843b10e620646638c5882d30694317828f02de14dc0d28bf70c5e15bc23785f10f86056401d8137087621cc43687ef10321ef46638633035205a229bd27718910a3e311828f000e3022147c0310ade11bc2f8815925464a0a0b7c56f08de17c43118ba5175e001c0198cc702b246fa0b4c169073205ba0d4c5bd03f614e45ef820318d906966728c9719fa069401e85f10ade11bc5bd8c4902b206a20d2c62f034a2f7a0d4c43b10e621b43eb87bd17f9069662a856f08de1f0c2f88623000e00cc0ac843b10da1ef431986310f4621cc3eb886b11221ee45fb81370d5e16d45cb828f175e014c064929308ae49cc33081a5035214dc91680f111ba23a440288b10ae21a642854bfd8f8618cc37a8c5725252fde3178c4b192e2ff45fb8623000e00cc2b7846f0be2056421d8873103200cc6348cc7869e0a625fbc2b519b518be2b78bf718922dec63c8ce50c5e0d0c663908b19ed2fde060856f08de1f0c2f8803b02b210ec43687bd0c6618c43d188731032325c63c8299069e2fdc6728cfd85762f42317c46f0be216fc6248c79007a0a6494288170dea1f542af81a303964a4c5e84531995e0d2462c44ff878a0fc2252cc8f227905662b781590a62129427f834f02c233f4669828f0c5d33f6625852b0a4a34cc67882d319b518be62580390be6340c5de8ced0a42240468386f5219913fe252853102b215bc31784ff1a213376948929289ff312c01c85f30b7e14942378bc309fe0a6438b88170abe1f54843462f8a6200e42f982990c5e) (q (ReplayFast.packedGroup 6 0x379a765ced51d95506600f84b88a2314442c854178bfa4122a0ac46326ee504e30d87988c23184432253898ba217849c451b595d61cbc8da875ea82305d40b984051e4a09bc0f49188a7131cb49c4540f85220c32a06d0d706194fb615a93eca673022499c540b80ca1192414c27b081d0be6331868110520be29dbc7a3276d502616593ea989f16ec1fe8665189e0be2a03d23f021d50160c981d4a80700e414c906702cd487616182c103a93f967f28fdf8a423f7a2efc2910bbe175c90e54018bf619142ed91c6a7ff1a8428953fd8bb619129fdc62b0e053b167628feca7f319846b45153a2a6044a9fbc661051d49260789248a7eb1c9490b53f384e6033410753f18092412a9f7c6530965225e11f823d112d4fb615b81d48c7b18f431c90a6a42f0b2c3d3866327da0bdc1208247242d4fb641590a910a221741e1823d22894fae65691a522bf223c418415982b23552147c7a722be102a0b8c5f90a4a0a3a0b5c171000205aa953c52b0a4a38d2307c60f254d4fa624f928b0b654f9e26b9050a367051c8d952bd8ca24af29e9c5f927a5278e13b89e2a6ff1e8c9bf530787264c1a99dc6f1267545c63329170a4ff194493f531f805e2292976c72f263d4a1637892eca42b193c9424e1187ca4852707ce131c2211bc7074eaf89b63aba9f2c64f09653d567898f551c7d4f8e88f8408a02316745bc4ab58bf200f455a4e258a4e3892762d0110a4a3b12774cee91bd54f3e9f193cf1cb14f8e291852f1ca11b162fa803b0a5e44743624afd830e062457e53dda7ba4e3295ec61925794f862f9847300a6423a7a1cee31c2a0b9c7a153df8c2e136c33c4d69a7ba45126b3cd6708de35a27fdc47508e23fea9eed13727593ba677384bf1dd14f6e0cf855ea7b33c2472985271e21443681c910c9d0b3a0c74585231d093ca609b85251e514f5e291907aa7ab17cc80c53d38be23c4a9e8c5f30bf23faa6e1c03120f536d66da852f0a4a3e726dacf930a4e3e2a6d7c059051a02ac84c4d7f9b5e35cc6bb85231afd36be6d7852f0a4a370a6d7cdb50a4e36ba9e7c5251e194f3634986c2a7973bd472585271df94f262b2855b032a15427aac2e71ea920de6b588371b194f1e028908e86130c249af508f805e423c14c44e189c2039a041c8cb0062020a9e2c03b0a5e41ea9cdc6ad27354ea601c8d72a6e34ea49b853c3873629326ffc2cb1bfd32763d38c9d228d4f0624882c683cb09d40f253bf83aa06542ad534987264d229dece1f1e920b9c77753bb829214529dcc2cb19594ede31586828fcf1e5c3ca87e69d6b3ad42918ea09b1f17e46c753698db24da2519c391073628ca17ac2cb05e938be2388e2ea76b0a4416353b38f4e19f29d8c60b23414ebe3d3867d173b44dc8a245b58f4a1bd436d85b517394eb63d38680a7572c341658a94a75309e413a8a1ca5e71e240f792f307bd315e41e8c56a74f137c08253a584be099c05f9038a747193c26b84b2912f225c1b3484987f21b6c1c6832111fa212442c900386ce09141e04ac38b4e281a438cac3200621c42618fd881530e6436c818901514e865578ab6a73f01641524897912e210a9c7c7a5271d4e7607880ef15314dee35b879d04f60e5c46d8bc1978248b24f1c27904e2278a7acce811eb20d2476f51238f2e1e549bd912305654e6e0a78518a6c34d842a8539983264dea0f2c6db07220792978c05925e14e5e01f809ca72b118403651c3848a470a4fbc6d913ed200e3c4878f10054e4e23792aea72311bc6a7538f8f3a2cba979c7970f2a051c979538d8f4e10329c5c14502f14e26368875ea70f185c2355385897e3a929c1ce57069a3b729c0c6a306794dfe3d28b2aa6fb0d2c73e41e58f4a079207bc0f700d94dee0339358a6f3166459453778c2e118a00cc019002a002c156903b00d94dd67c38e81069a3d62524ca4907362d229b9c7a526d54dc6520827114cd4dbe8f68321160d2bbe1cb8aeea6db1ad47f4536b8f422e429b4c6db15f94d362d3859f16c1470e13a934d238608129acc7970f121e543c093589fe73fcc2388fe4a6cf02bc056826ea6cb011c06e536382960f1c19c536180ca119a9afc65105c14d7619091eca6b702e41375359a1e20aca9abc5e90a314d5650e816514590396022874301c94b863d2839b25c14d4e0ad82710f3a1adc9a453518ca20b7a970c15d0b464b8299ec3992679418636c818920c21c0a3fec1dd0d72059462b87fd04094d3e1f983daa5ab061c36d92d4a69b09d4206534b8bb6178433c52e184e2103443088650fe220049705349830e1b6c98e52dd872a2b72941d21307010f661ec928307b51fde96e87f684131694104534788fa15429a2c291052a0dfa9a1c65117294b8697081b297ef19cc5fb53418f3a1ad4380533b833e4cec55b52b79f764adc7d8533f8d7205940678de0a67b058435c931ca6771ab41c25339855201b296dd2db11b94cde0228178a66b0a5421786ad0bd53bfe77f84711df14cce14d923aa6631a84368532f80160aca996c1ed04654cae39287498d6a1d22994c10504dd4c9e1f28760a64b02d41705323a1ca1642567cb690d722b3a445d1731116469a401c59104be1542269c0f3031a134a104c74910060822988c6bb15b90efe39283be9137238446a93108a67168421981610d764c84299889b11f1) (ReplayFast.packedGroup 6 0x198433194f7935a53144a754f587c623ea7dec4bf1f7953ce2758923019e26827a2cee51e8a0b9c70b54f181de4612a77c3fd29062512a76c0cd182d309e1328798854300f42fc84bd0542309aa75c6e706fd252ea41894aa9d307ac1eb450d8b7216dc28652a18042004c95054e78fc6490a89ec025002644f2a72c22901b9538e2918744a9c31d74369539f8c1a4e7aa6fc71f209b1e1c3b0494984f6252408880e92981252643489489387260455b89c2929341344a454dd86322642a6dc3171321536601085e329af0b848d75451885a10bca2854cb8c821c7a3a5c5930e955326a6589d6a9070c44a645481a9065202107c96f12c21e7c10753f3939e275c4e3879f27e553564be8ab71381534e4e987a3139d534614083e721cd533e7888ed9068e3b826f8cdf11c795336216842f087d532e4a0859f138d532618994c509e914060c585010a79531e3f1810ca98b19dc215842d02061392a61c25f04ae08d2805d00b0a4a3af2a60c42b085a19ac2724fdd885210bc27e8fdd08662682a5fc715238d47c60f691f0939716842ca89ca9f9f11cc7e754bd885210b44388998934b10ac21680ef01e226924d7c42b085e061c0c489ae8ecf040c3b349af92f22adc4d749a5934a1d9c4a554bb86260b82a5ccd43155e052c0c046a98d52144aa5bd17f27e208caa5ac27d24494cb613e932ca967169453954b18e221ed2a57ce971dde0d547e654ad8f321604a4754ab83260e8c1c1861b0de244eaa54c4bf1a4d3dc630d86e52275381e7038f70a6534d9c99453d38d4214629e8d3d127a63beaa53c6c70d9217aa88ec2e105ba19541ed46c3a23a1b0aa52c03b087130562f8860b12b51d162fc8c1480ab412c02a84408cfb1d14860867c86631a541a38330a197432c0b553158de24c523e3c4750f8e19227b8cf711df9528e1429404a46f0c848fd923723d9525e0a48577277652142a285e1292d528630f82b520ee0acaa4fc129039e4a92a4ed0df0c65526e383855aa933032482d824ea92f23a413754958ca615f425c549389aa407aa48c0bd0cae0b82a47c6a50a31523605b84d9096949ae2e88d16950f2a1c26a9049001600349358466a917135423354898f720322a43c4cb019152162bb8518a9070d2c1aa8e70a9033a641a48f6aa8ff3f242978faca8fb148429e54238dce508a8a9c27b019a454aa3dd14102194fee36c93faa8f30e3c9ee420f8b3e083a47dc7b111f54e869d09076a8ef17442f086d2a8eb0e3c8dc54738d421b4a65ec529197951c62f085188dd316fc374541b8d4e0d02893c0d5182d0ef60ee83bc9763067c37882a70709090634981371761044e827817d02fe06fc893410d821a090408947038f46218443188e11192506c381480587f6061c402546f88fa1392863c731218d51b62e785db0da5517e3d8945ea6b70b7405a935a991703bc3318c8b11c5460613991809d0b3a242928f9096b336d47424acf96b23c2456753c3a7362ada9abc2b72509293e9e192dd149d474e13c91d2826704f40994bdb8c7618fc2f540a5814a2f6a97cd2f904dd17962f284b8829b05349ab91ba9ee3381c7b883491d4d51ae2f885f5203119162ec85d10c89503e149940ea8d31b9c1c05467a37608c27a5cf4b1df60b9c7154bff97fe0a8aa32d11f0365121626a8484a84b047c9cb53cd84f209ec4ef44d38cca134a198c60b06b618cc45c9041106a0a940018330a57717dc95d93cca0071e84a12828e91371e841cb88db10c2226c42f4f79826e149c349850a9cef3de473f85231ced3de629785251ef1315e1c683210db61c9462b88dd2121225e1c68321112d315e420884f2005214e62b8852988701e40d848a39c2207ac86c8c4304692276451889ca8b3184c23141f583ea5162433c8670e8d518e23c945aa8c3056c56a545f874a18baa2ec1f70e760f6a47dc3b1050a1072433c8fb10ce103a97ecd3b0a4a343a37fd2fd0dfd516e2ff844088f711ec220545983e2009aa2bd0a923255066a0c85eaa8ab099c2a8545384c21642a28c72f0b2145b60fb916ca89f1ccc39b85eaa1fb17d487e4743801a1d0aa26c31b01c5512e2dd8b6aa89300dc254887d0871511e9768b60a423120c90840ab8b7616dc055864d0959511602081cb013941d683a84aca88702cc02280e0a88302cc070543f86aa4c7a254c5bb0b6e12a287ec523087643f4a1ec5b70b721a4c28244518b7616e422844a9814612a2a1dd0fd287316dc2dc81370a0d1fde029845282671a6c1984131826604c409a87f6a86f1b1c3648bf6a86b100c373879880eb02f403a501f80d650d277fc6e50e3d3bce008801f01c13b4e80f82b29c0f3b4c1aa834b1ce537c66f8834b1c0d362e6c58ef31dfd50d630f84669b17362c6c2846f1b0d481e1e692069da7392c1a68ed2a8671a9c19d53119d7e3a9425e8eb09e131ad498846a58d521a943cc4ef58a3e3bd25adc5231e1106961aa81a496b32d6c56586b716b128de51b83c2a8631a7c34e8798978309ec3d28bc1081950be13980cd041550b639883dea8571c8c2cb8744a20703cc88154298ff6217c2045427881a092c43087f1241150963b88746a47f09ec91f52c3a5864edaa11c3ab22a948fe91f8110a8431b9c5d0520984ee4822a0fd11f271912c625884e4a83b1ea43af541b8eea1a0a76acdd1069a))))) (q (q (q (ReplayFast.packedGroup 6 0x268427c843500de175418989490fba22144db80d1099100963e48107086a11b400d838702fe13e4320831309e253041309451126200842f182e102fe179c01285ad235e0cfc1638e5f20591f26009810700420384736464d8f92041c33d85d5080e10d4236864d06391f2649183110042178c17089b7086a049c21489a108663d2a2eed4dd139d1756a6e8991062e0e1c217c17f13221ec4a41842d085e201c8b689a313764fca21ac99702fe1564498801b803610d4a6d442b8f5e532a0bcceff0ab905de2a9817e803710ac249838702fe10ac321817700361774a4182b3058d05de0bf842b0c860e1c2f385d50dce10d44c887b10e3e1b4c0bf842b0c861b9c1c389910f621c7c1ac855302ee068c37a85e7004a00842148013085a10bca68817901ba0cfca34825f04ae514420e875d27a221c4a5e90e90f9224e44ce8c6d1335201e4c48923129e273c8c0910f128253444eb442ba90610aa3e4c34f198e0e744258812885710ac21787c9156e2fca3e4c02102ee178c172801b0026068c04e85e7004a10a42ee842b06820acc3e4890f1226245448682cb100e24441ad8f1908e23c6a488c42908563cec2388f38921f05dc3e4838b128a05dc3e4838b0036177415980250bce0d0400981a3013a243c03c8958921f00842f182e5100e0b2c4ab48079b260d6c6c847c9803600842f182e50026068c04e89711222251c1658d9482ef05dc21ac39512d1083e373838282ef0e1c4c8817f0f6226ec4a9893b085e10b48b6842b290626441c389a302fe1ec44dd8953041e2adc4de80130042068c012817704e2201c0ad831701ba243c0ef84351386254449383fd01de03343e487f98ff20812487c91b019a377a21ac27103be167c90287f9135e10d448b89a50f91201e138842f085a45b42158ab7137a26444d1948312de25844a294ef12be167c0ef8189100e0c5c487480781de201ca17420f926a25e4138838b062e0c64487896b019a083a49ac935071624da4ddc3e10c5d254e0d18387134605fc4c887b1085e179c2ea842b0da6254c55b86e70e3e05fc4c0c6430ab9254e2f383871346175436980250346004c0bc9483003610a42ee842f067a0acc72d895307160d6c49a8e7702ba39ca4a9c5e7004a0cf41c389a30baa1b4c0d1801302f2260449b89530d76057473f83431cb1268e0bf89910f62520c01085e30e620f8c20e825505c20f724c5c6b9072e2f024a5c6b91781250e14287ad07c61072326d4c509ed13f61f1831c82ff05fc4d0449b8db60e349a0443789fa14f412290e2886b0ff44a5417f936e10d40bf89b70bce1754214842d085e1b4421b849b1faa3f6c2938e9d227a3ea224dc9b702fe17542f386d1086e10b42179001085210b429185251d66262c9474437885210b42178fd71ffe148c802417f936e05fc21ac593086a5334326417f82fe10b421794fb138e10dc24d84e7298a26dc0bf80210bc626244cb84331346250ca6b85ac9287139c4cb842b09d600842148013085e3f744e08ab71286250406f94f32611268e4db89d30bce175421486cb0b564db44eb49998db60e4438049438bce00944a1449b938e126c4d64943867a384221bc17f1cca10dc4cc85ac886f10b44a192ed136e268c27a84ef020e04ac2368491085210ac216842f135a271c24d8fd91fe240048038dbd086e13f446949a382fe37144c44999885a10bca7d49439cca26dc4e985e70baa10a4216842f0d96250c35a928f1fde404c2928ec71317049c95049439cca05fc216842f131645b42d5464d933216844dd8942886b16544e3441f83be1674893417f936e26844d185e70baa05fc36583b713a6009400d80210bc6107c21485dd085610b421786b50b42272c1a0948305ca0acc21a89a102fe16cc4d189d30d6a179c2ea86cb085210b451b928e886b40148068fe91fee3dec7a98f330d3604f421a84370c1a19346d74a37804a10a4217822f1912386a4e5c9cb085610bc55b89a1134616844e986b50f3a05fc0128db70abe064c99589c111ea2384916838723fd272e4d089a30b42274c35a85e70baa05fc365901702fe16aa11ec23d146d26ee2c991f11395268e0bf89d6933326642d385a3137526664d185a513311dee7dd8fb1097a3f1a0bfd33f02fe1deca66859328a2075c18d831729a6264460b80d513414cfe3bd842f15d625020bfc77b085e2bac0bf8940a6074c0c040417f934226dc010877b002610bc57580df13a6179c01285d50da205fc491933f12d139960108429002610b473254d984f24e326ffc54b0de51dee3bd89c691171e3c2a8477b8ef626dca41894f00420edc2f182e5134216542148013111626b427584e71246265c21980e101a237faa6ac4fd1e291dee4e794d307f2274c4e385b70e525354a7c877b11921a026e2d4c529b136de216842f0b22127c2c44db1a0ae30624bbcdb11b6e11bc6e2491192ee01e44884e6d885210b443889a09ccb42144384e439c8639941a58e6caa0f0f84a744f3d9e7a0d2c7a954fd885a10bc458924d0e4653f2a64c41127794fcea64892327e62502a7bc92329ee26848d589d6a9ab10ac21786d90db653524dec5b90b6e26f2a7bc0f101de53da4e1c42b085e06240c389c2aa0b03c48b055038f42275aa80c0f909c953fe3d0923e934b03a44d254fd938e53ee8b68988a9f3) (ReplayFast.packedGroup 6 0x1da41a683551d9d24661498f4492170c944d248ad86aa39ba434c92b071224a23e2c97f0712264a192cef3052a0c941a88327868e3b72192c4fd064a0c9c1738f16864f13f414a8e0b09fa0d141a18e59003e37da192c29505263cfc1a18ecc86470c9c6168323064a4262193c81f103a1f1419388ac803f251c00f801129c915b698a83b489fb17a42eb86d109fa0c641dd8945123e263c4bd899f04f60e2406884092282465227ec5d70bd21b4427c864307760bc4148831d075e113624982c686cb104418e420b852a251c72c8e7f0686104474540a986ca113410580a9128e0eec4ea893f07c23b52226c20b128e0d941f3893e86cb0eec054867b1291082e48f80a904160d9400f81fb0022037413983bb01de033408787db0fba42a441290c5089a0b2c4c1444d92aa113414a8293226a532470483431e8511361dd82cb13090d961dd80ef0f4e39b2105c0a904160d9413983bb09a619ec06691950fba1fec22689c912da43244dc444d928e0eec17884fc86cb19ec4a383bb05e213f4492420b8152134c1dd866329e21e7c1dd89190e46167c8e540a9923e0d9405483bb130e24fc06684d304e646544e287dd03be1fec493820a86cb247c05483bb135224fc1658273019a32b48bb9194815302a418c89cc8153247c4a383bb015227544d483e5130e0b2c9f58cad093220ac9768851243e2712054c3650776263c4d487a122ca20a4432885d0fc6223c854886922e2440c0158291052a25ec98a89bf089a0eec332890b07fa0a249cf8945103e27443ea9293015225921b2c3bb07fa263c4d487a10b761994414886510ba217c44790a911aa46946568f19130e24c42698721138a22c4901856d06c93c6616583ba9dab443c4c34eb38bf61b4a756c0691d593a7606790a29cef1e7c35b83970e8e463464f4e6d819a4582732cc270465396e087876b23521f6a6fdc4b90ca61d8a6e2c27d21fe08c2429c85323f536de778834d1da136be0808026836f092c0db4dab81b64a2a6d2c0d901b626f2285c1370a15368639787609b3f4e8480f92849b2b1e3c3c0871e90f305841ca818925fe102231bc879273d18d631b85c30c69364e30b94129b23416c46b489d913a0092009c013294d0536009814c97b7004c5ed4cfd8026506265ec013289d07d600981f498db004ca334c27802646ea31ec0130c792fde009941097e7004ca1b4a8780264432521c0132749021e00980868033004c00c4a3780262fda042c01301090236009808c93af004c8c449d3802643424e7c01323ad272e0099106938f004c85d423b802608ea4e1c013214d2706009903a937b004c81c49b7802640f2013c013004d17ae00985ea935f46343a649739daa37da011c023002205f24a8c295052225444b949ad9e3a0b9c6fd49a585263d0a4d1c263184d0a8628e82a09343198c9d9499d80d652824cdc7a327f5265e25f944881ff03fc99c460f8bf6183a4c8c493293d26262fa8cbc92fb0e8ca5145fd8be6331a23dc5fd08f514460f8851092f311dc543497180260bc41dd8f248ffb0e343fe496f871a4b524b5c03d148525a61c6935291a711cc46948d98d4223624b0c5a32021257e30c912292b309d486444d1871e13424aac3bb059625524abc1272779078e0f191e28fcb03443f24953932625144b94951a20a24aa4a7c6631ad125361dd894985e20c724a3c293277a049c779423d8e4a1e84923823d23210d9642e90a910ca0ff4077827b11c60d941294945852a0a441d494ea92830a048db49239de6248a49dc28521cd0eee4a683110775244e72b83451db90eee4a68913062613d21b0c3bb06c20d8c8414939a85a0fa249bc7a1105124d69d99137193d24c614a829323b5249e4e2893f0b3226ca491c293106d246e13d938c922f4c542b0491584f64fe2489c1030cee503a44ec89d11e524467e48eeb06963d920b4c5e90bae05a2487c79f0e8d1da614a8e6f0696391a269c1f709a51d3e338830c8e9b1d3c3b4874c921b004c31e8686920f0f845f1488583c61ca41e182ed104e2152425c54117c1201e1ed83d70f9319545ca476f83d6541c1ee86ab0efa0cf41d0862e8e971c1c38887988c9b4a64090907100ba016c48345e7969629bc2cf8b448bc714ac2928f988bbb1b8c31044eb84ea09cc4fe44d3852a0a4c39d83de886b16442c5872f0b6510be67e8408885b10b46d284731f5d10b6238846f1b5505fe13c941f1a31006e2fa843a8027004c00d817f29f20a3a214c3b129a105fe4c880130cf605fc18b83af085d00862398f888027004c010842900f2248c18d89ce885317742f3897d002609e43a587f110c219320bbce0727222fba009c17f1262155c1d989cf002600842f3897d1382134c21a4013802626b2010c177132d004e00d84290042004c21684eb0bc505de4e7817f0ab205dc2f3801b09da0c644c8897d138224c49e689b712d20634326816128c91d2e00d91b88bcf05fc1d485e68c9b006c20445e7939e0c6c00d80210852004c21685e381c240c44d045d59b3e11bc6d044c988e211d47ca40258dbe535200dc5d507ee006c0bf80252a06178c26489d71262273c2ab94f913822e5c2dc88c3118a049ca7e88d51cda1dbc3a545e3863613262ea802529ed10d6189894e804b19344e780250636248a012c107086a11b43e48593004a)) (q (ReplayFast.packedGroup 6 0x27c2768d4b1aaa001c3e18be92342129423a8cd28a1717d44ba44a38b7e260224bcbd51786148c5de4427a78a1a44349851319b50cce12e826b03aa1f0c62585bf007617c41998bc30a4a15742af846d0a610cce01d825d04d607543e185bf0ade11d42af86f521a622f43ea87ed010223c40d6852519b50a7609b8d3c82db176c36840d7813e2ef483d8bd4813f035c2b584ed1a96027c09dc22d23c1027e4c7856b110204ec24b8c7b181e149c04f86f50e3a3554491816d053a015462f429d8f86170429c846f10da1ef4199862c82db1bd40b6848718bd05b6293869509da352c2de853910de23040b686bc813f15ac14e8497175e260c2368c0f131e220463d85270d2a04ec2b585bf056a314404f9291130d027e146802d00a604dc21385bd0b821f343dc88910f6e4954285809f094612d463149878276125c6078baf005a014c2368080930704ec22589830f224f2224bc49706aa312224bc13b0896260c4c7856b0b7e1e446268039092e13346aa8923130e4f242ae86f50346074c48089a4930f121c24b44cd8b7e1c74246855a892f263c62680390276112c4c1856b0b7e264c7e185f9099a1c7424b89a512fe10ec43987d719b913364c789931aaa04ec62689831f8614e443987d710da1ef42668bd508de1f0c2b590d30dea0a72266c13b08de1f0c4c78c4d007216fc94e9281252504ee4c1898f01ae15ac2df85c118f226a488b894d0276325c6aa8c49134a1f0c1aa84cd13263f0c4788475130e21ac43681a320821ef4616929d08220d645cc44cd8b7e17046558479099926a64c78c2f06aa348a4d2c98f17aa0d545d54993931e34541aa8c2a930f00bc4c39234931f035c2b584ed05a6352a4c3d0b3131925ee846898c81af15ac15f80d68a631bd48ee843a81af2ee44c7898702b235542b589a50a62261c4c1856b01ae16fc67887172212157c4bd846d034617fc4c6899319d926966aa89870ade260c2b580d70b7e314c6348531005a1c5c884855f242611b40d185ff0102317c4c9c7d70a4a21cc478498799f2261c4c7c2c10ad526360178c1e930f035c6578c5906aa30940a184ed1a96001c6448bec930713ec6258c731101254600e82e28ad715ac67245718e2a484a298cb7b1891035e18f80d70a62035c2b8856b069a33a42768d4b0eba34d22b8c0d702a60c7c2768d4b05a615c206bc31f12a231242768d4b130608b406b4985801647a24c1c34b09da352c302822d0ad6478467440d78ad6035c0bd49519306254462c49838ad6333c5bd8c2492ff2f5468a84711a4525ee2768d4b219a1b443518cae8ad713b46a585bd12f626142b5897f12f7260c1c3826b0f2205642fd871512164a0c4bd4983930631241a78c78930b261463d8353181d26161a783511899260e1c3879104d60a6c1c1897b18f225fe1a88d5c92f70e1c2768d4b206e18145a68c5892eb0d34731496d92da00ec0188baa92db30ac0168bbc82670d0c099495587162ba24a8c95119f1254e01d90ca92a30d2c6574497892e074c4a848818b7a16fc2b88c39110230da4a8c5bf0e3a158a4a6c5bf0b821204a2c46958d261a546348cd918a52526837803b178924fe19585f922f64bea1aec35d0bfe09ac2df825d2092156c2ae80490e2e0752498ca1707ce27f2493c0392341242e135825d0e2a43d4884849703a91f4634886930d2a43cc65d478b8e2a15a6248910889db13b42b48acc8df30e3c57945698b7a16fc2b48c3909da2d842e086f9215e1f422b4c5930f161e0c2b4875f124d15a62de85bf27fe16f42768b610ad21be660487d11aae1be463c4569921616f42768b610b8242bc498893f0ad233c465d8229069230da49fccef196e08a41a48c3292670c641f5493198c615a463440d781ae303a495ca4f163e28fc1cc8abc9253054c003492789da16f448fcb6116ce165c5ab491996ce2d842cf8a72910335041aa8c688ae315c46268c0f069630722b8c57119960d2463d44ed923213b42e08881123d13b62de85c109da12cc4938d2a8adf0144029856e924f17042de84ed096612f468891f5123d24960059062924717bc2f98c7a8f2b1a4c34a8d0319b232d2276c7950f16246432c891f09da34ac25e8d1089db011c2e8906509da4ad248fcc09098234aa48cc5bd0b8242bc6978d1109863022485c5bd121629dc539859514f5242e2de926d12c22d5a21bc8f910b623d444f843690d31b7c78a47c5a7060d549be476997f2377a361ce4105ce3d5a320d213028640dca11817c89fb36c450f43db86a606b412043258bf200f429186c2864707dc39d8be307b65244167d09522d9007e00f8964859b0b2c077883110ca0bdc3b5882885130bdc3b8918681531c841ef401f803e13f414a829101520e1c18c8289059a0b3c4a88397126644144bf42cf86b20e343e242cd85120e1c14a85d705220044320894508560b1c434809b1ee2072c6a78bef2092381c237898d071225d2144c39907160e544a940a9803e0c9405484fd0bae0a4c0088ef3134a0afc160892309ce41249e88f4b084200c43b483bb052a0b341678e4125be0a5414482911bc6379c6f980510c160c8a3b4c295052637f4700834b1bc90c9648f80d1133d082e6f48e170696380a00fc32509fa251c14a894d08221da47af8ee512320d2400f820a8ed30c9414a890b003e) (q (ReplayFast.packedGroup 6 0x153e1ea82e285cb0f54172433383de009a0e2c54f23a106ee02281bb038a14dc4ba80df04220cca4c9c38f07362bd20a6c1ed0299263e1f1949117c5261e12c91749307100c0c9825c85eb198c17a498184fe109a4bfd4811b6e39224bdc4af0e6e514c2724975803e14dc02289d701bd25b613280071d5d08062d2820092b31ad42d2874c929b25c4186492985f65242493c47d1095248e033806304b9243623a87448f9f3a5c6d68fb912161f3c40985fd1ddd242e0298473035a00b404048ed879e0972440c5f522491f4600e817c8f8713343ccc21104b91e563ca87991d7614a474f47998a3a147c75347959d6a3b023c8c0b904b91e2e3738e4c8f070a040f583e104611d2e25b84b50ca616323a4c819198d1a7656083e3157112ae36587490d3a1a7c2554749a7fa1b2a003c0071d591c3e0038d928c9b001c32646c5800e243235fc0070e951af600394328d4f001c99446a5800e52b234ac007291d1a1e00394b48c23001c97c4113800e044a303c00720b907f600381fc8c0b001c9ad45c1800e506a2dfc007292d16f600393ba8adf001c699456b800e18422b4c00717ed14de00393668a63001c352450b800e50c2284c007282913b60038ed2899f001ca1a44cd800e44ca255c0070d0d12960038ba68947001c2844497800e1a9a22ac0072435109e00392248293001c0a4435d800e273a199c007213d0cae00388ec864b001c878429d800e271a13ac0070e1d09be003905484d7001c8274265800e1e6212ec00704dd08063ce874882b309d4a14895881af0eb4a68409f800e3ab4233407b8c26484202bd4910fe9001e0038493000e170422a400780ae097402b807b177a001c0ac8201013e2ad43a284bf092e360c5df407b81ae015c03d838709da352c2df84a50ab643d45d2848d125243ea003c15900ae09940a9878b000d035e0ac805709da352c06b82650c0a2ee206bc0d70dea056402b807b070e027c3c1879117aa1c7c2468bbd04d631cc66c8bab0fa24f12135c05717aa05645e184970d2615aa06bc5bf0aba1bd40ac8057040201ec1c390fb18e62f0c135871509122f545de84970d26035a135c6f502b2015c100807b070e027c3c187911aaa1c7c3e1835d234200f45de415980ae01ec1c385bf08da0564905855b21f61c540a98007800e09762138ba482b311b42e0815924a612aa0acc46d00f60e1c13585bf04ba07542ae405782b211b402b807b040200bc1c3809f0f0616fc3c8855b0aba1bd438f81a321f62534244897f0bee0a6440a88c1109a0e7c1ac82010bee01ec1c390fb013e13b46a585bd0b5616b439f81730d7e1a4419e87d082b3015c03d838709da352c2de85ab0b5a05646428ca31931056602b807b040200bc1c3809f053a0cac40b87d502b20c940d192930a610c963c187910665056604f807b04021d142de84ed1a9616ac39f8057070e1e0c3c881590a5e0c940d18333a1ea128c38f4325813e0cac40b87d50bf200bc4599293191a31cc85c8c2e853b16f42768d4b0b561cfc02b807b040200bc04f85bf1a2a1e542fb8299102e20543ea88c10d7e1bd437d855f1aaa068c4a6929319f505be001940282b31a4c19240578402015c0b78153099e1e2c6aa80070d7a2fc202bc07b070e13b46a5826b04ba0754905805702b1099612e826b00f60e1c0ea8201013e242c87a8d5518921bd43e1892682b313b46a58c4b00f6080404f85bd02b217e42d681fb189206b414e940282b3080403d83871856242c0d6815884032ebc03d838704d60974132820102a606b40ea91a30dea027c62f850b1aaa253438a8c6118f611c434a93c48403099437a8baf013e303c29b82011aaa253438a848918c231ec62f86950a4611c46e142658f2209946aa894d0666303c639849127910cce03d83871949099603d838704d616fc12e820103aa157a100c62302a6001c2678bde80f731e41998bd100f6080435e8d54840315a4017809f0dea1c746aa87c308ea468203dcbd1005e0ccc04f807b0402355462487c316f6073487a86070955080638e84cd040230aa03dc07b06662f440a984ed1a96097413285bd0b5a07ec11882d31a2200bc04f84cd2102355498f88170d16027c69e906b1ab901ee03d842789da352c2de85ad045e2ee203dc333084e35543e184ed1a96129404f85bf00f6133c4b68c490ade15742af860788da1bd48d0456f98be11d404f84ed1a9616fc2de855f0b561bd438b873f0d8a31ea267c4ed099e352a03dcd550ade0ccc04f85c1034607344b68c490a164c7c40b87d50102181c03d450b813e317c2f884751e5231a46258cd918f6142c62944278922109a35ec5f9013e15bc23a908f020e17e404f85c10f864c7c40987bd252a13d22b5cbaf177a035e01e80d68a6f31a46398c0e8a63027c64d8d150bf222ca213c68d0a6d0cce135825d0a62054c0ea920b04ba09ac298815303aa48bc12e826b0a62054c0ea809f0b7e16f42438cd30666242c67490f50dea109a199c1531aaa0ccc64c453198aa2edc01785bf184614c42ad855f08da068c35e8cd30ad633a40ac894d19aa4a4c04f87cf10260caa0acc09f1aaa05644bd931e8d7b308c2768d4b091212940038be88ad731cc66d846d013e538a298cc2318e6336c017809f0dea14c438a894d091233a466a8cd30d2611c49eb4531805e) (ReplayFast.packedGroup 6 0x3b5a259cc2509653b967238ab69dbb46fc2f094848b0b16140944ed5a7021a8c6c1c14b028e360c19d4ed3984a12e2767d08707d92b1e3d4871e948f291c563815b14d516be00985ae9c071eb47014c258c9e3092760c15b03693aee3278653163514562bb85149d6b0e6c96e4eb18d920a7201ac03d00693ab63b891909933100c64c4dd78b5208e26c9c0371b2500d601a80391bad3aae03a945d24f13a567b383491d29192e2f8864b08752ffe09a8bfe975f095c118406780ce2eba1edc52707b510de2cb84368c9b124c3264e9b84f23a6a636c94718d915a613e856899db09a46764c9b860e326a4ccc7a5133138763558e1c92f719bc4bd4197832e455a399c03d246903fe0c880fe8a231ccc28840938aee174425c801d0ba61462045c0930116026400f8026864b0a6c1924ea78f3e19f25ffc28d17fd090629382409d37198ca3c480b84f2202a451c3e5114504c61fd81308edf0f843b74e7f8b5246d2737c5a11501398e68d8a769a670c6c00f8d329c9b2c742d08b2293830e049a289c098e714846398fe29c8f1ab49778aae95df333c5974ae395c60e24577495596ca2b341cb8b1c871f25541c78a2d071228d21c7c38f072a2ab237cc6f9149938c60a5825c811b251c04641e595822ab456e81e514c1346e2d185a71701236e3d08d1b11b538be3b28da10b5934ce4e58d329c5335ac25f8dbc98d3440463491130f2904a60a48694823304a408c825c8dd31ba41324e238f561d8a70ec3c90675386605d84b49c17036406d802693030fcc4c083ea9c13142c8e34a3f8e6228fa701c72f04c938063c487629bfb1e94205493992720fca6f9c0f50a2e33a2192c1a7064937a63878cba939327241f54c8da15a32326f2c57d0b5521e613c88789bc71e843a3918d244d37860fa858a9b9b097c05f89c0814b029414f4dc38e764c8a627c0f3189d36e68cf88a49b6f0cf48f34db196c22d5c2cc8a729b4f142c3654d9380763742376c6ed0c41360e200825c9af7251c00987609aeb00bc9204c1d8a5630726b9c5f3157926b64d68ec88667181405c833287b700b41ed4d678caa0b7a57accd5099d001e0038af504b935967d88dad08ea3f2a6b1c5ad1b4216ca476c403033e23b483b4d5d85be0b742e890729aaf06543794a3f8f561d82519c6e50341264e9388993146628fa4c9c99324d1355613b89e89a971bbc8b34d41878a0cec2f087ee929314bc4a44d3d87162c0a69ac39307322ab2699c6590bd534be12d826903a934ae05c82e29a47366c12e4d159b323dcc2388f6e9a2717d42fc8f168ad717ec3a9856a8e730f7c39a87389a2302cc2724d039a9e381c106927319f7353c7038471041933be0d68170985717e43e5411d8f0e33ba042c115023a00fc04280d918552fde5fb860499f3293c9524cf18c2a1c7c37382b299ab195466a4cef8cb21bba676c147134933a639d8dcc99cb325c2674c09802a302266ec5470ac5336ea358e0699b3085c29b86a70016038266ac3cd05bd334e29890e4999f2b0435b8b2c8f171ec43c54ccb97c248a265dc00708d132de28586d10b9e1bca65ac27f046532be3aa872f27de21c2655c32509d91d2e3a58870994b344c19e4ae58eaa2b9264dd25b04b2326a651d3010a25326e99285d909d932663778264992f1e1c1e4838099233b94767834d1c8d31e663c8d6708ea38ba646c21b10e1308e7718c231d1131ee3d484ce98f3388c71484731ac9307660e901698e714ac3ca4c698f2a14bc88049559582255452046e98dd21bb42f549c5938a2cb2631c1790ac931862cb8b2898bf32440404c598026365262ac5ef09fb1bec27e47398e7217aa629c55d0f523bfa628c5250a5e38e2626c531189705248724c499bae37842918dd895cb1d6c132499393262b9261cd3851d612b961c98ae4986f30dc295852d1f2530de7c6852f1f4130ce2948e8698631c3c2334c2f985e3a8c6bd84711d5530be617847508de35d2617cd7308e63a6a377c6ef0dd617aa615c9bd04b90d062f08340984b194c1324c2386923d7260fc7090e26099260ec52f0a5a3f9a607ce07041a11d45f74c09803a06825d5c455043e084c5d54bf987960fa25fbc3cb04b92fc62a581a096371c3438d826495c72b8c1c68b1a969b38745a68e18838b01a40e24bed816a04125f4c27d04612f7e01b895a97ab4b947e88db308de36e23e7c7cf1f09279606a80d113c92e9e0df81c904b910b62168ba71f4d0cc637d85ef06612f4631089c2978b02c440382dc8f9f1f3c7e54bc3886a16b25dfc7a90ec12ef6130825904692ee63c3877d0e3d2ede112821904b92ebe2a5861d06f606842ac86f28b87129484b85aa87eb00c4028807f0f961f342e183f49757068412e41a5826e06925d3cfb708ea369a5d2c52f06aa1d125ccc27d11292dee7c383551d012d3623a8d62963f18244ad4af58a9211924adc5f112b52af6028860b2565293e0e081cf04b927761a98ef093b714dc07049d9984e09724eac143004d048e091811704b927462ff9472939f273c4e889db02ca27624e8c15d02c227824e7c9dd13e6056c4f349cd9bea17cc71f49c984fe07ac11949c793861d7a4e2c38d15d116360fa858c937f098c12d8232937317dc61849a996320e4457647698ed239024d2c497067925d67808e3105ce3d322c2c5851345)))) (q (q (ReplayFast.packedGroup 6 0xfe41b04c8d842e32322b5c7590ad51f0e02287c2895717ec2554dfb816637ea6bdc7a91af5370e0fb8dc29cab3954591506fa0de29da407c65d0cbe203a878cf3312a136a69f08da8a1c7376c71e85271c6943866138236a1b70aac18650d189264f02867c2b51ea60c7276fcf3304c93a0619e8edf067538367408f8304063832865c14321953e4e8158f92a197023c8408338a19337341c0495192a2099285dc3ad1275144e2898794a1730cf419d814b21b542ce153831ca15f0ad498a49e181a22782185c30b26490c16182831ca14f01145e9817ca13f227482ed05d15a9227656a8ab915b22b5c44e8aaca1330e9ca025073a4ae023c0c986869d330a9c9424e49a0e62b025bdcb7b13bb3a644ee8e48a0771dfc81d4e99869e0d4474c508f84c210d2838d32f058d3dae7b593749f9331cc19c459da69a1672749ce931dd60d547e44d6d9ac2357c1aa8d6c9dfb366c1194ef9801e4baa77acef528d63bf42f78ef88b0b15142a1858496670dbc1e4826494db100419c441388261ed22cecb670b3a2e2a167c2cf0675019605a80650209165e5068a170b2e2842535c7a30d0116665358a69166216645994a6b94da2cf42ce8a6a94db16542d18a6c9adf00c401d8d6ea04f08844c24fbf8da21e527d6cfbf1f592586838896099b7336c681456d8ada157a7d9d46f09e93d8e130825904610e1612f83c707093ba61b6836f07a6268c12e4e219dd2409c7d984bf1c420d2c7b14daf81fa36ba846cc730b8141ce56d907315111bb622f86ec9d1723a4745428f8cc60a3a841c1cd17d13ef628883389c433ef471042218442085412e47d1801a1f427d9cee71ec20d2c7d950818d56488a74dcac1155a2a245168e9b15b50f4e12e83d31e39413e2a08fa68d531cbc3544fed8e06536277ad46b0bee17cc7f64b5b96b6413c77a4f118a6243b277bcda91f5a11d47e24ef59dea3bf25adcf1116b63bda82ed05d159936c679d938c92c325846d8505b84fa416a83dd47f1d25395672a8b1ca0e7198c9ee50719b6216542d18a7a8b1707b42c54c6198c22cba837ca810b2e29ea731ce6316ad418e39886bca0bb165456c5055a0aa4e6a82dc23921b2495a82acbe3155d413e294851d1e194126067810ca07b416c9cf503b8f0e1e3c3c986e89b07360c19e50399dd639241018dea9ff747fc22746538ca642927e9ceeb069e3a4a762c21d13b538b611282190d4d389610990fe98a33b148888eb70a463a8a0afc15f1ff63f4c2398fec8a9f02e42a749518caa0f444a885c095f732f42c84ae7845a3cc2555cae715560e5c1c48afa98934dec5bb4b2598a23122573caab15ce0e345924c5198a23894716502d8bb64c8a814c2df29220b742f0801d26453ea6028860b1f5110de21b942aa02f281c808c0cd14e54036a598b66a00b271456e8ac107222ab2800c9f5157f27f41cb8a1495572b7455f839115553dae7b58353068e39c27b5ce99068a3daa7ffc0b5174d027e26e809e9fef03bc8d54ae393861d824e2c9c507120e5c58146ef8dde455244dc27b11352aa65718aa8957702d43c84aa995ba2aa41c88aba944b06fc4f2c53722c51756674949122d913264f290ce87b71bec2f783da88cb118c23285d91449008601084c90ba93fa62a186a49863157461885509fc7005c0828c729eaf1b8c7ab4fdda13a3e5a7c7c66709493a2e26c825c98b343945ac46698ea61afa333c31b003e199c3348c5888bb117422f855c8df31be458e48678f42219a6ced45d0b550676612909c820306740804d91a50a1572688c0ad1a2104060809394986f364492a4c33986e3a0c6198e8a9493292458c40219f1e00846ce4fbb8d1a0b1a6e6c2671b993ede7dd8fdd1f6e29027eec399072a2cb27cfcf911c2a130c7cf4fdb81a203544f44fd98e620fa27ebc22d0d993f569118be327dd3f468148fb09f874a142af4fbb95ba2b041cd8a2c9f6f0e5c52c4faf8f0e18827cbcf911f3e12f47cb4f9b84e6277a742ce851f353eae06892429b6f52446db406d84c201b27d4d0e10c61037e29b80de9f4f14c42894f45801611a2538c0171e89281685188f893cf281406a80d113cd281653880cd14093e5609392ce9ebf407c7af4f8998e60cf265bc753196e09927bfc2850f6610727bdc1c509c93cf61738f3c9ee71d742d94da58452251c6d24f71882e33541324f6d8c2632ea16dc2db06193d9e33b8767020650322c2c58504b93d7e94284631efe186c1c14f5d849e4a3440f80d1257d3d4e33b8f529eaf1b942344f5382060c327a6c2650e1e1bca7a2c01503f2248a03ec03100f93cfe328865504e9050699b8743028204fc09191629e77218c464867e9e7353443674aa5954a03c48854f3385fe4d7a794c59f14213c965cb8771121d3b7e0a583dc96f72dec76f4f1d98e60cfa78dc7b10c5d3c669c6840d26fe2e32765c3491ec1390e7218ecb06920d5479f4ecf81ea3b3a78ac3491e3d3c1e2908faa9e034f3c9e54bd18d9a2f42776ceed1ded25864b08a76879b0f341f54eed9fd20d2c7b64a1b82ca058450d4e959d2a3bb25d7c25f175d3bce113821b04b93bc6111821704b904763c7811c9c630cfc9a5856e98e7051c7184c6984d605f23cacc690f2a14b46394ed78f261e1438f4ecd9e0a0d3c61c4ecb9d963b3261ccc391bbd393e7278f07069a) (ReplayFast.packedGroup 6 0x7962ff8444810720dc7a58d130105004608d80110b1e12440f2891105060c441ea840105ba003482943d5837e2e9c30280b907aa3ccc30349118636191418882df05c2100405c8ba683cb163c248801105260794141831b03aa43fc69793bf032a3db438a8c8309de012c54380bd062e1d9c64186231f363c14818928f06a2449a481cbef041a353c89989008f233e342f18e868b1f0044188949102360794141831b058e496c2c785570ab22f8427784e527321e44799458f83ca046c008831706220b1c2c782c724b60a0c70c82c7050605b42c3458fa9220c6c2c788ed8aae15646ca8cca8b1f496ca488283063623b424384e90aaa4af42c785b30f6a21c448181bf174e3c443028bf7079e03d44888acc9207362466a91748b1f155492d94910b1e16b43978df103aa43fc2c3818f2059163e92d949110e21d945fb8cd516ae097c0c981bf09da163c3ca85db120538660df8ba70c0a2fdc1e783d5239a0f626f8c1bf174e07dc30248eda4b64efc2ad81bf174e18145fb83cf11da0f541ec8aa724f93626a0281d521fe31bc8d9934e8b0f0a6c0d3940521fe13b22bac75f1fb21d922b5c58709710f1e41b8f4b08ea3d5204bd2852846156a008c11b03ca0c5c04b8011090e12441e390d10536069c5d3855909d211b40d1810727a24ef486683e903ee38644388837099b020c7a543c78022025c14181e509220c4469790ff280a15641e3816d8b9e05b21e3c4ed058d00460f2811b062e0c4404b93bd05060c6c27783f307d210041e381bf099a00442ba856b1be115d65f98668878f501487f8ed5127107ce3979300812f15d41888317023607949de83e908021244274848708da068c08390d127a2025c5d383c703e607dc25a85ad12c221c46c48acc812f0fa404b90ff236624e2772cb5701aa29da738cee520ed15d62ba8311062e39c4814863b0aae0c6c2448623154e11a48ab9112a05339c42ba8311062e079455382c719e21ea41f993bc9ce315d4188831703ca156c73882b9250a0c6c32284890ab62a9c9de917b07d210041f9831b20b2151c9ef84d515ca4502738c1e50aea0c4418b811b037e0a0c9de8df18ab60fa4200811304ba01241e382c720ee497c8bd4a438b6603d22bac1e505064efc188831702360c6c9de8d2f21fe0754a02893907e60a546c187a90ba6125c7c4924509ae012c521433381720f3c2ba8f1c83eb4de453341efa07615420f2c2b5062207340e18283243a0ecc1d3811b233e07bc0f285ad27d21cbc1918947039a012c0e1828306360ccc23e855501ee07d42c6d02927790cce4a3855b09de04040fa8cf304b907960f781cd03860a0c90e83110236467c02582b507660eb41d3831b03ca11f42aa80f7128e073419985171b063b543ca86ab0eca2b542c6859d1d250cce4a381cd1be21b3c77693bd03860ccc0fe4df18eca25fc5f6907b15a907966f88ed50ab607940e693bd292221c459a842d0a8239c26f8c1cd224907be08d83ad07d210040fe81f70b5a07ba4b2cef5181e45da0f7c3ad07d2046c20081fd03ee07bc1d3936303e60a0c0e18311227a073490e919f00960ad41d98961231a11f407b802712ca05a46f8518d8636156c2778101004e175c2f486d12319467e1d983ad074e121c8cf84412096174400682e127793e266398f88a33f070c14183e9227a10040fe936303ee16b424381cd28b646362ad853520360c6c083918d232207941068bef1c86234c6a785410ed23c2c28f8f16a3233d546f88add159218ac56d41e583ca2b228c6cb7f15aa2df45f7862b167d46261178ef113021e143c6875ea30f40c4566517b9e86455c5544eed8f0a4762765cecb1dcd38865668e2115bd01f603e8031254536266c480831dd945de703808304193e267c4934b134945d67c293bd12aa52444385113a2262d1a8abc8371e9611c44ba514190e225547a14d8b8042362c1a8815e8aff15fc70c4f9b94e62d8c58e8f9b152944f61f4840117ed3bde5f0830d1ea64dda755ce3f1fd6130c80a4e71a77a3aac4388b351dee39c453951379eaa20dc23989749c9f2f841634341878a0d0498d49739c8637c49d5876912e61304727476985ce1da2899c5f30bde3c5a6cccd991b1a0d2c6e74f3d81ea435c17187370b1137c66f88f3d1e1d449e5448ac115b63e6c53047038c561c0a892d125295e2b22892d4af03cb2b7456d862b03c9448e3c687609d033e249928e80a22729bc5498b191f37198c64e4e91a79a3a4413b89fc93ef1b6c4fb427184e23e6a888c2df277944063e2928e9f5f0d347b74e91a79a2902747c7611f5e2b8a746c0e3044a276a738d10120723a347488e8f054239c2536caad22d22b5a4c5c98b1711269653689a48b372e042cd8b789d8b038c0228ec4a21b19dc27a4dc9815a0412036c04b1eea08cc0368e649b2f14847c54d899b1237241a58d96a21716e42dd8b6ca2130c94159506f8ab21b3a2cec59d20dd441e83b8d4b0abd38862d38a60923309943108cbc92232444710891897db2b5456f85a115990c1e1838beca203440481c820306923812880ceeb06923d926e6cdcd041d43ee0bd8aa722ce4d625c5c5950b422e2a87ac79f23793f5690c8b7a8ddb41447ea46738ce61bb2701c3ff1c050b6e07d82da9937098464d430b8ca20c2a879c59310e1275614a89d486c3)) (q (ReplayFast.packedGroup 6 0x43643024019858200620e2c7a90bae418c5df4151a386202a0a6c5cf0ba63292036c61709c101a603481a080330c5c15a811b0622049c096801900da05341d4847d277a1c6c386831b09de136c4a8897f02a1053623e93bd00220ed40a6856280db006423e8019025a049c188811b062e04041d481c50f52471426d84d500da1c3458d8ae51c3a1cc44b98150838b0c6c4c080691d5e13bc26a81c519aa2c6a0e2c0691d5e1c6c96c8ced0b9e49141e38b3522022b22036ccd517ee07141324019825a049c188811b062e01b400c83a9277a0a0c1c284e9070e0c6c38d8f8904190a0e5d782830c090e169de94910636041c27795010bae4d4419182830b3a16cc74983d485072ebc213401980da251c09681270622046c15a8317070e00441da8019277a05342b18115090e08340258c27251504561b68114841b00449b8831b12fe39220a6d315033e0456199825c80db049c096831102360ad418b8011063604541d4806d122e0db412e8d9b2676158a036c4e9041a0a541b6836f029a09742b5838507d2121c036420d802215b20a6c36d18e638c419b8d22822b049c80d812d0622046c18b8011020e0ed437a81150f8605340a8c01106363a6a08ad13712ea3d5408a8836829b353c1068bef26260456304805300fe44cca4e41018022159207bcb4f195a2a5202bc05719d102fe2438564812b1514625408d96363372042c42300a64c12041c75f1e622f4203ed2cd0c65004604680110636124433740118106251c04a801100fa05cc04281a7053609a420084030346041c04680bf1c16013407b847b0c0e31d40808fd51aea36b2080c2c1011902fe04680850802020c05f85570506004413182370f1a1e1420287610b1a16aa05fc08501060b040d3829b21a209b403e89112779023604a807d010a069c14d81cd058d020e042807d012a069c14d831b039a0b1c868866f010a01f43c2878d002208b4136826907fe1d7c4c0407d80220214131807d17d20304689829e80fb02540428011017e0214134801121de098c65a82d300fa09b420183ff03f60a0c0d183b3130216a40419245209601542f685d3001e360c28c8cb9186a34fc6328135069a500a041c085002209a487782c10f2e1e142018d0d010600744d28da915921f146ac4083809602140d3829b0022156c18d84ef020209a487782c108021e5c3c28403080a068c08382dd022a053404189a5004e1794046414d878e2cfa08ac3c71591020e686826904c61e4c08a8c81279231446bf84d508ea020a08ac55b0a6a406c0a88bef041a1504469897480fb0214008807d017f030406d80bf010a09a413683ff2312004205fd045053d01f60088555010a09b43c2826921de10043cb826308060ffc0d18107196a124423e848705a64ac44c085a9213e01f400e89a519b6240c35c8d5880fb0214686946b09d211b40d38401080a068c08382dd096a020c03e8836810734340468c811a72020c291928e811b38644b2408580220a0c05f80db011a1c6400880bf01b2036c08a8947010a2a1a08ac0bf0022085c0a68115149d053600880bf045e085c38c814d09a6320c06c80db05060c6c083898721de2a1c44a8191052a17a42ef89ed18961c543ca860712b91c66160814c8cdf1c54a0040bf817e19bc00882830622187681a90d90c3902fe05f811b002206fc110466f8506004408d80bf02ea044a269c491029902fe0a680950506487400882c121fe32d46428dc5063612440ca855b0e2a1c64385863f0c76012c7b681832132261c18b83110c4623b449a89b307d616ac2699097150e19bc26b80bf15f64c6c27d8cfb230e2b6c68a867f155a2b5c463835f217926ce1f28ae526a2455a49acb4715922a4c5768b190cc60e2449a48ed829a12448e2414d812a0532046c173011905360938011029a05d40df82830622046c0898e2882d338446ce414d829a00444d9831702d105be0b78d7491b3173c2c3416982d20a0c188801121fe32d4a028987029a155c47688d90eba16ac76a85d507d523b60b4814d17720a0c18881d50322063ca02898706360b1c2c38cf111da176c3d48db693670ecc6e24169876605360b48283029a4efa2ebc7810f121d820a6c1c300220a0c188814d17d207ac30e414d8506426418881c302d2004408d868704ba3bcc5fb8fc9029a00440f6844128b6174481985d712e641722ebc31b23210536141811b0022070c779825d056a012c0088169063613bc2ad8101184e05342eb85e91f7e26ca0b4c55902d11f0e1e28fc8811b36943e19089011905a61418011024e046c188816902ea044c0df8e298d0e187630293bc82d305a41888317024e0a0c008831b21fe42646e28cb521a2161c4af861d15ca1ed42d5909707d505a627483a700220a0c2aa847d090e07340e1812702360c4415a868703fa03dc02586051f9207b48568c6d184e427c779816912e538669478c390a5e3eba6f8c70f08d1118e23193770c3602e2681c9470c022b8a4aecd0312b901f6028807c934738a46d9456b8eb6104a120c35304810b9626b80bb817615ac4d140b98172268c32a82e49b53303c56a8433159936262878434802302540084d2fa78641da689c48722fd00460938010999707dc86b4bd78eae1d444d146079a2642da2c7cbd720d111162958f0687ab3ed47e28da91dd5) (q (ReplayFast.packedGroup 6 0xa9616a8003054938761d48e1d16353bde1178f729ddb270c3b14edd8d465382049c093208e00340078edc8ddb050c441817d24ae08b43768daf20e53ba64948f549dbf0d641594ec58b524e6a75dc7570b653ac634484f89d37124c5854bf784c22fda512c1ab1449364e0d58d929d2715644764e658be24e4a691c1ab1d890f4e3c683d2837706ac0dd464d83561932618c38522b925460c78d228f870b0c3e146718f1e25422f2c3e3218d12c621885e481fb03f4258430780c60c1a16dc67105b5037602280dd0f3308740d58798877307fc618436187720d8272cd345219139467f48cd28d570ffc7b843d38d560f4a4f2c1ab13c938e681e92549c0f2aec1704dd9928e09f48704d77a1c635dc76385211c7135de28f852d1bb1353e28f8d76966f4f6459b8e590a423c3259bc51f0a5a3942548ca9123022cda69ec79f1d25342613e8e6499e340347314ce7807e047ca204149a4a215dc2f0948d0a32422c0a44ccd88fa322626a91f297df0c6c4924b55807e5102167d095059e45b47de4b5380a6499c50f44a38cd6128a227c803089e13943c3945496174e5c92c805b00ba2eda578c26104b208ca575c1cd258d02563508094958b2f847a9940b1ded2ac63d78cf08e731ce47c98fa08e731ce47cc85231f191ce6815851f1f151c9e69a8d3c8e1745f40d946ef84561d9230acf090c291a5e8d684e1053911361158bb283574ae40d3829b03560b041618fba83570c6c22686ef1d36069c14d80c1058e1a5c94d80a70ba606aa34bc1cb0d2d1bbe18d81cd19ce33ca226c12718fa100c81b844d0dde1c2c1d98d0919123bb4367470ba5720c6c853469788060ffc3778a2f199911360d3829b089a069c14d80450d2e0b1c0e5811f1df205f2377cc1104c60ffc1148938865b2bac59441e18e4e0cb40f0463995b60c6c4fa461595ba2ac41c88ac48bd717ac15786ee8bab004427944f196aa2c2c578923716a50ec6008831c82ef00442ac801f02ee05cc0f58401174e05d46d784f082ef0ecc13e840103d615642ab801109f247cc5f787af076219ac37a85d5149e040c07e84d920f22fa411985c30dc61b8438586e707ca170c3c3849d0a2e526c0f58011003e18540bb87388c2b17442e982e1235e16ac1678ce88bab156400884f91f76156400884f904fa17543d786390dc618547c7946c97df2f8426e8a4f03fa3eea325c2fb058d1756189858682ef0f14116822f04fa19ec20080110b560c4c2ea949119a6312c00780e920963ac46a7817717de381c3048b350bca38643254eb1a30e3aec7588ac49d772b044fa91ab15993ac6582838915bd0ec61d889ba9d371e4c2158a2697ef097c1318bf69223125c48844ff89fe2dea749c66322913a3e3ae8ac69813302455d497392e631ea0a0ca25028138b64928e2d01c522062978880933b26745f04cef869e33ba743c5f7005e4a7a724c47d203d38a618e8411058d382e23b917e9c0301040e5938a944b07245124de988fa524a6dbc6e7158d342600881731a1136a61148bb2944b00445124da5a0ce05aa6cec12b252d027e111809f1de1364e6738229038e06f44f246959da6007434a423b84ca1afc8e6823a9b0751ec48d4d7f9f6613e26bac765044240bc8914ae3928e1ea431d863f15c534fe748810e9a4705cc93d4d15a79a10325edc6c717b533f63bf904c99f7007c007801717a63992676ccdb17a60cfa66ec73125ad336e77e82389973110482585cf1e8932de2a38de8995b121ca2d4c658bb217448e689c696bb16e42db8b5c986b0aa418e4bd1863a2e7618082c695db1d7c4b989a0950f274c18e4a33812a09724f6c2b50bb926ce17182dd0bb21944202829c93432ee43af49738e5a1cac5ed4965a1a215824aec31d075e53424a8c2671ef524d61d6831c922f2c7406a8a6692233ba46c147c385821f0a481d09501ea4802476c01109f10a4614d81a705223ac2469c4cf1465202e33b831c8e071c0c48d47c385723eea39ac6b9173d1c6613c86d907362e7a30eccb70d9d185e1cd8fec8c2309dc03c87a50736509c91f45e9a40e3b7a2f2c0351b25177e5ce89a08b1b2c7413c8a4c8adb2b6c1ca8a568ad72c745268563872a2b32277d4a9180913863c08e0089a727b472744b584ca0dbc35e429382ea05cc1498027184e3ffa255c715092212aa034c54900d1081e13980cf040d0c8e2b293470abd08367918f5d1f6105a62a4856280330b040b483a900320044106827f09a6251c25a83230bae1d943d48215250e0ad408d8601044218442a48e8e864700640b483a9024e0c4426984e100221f442d5832305ba4ef2270c20d024e09fc188861d09a7083413f8127062205a41d4801900220c6c1168213096a15ac3d4941d1e621b34396872b0e5e0ad408d860109c213bc269887119fa13542ee456b803205a41d4820d024e12d438d870d062e0fac109822d04fe0c44008831b0c020ad408d84e109de134c4388ebb09ae135458d90970bba1cd467e44d3966a134c66a83c689c3154c9438baa89a72cd44b68bd4896b44bc00c447b80fe437c60c4423945a09e4560420d803200440bd4169824e0064008817b04fe0c443e88423062e046c1da93bd022a0b740b4820c88470064008817b04fe084c18b811b076a4f6c12e43d585c20b7432a92c4870b1954170420da06a) (ReplayFast.packedGroup 6 0x3cfa525c0151da5291600a8c72946700547794a2b802a312a513c0151c6127be00a8ef093b3005461244b3802a12ca094c01502511ba600a86e8937f00546d34007802a001a4c8c01515c9260600a8cba92f300545d5496d802a2e9a49fc015149d24e600a8caa9247005460f48eb802a2c6a44ac01517311e5e00a89228f0b00544b64123802a048a387c0150e1d1b1600a86c48d7f005435f46bd802a1af2353c0150d4d1a9600a86a48227005408941fd802a07f2302c0150c09170600a85c08b7f00542df45bd802a16f22b7c0150add14de00a85368a630054298450b802a142a284c0150a1113b600a84ec8e6f00546964699802a1a6236ac0151129125e00a849688ab005422a435d802a0d72195c01506550a7600a829c84eb005413a426b802a09aa132c01504c9097600a825c8bd7005462645e7802a28ca2d7c3511d8d128600a8e31003a3f8a232c26726c10f4620e87170ec90ec613b918285230a441d98ac685230ecc00a86c90f52004400f85590aae0a442328265053a19a4398872d0bba23ec18e8ac505c634ac36a8cf9058d0a462ac8011003e0f4400a82910cd223ec15583b088cb1564008801f07a32fcc27b414b8e6e23ec250801502960eac3738785158e1b2472f86a30022007c19585ea8297397c23286a31d6600542328e5f07a2350c0a58d4d0e6e155c0c99423075615645f084db149e1f3a1e8c3d108cb1cdc47d846487a3397c19b86d307a20adca1143d1802a1e5c2fd85ff0ba2173c39b88fb02ee508c72f83ab0dce004400f90b30f5e156426790970aae0f442d78be1085a3e149de8ac90bce05047e947978e6e23eca1180110d1242ca39bc1931cbe0eac00887970d461564388873711d6325c75884ce91d70a140c994231cbe495c9f647379cbe1a8c00887370e2a508c1d586e7002205dc1f98f8f21651cde1f583e9067e495c3ae87368f2f1e141d58db70f161e4e1f9878d82ee0faa3c2c2b928451cde13e8cfa8cdb09f49f644db84b24fb2250d423002242ca232c6e728460eac008842b216509be13c947481f7005417182df1a56003400e80fb04dd109618f8bb0880b4e345b14019802a026400c4403802a09f44ec440183f610045258a1b145510060ad815d15950ffe007833513810cc626a8464854b098426c8afa853f220c82d8cb0851b011ca20426d802a3822134c0150031098e26480111432035452241ab802a381a0d3c08903a9029e13b941f2411010e336910c802b0a7c00a4029a3a6346200ac029014e412c00a402998ea098c00a80490086011c014867b035600540d3828d180a35445e68c451ab244cc02889b91022204c3de84a108e634744bc8d27084a028c3db8135026e330c6408d38814302845a94263944e0034200840505ba100c3cb8785001e269400a8047014e098c1ff844100aa174c1348939277909a60078015009209a4136826307fe40fc6d589810b52146469c429f814e516c00a41ab802a320c053c487002902960e5864480fb02240488026802b01f400a8d5080fb029403e82bf1799029667080a50662004426d8d0d014e289a052c29f03560292053c401080a31d405394a924f20b9c65340a7806e19ec0d38c1508de072c6228d1d069e24fc297852b1ab2096c6a340a5814a31d405383511815029e0d3860b1a1a029c0528c75053e00f445281ab1022302c5f2904106b60a92198c015034e0a6c19882c68c8b4a1c94b4331802a100c1ff8a2f1dae02940608cf306624a1c6ce43318802100c3c983ff07d228bc1f58e8f137d01f66868031002a069c20183ff18b601f405380a518ea0a7c0d58c0118162f9423a834b066222cc9d8928917cd01f600a81a71a1a01bc14d840307fe35443228107002201f437a83b5058d1916686801518b633cc6a8864500de069c14d84051c5119160d38475006219ec7a280d11579136e00a92a880fb014401885f10c1611d403e40a589b60292277c13502cd005600a8cf286831a84511401598ea31f408387c305820b0c39b8d0d034e10042018405180a0b9c5e68ce1194e49e416e82df09de005400e8d8f068211b42388cc30c8a34741a1871513de24fc6ac85231a711cde06084db83560a7a12dd46308fa33348f984db09ba096ca4d855b0aba2f845eb87110e2e3a4c7dd85c32276072c52785d91a1a101414f94a905be10149d58ca684b711f48f984dd09b633342a085490a8e117c5eb8bc31f321594963871104b609747798bb7261a1afc27c87510b8616ac39b93bd05c623ac4c88fba84b715945e184050806096c200878d093a1d746bd8a830cb2304488e87d104613e66666854108fa47cc26d854717ae2f0c23084dd28c6004427c8b990f1a498c24e875d1f363eec5758f9921053e6e008944517d23e66060829e97af2f5c24f4f938f1e47cc26d93c89f1b156c2ae91f31d2619ac35f4f8b8ea21d5c1924f898a824aaa7bdc6fb18313dc61018dc69edb178425c48c189aa4292437c57700e91b0621d886d0f7a21bc46086c10b92434a7a2c4751829163e09b858e9e1b079c2c19471206511ee239805308f51a562bb93a30d293c1e0e98e9a85073d8c141436986d220b277ed031134606b461c4e4386423da2355d3510d551f165cb879f21b91da672187690f8a3c5a16ad4910c0a359c9a8867104c90b3606894e70599)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x29340148b1c8d37143460384c31a910a7e2db85b901ea1a4c26a869a802b006c2868431002a35343519037053e002c00680410fee1b9c43e86d30e621ea463d89d909ae12da43ec01b0bf6354c23a8bce8fef11b435191c702da522c5ea429f9a9a1a8c441829f19620f943ccc1770d9d1a6e55b8b828d2716ec2db8b6e8c8f1a8c0a1903721da391c378819f23e6135c26c86a504ba072438885648beb135455b40158d4640dc14a832f0dda0034a4a825b08da2adc00a4523819e2842286c2c51a1d114645584f4815711440558bca89531a6c09e850c814b04ac05244a78b6e2d82242c46f087b355c29c433184b6006a162ccad003716ec2db8d5b0952006c162833117b232142458bdd18062e8ca1f88110f7222440648bf508ee412c220800b0b9e11a47bc854117f50cc6897801a858b344c00d40ab8b7616e43fb401b9a1e006c4c08d5b0a52352200dc01b1312356c68785f5006221f40558c770662510c69484bd087a0b1443988191d0d0cc64c08d48858b338c6c98cf481572604687801b1ab6311c162888110ea224468f943d10fa16ec2db8d491a760cc42a08d29097a02ac2538b5d1952191c3fa87ee858b356c40889b918ed006e68789891302356c43e801b0a52148c6a88bc71a624a5c700807b80ba016c3cc401b9302352443e8c3f179e356c4c4801b1aa60af464a803f0bea0b14671807b1a3e145443d8819198e31da03dc989003e26042db848500f601846f08b78803700fc6ad803b003e006c68f849300c202740d181c103a6073c29b8ce3004e0d4c349812f1a7625244688be4987f21f4623864d179d2f9625e8d28931312a40938c06910311c41bd907d110126064c0887d131208bc6754989976621f24c0c87d089a21f44c4898108da47cc5e7847108ea347c6a984dd0c264b64585cafb176526264c0846d007e04844c48b0a9303260401f812118d226260e08be49303356c2dc898121fa262468f847d1686150469d49899ab62604623852f1ab6006c6ac8b3e930300c401d8ba890fb12a460345458b722d7a28ac5bb0b724bc227ec55d0ab607f45dc44a989fa12a46878c771ab616ec92293f1190a412c24580550ba6311c6a9800f179e34ec872943f0a822044a448d1e8953356c2fa84fd0a2a347c2a28d3b0a82234469484a910fa14a462390ed1a9230fc2ed855d0af607244c048d18a82135488545458a2a347c6ad85f50a4612a46668d288a2b15146a9851508e2234228ac5451aa600dc6ad85f509fa265c87e8d291a7614546a4898910d61ee41bd88d185862f3a28ac5b70a29151601b8d5b0bea13f42db846f0036265c87e85291a5234ec6a485158aee2d1227ec4fd090e343a27ecd5908fa23442368d5b0bea265c01b85b9092634a468f8bcf003613f4297852919c6311c6a4813b028a15dc28a948d0b5616b42a28d749ab312446a948d188da356c01b90fd1a7522ae2dd831b09ce2d3c0688a0a8a6314c45e690f70a8615e4132487d8a5e12a625f84a910fa37ba360c5f50d811a4ea1e869311222344455433188fa1504198401b88de006c6abd07d08a13546294852f18751f06237845088a750e409b87c086f716ec2dc805308e2114a1b9c37b06e63eea6a7c079076245f40d8436986d2238a6a3c2df0d5618142ec85e10326355a69cc427157934ae008838e9a4f20dc7aa89752992032418e87b90cf622e49574d1d890e11042e8904b001a349c68e93f128b647542e9800f1a560f94171833f0eb61d5410d8c8304fa0044758899118161da489b8ac89a5709f411891211a564ef2696d021213d112619c84490675347667d827d090e4fc4220945b1a3a52da67dc27d002205cc67d4d27890e16ac13e801127e21104a2d94b719f634762e885d303d614646958b369a332ef46794d0d99e643fa30ac615155533e613d940699e7004400f80910112100a670c011003e1374030840299b30ecc3674cd386260aca661c2f1159532ee79d8936996f0ebc78d4cab94a6518453b4acb86222a6a184c30925e513c62788aca8967099439784b28f7f032402987be994f0f1425a4621a35a18847764c9786060c72648c0531cb932061a183511f0119d633a831c915b32444568ec706923e02456c34b115931f66be8f711ad50f060ee83c08ceb19d486d4c759b7e3b1c6a78d78966f2cdc6bb82e71cd63d442908f4e98e7056c74b4015802a3e3234ac0150d2931a600a8e9a98b700547834c4d802a387216ac01505a9052600a8148812b005404a4c4b802a4c32251c0150945311600a8c68981300546044c25802a33e234bc0150d2d2c2e00a8b0a828300540a0409f802a027a60fc0151c592aee00a8aba9823005466c461d802a187211dc0150475302e00a8cb68233005408c45e9802a17a2141c015050512ae00a84aa838b00540e244b5802a12d2602c0151be1045600a8114922300544884293802a0a4a199c0150665023600a808c980300547e44b33802a2cca5f3c0151d012f9600a8e8c9233005448c4bd7802a43c22c2c0150b09037e00a80de979b00547884bb7802a409a5d5c015209d088600a8220974f00548464b99802a39425a9c0151d1519a600a8668963700547d3419d802a067257dc015176d0ee600a83b893b700544ed4ae5802a3d32562c01519a52af600a8f1c94e300545384a4f802a) (ReplayFast.packedGroup 6 0x4cf494940c5892624fc2b24001802a006c64780011a1d02862ab8ad680ff30b460940018002147429284fb00fe12a44498877018901fe2258779048609443b680a1006211c41bd805310f61ee43eb886b117204f43248e650fca01fa09ec015027a113400d8d45197e17ec2b8413d803616dc6208c1b1876124425585fb0e2a0a548f987510eae3e4c09e8b4512f61ba2050c1450896005400d80c50f7222e405085f108de18240cc8c3b0242124c77b84f918b631a409e867b18423dfc55b89a90c5906660e58015024219120a2c015175211345e340a1802a006c050829b028a2ea45da8bcb008a17ec3204145988e005401f81cb058632c466040a1802a006c5e7803f01fa17ec15e8c130c8231fa000c00110d61ee444894390189000600d85b70b720284a1c85070a0a000409785c50d2210ec2378471028a52fc5e54145a16a311a050c89310ee0284062c7c10a2a031416180fd802a31046498121255903161bd8bce8143224c43b837b179e121444988770a2a226440c80a119260aec6388cdf0bf2331a050c515057a325200ac5b7002a14340508b45033216dc00a8b78814316dc050801514f616ec5b78c0709d2148c5b040158142301c2dd8015169e03142749016818b006c0a2825b0b7600545a7899f028a028400d8777048609343b680c50af22d5c2d98ebb01fa2fcc7588b6500222b3499e8a4c81fb16e414f8b5e818b03142dd8015169e16e45af80a11006423c27240c5802a2cd42dd8b4f0b722d7c0a280a1180e006c3bc876d0aee15f426b84d5156e2bcc35f8b65018a2d8c27c862b276e00444638a4d11c24bda062c31b202d005660380d5014214342dd8a7314ea00544f484e904110056603850d014229cc2dd8a75127a16e453c8145002a00dc2188421020e031419784f901fa11b422d8577188e34ec68f92fd08a610f40298d53092a2f3a197c50d014216ec53a84e704110a7e2a18264828b1a6c050814514e50826537843314ed051600a8c07188e080c6a440a18142005400d86af0eee16dc12182510eda16e40a28f750d362d845af81ed265a312c1198a4d140e0a0458e840f10ca1f8c1d88b350aa62d944958b9e828b02840a2829f0b52143409e820916ae0cbc59a43418d1e0992197c0150a1a10c400d8c4725fa143c7c484ab1a3e09262378d52841300542868431180e006c25f8d29188e13542bb8d1f25fa2cfc23784ab1aa5051605080150a1a10c400d85b70b7205145c18b6101fa311c26b85ab0ea21d5c5bc82650a864bf20a2c0a109ce11b42c9850d180e006c35787790ee616a40a280fd16c62d9c6948ea70be2265a0a2c5a90142139c236859309aa15dc00a850d0862006c35787790ee61db46238d1f25fa10f45be867d1701028600a850d086216ec2db8b6f014205142bb8b6b25fa311a0a2d1f30b7616dc5b781ed002a301c65a8450814316ec2868c0701422d3a00ac50d180e0054050801b06ba0cbc00a843f028a44e497682090d4243b40bd80110aaa3ac2104c2610b762d3c00d86a1144613920a2cb5702a6006c35787730492090c3b68b670412006c1ae86a1087e267c2dd8b4f028a43b4197801502a6090c1268251229a07b42278789149a0d04a808a070d9e353c2a98b348683006c1a0835c887f16ec5a7801b06ba0cbc2bc843f094e137c32344a780360d7435090ed0b762d3c197843f0b6608b45b38593002a08842a6819f0ece139481b8a950cd651745b18d3d1619113e44a81751b5d10fe1ae832f0af616ec5a7801b002a1d5c976853109be25b40bd435d865e00540a9801b0b7615145a78b5706ba10fc3a8859104c2096c40184e4887f054c00a832f16ae0d742dd8b4f0a8a006c2d9825b089d0d7600d86af0ee60924121876d087e162c5b38209841229ca197c5b7002a03f45b0429f8b6e2de42868b45033310cc5b040fd8a1a301c050c4bf1a510056050869b1102028434d8545002a006c2db84d709b2135407e8199249e2adc57f41998a8a054c00d86af0eee090c126876d15e62adc83b85810b061afc4b6838716ca4c7452640fd89b2135c050869b003603f492785810b06054c00d86af04861db435f896d16ca4d2452640fd89aa135c050869b0a8a054c603801b0d5e090c3b6829f01fa06642a887870dca421c5b29349149a004480b419981421a6c4cf81530a8a0d64286843100361abc121824d04a21db412f8257032a06641ae8181149a12ac9a48b650aa61c5c59a80211a9e1be418b8a06853f028434d84a6827b16e414f8b428143006c05084d5065e00542868d1f1a763314254889310ee0dec28a8bcf056e3252050c01b065e0054603850d006e10842dd85b920a20cc48f989a70926124468f8d3b198a32a46a98bcf027a028214fc5b916be10cc5bb4015980e006c2db85b9052a40dc3518d4d002a0a7c19786ed001a52542fa857f09ae13542748ab716be2e0c50780cf14f216a4323c6bf0d9d15fe2bf84b720a2174476e91988beb47cc00d832f0b72135455b8b42853f006c81b8d4d002a16dc2dc829f0c8e03d434985f51681191e323801a853f006c81b8d4d053e1a8c87686a50fed22062dd8b4e8fef1ddc2dd8243049a1db42a9855516e62944a25933d15a11a9600d90370d46353414f90ed0de2050c0a9824d0eda135c2aa85530d4a1b3c3d68fb70d36)) (q (ReplayFast.packedGroup 6 0x2b6c3808775275905367488f1910be2094430883d05da03046eb815306ad047e06d8023076a0dbc1b6832281b707ac39891af010e17ec2e8802329a2026406d82b71f8628bc7c240dba9a2192c163831d029a1eac1bb80d98d12099204cc27d2236260c76a40878046484a026c31b003e272a011c0130ea60f9436386c90f521c5c38387150d7e199c020895d004609fc06d80d9022e047c10b8abd058e270449c404185e20eec4e9402380260f943a986bf015a1c1c38a87170cce0a444ae804d00462fcc94381070e2a1bd489693d11eaa3d2c02080990aa620dc9c3803108f625d2026c7150e2e004c3a986bf0cce2574026812b2769013638a871700261d4c35f866712ba09fc21e86c70eba32d40f687e70542336ca34870705220ac41f280ad07ce1ea45f9804d00160ee42438c8d16ae4eac37c8e670f2214847a0404d8eba32d404381e70542041c01382c7009a01ac2a8855d08da121c6468b57106e3d2c61590e88563003473a40ad85fe4d42009c6c70d921ea44a380130e6246bc0bb87170e0e1c5411d8f8f13a63ccc9a1895d0fa209fc14140138e2e1ea436494d1002602b415082390ea20ac4850894704762fcc9f291f3090e4adc16dc56b1f090ac67b18cf31b8902b60098717128e1b1c36487a90e0e02b4008817505621d4413289d313962572158c9470d2e3764044863b05620b1a056c7070026251c36487d113664ef2009c0130e2e049ca6889470d921ea415c801b063a325c15589c30475004e21f871729a2251c00981270d8e1b243d482c70e0a1b1418e8bdb13a61cb44ec8658802710fc38b86c70d920b6c4a38013023e534483c80ad17b6006c33a42db823e1764396907916aa0b6c699895c887f1c5c8d887ef05f602c45279079058d10f61308f630eba08ca1b0d0f929863462000c00106c110c60008804826300040984403800221221bdc00124990dae000880884a70004129435d800223f2198c001116d0cbe00088b4858b000445842bd8eb21d4c13242bb9d8a4b8c55742a1975e1d747ba426d84ea09b214fd48d0b7d094613e82331eea0984686424d8f522bb2124c6b91c350796398932683332b9c67e413f82ea100a091c1930805046611486ee813b3e84770834b1eb501060bd8041187a08740228211027e048c4ed4041a50e05ec9de8213043e01040cc883680834a1c02090b5013a04fc08c4199a77a07940cc8eaf0cd251b423392d90487137412e41999e9600c403782091eaa25d48ab81992526068c2b286f5150a22e43dc948723e508263e1866e83331f5c45f87cd0f7217c450f80c91832399429a84cb0dea19ec2ea856082930c4c558413d969628045378b190f4202ae736824729d9027e5a58a6f0b4a2cfa03fd3d11f62529443687bd0c6a3f2a00dc71700361d443a9831b003e1b244e186c7139601fc3268493018a4834a618bbd19e60adc05585dc80ff0c6c00f86c90036270c3d791310f0e1cbc0ce86030ea21d4c37a8fb11b5a1dec3e38fca80371b2436387af0636007c4e582650dc6133c00d8d3306362d544928cd31f75006e371831b0162249483c92751f75001624b8bd3000a00561d489a4800b1c7c373833c8007085c04f40018036000c2fd80010c261c542408d168003000468f40038002347c104814900fe04f4037847d066206640018d451a6e001400a82431a49005600a813d19be33bc620804500de006c1508cc110fa35344418cb102ee484a002c003041234dc09e814900fe0cc46a2851d00de11f41218b31097a3492001c199066211f4104814900fe04f403782431a9211d401885bb0b6e16e469d851d11e22434435887310da21d444887d70f7a141c28280050006172c2e48081095a434c1cc8cd68487524c1634199866211f41048149027a00542dd85b70b7231c46338c6b08ea066428e8c0d008a2ce44ca8b3b167a118426a8de0841301fc09e806f0485052603f813d00de05241988d0504123404121c927058d08260a48d0b027a31742f9807f19a208246148243028632cc1a184a924ca4c7a121c149185200548448cea84130d3c0d681370a422aca03fc07f1a1e052600a8149003501fe6a9801b08fa2bac1988717027a082469d81991876147403f420988fa15042ad413d827a2f3a090c0c502410666292943b11e10486090801f015611fc01f89bd241a33848f941498bfe051623b9064815711fc030939680ff006c2db85b911e221ac82088910a0e12a40978c1b27020d641b5807e80f701ec8fe40018036000435094bf01560b141248d0e8003000469d40ab800234ec16280ab1a1d04f609e801481570054055813d8242049624980fda0f2031605680af184902ae07e80c500361a8400a86d10e2e1c5466f80ab179621ec01887d72526452c0d18c41008a123a07ec0c500361a842f886090f821ee445c8bbb0da1031600d85ed0bf6031409285150f8202ac6498c7101fa39ec15d88730e92337a092c7b910d639ec4658bad09262cd2062c0c5003617ec6a940c58036174435080150f821ee44358c770e6604f469480b3213a4294062858309b214ac2f38c47024a08748b1413d802a006c25e8d491dee33d2062c7c10f7222e4435887b10321f5c304801b0ba200543bb8243049a1db490a8149213a429463585810b06136401e87330d7e03145e7931f253a) (q (ReplayFast.packedGroup 6 0x29020d0c623275d04968f984d705820c6c093801114ae01fe03f82c3002232148958efc80ff320c438401b80220c6c2c68b1d275e2d8a00ac5df1639001618d868d06262fbc092800502960ecc7dd843d00360aca002c01506360014689812501c62fbc189868d0f5e1a2418c84470f0e01fc21f81a106360c4c16d8b3480ff068418d801f0f5e00143468d130d12038c117839f0626049400a831900fe0b6e16d8b4a873f19a44d08601056a020a16dca0115263fdc58c41a18d1a0c6c09280050267344c5ea407f97aa2cd200ac31b000a344c09287af0d1a2f4c0718bef06261bd433d846d09ce154c6e48689158a111c32987c9002a08a411789ef03420d641d482c706ea01fc5ab90e905b604cc31a8ec2826722e445e88350fda39ec74f8e7302663a0a16dc2db0c6a22f445f87ed103239ec2fe8f9085b740542958fde80ff4f449888dbb1f2e0d3c6638815102621343de839f0c6a114200ac31b01c61ebc3468313088e1e1c329831917a601fc2e194e9002a0b6a21fc68d0f5e008c21589ed1a0501fe3d7868d0626111c329855306362f4c5628465089a19ec37a868d08da3a5c21f807e88cb1dec5ab93ab1f623f1c28e8f4688a306b46e54447899e23ac88482c6887f0c6c5e983130d1a1dec60f81a107521f3a21ec31b124a05240928fba8487018c6e44121a8da0aca03dc7a519f1001623e831b000a01ec090821d042210f47dd8be1203e1524121443d86360734853412182820016002831b17a500165f787af08fa10f4346843f000a0c6c071831307520ecc111821700d2090c35340058f5e2fbc23e8eaf0d1a10f421f871704ca00146b191f30432089426e84fd0a920972002cbef08fa3abc3d7843d1c160c6c090868d087e1c5c15a80e3177a530c2238451000a15044bf84538f2a2b5221fc7af087e0c6c23e81211c163eec38f8be10c3e0c64425825b0aae152419f80e313de0b6e3bd82da88a311f42ae444793de2beca1190ef02ee344c23e87170aae07f466683871d622b140f687950ef613c200dc01b28d910fe4ec88c0887b1e1c3728c048377016c272407b837601ec92c43bb805e4ea21bcc03906f10e8e4f48f29142d0de64dc88170d162044448835525763de42cf906a86df27a45618a1686db136424e433f8aa213742324323869e16ba154c2a90ad103760df81c90a6e007c51280dd00c6275a182d1f312f616b215dc0ad0ade007406d8a4485431b2436389d318f50a5607783b084db045476a423b862e004411d831104da0ed41b691cd025a06aa136c01104760ed41b6836f023e415400883228477047c35187090f520ea419e90b9003a2f5a0c0c12d0e6d047e08f801104761a8c6cd875d04da049c096811b1a8609741f2819f06f205ec95582bd03020a5424393a310e22d5c4b08acd14363afa14ac19f002215720a6c96d127e012a08fc11f052a053411d87590ea60a8426782bd0de20ddc4b242a18d120c74859867721a213ca08fc087052a0fa4664823b0eb2047c599429588221a8c9878017003a003c3ae83e32972053404c823b052a1054522948d01b60a841bb8301274e0af2150cdcd1f8505360a68099010e08ec351875d03260a841f1930f050a0e8c6a694b9003a2914a02948d01b6487424982b706320c3c43894ab1e963d544ba846f161227fc5488a68854308ec0a580870d46366c3ac8cc907d20cd490985fb05420aec15e86f106ee0c146438fba860b0c744a68091058d0aee3c78689192e4552150cb3303fa1a24182423b8d460cf411d826d825a046c522423b8d46366c04c875d067a007484a814d150608ec3a583c5206e1d4c7a584b105421afc13642a18d1213d2136d1c71eaa1b442f687590ea60af430e826d0a6a25d42378609087221ac3dc8447106e124c8f9426d8a8e2b9211dc6a3067a007454183e3078a1d744819095206e053404c8087052a25843ae87590ea608ec4388b57159a43a47a5829704da19ac405426d89961d743ac8753057a1afc30e826d12aa151c8058f430ece25d41da81d308de349a11dc4b92746174411d414d8d460534150833e829b0534150c00f208905361f185ff0d460a540a68a87029a1a8c19e83e3078a17fc6cd875d0eb21d4c14a84cf057a32649988377023a0604a46874f06390536351833d0bfe1d743ac8753052a272c2678c651931026607180878d46021c1f2833f17a6021c1f280990d460cfc00e875d29721d640118295029a319425d414d810e0f9c1f28d4d0d461d7466d825929720cfc00e8099120a435c19d82bd06ee0c3418e87590ea612d40078017052a342401184e71df2484c2fd82c68133021c35183e5067e0cec00e87590ea60f9c04c836f096a17a408fc689219e13d204cc6a3010e0f9419f8bd30131036e17e82dc8133021c1f28d4d0d461d7419f800f002e0a54684875907ce008c351833f003a003c14a8c65208a0b8c438892b1e85021e35180870ba2026419f801d05c62f4c9de4099810e174435191af0e6207ac06d814d0132047a0a6c281061e0e845f3411f823e008c06d83b5066a1a8c28c82bb06de425c3cd8ec50e62388c7488387063e1abc0a68a4116462cac56089fd165a0584150883f10761fcc46f81b30e02092c3ba83b98fca2c72150c31f0d5e0d5a0a6ce911e32218c464886111c246bc164814d15ba) (ReplayFast.packedGroup 6 0x191c031844e8c8f07bc06e82932779185606e817504fa004400f822d0426044c3cb89d7016e121c4388b648adf004459f8ad516fe2c8c506855518910c1e0b68b2f060e057c0b6801115be2d2c5c08a170aaa262a227c427055a3f52183c16d1721085656f8b2f072e2e420f7c1cb042904fe0e585691176155409f415f839615a4236815f027f0b1c5f08195027d057e23693f1039615a4236816d0d9e05cc008801f0042057c6c5855b0c2a39c422791f2827f05cc0ba8011003e01ac80f8daf027d05b60e58011003e05b40c98215055a07bc09f42158ad20b1a0f7c011003e05cc0ba8daf12e205b40f7855508da15a406e82ad222e0c1c18e89d7235e19ec3d580b7042a021c08e85ff005615bc4388f5512ea2c7c7a5456f845a4ef210ac1730332459c2b78fd70bad07be0b981750022007c04b855b055a309c149844f235e367a0b6c56902da0b1c2ad81bf0552497c0f78215042607b48d693c9249e1d920f7d25f037e09f4008801f12da1e5c27689d70b9e17642ed80b703de4bb487b416d84fa15542b48173002206fc16380dd05520c743d5867b08da16dc2738e7f0c0a0ce40b68d2d045a084c3af84ed090e180c657909f006e3d2c5ef8f5482db05b4276821327790aa6008801f055115a6248864081ff004400f80ff0ad119166d784f68c83004434684f88c7f05ec4e78e968a2b04d4a0144b18962473226dc3a90a29037600880dc834f099c26d41918322069a31dc0311e8918d62f78f7a8be31e1c2f840bb93b202ea2dbc3e50b6d036e05a80da82f30c6c0bc43bb807a0eea1ffc01d07fd18b612a8bf6866709841994445891611147d6461384463042307c78f21f517ee469826483e307c46c4408d8f1e02322fac4071e3117c63bf8c0a8bdb1ea44d042e593b20b922c2c5850bd50256133809486670954199446588ca2dea2f3c7951595178e4d2837707910d1e1a383531c89177e7638f81068a22b22eec5dd1d7a3a8c28e8eb68bbb3f94295900a8bab44ec2e5cbe11f75082ea648f42806f082c64080371bed172606689f08b8b0354287458f8a4e163a2d0c5a10b873ab46b442e385fe0b8c3968264814f01e4a7f824b014d16ee11789028a0f141c53945b980e603b491f42458a5a147c10282450a791006539817b0801141e0bd85068b6f384418d8087147d167e92b8cec817f16dc2cf80be8b6f121c9f8859f08f20c4c245904b0882156c7dd89870016003c2e782b3156e1a2434791f3173213922cfc4870b3d16be41b8f43035a1252200c4011d11167e641848b28b64fc423c84412096174c005800f166a167c3d78e930aba16bc5bd8acc8b5f2b34989833d1b3647cc27c819f0301167e6318e93029305247dd4591a6de2b022c5c34f1d2d16061a983511cad15fe88286eb24ad15f668d8e6f1cc515ee71d82e71ea100de1a38de6806702940158487014a00cc9f8802b806e1a146c2802b1bd902960528032896305ec01194768067406c258848b006500d63508ca2806700d46f680331c95141e2008e96851342a44278288813b141c04e45718d9e18022b0c18902fd11864db80271b5e118444584e489c7414403a84e30d311546828865716a5153674b9039069e3832108c94720be02c4108821d13aa009c5e282fd04d5047608e8e588a8b3a5c7ac834f068a3b420ddc061037514de37d86c08a630dac41782f68a47004449a45158c8636da02dc05b148d143e4f08a728a1b13ac5334507870e3204a6745059eca080c70244fd8f22178c6cb44f18426087c12e44bb84f603c472d9160896b00f46b74039807600e496944ab8bb249aa254c17b1d2d129e7ba90ee892f272411c44959bbe395c1738e6a88271c6c209448f8672420419e43c984ca0f242b7447988f245fc247847900aa3c2c71b849505ce3d3a24ac47928c6123c642848b2096003402a84410ba24fc475c9013201e3704785943f1022410417082f105f6093c797448f88f2150465c4489817a3cf403a448591420cba1bccdc11afa373c1bc8dc687df0f241f743c383ba094c42b83c288f71684529447788fe32221aec83306b911c60598047210911961e288ac80bb1c2415e86c70d92274a01bc037006200f46b0405b80b6017450c443f82f21a341c3843f00461192233c08b0c9505e621f8023070e05e4232cdb708c905e60bc8643087d05e627c8179087e18ec31f84670dce251400a829c88cf13e41c394d11a551196a68838e82f310fc01187a9070e05e221fc38729a23eda21ec7510eae0992144c1dd05960a221cfc2bf04d10b6e54b8b6922060686855893682fb0334503416f8ee235a20a6cb97218249ba092c517250a425203fc04b029a05ea02ec15d02ca28a202dc15d02c2297a00dc1cb00b601745db4015a3e60c6c18b8623002219dc00d858d16c6005454a401b862e006c18d81270586135c160860f0022041c03f937103f6320c3038f052062268c61c8efd064605ba00dc12709ae122418b865b0c4605f4092807f003505f6008912b0cb621c400d4125862e0044160831b0c1e0ae49b8842316f640843e88f331b22432a03fc12500fe0b0418b801106362cac52b8f85072a2b6a092c07f0cb6068409383170586004452091f30cee135c16093bd26be003400e941702fa3bf203fd1f309ae0b0409383170cb6004409281a100fe)))) (q (q (ReplayFast.packedGroup 6 0x181c16182bf056e40647d28f370bfa204440b87b920821fb401f8ffd08de235c21c9255097e0b9c9f5403f892611dc8048d712232404a013c05f09265094249805f007e181c0d180110396074c0e081cf003e03147638fa5004e0c8c097940303f6037a02fc05f09163fba02fc2491d8e017c79b80611ffa17e415f8fa5198e204440b90410fda4e7c1ad8f81024a14e411a41259d8e149409290128493005c85a42358586406210ec73916ad08562d38e9c83df143c2e285c8834f105418e4175915a177c1a88346822715f467840e981ba12542958f4a81c30a040f68941022e08d2044d39d22c101be00881c7037a2792023cac1008e01bc0ba80c1002227f405b80e1063e03a404482bf16f60f945838aaf065a426ca638856811303a405b81a715de3b1c0708011003e05d4023803f0112026c0e980c5004e053c5918113138a0adc04b41139f0e3e7411785211f4103a607081a70022044a070c047034e02dc15f82b7220a2714611404782ea03a416481a7165a09f405b9099018200440f780471c222c1c86b92ed110a2ca2023cac1016242546a0808701c22c8c023824883df03a4164827d016e42640d3817501822b045968b2f16462ba424d88df02e7209417640e9834e2cb413e80b721322ba436d817502e6261c1c38ac101d246bc597909111be235459181ef17c616ec67441ef965e2ca4630872321a903a605b8173130e069c596827d21322ba45608b0718ae2cbc133921d070e03a436d8175002207bc59385551632315c5978321018227f410a87292136225c8b58854842b2ca419692ed0a820a345ea41ef960e2b040c68591108e210c45088510a7a47ec27d832c82e700444fe8b1d04fa02dc84c81a7165a07bc8d781eb0d0e2cbc0c78173091e0f5a0f7c1a704fa02dc84c8ae915822c1c1908c0103de05d47b4855b032a27ba0f7cac1034e2cb459186b902ea09f405b9099200a2ba42aa8b27031a1b6c060801113fa085418984e7151e2c843328369053643440f781fc842b063436d89fd16564dfc27a90430996239c46e88e511421f8c42088c90a7e043491d90bf293219fa0f7c01102ea249458e801f042e086461390ad008e1dea0d3c55902ea00144764175816e2c8c5608175114e216410a8177160e07bc594932d0b522cbc35d81a683df426c8fd831f1cbe2ba20bac1ef043a05d4596421d83de0a4c59783e5160e087459180b704a2164c2d4830716510a4e5608b230d760a4c2c982a902ee2c1c1838b29034f0a9458e8177160e07bc10d8ac11646069c5748a830642156458c945b08663dba0d3c0b704fa508c0d38982854b05dc560821d164602dc13e8011003e3b1c1568323068a3e0455782a5280a122c78042a5955e0ce4600833b003a176c2f085d30a220a9425b430791e6155c59342ad816e3b1c0bb8b071582087459182ad15d20c847c0909508922d62156c177016e09f40c9940528d2122c5578db485532c8c560873f043a00444fe80b7165a1b3c58e86bb01a2385c97a8323212623da149c21d047f02dc128421d8766085659681ef02eb05d458e41ef95822c7400889fd01a202dc5f481ed04fa2c8c68e8b2303da48ac58e8dd51e1a391c9e98e1882eb00444fe80d1158205d405b932d19f62c8c72a86b91a3a376c71e8e2727a64a9a0bacac1002227f406886f502e62cbc05b827d219a1d6c2d48b230d723474592928f0d2a150ca4685bc82e703443ce873f07e609f405b8ccf1c9a1d3447a88f911c21f8c086806f2132401457486db0e0105b645087e30a7a092c11f810e82bf00142af413f97620ed208bc21d016e01146228267022e348a091c6090c163caa08ec4271801044e04386ce81ff32041938f1681bb15ec78740b7839a03fc18781cb0ad20b1c08980b701fe09f420e81bf01ba047404790250c0a4ef208ec11301ba06fc13e85e103564ef205bc27d01fe10743be877f01ae05d4008801f22aa066c8b380dd184e275c149812320aa08dc05b849c822706fc07f83e102be044c2bf83828227057c008801f02e605d413e81131b5e03fc0df83e10c0a084c11480d7027e15a43cb89d7016e0c6400886cf003e105c513811d20ee1804243855a82bf03fc008801f02e605d413e81131b5e0c6427b855502ea09f408980ff07c2084c11681cb01ae15a4008801f058e105c276879712be24e44eb8bcd0e7a02dc6f0413f81fe0c640b9817504fa004400f88fb0ab2057a07fc13f01fd057e322811281ff06fc0e5856901fe057c0bb827d07d6181416380dd2779057e0118199158d04fe2b481cb037e0aa416340ff82e605d4008801f02da057c09f81ef053606fc07f844f271e0854183856f159227d45608a891e12155456b86d9178240141568123184e275c1498daf016e2b4462787210e461c9456c8ab919d20cdc991421582da113c0af80110c2a15541cb8b2f1702285c10a894b17110e5e008816d02be113c30a85550d9e1adc28b83971f49145e0af856f02da113c9c7813f037e03fc0f7829b02e605d4008801f151e2c9c36c8647055a048c61389d7052636bc05b8b210cca1924477942b16523fec8ff93230a2e17842e98d4a8c932a3c1fe82c506f61c8c5838b2919d2408c6e146478db2401457492db268118565a58b1911362802227c15f169207bc30a8add03de06fc0b686cf04fa) (ReplayFast.packedGroup 6 0x8844ab8f85015a09ae9ed83b48333228c43890d701b904b60aa8a331d2d04a601186cd0f5204a2056c0230f520794056826b02aa1f4494381990bf60b8c8cd4107825a041c18b80110ad506ce008831b0ad904b618b812d07e600440838506825b041c18b8011063616340968593163a0ab45b3412d824e0c5c24b812d020e06cc11b8fc703da247a156c5c316c5041e1568311062e00442118107060d0ab6156831701f20e5c7c28127041e0fcc7cf8f43045a52444378e8519850e5e008839707620e5452d43b1862e2cba1cbc31706360ec41ca8b2b072e0ec41ca831b062e2cac3cf8681118a23549908b2287630c5c0088a4100220c6c3d08a5707622e5c46288d52642294a1d8c0110cc60c4451042ad862e04ac00882ad065209a2156c3a905590b5e16b85e8873f00c421d43978cc60c445474019802200641da823b215d06ce0a9811b062e13c40c181b2802b00546ca4383981217a21add10f147903e624380f90256516c13440f9802203e42ae4181a26e25d441b87bf1ea903e618880f9025632141ad40f9a8b611e48f980f9190a004483b819f156e053c35685650a323654272858303010d6e220904b0b9e41c21a6d1710c6e440a1a3c54b04b90d067a183cb21ad06ce008831b149a16340d987f110c2101458e433b816e10fa07ac31701e90456208814319920f1410f80db022a0ce219bcdfd10c20c9e4708998860f2b0431c894f15110bae4898ee285cf0d3c1a18e7c85871a3c3da42a78d960a8e2f0869f0d460f6213acbf30539095e9aa815d02c22982107c1272061082605b8a2483bf13f474441af8072392a0cbd1ad065505c633187a30d05055e2488208802f005c5538c5882ab13c46ba40cb8636007c31e827480132b540048b1102ae2de406581550426008c5be80f51646283413d914510ba213c8fd84db15f1055e0aa87a90196008c2d4872f0ebd05560658155022e03d4506800916ae03441f58e1e82ab2b5407a8b23141a00245888b8116fa0fac49b885f11aa217442787251d2e243c1a6923d048e46ac5ab40cb94ee2df407a80091622279c56a8b23228e21944008861108a0774506827b040a056c52980cb15f20e249ae855716ed032e8a38ad510ca20040ee827b040a056c0a58a5280e72fcc15e400981ea0c745be80f516462834004891516d500260398009020619dc91082d70c860a9c1d4819708cd01ce00480730aa62dda039c07315f22df407a8b230f4e068c56a83951a2a218c464885f11aa2094432880110c2211442e86df23da48ec14d80cb14ee056c53b8a0d04f639b44f3912881970c7c56a8b230f4e0fdc7088b8102aa2de40658ce882ab1c8c162866116d63d4c065c2c91e4a0d2c175407394a61564004ca0d00e62a6c0778b7d01ea2c8c3d38e6d14ee2b540bb800914a501ce59f8b7d141a03d459187a704f626c44da82f115aa45144308865113e2114400800914a605dca108a7713ce2be48a98e6d071220840398247049603ac10281570f76155c40e8b77247605c41514009941a09ec8a288631192217c46a88650fc621843f88b3f0f4e26c44da839500f20ec42dc8d83049603ac4f380cb035e084c0aa8b8100123c9465d8b970bde1acc313865d101903d616182e714a60924506830702f6294c3d88b7d14ee2b540ad83af1d120e2c57c830f1536198c07780f511c6431414d820f04ae10741658b1107c646145c040f595aa05ec53b8a5302b60ebc744838b15f20c3c54d80ef07fa1b9c5bb8189105a20c43f8825303ba077c5888b7907fe0c9c321878b255603d48b6898f0b650c9e5bb818918862cfa183c2e7058605ec5068a5304922df453b8ad502b60ebc744838b15f2154c942830f167e0a6c54d807919150b9e5be87b1075e0c3c4dd94d115360b9c58842c3858605dc58882c308520c3c5be8a9b05cf443c5c042c394ee0b0c1878a9b170253d45be8a0d23022c42161cb7d061e2a6c33194f114190ab6367839e855302dc87742a58fea45341f4429f822e01bc072429388320a1a146c061180909261388d54846b02dc13e81911b8a02446364213800e13e2082c7a915c6537a003c0230f521a343448005046a41fc3b285ed0e5e0afc1898c4d19aa09243468023046a17b41d982b50eca0c4c14687a904261f44943800727e21802003c01f138e020c22e8105000d01a6034825c851b008c11a8765043e1a3483f85ed057e1cbc00286890f520c4c6268cd504931da40028ac9226e2b545d58b36846b008c3d481e5000a007c1898235044e2efc6b393bc846b1ea418991f30d12008c0f282d50b52001411a84a30eaa4ef211ac68d00461ea41d98557016e052c0c88bb91636111c35e8091038233cc4a88dae837705ec4e78e8882e31b74306853e817b1a341d486e71f1d02d605a80bd09c904be130919c824b13e4758834081bf073c55d807c818b451c43188c910be209443288870fc6033492487a7083e4eb48c59135209219fc32e80eb121a4c7c83a84c68037006ca22405fa88a072c4c2403f8caa153a01ed49126be06ea013cf170916124c3038fef004e00fc0d181cb03a6073c7638fa50646331c0b8881720261fb401e82c3203211bc7fe92110a82176c5f584dd145500f67f7803d0c0e10e43a2928f183a15dc14f403f804e3fbc02f8493025651147638e41007a)) (q (ReplayFast.packedGroup 6 0x4f615f868d027a2f54003413d8636038c10b892506260afc18c84e70c2637240fe868906520dcc15e4083991e016e15f82b51a260c6c346907f01c6088c39587310b3e2f4c650872f003e1eac30089c7010611f400391f3181e19cc28d84528067064c01e82a8800f0c4c18d8a0115260c6c0038033080e04f402d88650fc60a3a04fc5f31ddd016e6fe840904f6280a019c3191631001e18c8b190636001c13f8b3514023fdc5a54007863609fc00384c90066027c59f8ac9054a29bc3ee8165261500ce18d868d09920014019827f0cf60c641c383b3057e0ad40bd805b1d2210246af8dd31ba237744328d730fc603bc69f42a594020a3e7d58b34851b240c02b409f8b32164c346809f0cce17b439786be84ff0c4c54942698426159212fc3af0d9d09061c3843f067643e2108ce1107ca021c3b241f182ae0b1a0efcc530ac9073e6f286be838302dc1b0417d8fea30c46b391ea8203005427c40fd857e00f2074c0450421024618d8090807b00f404d8060807b124c01e40df863647cc338812480c31a3400d80608123084c3c64061863202448028060814b0a146a34097878a0aea048c2b7012e00f2030c31b01fa00f40e791f30cd6018401e831b003e029434680911e8602d424589bd01be13648188a73166a05f470740df89ca09747a18ccb00e9029601e81cb00c200f47a180a50baa176406f825f04ce24fa06fcabb297502968f9803d0636007c0ca845f01be475490884e3206207c45ab85ad03bd018601e8091014a01848f9803d0636007c61384dd127d029601e827d016e47cc01d81c11e8619ac05282391ec6154427240a5891619ac05a80a50206136416e90310b6e2b343678464814b09741a084e4807b159401dc68d0037122c8f9801b007a07040e780a50b5a00ec2578b5280770c6c3d78eb1003600f405285ad0b661cbc35f82650dc2046c2ab81cb007647cc2728261264610d40a78268814b001418d801b007a084c24f81cb17d205dc499403d8076006c002831b1d62072c0e08557039e2d5c18980e915760b841c28c310bc21afc289403b8036068c3d7800506363ac48f986f5039607042ab81cf007a136449f80a50b0a0b947cf87870e0e3bd43af823f1fb6044c6ed8e271c7a38d401d8240814b47cc26c84d50b7e2d4c1828213093d00f600286f50cf6479481880a51e0a3b3408086030c1618242ea82b71e59006e00d8319056e36441c7401b8f5e001418d80a5056e3be49528eb10dea19ec01e8fa31e423e7c77190310c16006ca4a81010d7e133c4d28174807b0c6c18992a5000a3ac48f98f431f0a0b741c2803d078a1afc94b826982ea2b32131cc332556077a128c4451d2d08ee17d8c6e8443033c8e042018e4a0802107c3fd0a6106ce1fe80f3277220bc1b5413d8ab629240d983871552083c18d81990de21a3c344826504423d7c09e42218d121bc4347826506360664110813d9a5e1cbc089813c8443068c131819f0de241dc26a84790a82137411090ff086a2f0c2cc88711bb6389c9538b56844309940e483d2841f0e1c554831b0332038a0d9c38726ae2aa20ccd285033e02dc336415597c211a430d9154829302dc253412d816e4cb2095c9771fe611d47e74129835a0d3c101852d1b4a26e2093c5db055e023a08dc48304ca151c14641078626497a080c5f31b7103e619d8251087d00462fb93d480170ecc2ac8c850022122c221945b0016052427c40958efe150c562401987da3a5a00ac12b0022006400a810101f209a45668b65080202547c386b916ad025600a81010636025400883170b1a03e42fa885d109e00640958269020e0f940938b0d1e860b2486b915b288d03e608387a9002200540808a4d0032025418b80f906362b345b194d910ba213c09685930d9a50742ba8cdd0e421cbc13f8b0d242e2d84093811b152a47ec8ad8af3059204a47a1830d0bce0dc40aa412d802a02540088101149a0c6c5b194d910ba213c56681070f5200640cc81e5024e046c586812d283a1cbc5b0915b05920372096c5a916ae2d840b0887923f62d7c579819f0259066600a8011003204ac1348178802b0064083831700220e1c0cc838f09b625146db801512e5040600c810701f204ac008812704d2083c0bc40198366088400881070032008c0bd831701f202b40bc8e9704761c243ae83e9057a4c4408093a283670c5c00881070032008c9b8817b012a0e3c05681b30dce3a5c15e865b1ad1088618b80110ad6041c00c802314e62d5c04a83170022100411d8709159a05642838b610ea61d741f482bd054a04069f38ce880331abc04a831700220c6c0cc810108da13a400c8a4d0b1a17d4432885d111e42a45b28b4f0e320cdc188834d1529006608086af04420c6c0cc8095020e0c5c07c801114ae2e3438c8b85051e049c00c820f9f3e3d0c5fe820e851f0c6c04a801114ae29f49708b7c8443066408084e9012a4fdc14783111531066618b80111f6d05e60bd8e89015b095c6554095820e088408d812704fe0c5c59180f900222c7415680ad114621c40cc90d70b2a3d2c2948957065a130c720809509e102b6083831716460884156811b002205e413f80ac855b0c5c58e812700222b04520816101f230e47528ddf09863afc5fe849484430c5c560801114822c8c0b0817b122e049c6ef40ad845a) (q (ReplayFast.packedGroup 6 0x68c7aa80dd1e8618ac31485a3071a0ca4182809b09da20dc2ff84cc836719ec18e414d8cf61b3c0a681b3074a0c720d9c67b063a0bac14786cf28ee0dac0a6814b05ce06cc3cf86af0f6226ec1729319062106ce1a6836105be4fd416582ad03663d220a6c36b0cf61b3c182831d029a0d8454181bb1c850536367867b051e097c18e87b1069a198c17586af13760b942d2814c84bf0a3c1a686af070e097c15693f504d60d842c9828d088d06ee1db801f061e06ea00fc407083e0b9400f82ea83770d34165830507f61abc3928319062e1e7c487866311de235419890a9109e0bd41b183be8367007c1728361080e107c392836b0d5e05840d9830506420e2c1ab8839107a213c47a83bf121e12ca0d9c01f05ca0dac0b08407083e0d8435786e7074a0c3c1a686ab03660b2c6a68e6a83670dfc14d8725069a0c6418b890f23ee0bd200fc36103f6077425a828f0ea6047c1b584f305ce09c40dd83050dce0e94a3482a1003e060c1a681b3068106ee1c58411037513ce25a828f0632055c3838290896b0d8425a84bf86320c5a25ac5a51a7a0c3c1a644b385960d3418a8316895f059417541f38712052c1824019803216cc3838717092210f41e9866705490066257855902f61c1c3888487092611f424885530dea006436384b503e612fc35f83d3054907ce273804d096607cc4b044bf8ea602b474b44b5815a3afa00cc17b0da602b4350850b0032290c2ce8ea91d4235e475e86090f8e4e8c98844af8ab205ec3648559015a0fcc74b4489a1d246842ee445b8b56427409185ac88931124775834f1f051126729858b1d1110ee13d82e48777138425741af896a0eec0d740e181c2104e20980871765104e7088bb281c30b04357805b008603045d983d7022e008c04382bf01c2323c2d493d302464f4484e82a5020211b42aa845b156e0ad46d68fb11e46104c56a8e970a4a3f02209ce9700623a542098b7d02c23ea2209c0310996104c3df8fb888271d9c0f1827708262a7c8bc8b1483c7288452a81e31479104e3d18277232e2a6c545816126910386209804309c22ecc08b8bbd00b60384272845b020103865d9805b0086435c233841b01c237ea209c05b0549010e5d98043045e0054074803906ca0ad4152821188fa3d9a091c0232399010e01c841301d200e41b28411176608bc111847d054a010c233810309ca161424440e9820200e6689800505820afc5d98039000e47cc5ea821709ba27bc0fe81688073344c16080e90c021a24002868f0626016c33d82b5085e0afc5d9822f022e088c236847d09ce126c25f858503861e542af8b570a96112410c803881d3001402d86ce80734f4480a8ebf024618c401c88bd0fda10ec7f34015802a0842039c01501d1007e00f807289e3005433a44ed803e441a13ac01f04e9092600a824880fb007c03e4009802a0022092c01502490a4e00a8292837700540dd4213802a084a275c015200113a600a863e80bf005402f41a7802a069a1b2c01506c9138e00a8abe88c3007c23044c9802a1432261c015262d07be00a81ee874700541d1405d803e017225fc0151b91090e00a82428543007c1504087802a021a25bc015192d12be00f8620849b007c1264065802a0192250c0150941010e00a8042894f0054859449f802a4d9224ec0151c51126e00a8612892f00545e84483802a35fa23bc015186911be00a859e88d700543a04467802a433a22fc0151d21114e00a8d2284e30054138444f802a27da1b7c01506dd112600f8918888f00542cb4445803e36ba221c015202d10d600a8fda885f00544924429802a38ca211c01f1931107e00a8930880b00542754401802a10ba1ffc01527990fb600f8cbc87af00545e943d3803e2fca1e5c01513c50f2600f8a368763005467b429d803e0a721cbc01f136d0c7600a831c850f00541434385802a24821b9c01512390dc600a89f286d700544fa4361802a27ea1a6c01513d50d0600a8a0a865b005450a4329802a280218dc015141d0c5e00a8a12862300545034307802a2822182c01513f10bae00a8a0c85cf00544ef42e5802a27a2156c01513f90a9600a84f4851f005450b427f802a284200fc015003d09ae4d78c9e84d30f8481289ba84834ba414c422598460b9c17542199716166a0cbc01509e5057e2368100828b12443468100827b001c5a3403b8076172a071c4e7007502663618f1680b7513402d831b06260c64002809901c6139c60f826b00b60c6c18980e309ce307c0e1809881c7026407e805b0d1a0864003917f23e6038c0fe84dd17a9038e18d8268813303f402d80050456089418d8099277e09a204cc0fd00b63eec18d8bd30b6e1eac189822f214208ac11284e7183e020c01985550b0e4e642e08f8b1ed6427a041c43f1f09016e02d8e230e5e065c84e87650f56138418d801f0d1a020c15f82b5013217fc0a2862081331a3433d8fb11b5a3c8c3bd863b1f95020e18d805b01c600f41208f8480b7344c02d868d000a0c6c01e82c717a6328418c87ab003e020c83f8f310d9a1804397819d0792271c0ba82af159a40147cb408380b61a3418d80e3007a0b1c49287ab062602643a99109006641dc0af405b80b61d4c3d5831b01c6020c09e831b124a0c4c387827f09ce184c2a4846a84ff1c3c10b822323e61e1400184d50ce1) (ReplayFast.packedGroup 6 0x8c3a980ad02a61d4413f854d14ed0a3639787310ea6008c14640f5863203d2146cb79162229dc8fd909b15f20c7c72f817b18e6294a13fc0090e620eac54183870ea21cbc3a980230d5e016c57c8ad516f22c4453b83210a0a214a13ac0b712f10886139822084d71b2413a42198432247a09ac5270269097e109855a8493045c80e4239816e3712116c0b721f1048e0919476812b1e3c04a421d816e2fa2013c0271b9d086e0d1824883e70f9c3d690a0839331d41bc41c785b60c1a0ddc4ff02e906961fc83c2832b1ea41e841358bee0692097c267067d007600e8308824b139c251411d89362eca046c7870119037e24a852f013103662f584c3158901f6297895280970ecc02580d900fa16a410d831903fa156c1f5873b23e604942a1836c81b347cc33580fd009601f4117821b04fa001c2d585b70f562644346831305aa17c489b409fa922335406f407d8766070c04f807d23e6012c26e8afa80fb02dc13e8be9245607a403e811d0096027c05b8be908f223a412d8007016e09f4890922b03f6068c34683a70672036208ec27d016e3d8c5d785e11a7212ac04f847923e6012c0fd81a304b6135400380d992fe3bd456689a31872479423a8f6f026a500c782409fa3e619ac05b809f01b22fa409780e98ba2491206cd17f013f47cc335867b0d1a04f404f8d1120f210b204fc68d016e09f45f4922b03d201f4216404b809602dc11c805b01d1024634780d880971a3418c809f0122016c3d591f30cd602dc13e823303d2079c7ba812d15e233cc2ad93890b0a12e4097846108f2012a074c68d013f027c05b827d06320fac0f580e90465027e05b8bbd298633cc05b82391f96027ca618bbd1b5a02dc74b867b04fa07ec0d1813d074e11d408e8d131d963b9c28a8f6081f7101407d41598f4a2e3207dc43b099102760e48415043e0a1a04bcf9f043900e61a6827f243e0d8200fc36b02b20b9c009828f003e015c1888039075e0ab404b87a1065214cc175409782b20b9c00f801300ae00e42a9831b06d60ab443c82ea80730a3c1b5832d0d6e3f3420883eb00720ab41da8099078a03ea02bc01f002605641b58f85032a3d0c02b809707e60fac1168464812f1ecc20a8097225605d202bc1951e860dac009801f1f0a06ec1f983f1062a0f1402b83a3013906ee0ca8f4306d6004c00f8f85007a06ec10f81c7013a0c641f58fbb05f6015c22341c799fe1ecc04b41bb82ea0ccc67f8415046506561b5801f1f0a0564690814d9d123e941aa8ee2803f004c367871700260564173801f1f09004e0ac82e706d60c64156801305ca056c0e3401386320ab41b5815908be102442e884f10ca216c43088450b6e0d84009814d0b2616a413f82eb243e47ec84d88f3069a0c1418f8bb10635004e173836b0d5e021c0118013065a1c6418d9077060a0c84983414d8b6e0d8418c82ad02b2117c204885d109e41fc397814d04fd05660dd805b06320ab40ac85b706c20654096827f037a0cb46fe885d109e053690f814c832b16dc1b08319055a016c2d4831104fe0bac68e81951bfa0cb40dec559042506562c9886510ba216c427917322b223cc90f834109320c6c1a68103256e0654519415983760b941b5815904fe12bc0de415986320ab41b5815905c9071e0de827f02b3056417541bd86320ab417284050812219440081bd0b2606e421a8310837b1cbc18c87ab0aea1d8c1f4811f0626015a0ddc36b051e06ec0e38319055a1e4c3d0840b065a218435b81bc838f071c0dd836b051e0cb435b879d06320ab41f9840b006621841938304838f06ec18c879283770a3c0dd832d029623ec18282ad0f42102c43088450766155c01e831b26663eea0ddc1bb06d60a3c35b879d1f0e0c64156840b10c206f647083a713320c120ddc1bb19b23e120ddc31907e61e641f5416f82de0c64271416f82960c141c4805d86320ab200fc36b00ba0e5400f84bf055901765e4801f062e0dac14786af00ba0ab40ab92271bc600f442e885f0e421c8c85488d504fe1d342c98ecf13a23eec781829b0652139c1a09103029b0c4c1a6405d897e007e33d86cf062e007c147831706d61abc15683f307d605dc173845f02de378a00fc30f003d004e1b5805d0f5a0c642088317029a13a40098e1121420cb41b0827f0f461ca418783a1069a0c14331840283670b8c16e414d85ce0dac04382e500df05ec639405d80de047c0a686af076a1c2438981b30d8e1b2402e82bd009a0c720d9c45f055a0dac17383950812217c46a828f07e60fac0f588db0e9a1c84391859307be09fc16b817da92205f20a6c2ad0d5e0ea407dc2e7065a0ad438c9315063501be1b582ad05d61abc0378023010e0cb407d82e708be21e42da831b060a4c5415a907681f7021c708836106d6008c2718f8506d63da419083a7060901be1b582ad05d61abc17284e902ca101474b814d070e06f40e3806f02b210249de827f10c22aec397883d1e660d5c491831f239a517407d414d9f0a0ab41b581f309d5007e0a682eb06d606cc00f90bb05ce058474b817b0fa212c421f82e1022e082a00fc67b029a0bac0d981570f5a1cfc1a6836b06ca0f8c3ae811f07ce10541b0801f27120b94165832d05be05940dd8e891cd20e641c6862b05ce0c141948493213106ee19682e502ae0bac1b5817b1b52))))) (q (q (q (ReplayFast.packedGroup 6 0xf61888a950886490a008c0431f95003e00182bf0d1a003c0088f1328b64fc480c8ec306aa2b32008c00f0d1a000c7898dcb0cf604f45ea868f0d1247cc18884dd00f229340e881cd159a244476183491ef9003e3468dcb0cf604f4007801119122f52008c68d28b64fc4761868d1a2638fc78990190cf604f400890150126015480740119372205c3458355040614b40b5807906e1003e34690071b9619ec09e803d17aa3fe4689945b27e2014c7898e3f20323b0c00883550482028c82591f3248a204402a800f0996174c3dc8875201e146487285670a6a12b42e38458807b1a34803800308f23fac8f284bd202a00148f984dd17662c2c025816880071a3433d8003007a3eec033813d01123e8c6e58e3f00b6344c7f58bd5006201ac30f846910964b642a3812f201e37a480384bd202a2bec12d844d0b6240647618567035a0d4c2c740898d1a00f46e5800300ce19ec09e8fa30182047404480670d1a110482580550ba6003c8078519012a15e4048411d81823aac80a945b27e23c4c80c81291d8502268f28ccd17a9019e2438089000611f4033408989ce000c34691e500af414401fc68d1ea9000e01e805708da47cc3468319163a0c4c02b80bf0112293400185630041000e526846d1f7602fc083806b0c3e11a426e86f1033e024401f811b08a6000c74b84511f09046e7e58cd51ea900fe1438bb304ba00fc1e3408980ae022406cc68d017e2f52044c68d06260c6402b846d1f76041c035861f08d226740cc86f1012219ac04484a507d23f2a044c3ef1f95015e02b8fbb017e1a341898fa30d121a3c3468feb1e262ad47e58343069e3d547618cd51efa050c04883771349015e7dd83130632016c58e842f1766030400384e705360014347868902364e3c06c808900ad036658e84e7017e1a3406c839b0066293208dc1c716a1036615989930b9e155405b827d01b22aac4df8c5080cf19ec033813d007a1a3409940678d1a00f4163831308da344c033811b1b95019e27383d70ca6429404885e100ce04747e5411ba7a23fac7898ff91f46401c02984bd24ee40542268ec2820b122c6d140bd9fe213047fa40ab819a20040b685270a3e2422026d169186e48ea01dc5a9025900960bd802307d20064189842b017a1b8c37286e10aba43446528174802f0ecc00b401b82be005c00d846d004600ec3aa812523e5006e38e870d08da155c0e981cd004a002c23680230f52006c01d8755132219ac284403b88da084c00c87a90ae9006e02d8c79185e1a2410189910255005e2368019020a155c01a811b0016005c01d8d8b08da006a00bc1050032046c2f6800b0b261ea438f86e11b6e11b40268035004a155c109800902ca02ac1c48e89002e072c7ab8020815711b4012804d01562c0208dc46d0c820416082846d00321ea43468c62820b041423680230032009402681ff03be188c08d89910cb6327452b411b80320932082c07908da084c1e58025006a01341ca93e31d81013601a80251646059410980fb00321ea42ba8593019a06e43ff87e1232a01345474025842603ec01a802300321ea42ba83e90b2629bc53381050aae052c53b8a7914c61b7c0c6838908122184432889f110e14f401284fb14f645b424c8a73086610d4262410585ca287403c8395081221843f880ad0369039e21a8a72809b0c4c0804035806a084c0268a610f522b2400c82130aea164c07d80e315b6016c346836b15820334851886508120e1c0308db71dfe0e3c005803b18f1038e1b58ac101571e9c05540df81be3d2a065c11b1c9d00d601a804d8632008c1f38407061e29841b5869d15b6460454440358ab2154c00c803509b602b422f838f15ae28b456090b1223e100201ac55300321ea40f284db006a1d7c397909e80832b545568ad9004a2b5a01ac5930b522272011c0190f52008c1d48da1177e1d9439885930082154c44e8023006a00641d48cfd177e1cc40e283b30f5225fc08c87d103664ef201ac0190069010600c8213006b1ea47174023820a00660ab80190202032c07187070f521b2413580350cd223ec38b829d009a1174146819504b2380c272819d2036180c35f827f00461bd42368553090e1aa44b08449091100d600c86c90d8e0f2402087a90f1209ac14684e101c6008c06587070522047c24e832501ce069c2f2827f04ae065c38b84070dea154c980803514e23b7c7448225073a213440a82d50542406c68981ae85ab121c87442a1914a3b0a135c019054a038c14686c90f520f4c38b86690d7e1cc413582a1077602d417d919a8543341c0f8426b81c6006438b870704d6094624b84f08197008c0bd801901961e1c14840cb81c6008c0bd83b303e20a3455386c70d921ea43b1811f1cbe442402086be809b0a9400cc6c70d92013435f80e30e2e032c0118319003211047dd8d070e5e19a402d828d12c204ac7e88b3481c7008c38b82510632038c00c91f284a3008c8e782d50d7e19a4146827f0542155c354825085430a8416a86c90e0e0a743348157051a1ea422e82b707750b5636386c907920134150c493032d095687390c504aa4722146c6c70d920a3402683c905490a363a886be84ff09fc35f86c90d8e0134004427f95aa03d401180fb051a213c42e87310ea609fc74b817b1a9a397c591840907122be213fc00900b6) (ReplayFast.packedGroup 6 0xa9426c84d50202007c009875d063a3d9c18690d121d62ff413681fd0525009600987570a1623a42e880190da1007e3ab875d003e42845d9875d12524ef200fc75d08b601d49de40138006135c152401180060a92003c3230b023c5a002c113229a0862001c01f008e004c18980030182016c002939d26e64582001c011006600e42368007003e011c001868d0cf625d47a18493090e182441b93d100563d2c02992af12b622e445e88bf01a21ee43ea88191152020425d839509324c7c7824011806600e4236801f008e004c1898387057e004401e84870056009201ec03301fa36b441b80431b4500ce07e803280234e7400840338592011c00f827b00260c4c019803d081100ce189801f00264e741c38fbb06260b24023801f04f6004c0258059021e0334539803f087e16dc019823a80b31f6c85480f6809709ec068810f02e61f7201ed39d10ca21743f190a9021e034407b4039802647ca008c0c100b6001403d936b19f1001e00f801306261a24347844b002211f472480071f7600e41648065009607f49ce808d012233546d6807914a200f4510404b88c6151c05c4039802211f4003868d00aa00440098e491f760e1c2258047003e09ec189805b000a00e43ed87e11112218c49b8ad316ea45c455140398182011c009801f04f60c4c9ce810e804b1a349e88047003e09ec001867b1e86102415a8865004a26b43f180d12486206a008c47f00210096001867b1e9630544d6401f803e004c1a08313069a00e40238319004a440c14d80fd1f75009617280fb2152217492e840f08120a3c3d28387065a00d40b780248073004c189804b0b6e0d841a0834d28124ee424c882b25da214401c404b80b203f4025885d21520c4c1a691030536007c7dd405980260d02025c28f008e1e848a8840b07fe05bc1b540478632004c590831906262a3c02387db111242a418c8b1d0cca03cc9dc82f72206469c8b891a505921264156801323e611b418c8b1d01a20164001860b0d121a3c18c868d0cf62c1c59487f517c645b46748f95029e273495788b90f72115c29a8ac4808f0c6458e805d01a208848e082771482011c533403d8cca45c48af82f6805f121c77d401380260c64156868d09ce001c0088319062600bc01e8013009601540688b2f00c2357416f82dd18f217648a7832a80c30c4c00983190d1a2a3c07784e7000e00bc01e801100962cbc00d8b2d01a2015416486890d1e16dc25280fb14ce1b5c8ca87df0fb61f7447090a90ff6209417982f705361dac7dd838715820ba438086af06aa3b6c2ba404b80b62cba009c03d005e139c003831300c2004c0258aa1150203440778067000a2e44308807b14b60e1c1c880331609019e009827b005e012c01e80d106262a848ca87df0fe20b3458b84e70022018454080070d121a3c0338b9102ee296c03c826f1b5a20dc57a8b0480cf004c017804b007a0c4c55080ef06324e3c8c5404b8026018401e84e7000e0c4c18c801b0096297453f80ef0f4a462a025c01309ce001c18c801b01fa012c2b2401380c200bc273828f05ca0044025843f0025012e02d83130d1e012c05b827d006608e40a48fbb03221d54884406183f62ecc01e80d500c2139c0088bb3000e1a3418986890d1e0c641e38b4d18f218b466a80910a8e17c406581d1050d0186273868d0022001c189868908f244dc05a80e905c101561e38479226d00f601784e7000e0c4c18c8003163a015453980fb007a0c4454a8b670fc2033400d886322ca2d9437e840880ab0c6418984e7000e00bc02a8061009600cc7dd925f01b101565268b1d06222d9c00d861116c900be273800706260c640178b1d00aa117c526915110ca1f8c18882951529015618c802f163a1e84273831300ce02fc1c3804b01f601542064067805e018418c873f09ce001c346806b0096019a035c02f00c20c6439f84e7000e1a347dd80d9020e00cc033c3f31766110c5a6406189ce0042017c0671a26019c23c800309ce001c030847300220c4c346913725ce524406880bd0b2600ba033c4e7000e000c030847500221a345ea8c8909ba019c0358e2b21e60344017406b976610bc02189ef0a92134a033c68d09ce001c0088d6480c3139c00880070d1a01845ea8db3191236f44d184bd1b8e3e546d6406189ce004403080d11a2635aa030c4e700221cfc189802f0b26111c1b781ed02fa36b441b8223296d00be18c82ad09ce004418986890d1e00bc6e38dad1f2a20dc6b582c9292218b466a8435047a268c048801f044e0d8408286711f7624e467284ea805f000c273800708e61a34008873f06261a3c0178bd51fea3ee4a2d93f10b66491400f82271f762364631402f89ce001c00184750d1a0044033802f09960c4c26e84791fce3ec47ca80610b66027c5194067a496363423c92d0803f0e1c00f4061830211e41e34057854e3f3201fcb670622068407b4011857e0182007d1331e86026441b89750df62402001c68d0006004400182bf00ce015c346831327a200ac08d8feb1c7e1a34789800f08da10e443987d710d6108418c8b1d07ee1a340018fcb056a139c01f9051070e0a2c8038f351b96028c6c78051131a042c3db810908120614347868910ca094c65381391ef9019e243800e80af015c007868d090e479202bc00f09ce015a02ac8650fc6)) (q (ReplayFast.packedGroup 6 0x12c1b5866301de23fc887918511862ae453090a90c5e07ac862877d2391005e025800b15be1e7c1b5801715720f8453081ef04e6465c08f40178096002c0928ade8017047c1b58001070e5344530827303de101c025919522f21f6c55c869d21521cc412a40018002012c1b582b500162b04032827b12364f7442f8661104a2b447a982c905da04741b5400b8002012c1b58411075a0ebc1878a2d15ba2a2413b87a3217e465c46180c12152464c9de400180960dac00b8a890cc60004560827b27b90006000800b15aa05e4a688adf0d9e3c247d2400b802e2a2402580350f622b7c0bc862f07c2443c55c40018096005c544866307fa0084000898721fe25f414281d50daa063c01688fb006a002c56f800904c61e7c02080a10aee3a12016c0211b46000414281d50306005c0258a890cc60dac4be8aad130e43fc36a8ad70dbe0da402881a301de3a240168add00be02043e980790fd613bc0b38367026e04c4423810b02d9017e961899a802f0c3c1b5804b1582246c43287e310c2227c01080011d12368c00d8a2d002e2b743818ac90aaa2b5c56a86d91782149c055853d0a76062c0824017803628b401a87931f09000600b8a2d00360c3c1b58017145a09dc02f81530002154c56b80a9105a1fc485840a986d62a240778017145a09dc025815300be00042a98ad70312033c08780c10151033e13b870a815343141648f428003012c56e87a306d62a24077866307fa005c516827702a6044414d80cf20c205c456b88c71186233c942884521522ab486286db260e10c41648001058a0c7c0eb80a9157104460258add0f460dac54480ef05f1033e311802124c1005e1b5804b02222b0448d88650fc6200400b8add0f4602dc53081a300be11b40a9896312ce2b5456680cf0b4607641034111816e298403cc30f00960dac544866301de46048c28ab912862b7a02fc36b0042368c5648079145a005c56e805f037e0a14025862b016e0c3c10481ef1c263d0c25581aa80bf0dac05b8a6104e6054c0258ac10f4e246c432880103de44a473640178016005a010c4930065005e2ac80b700960dac56481111582246c00b8861113e155c02f8aa7004205542258a6c822302dc530804b06d600d456f830f22de2a2200bc36b0096188c5648407002e32ec56f401b86d6012c56081a300360e3c48d885f11aa218442287a701862ab40c3806505e204a4038807704ee259c014810d15ba00d456f80090b8614b4801410da4624c1c30b860b17fd006e00d809f21a1029e32182c680372b0402587a706d609dc0d18ac90c2201e456e801b15be454c8a8806514c2170c43088650b261fc43f18111021a092c06080a703620e3c0a986e71eea4b22094cac100960dac13b81290fc2218c8a2412986d6043408ec0d11599046e2498da281430474530812b15721c940948add0f3e2ab41fd80a110ae0cbc1e086df06be2b5c2ab841102f102861b5811d14c204ac55c859302522b7413988011142445408d80a1015904ae530836b0fea164c5cb81ef21462332094c11d155a1b6c530879f02522ae41bd88ef04022b52094ca6106d61fd42c98ad512b207bc502411d859e047455c87250e7e2fb43e24125a21e047e1878a88823b0f84a2e411b955a21a436f84fb22da2ae43cf837b11862e5a020cad7155a1b7c56c80410e461212033c30300cd0426127805118bd02ee8829155023e3cc2045c2631f2e2d5a044c47d0ecd020e0ba84650b9901f65448a2107162a2a01dcadd0e4e2962009c11d017601940098ce7242a004426c807b244200ec2ac855500fa020c00f811a81071d6430e407d8026485405d8065023a004426c922107ae46bc19c807c8077047405d80130022485403284d9244201ec1eb842f235e020c4f7833917e20af403e40138176019408e8109002609840f381e903da022c4828089061a389409240138026042405d811d235e04a404d8555007602dc13e909904661d74008875b291a427c03d8ba702e904a605d8065023a04947a98010824b10fc089c2b51e85042605d811d0212004403d8f84817702ec00f812481770f9c0f987ad050233f42eb81130176292c118821d0fa104961f391ad09c207cc3d682811bf602ec11b411d97fa005486b411b803208b42af407d9c22435c2388607023207ec2368011242a1364089806500f63d4c9108175053600d45608add155a401419b84d11d1201f47c8411387ce1eb40f98cfd033904261c38235087d041e7618f13203204d48074105805a059c3f492928203142c37940fd82b61e9c0a840cf819e412467c80eb01da208498140c3818603ac67c40f784f2103443087f1036e48fa079c39b03121c6491c87d902fd03a60b083950ac1000e001825081b3000c0ac40d5800652c2065c00316f900260018008817f000c0d340bd8006148a05cc003096d028e00184a0813f000c253409580061272049c003092d02460018482811b000c23b4089800611aa03dc00308cd01b6001806c80d7000c9bf4067800619e2032c003063901860018b7080bb000c5c2405b800629f202cc00314ad014e00183168097000c56d404780062caa01fc003162500f60018a9c8073000c5c6403380060402012c003171d007e0018025054a1364080801f002610f400c8493006607c40fe8419068e157a019c003004a) (q (ReplayFast.packedGroup 6 0xadc0248dad00ca1e041e4841d0bfe0a1401681ad001605ec61c8c7314e5003600780030ece0ad47c282b91f960124022806500a23f3437d805509ca1e043c486511e6610741ec800d050a1bda02acc9b0f16002c21483511bd5012602280030ece0ad4032800f29a21e0c13483e11376050c65b878109ca446c22285d10092015c95b8ace803f20dc4ba8f431eaa007c06480a101310116001927f01b61392007c00f00aa36a4022804b08220f5c6a182250015011603283010089015615a800f00aa01cc031804b1a862a0c960945f1e71018e2a2800a80ab01940078157056e2e74022c0b900060242007cd13056a003c02880730572027c001814100a201cc08c822b016e3e143bd8fc713262ee4002400f856e0ae415a8003008a019405c809305560bec5d981fb045208bc4f7800f028e023c3be8d13001e196430093350f2a2d5c7cb8dbb0392041c02a80071219011618780450486137c15a807307ae026a02acfe11b663fac75283db1fdd011615a8073001e105420b804b061e011412e837512be2e9a022cf95042e0ad4039800f082a291402580af03f20ae420b849f000601143c48aaf0b110116039800f00962e9c157837704ca18041f6400f82ea002a001c011001e0adc49480031766044c265801f09aa25d200fc15700aa20dc7aa8609019221ec3dc87d71172242c24a912d27a200ac005863307324a4a001c0030c9e186426b80668007007c15b82b5001e055c00180930602018ca688417008a1e1c88486e70d9d0116022800304b2003c00f82b702ae0ad404984170a160f84237830100c6534413383810241000e00f82b7056a003c4948069016627bc036809f00061e1c3be875314961cec1f5400382ae000c04087590d7e0b0a040c50b04ca1c1c6ff406d80d2003c15a808080d3011400f82b7056a003c4948113047e037407c802d0b5e1b3c8968455043e1c4438382b117323d2c00585e3149633a41f580f50a3a3c2c1a18f76808b007c007875d039e433200fc2b7056a003c0ab89291b5a4ef47c280b3210a2ecc0228e97035a00b41548987038209f487f86d5032601a400f949501aa02e400186bf02020992034d3bd00b22eca007c083125201b415b88370572044c1c38065173a027c04680b901323d5400793bd001603fc0a19363010e02a44ba806912da28ba034c7a90f26027403440a980164ef462a853504ea25b41f987a9146101b649482b91eaa003c0898099277a105c15b830f106e002c07f81430bc6049c327806700da132c4ba80c90143415c31a408782264ef400585e301fd003e15c82b712523d5404c849502260d4c1c3901b0b5e021c23c800e810f406c4948ee9013201547a580df0a6d020e05983d7210a48540438083008a010c04d809f001605d419e89031ed9026e20b808f8016178c0ba4083816642140228082810f02cc84280451f2a020e15a805080b30164040c00b00e6012c1eb8d43044901e603c8345069e3b6203cce790686394a02cc00b00e6001c6898059045e01cc025800b02ea2abc3ca821705020f5c2378b5720da17847ee4059a9a201cc78d805880e70a7c00582091a42039478d94d10492050c367902080bf2ad46d98ab511663c9a025c04b07c22eca025cbb303d6012c1d0830f0836201c1eb89a526861dba025cbb3061e07ac4dd877d07ba2e543bf8269196e012c02f80b103360cd40058b9300e62774041405f976607ac4dd877d07ba0c3c5ca85e104d2023c5d9830f03d626ec3be83dd172a32dc0258b9300a10166367805196f6002a025c7ad07c61cc420987608083021c708402d949a000602c82e7000203445d980ad003705ec6ef40158f3e169c10a88cd11f2450a000c2e701a200040168041002a117c520801b14b500563d182e7087e0054496892f08be29040618d830b2616a448d93dd1b6233e44108a5314aa21943b8862b048e03b498185030ae5010601680010f460b9c0688041087e24b4497845f148228f40618d8312364f746d88cf910422174315862901da0204981884f0f9a07844074041805a0b9c52d8041147209ec2d08a3a808300040168a5b0f460b9c0688725125a24bc22f8a4121ea46ac8a88cbb227e39dc8c78d6910ce168407588650c4a18ac31487450cba1ac444384c7115e21fc256402d805a296c3d680411c22021c0f24041805a296c0f982e7061e078a016c02d00820c3c510404185ce443c47f8a3d1186515c483402d94aa0c3c5108663218500061738041009600b452c8a4114b61e9c414843f04260f9400c885d0002005c26d8a3d109e29548fd8a34805b0104016804b861e0f9c1f08a5b06b62882020c041196e2962020c2e701a2002c020879f05ce24b4497845f148200cc6b48cbb227e11b43b8865f0cba0a5c8ef86b310cd010652c802314b500b622f8a41003711ec2e1401780264bb2005c001070e002c00d8a2d002e2b7c016833b008206f4802404184fa019474c90990136097a016c00b009600b400b8adf00020e1c00d8a2d14c2038c2c98035200a027c05d402d802e2b7c00083870016006c51680650096008c802809f220a2e8467e91ad010e164c0718a60802f00041c3800b003628b41b58ac104f6012c3d3873f197645446b485c310be1dc42c988d50e8e1bec56e879303823882005c11f002e002c56f8001070e) (ReplayFast.packedGroup 6 0xf400e800b1766026435c80cb15364604175403f8006124c0f8403d801a001c187803f06c22c5454682730f46198c07787e5161900360258007000a00842af83ad12860a3c5c88b81019a002c83786b91c81001e0028021003a2a040038a6507c642ec011855e800f0c3c0108007075e02f42af4007803a0c3c52e849300b60b948f790a91186198c0038a6b14fd001e00180a6800b00840018493000a010400e8a7700b61e7c1878a5d05ca29e453f86b50db200345328007086e29ea006c66307fa1e7c392835d23dd001e02d830f14ba1e7c17290bf1186231485488d5218a0b246f9859324dd001601080030926001c139827100760c6c02983ad0db20bac2d280050c460b1a003c00700a60c3c01e80ef019a012401c873f001a00fc0258e1f0822385400583990d6e00b48378e40800f0c3c02a8007002a0e8405e800b060a25a4173401580064342003c0550092005406680210006124c236855f03460eb402c82ef05da0b240f882c7091a181c02f86b7000e01cc04c4059802a209c47b895916ad01563cf8049061e007454f832d0852465a024c0030926010632183af058d00ee13982710ab20cb2014ca5b0ab22e42010c01d0042016c2a98a7f0f460b942aa8a1d04360c3c52e866301de1f9453940218aaa00b42aa8553003a00845bf800300524a1457c839302f100a6208806f001500862aa801d02ba00840bc8411095100860018387250a15542a98d350075002600482e6803b0c3c014801d277a00cc1408003050602dc3e883d505c2050c2f0833d0742434200ec03307c2007420b82810576002c208800309260c3c0f882dd02ea02dc3e8401d861e008400583e10822105c01482810006082c4d6801d0132028c1a984cb092a47e41ac803308da124c71c82c7090225d2010c30f02ae000c010809480530c3c1eb804b236201cc009800b00b210441d783a1091e0122009c0330026534416080d7061e0f9c01187ad0006121c008855f0ce6340c020812301c24442009c01300da019200bc0650066005c0148013235e0bf417f809080533ad4a6c885f104a0194001802b00aa3d4c16482ec802f019403380091d6a536443188c90f4e00cc07b80c300ee01c402a80172466536442e884f10c2211444f87a700ca0bc400189ab134e2dcc5878b6f0c2e426c8ad86250c520c7c16880f316da4c5457b8187021a00a202ac0090056492402a8a7480cf00cc001821080ab002475a87a70056458412580292492057402a806716d501b604480108013014c01982ad00f2154c004806d063501e615687a703460cb41cd94d910c20bac2af800b107a0ab4196839b0346117c03281610d7225bc1ab8425060901b6074800a80ab032c1758b23070e013c01580fd018a2d5a027c0fb005601940198003009e0e1c03680cb00aa01a47a982c905d2294c2ac8555039a01145bf82eb16462ddc0058e9706aa2f02036c04f01f600ac019804d148215642aa81cd074e2cb40058ae90d7205943fe8ec71d2e2c1c1f9875d008a3afc6f981f4809b019401980fb00da0e1c015846d05e21024430889f108a01e401685590aaa0e9c01c8b87160649240264079806600b41c38555074e002c9b4873480db0e1c17382ad0ab215541d3832d0016113c39a404f81f600ac019806d00f2020417382ad0ab215543d3840f065a0c6c43088650db2227c400804f048a13ac5cf404f855a103c4328801065a305c0dc81db02c6013a040c07901f600cc0408a410ab22cb43d1808300ce2c8433083b8810703c40338b20810301e401580fb00da00cc92487a7081e2184432889f1002019c52885590aaa2dcc5b686d922c2091c12594ed28fa081203cc02b006600b402980470ab20364033950500c101b6065806700d30bac591924916d5019e03280330926000c7a984910c9501564138863228a2c8a015cee5006600ac07380cd05ce03ec2ac84290aaa034c0638055009e0c6a02ac02b01ce033417380c1039a002c0b28495008a3a5a027c6d9006611b402982ad070a0dcc8a28861113e140402784eb0235013e9818085009e14fa015c02b01a24042015c033090e05140d1803308fa00ac172805502b6002a02ad3d1086a05ec032803308da0bc40018ea507ea32443e5402b80ca00cc23e80c1092600ac9e88003058e11b41788dad1b9636cc21a843910d64104172806705a604ec0138055174a360446b8d8680cf124c0bd80c118f9018e001820c80af010c163405580064b2c6be4051800636b480d81091e450126367897e808b019417e8bf903f900de0328115027d007e0018f55001e26b200ec0ff1e85001e003814c801f0194178860b1735003616582ed0512208a002c7a30d6a1bfc9374003800611f40194003801e000c00884cb0ece019415a82b9056e007c0228049001a02fc20b8cd50c5a0f8c1e28939001641dc00281bb003a41dc01984870b66183c5e68096803b002c15a800f006e00cc64084870b66183c5e68b5b1dc9001600780110996000c3b382b505720adc00f8045006600341e280bf00ca105c3168cd5127241dc00583e3009201443c7830b1e6600748b387431ee6121c045800500f1014627284cf1726446a006c0030ece0ad4032800d00a2139405a826104b2446c88e90e7083a17443d881a880a3000c3b38045001a0a8c00782b51f0a)))) (q (q (ReplayFast.packedGroup 4 0xb642b88422802301947aa82ff079a33fc4758f7d06961b3c80c40018062207c82087ed1022232c1cf829902c20002006c0030926015a003c005000e004400680b720de002c1f594ae801b0014032800700ce068c0064011800a019400380670346004c006c015009e0032003c00321a2070c0e88007000a019421381030021001e00280070346013c006800b039a01940018f53020601140fe83cf12fd003600281a314ce00ac006400783460014001849303e241bc0098007008a00ac027807b14ce0036026806900b5001e2ac80050006124c0f891cd001641bc3988013074e07440e6815703460194178846d241e3b5474a8bb300a10016002801d000e003437a86430ab20ebc07a8021004a0a3c0148b17019a0574025801a804b008c01a80191b6e0f8c0bc8ae1071628f2010c00d075e0c3c2ac8643000a00740108aa1003236dc03e81788043001c00686f500760ebc2ac8643000a008400e802d007e05e4077828f006a00646db838b060900360038005061e00f40068aa1051e4604012400d804200342af403f859600fc3b88663034a062402e403f8596077400182f7041e20ac0c18afd10a20e841be831f07790036003803d03ba0c3c00e800b001a2a7c1d8803b08522dfc14481650ff1003618783ad127600fc00680a5000e) (ReplayFast.packedGroup 3 0x37d47898ec91b1a3d74017400b890e00042498003000a0b1c003806505e211b49e8800d0016006c0078feb1c7e004455a80d1278d002e249800500ca0bc4000800d00060b1c2368db3106e2f240138ba51afa04546cc800a801f4f4403282f10036182c127800f002a410437a8e2b12d61b3c720401b800626b400d8e61001633fc78a401b80ca000c4d682ff001604541e68f1f11d60d2c3678f36802b4f4403282f1001e3d7437a8f4b05fe0052006cfcb1b5a018c70f400180060014249800700ca0bc42368d1327a2006c0068fcb1b5a3ec4791824f00023a5c08b814080370b1c0218eee802b0b0c1f583b5079a)) (q (ReplayFast.packedGroup 2 0x1fc1cb4009805a157c29a801300560e1c004845f00ca0bc4001800d008e299c5918b2102ba2a944468df9135a00dc6e9400d802600ac00b8cf901e20182005c00100260014160802b000e0a1c249846d0dea154c3d48035004600641d4870d02f60e0c00f8d6c80031244002806505e2000c24980010016) (q (ReplayFast.packedGroup 1 0x5c01c4007800e00b2004c003000a4344243849127a2002c23e8001000e004c1438065092611b42af800900ce3d4c0818677011202d403a81f704ba) (ReplayFast.packedGroup 0 0xcc0008013176600040028003090e124486893d10016001c004806b165a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32069 : (runProg 6 (evenMask 217) (s32069,get4 s32069 0) p32069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h48 h54 h82 h84 h86 h88 h90 h102 h104 h106 h108 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32069 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R (R Z7806 u54 54) u118 118),(R u1 Z5 1)⟩,⟨Z686,(R (R Z4864 u48 48) u112 112),Z686,Z686⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6090,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6945,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R Z165 u20 20),Z3666,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u79 Z787 79),(R (R Z5189 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u108 Z1852 108),Z6246,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z7107 u30 30),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 Z1161 88),(R (R Z5647 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2087,Z6547,Z2087,Z2087⟩,⟨(R Z3094 u44 44),(R (R (R Z7263 u54 54) u82 82) u118 118),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z4468,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1390,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1390,Z1390⟩,⟨Z2338,(R Z6748 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R (R Z7632 u54 54) u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3506,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z710,(R (R Z4962 u48 48) u112 112),Z710,Z710⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6123,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z6991 u30 30),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z200 1),Z3722,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z939 u20 20),(R (R Z5505 u48 48) u112 112),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1885,Z6312,Z1885,Z1885⟩,⟨(R u113 Z2946 113),Z7133,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4035 u48 48) u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1236,(R (R Z5728 u48 48) u112 112),Z1236,Z1236⟩,⟨Z2143,(R (R Z6596 u54 54) u118 118),Z2143,Z2143⟩,⟨Z3124,(R (R Z7341 u54 54) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z562,(R (R (R Z4608 u48 48) u102 102) u112 112),Z562,Z562⟩,⟨(R u84 Z1425 84),Z5954,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2365,Z6826,Z2365,Z2365⟩,⟨(R u63 Z3268 63),Z7684,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z728 15),(R (R Z5008 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6159,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2691 84),(R (R Z7036 u54 54) u118 118),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1933,Z6439,Z1933,Z1933⟩,⟨Z2989,Z7169,Z2989,Z2989⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4176 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,Z5774,Z1287,Z1287⟩,⟨(R u108 Z2217 108),Z6672,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3183,Z7428,Z3183,Z3183⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4680 u48 48) u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1470 u30 30),Z6006,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6872 u54 54) u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R (R (R Z7721 u30 30) u54 54) u118 118),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u79 Z748 79),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z6200 u82 82),Z1809,Z1809⟩,⟨(R u63 Z2814 63),(R (R Z7066 u54 54) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3860,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1072 u86 86),(R (R Z5594 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,(R (R Z6486 u54 54) u118 118),Z2015,Z2015⟩,⟨(R u127 Z3045 127),(R Z7234 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z475,(R Z4404 u90 90),Z475,Z475⟩,⟨Z1355,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1355,Z1355⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z6714 u82 82),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R Z3225 u118 118),(R Z7578 u30 30),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4754 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1529,Z6038,Z1529,Z1529⟩,⟨(R u113 Z2534 113),Z6900,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3395,(R (R Z7757 u54 54) u118 118),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R (R Z7817 u54 54) u118 118),(R u1 Z18 1)⟩,⟨(R Z694 u30 30),(R Z4874 u102 102),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z6096 u54 54) u118 118),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),(R (R Z6969 u54 54) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u84 Z175 84),Z3680,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z811,(R (R (R Z5427 u48 48) u90 90) u112 112),Z811,Z811⟩,⟨(R u104 Z1856 104),Z6258,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R (R Z7116 u54 54) u118 118),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z354,Z3886,Z354,Z354⟩,⟨Z1168,(R Z5663 u102 102),Z1168,Z1168⟩,⟨Z2107,Z6558,Z2107,Z2107⟩,⟨Z3101,(R Z7279 u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4500 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1395,(R (R Z5859 u48 48) u112 112),Z1395,Z1395⟩,⟨Z2342,(R Z6760 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3254 127),Z7643,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z35,Z3536,Z35,Z35⟩,⟨Z714,(R Z4969 u90 90),Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6131,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,Z6998,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z212 1),Z3756,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u84 Z949 84),(R Z5511 u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1893,(R (R Z6343 u54 54) u118 118),Z1893,Z1893⟩,⟨(R u113 Z2955 113),Z7141,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 Z397 104),Z4070,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1247,(R (R Z5743 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2153,(R (R Z6623 u54 54) u118 118),Z2153,Z2153⟩,⟨(R u63 Z3140 63),Z7361,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z576,(R (R Z4634 u48 48) u112 112),Z576,Z576⟩,⟨(R u84 Z1429 84),Z5959,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2384,(R Z6835 u30 30),Z2384,Z2384⟩,⟨(R u127 Z3291 127),(R Z7689 u30 30),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u15 Z734 15),(R (R Z5017 u48 48) u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z6164 u54 54) u118 118),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2712 49),(R (R Z7042 u30 30) u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z256,Z3829,Z256,Z256⟩,⟨Z1023,(R (R (R Z5547 u48 48) u90 90) u112 112),Z1023,Z1023⟩,⟨(R (R Z1950 u40 40) u54 54),Z6446,(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨Z3002,(R (R (R Z7186 u54 54) u82 82) u118 118),Z3002,Z3002⟩⟩,⟨⟨(R u65 Z447 65),Z4340,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1296,(R (R Z5784 u48 48) u112 112),Z1296,Z1296⟩,⟨(R u108 Z2224 108),(R (R Z6695 u54 54) u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3200 u30 30),(R (R (R Z7442 u30 30) u54 54) u118 118),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u108 Z604 108),Z4706,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1480,Z6018,Z1480,Z1480⟩,⟨(R u49 Z2515 49),Z6880,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3327,(R Z7729 u30 30),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3620,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u79 Z752 79),(R Z5148 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1815,(R Z6212 u82 82),Z1815,Z1815⟩,⟨(R u127 Z2837 127),Z7079,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R Z5604 u48 48) u112 112),(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u104 Z2063 104),Z6492,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3056 127),(R (R Z7240 u30 30) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z481,(R (R (R Z4408 u48 48) u90 90) u112 112),Z481,Z481⟩,⟨Z1366,(R Z5816 u102 102),Z1366,Z1366⟩,⟨Z2300,Z6728,Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R (R (R Z7586 u30 30) u54 54) u118 118),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4764 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6056,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),(R Z6905 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3413,Z7765,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,Z7841,(R u65 Z22 65)⟩,⟨Z702,(R (R Z4894 u48 48) u112 112),Z702,Z702⟩,⟨(R u88 Z1643 88),Z6106,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2622 113),Z6973,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u84 Z181 84),Z3697,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5464 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6282,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨Z2912,(R Z7122 u30 30),Z2912,Z2912⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4000,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2128,(R (R Z6564 u54 54) u118 118),Z2128,Z2128⟩,⟨(R u108 Z3109 108),(R Z7289 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4540 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1401,(R (R Z5871 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2347,Z6764,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R (R Z7650 u54 54) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z718,Z4980,Z718,Z718⟩,⟨Z1712,Z6138,Z1712,Z1712⟩,⟨(R Z2670 u20 20),(R (R Z7007 u54 54) u118 118),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u65 Z226 65),Z3769,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u84 Z953 84),(R Z5520 u90 90),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z1912,Z6410,Z1912,Z1912⟩,⟨Z2966,(R (R Z7150 u54 54) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4108 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1259,(R (R Z5754 u102 102) u106 106),Z1259,Z1259⟩,⟨(R Z2157 u44 44),Z6659,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u127 Z3154 127),Z7387,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4657 u48 48) u106 106) u112 112),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1439,Z5966,Z1439,Z1439⟩,⟨(R (R Z2398 u102 102) u112 112),Z6844,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3297 127),(R (R (R Z7695 u30 30) u54 54) u118 118),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3591,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u15 Z739 15),(R (R Z5032 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1786,(R Z6172 u82 82),Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R Z7047 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3842,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1032 22),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2001 u40 40),Z6455,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z7216 u30 30) u82 82),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z455,Z4368,Z455,Z455⟩,⟨Z1303,(R Z5794 u102 102),Z1303,Z1303⟩,⟨Z2241,(R (R Z6702 u54 54) u118 118),Z2241,Z2241⟩,⟨Z3209,(R (R Z7484 u54 54) u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u108 Z610 108),(R (R Z4714 u48 48) u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1491,(R (R Z6024 u54 54) u118 118),Z1491,Z1491⟩,⟨(R u113 Z2526 113),(R Z6884 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R (R Z7739 u54 54) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z146,Z3639,Z146,Z146⟩,⟨(R u15 Z759 15),(R (R Z5158 u102 102) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1822,(R Z6223 u82 82),Z1822,Z1822⟩,⟨(R u127 Z2847 127),(R Z7096 u30 30),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3874,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1129,(R (R Z5618 u102 102) u106 106),Z1129,Z1129⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6512 u30 30),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u127 Z3063 127),(R (R Z7247 u30 30) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z485,Z4424,Z485,Z485⟩,⟨Z1375,(R (R Z5832 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2314,Z6735,Z2314,Z2314⟩,⟨(R u63 Z3238 63),Z7596,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4817 u90 90) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z6064,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),(R Z6913 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3434,(R (R Z7774 u54 54) u118 118),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3496,(R (R Z7852 u54 54) u118 118),(R u65 Z26 65)⟩,⟨Z706,Z4911,Z706,Z706⟩,⟨(R u88 Z1649 88),Z6118,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2633 113),(R Z6982 u30 30),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3706,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z888 u20 20),(R (R Z5484 u48 48) u112 112),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1871,Z6290,Z1871,Z1871⟩,⟨(R u49 Z2929 49),(R Z7127 u30 30),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u104 Z386 104),Z4030,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5713 u48 48) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R Z2134 u106 106),Z6580,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u108 Z3114 108),Z7297,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4596 u102 102) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1410,Z5891,Z1410,Z1410⟩,⟨Z2355,(R (R Z6816 u54 54) u118 118),Z2355,Z2355⟩,⟨(R u127 Z3263 127),Z7674,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3563,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z722,Z4991,Z722,Z722⟩,⟨Z1735,Z6154,Z1735,Z1735⟩,⟨Z2678,Z7026,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3793,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z1922 u102 102),Z6426,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2981,(R (R Z7161 u54 54) u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u1 Z423 1),(R Z4156 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1282 u90 90),(R Z5761 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2204,(R (R Z6666 u54 54) u118 118),Z2204,Z2204⟩,⟨(R u127 Z3165 127),Z7413,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4670 u106 106),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1464,(R Z5988 u30 30),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6854 u54 54) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3318,(R (R (R Z7703 u30 30) u54 54) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3596,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z744 79),(R (R Z5052 u48 48) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1791,(R (R Z6192 u30 30) u82 82),Z1791,Z1791⟩,⟨(R Z2750 u118 118),(R Z7052 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z275,Z3849,Z275,Z275⟩,⟨Z1064,(R (R (R Z5577 u48 48) u90 90) u112 112),Z1064,Z1064⟩,⟨(R u104 Z2007 104),Z6470,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),(R Z7223 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z469,(R Z4384 u90 90),Z469,Z469⟩,⟨Z1341,(R (R Z5800 u102 102) u106 106),Z1341,Z1341⟩,⟨(R u108 Z2288 108),(R (R Z6710 u54 54) u118 118),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3216,(R Z7567 u30 30),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z619 15),Z4733,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1495,Z6031,Z1495,Z1495⟩,⟨(R u113 Z2530 113),Z6895,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R (R Z7746 u54 54) u118 118),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z159,Z3649,Z159,Z159⟩,⟨(R u15 Z764 15),(R (R Z5179 u48 48) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u108 Z1846 108),(R (R (R Z6228 u54 54) u82 82) u118 118),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2855,Z7103,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z335 79),Z3878,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1154 u24 24),(R (R (R Z5634 u48 48) u106 106) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6532 u30 30),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z3082,(R Z7254 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R Z507 u106 106),(R Z4444 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1383,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1383,Z1383⟩,⟨Z2327,Z6744,Z2327,Z2327⟩,⟨(R u63 Z3244 63),Z7622,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,(R (R Z4834 u48 48) u112 112),Z669,Z669⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6078,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6921 u30 30),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3451,(R (R Z7794 u54 54) u118 118),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3458,(R (R Z7813 u54 54) u118 118),(R u1 Z9 1)⟩,⟨Z689,Z4866,Z689,Z689⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6091,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6959,Z2594,Z2594⟩⟩,⟨⟨(R Z167 u20 20),Z3668,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u79 Z789 79),(R Z5418 u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u108 Z1853 108),(R Z6250 u30 30),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7108,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 Z1162 88),(R (R Z5648 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2090,Z6548,Z2090,Z2090⟩,⟨(R Z3096 u44 44),(R Z7264 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z512,Z4470,Z512,Z512⟩,⟨Z1392,(R (R Z5853 u48 48) u112 112),Z1392,Z1392⟩,⟨Z2339,(R Z6751 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7639 u30 30),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3527,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z711,(R Z4966 u90 90),Z711,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6124,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6992,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z940 u20 20),Z5508,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1886,Z6334,Z1886,Z1886⟩,⟨(R u113 Z2947 113),Z7134,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4036 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1238,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1238,Z1238⟩,⟨Z2144,Z6600,Z2144,Z2144⟩,⟨(R u63 Z3127 63),(R (R (R Z7351 u30 30) u54 54) u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z565,(R Z4620 u102 102),Z565,Z565⟩,⟨Z1426,Z5955,Z1426,Z1426⟩,⟨Z2366,(R (R Z6827 u54 54) u118 118),Z2366,Z2366⟩,⟨(R u63 Z3269 63),(R (R Z7685 u54 54) u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z730 15),Z5010,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z6161 u54 54) u118 118),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2693 84),(R Z7038 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u22 Z250 22),Z3826,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5540 u90 90),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1942,(R (R Z6442 u54 54) u118 118),Z1942,Z1942⟩,⟨Z2990,(R (R Z7170 u54 54) u118 118),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z440 65),Z4188,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,(R (R Z5775 u48 48) u112 112),Z1290,Z1290⟩,⟨(R u108 Z2218 108),Z6690,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3189,(R (R Z7432 u54 54) u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u108 Z601 108),Z4692,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1471 u30 30),Z6008,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2509 49),Z6873,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7722 u30 30),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3617,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u79 Z749 79),(R (R Z5123 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1812,(R Z6204 u82 82),Z1812,Z1812⟩,⟨(R u63 Z2815 63),Z7067,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3861,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1074 u86 86),Z5598,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2016,(R (R Z6487 u54 54) u118 118),Z2016,Z2016⟩,⟨(R u127 Z3049 127),(R (R (R Z7236 u54 54) u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z477,(R (R (R Z4405 u48 48) u90 90) u112 112),Z477,Z477⟩,⟨Z1356,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1356,Z1356⟩,⟨(R (R u108 Z2293 108) u112 112),(R Z6720 u30 30),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R Z3227 u118 118),(R Z7580 u30 30),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),Z4757,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1530,Z6042,Z1530,Z1530⟩,⟨(R u113 Z2535 113),(R Z6901 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3397,Z7758,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z7837,(R u65 Z19 65)⟩,⟨(R Z695 u30 30),(R (R Z4879 u48 48) u112 112),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R (R Z1628 u24 24) u30 30),Z6098,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2598 49),Z6970,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3682,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5439 u48 48) u112 112),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1857 104),Z6270,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u88 Z2903 88),Z7117,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z364,(R (R Z3959 u48 48) u112 112),Z364,Z364⟩,⟨Z1171,(R (R Z5673 u102 102) u106 106),Z1171,Z1171⟩,⟨Z2108,Z6559,Z2108,Z2108⟩,⟨(R u108 Z3105 108),(R (R (R Z7281 u54 54) u82 82) u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4512,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1397,(R (R Z5865 u48 48) u112 112),Z1397,Z1397⟩,⟨Z2343,(R Z6761 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3255 127),Z7646,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3538,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z715,(R (R Z4970 u90 90) u102 102),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6132,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,(R (R Z6999 u54 54) u118 118),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z213 1),Z3763,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u84 Z950 84),(R (R Z5514 u90 90) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1896,(R (R Z6344 u54 54) u118 118),Z1896,Z1896⟩,⟨(R u113 Z2956 113),Z7142,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4078,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1248,(R (R Z5747 u48 48) u112 112),Z1248,Z1248⟩,⟨Z2154,(R (R Z6624 u54 54) u118 118),Z2154,Z2154⟩,⟨(R u127 Z3151 127),Z7366,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z577,(R (R Z4635 u48 48) u112 112),Z577,Z577⟩,⟨Z1430,Z5960,Z1430,Z1430⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6836 u30 30),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z7691 u30 30),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3582,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u15 Z735 15),(R (R Z5022 u102 102) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,Z6166,Z1765,Z1765⟩,⟨(R u49 Z2717 49),(R Z7043 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3830,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R u22 Z1025 22),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨(R Z3012 u106 106),(R Z7189 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4344 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1297,(R (R Z5785 u48 48) u112 112),Z1297,Z1297⟩,⟨(R u108 Z2225 108),(R (R Z6696 u54 54) u118 118),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3201 u30 30) u54 54),(R (R Z7451 u54 54) u118 118),(R (R Z3201 u30 30) u54 54),(R (R Z3201 u30 30) u54 54)⟩⟩,⟨⟨(R u108 Z606 108),Z4708,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1481,Z6019,Z1481,Z1481⟩,⟨(R u49 Z2518 49),(R (R Z6881 u54 54) u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3328,(R (R (R Z7730 u30 30) u54 54) u118 118),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3632,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u79 Z753 79),(R Z5150 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1817,(R Z6219 u82 82),Z1817,Z1817⟩,⟨(R u127 Z2840 127),(R (R Z7080 u54 54) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z302 15),Z3866,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),Z5606,(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1098 22) u24 24) u30 30) u54 54)⟩,⟨(R u104 Z2066 104),(R Z6495 u30 30),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3057 127),(R (R Z7244 u30 30) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z482,(R Z4412 u90 90),Z482,Z482⟩,⟨Z1369,(R (R (R Z5819 u48 48) u106 106) u112 112),Z1369,Z1369⟩,⟨Z2303,(R (R Z6729 u54 54) u118 118),Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R Z7587 u30 30),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4809 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z6058 u30 30),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2540 113),(R (R Z6906 u30 30) u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R Z7766 u54 54) u118 118),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R (R Z7842 u54 54) u118 118),(R u65 Z23 65)⟩,⟨Z703,(R (R Z4898 u48 48) u112 112),Z703,Z703⟩,⟨Z1645,Z6107,Z1645,Z1645⟩,⟨(R u113 Z2623 113),Z6979,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3699,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5469 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6283,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u49 Z2920 49),(R Z7124 u30 30),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4004,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5702 u48 48) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2130 u106 106),Z6566,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3110,(R (R (R Z7290 u54 54) u82 82) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z544 79),Z4546,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1404,Z5879,Z1404,Z1404⟩,⟨Z2348,Z6780,Z2348,Z2348⟩,⟨(R u127 Z3259 127),Z7651,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3543,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z719,(R Z4982 u102 102),Z719,Z719⟩,⟨Z1723,Z6140,Z1723,Z1723⟩,⟨(R Z2671 u20 20),(R (R Z7014 u54 54) u118 118),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u65 Z227 65),Z3771,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z969,(R Z5521 u90 90),Z969,Z969⟩,⟨(R Z1918 u102 102),Z6411,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2972,Z7151,Z2972,Z2972⟩⟩,⟨⟨(R u1 Z411 1),Z4114,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1260,(R Z5756 u102 102),Z1260,Z1260⟩,⟨(R Z2162 u44 44),Z6660,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3162 127),Z7394,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4658 u48 48) u106 106) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u84 Z1440 84),Z5970,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6846 u54 54) u118 118),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3299 127),(R Z7696 u30 30),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3593,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u15 Z741 15),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1787,(R Z6184 u82 82),Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R Z7049 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u22 Z264 22),Z3843,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨Z1037,(R (R Z5567 u90 90) u106 106),Z1037,Z1037⟩,⟨(R Z2002 u40 40),Z6456,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7217 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z459,(R Z4372 u90 90),Z459,Z459⟩,⟨Z1304,(R (R Z5796 u102 102) u106 106),Z1304,Z1304⟩,⟨(R u108 Z2276 108),(R (R Z6703 u54 54) u118 118),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3210,Z7485,Z3210,Z3210⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4716 u48 48) u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1492,Z6026,Z1492,Z1492⟩,⟨(R u113 Z2527 113),Z6885,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,Z7740,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z148,Z3641,Z148,Z148⟩,⟨(R u15 Z760 15),(R (R (R Z5161 u48 48) u102 102) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1828,(R (R (R Z6225 u54 54) u82 82) u118 118),Z1828,Z1828⟩,⟨(R u127 Z2849 127),Z7097,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1150 u24 24),(R (R (R Z5621 u48 48) u102 102) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R (R Z6526 u30 30) u54 54) u118 118),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z3068,(R Z7248 u82 82),Z3068,Z3068⟩⟩,⟨⟨Z486,Z4426,Z486,Z486⟩,⟨Z1377,(R (R Z5833 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2318,Z6738,Z2318,Z2318⟩,⟨(R u63 Z3239 63),(R (R Z7603 u54 54) u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4819 u90 90) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6066,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2545 49),(R Z6914 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3437,Z7791,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3498,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z707,(R Z4912 u102 102),Z707,Z707⟩,⟨(R u88 Z1650 88),Z6119,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2634 113),(R Z6986 u30 30),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u84 Z187 84),Z3713,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z917,(R (R (R Z5490 u48 48) u106 106) u112 112),Z917,Z917⟩,⟨Z1873,Z6292,Z1873,Z1873⟩,⟨(R u49 Z2932 49),Z7128,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4032,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5715,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2135,Z6586,Z2135,Z2135⟩,⟨(R u108 Z3116 108),Z7298,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4600 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1413,Z5914,Z1413,Z1413⟩,⟨Z2356,Z6817,Z2356,Z2356⟩,⟨Z3264,(R (R Z7676 u54 54) u118 118),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z723,(R Z4995 u106 106),Z723,Z723⟩,⟨Z1736,Z6155,Z1736,Z1736⟩,⟨(R u84 Z2682 84),(R (R Z7032 u54 54) u118 118),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u65 Z238 65),Z3794,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u84 Z1004 84),(R Z5532 u90 90),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1923,Z6428,Z1923,Z1923⟩,⟨Z2984,Z7162,Z2984,Z2984⟩⟩,⟨⟨(R u1 Z424 1),(R Z4164 u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1283 u90 90),(R Z5768 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2210 u44 44),(R (R Z6667 u54 54) u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3166 127),Z7414,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z593,(R Z4672 u106 106),Z593,Z593⟩,⟨Z1465,Z5990,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6855,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3319,(R (R (R Z7710 u30 30) u54 54) u118 118),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z745 79),(R (R Z5053 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1796,(R Z6194 u82 82),Z1796,Z1796⟩,⟨Z2806,Z7058,Z2806,Z2806⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨Z1065,(R (R (R Z5581 u48 48) u90 90) u112 112),Z1065,Z1065⟩,⟨(R u104 Z2009 104),Z6472,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R Z7224 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,(R (R Z4393 u90 90) u106 106),Z471,Z471⟩,⟨Z1343,(R (R Z5801 u102 102) u106 106),Z1343,Z1343⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R Z6711 u54 54) u118 118),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨Z3219,Z7574,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z620 15),(R Z4737 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1496,(R Z6034 u82 82),Z1496,Z1496⟩,⟨(R u113 Z2531 113),Z6897,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3392,Z7747,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3651,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u15 Z766 15),(R (R Z5183 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1847,(R Z6232 u82 82),Z1847,Z1847⟩,⟨Z2859,Z7104,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1156 88),(R Z5636 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6536,Z2083,Z2083⟩,⟨Z3086,(R (R (R Z7255 u54 54) u82 82) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4454 u48 48) u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1387,(R Z5845 u106 106),Z1387,Z1387⟩,⟨Z2328,Z6745,Z2328,Z2328⟩,⟨(R u63 Z3247 63),Z7629,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,(R (R Z4845 u48 48) u112 112),Z671,Z671⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6079,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),(R (R Z6930 u54 54) u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,Z7795,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3460,Z7814,(R u1 Z12 1)⟩,⟨(R Z692 u30 30),(R (R Z4869 u102 102) u106 106),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6094 u54 54) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6960 u30 30),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z172,Z3672,Z172,Z172⟩,⟨(R u79 Z790 79),(R Z5420 u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1854,Z6254,Z1854,Z1854⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z7112,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z349,Z3884,Z349,Z349⟩,⟨(R u88 Z1165 88),(R (R Z5649 u48 48) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2104,Z6555,Z2104,Z2104⟩,⟨Z3099,(R (R (R Z7270 u54 54) u82 82) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z513 15),(R Z4478 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1393,(R (R Z5857 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2340,(R Z6754 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3252 127),(R (R (R Z7641 u30 30) u54 54) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3528,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z712,(R Z4967 u90 90),Z712,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6128 u30 30),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6995,Z2652,Z2652⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z941 u20 20),(R Z5509 u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1887,Z6338,Z1887,Z1887⟩,⟨(R u113 Z2952 113),(R (R Z7135 u54 54) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z394 104),Z4046,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1239,(R Z5736 u106 106),Z1239,Z1239⟩,⟨Z2145,Z6619,Z2145,Z2145⟩,⟨(R u63 Z3128 63),Z7356,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z567,(R Z4624 u106 106),Z567,Z567⟩,⟨Z1427,Z5956,Z1427,Z1427⟩,⟨Z2367,(R Z6829 u30 30),Z2367,Z2367⟩,⟨(R u63 Z3271 63),(R (R Z7687 u54 54) u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u15 Z731 15),(R Z5012 u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),(R (R Z6162 u54 54) u118 118),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2694,(R Z7040 u82 82),Z2694,Z2694⟩⟩,⟨⟨Z251,Z3827,Z251,Z251⟩,⟨(R u84 Z1016 84),(R Z5541 u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1946 u40 40),(R (R Z6443 u54 54) u118 118),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2991,Z7171,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z441 65),(R Z4316 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1291,(R (R Z5779 u48 48) u112 112),Z1291,Z1291⟩,⟨(R u108 Z2219 108),Z6691,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3198 u54 54),Z7433,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z602,(R (R Z4694 u48 48) u112 112),Z602,Z602⟩,⟨Z1478,Z6014,Z1478,Z1478⟩,⟨(R u49 Z2511 49),Z6878,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3325,(R Z7727 u30 30),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u79 Z750 79),(R (R Z5134 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1813,(R Z6210 u82 82),Z1813,Z1813⟩,⟨(R u63 Z2826 63),Z7069,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3862,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1075,(R Z5599 u102 102),Z1075,Z1075⟩,⟨Z2029,(R (R Z6488 u54 54) u118 118),Z2029,Z2029⟩,⟨(R u127 Z3050 127),(R Z7237 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z478,(R (R (R Z4406 u48 48) u90 90) u112 112),Z478,Z478⟩,⟨Z1361,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1361,Z1361⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),Z6721,(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨(R Z3228 u118 118),(R Z7584 u30 30),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z643,Z4758,Z643,Z643⟩,⟨Z1536,Z6050,Z1536,Z1536⟩,⟨(R u113 Z2536 113),(R Z6902 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3399,Z7763,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7839,(R u65 Z20 65)⟩,⟨(R Z696 u30 30),(R (R (R Z4885 u48 48) u106 106) u112 112),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1629 u30 30),(R Z6103 u82 82),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2610 49),(R Z6971 u30 30),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z178,Z3683,Z178,Z178⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5450 u48 48) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z1858 108),Z6272,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7118 u30 30),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3992,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1181,(R (R (R Z5676 u48 48) u102 102) u112 112),Z1181,Z1181⟩,⟨Z2109,(R (R Z6562 u54 54) u118 118),Z2109,Z2109⟩,⟨(R u108 Z3107 108),(R Z7282 u82 82),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4514,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1398,(R (R Z5869 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2344,(R (R (R Z6762 u54 54) u82 82) u118 118),Z2344,Z2344⟩,⟨(R u127 Z3256 127),Z7648,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z716,(R (R (R Z4975 u48 48) u90 90) u112 112),Z716,Z716⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6134,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2668,Z7000,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3765,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z951 84),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1897,Z6346,Z1897,Z1897⟩,⟨(R u113 Z2958 113),(R (R Z7143 u54 54) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4105 u48 48) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1254,(R (R Z5748 u48 48) u112 112),Z1254,Z1254⟩,⟨Z2155,Z6628,Z2155,Z2155⟩,⟨(R u127 Z3152 127),(R (R Z7368 u54 54) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z579,(R (R Z4636 u48 48) u112 112),Z579,Z579⟩,⟨(R u84 Z1437 84),(R Z5963 u82 82),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z6837 u30 30) u54 54) u118 118),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z7693 u30 30),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z88,Z3585,Z88,Z88⟩,⟨(R u15 Z737 15),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1770,Z6168,Z1770,Z1770⟩,⟨(R u49 Z2719 49),(R Z7044 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3831,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1026 22),(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1989,(R Z6450 u30 30),Z1989,Z1989⟩,⟨(R Z3013 u90 90),(R Z7201 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4354 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1298,(R Z5791 u102 102),Z1298,Z1298⟩,⟨Z2230,Z6698,Z2230,Z2230⟩,⟨(R (R Z3202 u30 30) u54 54),(R (R Z7459 u54 54) u118 118),(R (R Z3202 u30 30) u54 54),(R (R Z3202 u30 30) u54 54)⟩⟩,⟨⟨(R u108 Z607 108),(R (R Z4710 u48 48) u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1482,(R (R Z6022 u54 54) u118 118),Z1482,Z1482⟩,⟨(R u49 Z2524 49),Z6882,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R (R (R Z7732 u30 30) u54 54) u118 118),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3633,Z139,Z139⟩,⟨(R u79 Z754 79),Z5152,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1818,(R Z6220 u82 82),Z1818,Z1818⟩,⟨(R u127 Z2841 127),Z7081,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3868,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R Z5613 u48 48) u112 112),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54)⟩,⟨(R u104 Z2075 104),(R Z6496 u30 30),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u127 Z3061 127),(R (R Z7245 u30 30) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z483,(R Z4418 u90 90),Z483,Z483⟩,⟨Z1370,(R (R Z5824 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2304,Z6730,Z2304,Z2304⟩,⟨(R u63 Z3235 63),Z7593,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4813 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1549 u90 90),(R Z6060 u30 30),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨Z2541,(R Z6907 u82 82),Z2541,Z2541⟩,⟨Z3418,Z7767,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R Z7849 u54 54) u118 118),(R u65 Z24 65)⟩,⟨Z704,(R (R Z4899 u48 48) u112 112),Z704,Z704⟩,⟨(R u88 Z1646 88),Z6108,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2624 113),(R (R Z6980 u54 54) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u84 Z184 84),Z3703,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1863 104),(R (R Z6287 u54 54) u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u49 Z2921 49),(R Z7125 u30 30),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z380,Z4012,Z380,Z380⟩,⟨(R u88 Z1217 88),(R (R Z5703 u48 48) u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2131 u106 106),Z6568,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u108 Z3111 108),(R Z7291 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4562 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1406,Z5882,Z1406,Z1406⟩,⟨Z2353,(R (R Z6791 u54 54) u118 118),Z2353,Z2353⟩,⟨(R u127 Z3260 127),Z7657,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3553,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z720,(R (R Z4987 u48 48) u112 112),Z720,Z720⟩,⟨Z1729,Z6146,Z1729,Z1729⟩,⟨(R Z2672 u20 20),Z7023,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u65 Z232 65),Z3773,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5522 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1919 u102 102),Z6412,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2977,Z7159,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z4136 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1273,(R (R (R Z5757 u48 48) u102 102) u112 112),Z1273,Z1273⟩,⟨Z2189,Z6662,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R (R Z7395 u54 54) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R (R Z4659 u48 48) u106 106) u112 112),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R Z1443 u90 90),Z5979,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2401,Z6847,Z2401,Z2401⟩,⟨(R Z3316 u112 112),(R Z7701 u30 30),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3594,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u79 Z742 79),(R (R Z5047 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1788,(R Z6188 u82 82),Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R Z7050 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3847,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1038,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z1038,Z1038⟩,⟨(R u104 Z2004 104),Z6460,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z7218 u82 82),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z462,(R Z4374 u90 90),Z462,Z462⟩,⟨Z1308,(R (R Z5797 u102 102) u106 106),Z1308,Z1308⟩,⟨(R u108 Z2277 108),(R (R Z6704 u54 54) u118 118),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3213,(R (R Z7486 u54 54) u118 118),Z3213,Z3213⟩⟩,⟨⟨Z612,(R (R Z4718 u48 48) u112 112),Z612,Z612⟩,⟨Z1493,Z6028,Z1493,Z1493⟩,⟨(R u113 Z2528 113),(R Z6890 u30 30),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z7742,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z150,Z3642,Z150,Z150⟩,⟨(R u15 Z761 15),(R (R Z5168 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1834,(R (R (R Z6226 u54 54) u82 82) u118 118),Z1834,Z1834⟩,⟨(R u127 Z2850 127),Z7098,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1151 u24 24),(R Z5623 u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R (R Z6527 u30 30) u54 54) u118 118),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z3071,(R Z7251 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z496,Z4430,Z496,Z496⟩,⟨Z1381,Z5837,Z1381,Z1381⟩,⟨Z2319,Z6739,Z2319,Z2319⟩,⟨(R u63 Z3241 63),Z7604,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4822 u48 48) u90 90) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,Z6067,Z1553,Z1553⟩,⟨(R u49 Z2549 49),(R (R (R Z6915 u54 54) u82 82) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3439,(R (R Z7792 u54 54) u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z708,(R (R Z4917 u48 48) u112 112),Z708,Z708⟩,⟨Z1655,Z6120,Z1655,Z1655⟩,⟨(R u113 Z2635 113),(R Z6989 u30 30),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨Z934,(R (R Z5503 u48 48) u112 112),Z934,Z934⟩,⟨Z1874,Z6298,Z1874,Z1874⟩,⟨(R u113 Z2940 113),Z7129,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z390,(R (R Z4033 u48 48) u112 112),Z390,Z390⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2141,(R (R Z6594 u54 54) u118 118),Z2141,Z2141⟩,⟨(R u108 Z3117 108),(R (R Z7305 u54 54) u118 118),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4604 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1416 u20 20),Z5915,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2357,Z6819,Z2357,Z2357⟩,⟨(R u63 Z3265 63),Z7677,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3566,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z726 15),(R (R Z4998 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1737,Z6156,Z1737,Z1737⟩,⟨Z2684,Z7033,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z239 65),Z3799,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1006 84),(R (R Z5533 u90 90) u102 102),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1929,Z6434,Z1929,Z1929⟩,⟨Z2986,Z7167,Z2986,Z2986⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4173 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1285 u90 90),(R Z5769 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2212 u44 44),(R (R Z6668 u54 54) u118 118),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3175,Z7419,Z3175,Z3175⟩⟩,⟨⟨Z594,Z4676,Z594,Z594⟩,⟨(R Z1468 u30 30),Z5992,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6861 u54 54) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,(R Z7711 u30 30),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u79 Z746 79),(R (R Z5098 u48 48) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1797,(R Z6195 u82 82),Z1797,Z1797⟩,⟨(R u63 Z2808 63),Z7059,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z294 u86 86),Z3858,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1070 u86 86),(R (R (R Z5582 u48 48) u90 90) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2010 104),Z6478,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3035 63),(R (R (R Z7225 u54 54) u82 82) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z472,(R (R Z4394 u90 90) u106 106),Z472,Z472⟩,⟨Z1344,(R Z5802 u102 102),Z1344,Z1344⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R Z6712 u54 54) u118 118),(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨Z3222,(R (R Z7576 u54 54) u118 118),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z621 15),(R Z4744 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1497,(R Z6035 u82 82),Z1497,Z1497⟩,⟨(R u113 Z2532 113),Z6898,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3393,Z7755,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z163,Z3661,Z163,Z163⟩,⟨(R u79 Z785 79),(R (R Z5187 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z6242,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R (R Z2881 u24 24) u54 54),(R (R Z7105 u54 54) u118 118),(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 Z1158 88),(R (R Z5639 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6540,Z2084,Z2084⟩,⟨Z3089,(R Z7256 u82 82),Z3089,Z3089⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4456 u48 48) u112 112),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1388,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1388,Z1388⟩,⟨Z2329,(R (R Z6746 u54 54) u118 118),Z2329,Z2329⟩,⟨(R u127 Z3248 127),(R (R Z7630 u54 54) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,(R (R Z4855 u48 48) u112 112),Z676,Z676⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6080,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6933,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3454,(R (R Z7796 u54 54) u118 118),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3462,(R (R Z7815 u54 54) u118 118),(R u1 Z15 1)⟩,⟨Z693,(R (R (R Z4872 u48 48) u102 102) u112 112),Z693,Z693⟩,⟨Z1606,(R (R Z6095 u54 54) u118 118),Z1606,Z1606⟩,⟨(R u49 Z2596 49),Z6967,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u84 Z173 84),Z3677,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z810 u112 112),(R (R Z5424 u90 90) u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z6256,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u88 Z2892 88),Z7114,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨Z1167,(R (R Z5659 u48 48) u112 112),Z1167,Z1167⟩,⟨Z2105,Z6556,Z2105,Z2105⟩,⟨(R u108 Z3100 108),(R Z7271 u82 82),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4498 u48 48) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1394,(R (R Z5858 u48 48) u112 112),Z1394,Z1394⟩,⟨Z2341,(R Z6755 u82 82),Z2341,Z2341⟩,⟨(R u127 Z3253 127),(R Z7642 u30 30),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3531,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z713,(R Z4968 u90 90),Z713,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6130,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2653,Z6997,Z2653,Z2653⟩⟩,⟨⟨(R u1 Z207 1),Z3741,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u84 Z948 84),(R Z5510 u90 90),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1892,(R (R Z6342 u54 54) u118 118),Z1892,Z1892⟩,⟨(R u113 Z2953 113),Z7136,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4048,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1245,(R (R Z5739 u48 48) u112 112),Z1245,Z1245⟩,⟨Z2146,(R (R Z6622 u54 54) u118 118),Z2146,Z2146⟩,⟨(R u63 Z3137 63),(R (R Z7360 u54 54) u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z568,(R (R Z4633 u48 48) u112 112),Z568,Z568⟩,⟨(R u84 Z1428 84),Z5958,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2368,(R Z6830 u30 30),Z2368,Z2368⟩,⟨(R u63 Z3273 63),(R Z7688 u30 30),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u15 Z732 15),(R Z5014 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u106 106),(R (R Z6163 u54 54) u118 118),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,(R Z7041 u82 82),Z2700,Z2700⟩⟩,⟨⟨(R u22 Z255 22),Z3828,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z5544 u90 90) u106 106),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R (R Z1947 u40 40) u54 54),(R (R Z6444 u54 54) u118 118),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z2992,(R (R Z7172 u54 54) u118 118),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z446 65),Z4320,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1292,(R (R Z5783 u48 48) u112 112),Z1292,Z1292⟩,⟨(R u108 Z2223 108),(R (R Z6694 u54 54) u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3199 u30 30) u54 54),(R Z7438 u30 30),(R (R Z3199 u30 30) u54 54),(R (R Z3199 u30 30) u54 54)⟩⟩,⟨⟨Z603,(R (R Z4696 u48 48) u112 112),Z603,Z603⟩,⟨Z1479,Z6015,Z1479,Z1479⟩,⟨(R u49 Z2514 49),(R (R Z6879 u54 54) u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3326,(R (R (R Z7728 u30 30) u54 54) u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u79 Z751 79),(R (R Z5144 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1814,(R Z6211 u82 82),Z1814,Z1814⟩,⟨(R u127 Z2834 127),Z7070,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3863,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u22 Z1082 22),(R Z5601 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2062 104),Z6490,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3051 127),(R (R Z7238 u30 30) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z480,(R (R (R Z4407 u48 48) u90 90) u112 112),Z480,Z480⟩,⟨Z1364,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1364,Z1364⟩,⟨Z2295,Z6722,Z2295,Z2295⟩,⟨(R Z3229 u118 118),(R Z7585 u30 30),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4761 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1542,Z6054,Z1542,Z1542⟩,⟨(R u113 Z2537 113),(R Z6904 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3412,(R (R Z7764 u54 54) u118 118),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,(R (R Z7840 u54 54) u118 118),(R u65 Z21 65)⟩,⟨(R Z697 u30 30),(R (R Z4890 u48 48) u112 112),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z6104 u82 82),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2621 113),Z6972,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u84 Z179 84),Z3686,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5460 u48 48) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 Z1859 108),Z6278,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7120 u30 30),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z3996 u90 90),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5683 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2122,(R (R Z6563 u54 54) u118 118),Z2122,Z2122⟩,⟨Z3108,(R (R (R Z7288 u54 54) u82 82) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4538 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1400,(R (R Z5870 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2345,(R Z6763 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3257 127),Z7649,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z717,(R Z4977 u90 90),Z717,Z717⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6136,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),Z7006,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u65 Z225 65),Z3767,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u84 Z952 84),(R Z5519 u90 90),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1911,(R Z6408 u30 30),Z1911,Z1911⟩,⟨Z2965,Z7144,Z2965,Z2965⟩⟩,⟨⟨Z406,(R (R Z4107 u48 48) u112 112),Z406,Z406⟩,⟨Z1256,(R (R Z5749 u48 48) u112 112),Z1256,Z1256⟩,⟨Z2156,Z6658,Z2156,Z2156⟩,⟨(R u127 Z3153 127),(R (R Z7386 u54 54) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z586,(R Z4652 u106 106),Z586,Z586⟩,⟨(R u84 Z1438 84),(R Z5964 u82 82),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6842,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3295 127),(R Z7694 u30 30),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3589,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u15 Z738 15),(R Z5027 u102 102),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1774,(R Z6170 u82 82),Z1774,Z1774⟩,⟨(R u113 Z2738 113),(R Z7045 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z262,Z3832,Z262,Z262⟩,⟨(R u22 Z1027 22),(R (R Z5558 u90 90) u102 102),(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1990,(R Z6452 u30 30),Z1990,Z1990⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7215 u82 82),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4356 u48 48) u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1302,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1302,Z1302⟩,⟨Z2235,Z6700,Z2235,Z2235⟩,⟨(R (R Z3203 u30 30) u54 54),(R (R Z7477 u54 54) u118 118),(R (R Z3203 u30 30) u54 54),(R (R Z3203 u30 30) u54 54)⟩⟩,⟨⟨(R u108 Z609 108),(R (R Z4712 u48 48) u112 112),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1490,(R (R Z6023 u54 54) u118 118),Z1490,Z1490⟩,⟨(R u113 Z2525 113),(R (R Z6883 u54 54) u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7737,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R u79 Z757 79),(R (R Z5153 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1821,(R Z6222 u82 82),Z1821,Z1821⟩,⟨(R u127 Z2846 127),Z7095,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3873,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),Z5615,(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6504 u30 30),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u127 Z3062 127),(R (R (R (R Z7246 u30 30) u54 54) u82 82) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,(R Z4420 u90 90),Z484,Z484⟩,⟨Z1371,(R (R Z5828 u48 48) u112 112),Z1371,Z1371⟩,⟨Z2312,(R Z6731 u82 82),Z2312,Z2312⟩,⟨(R u63 Z3237 63),(R (R Z7595 u54 54) u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4815 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1550 u86 86),Z6062,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2543 49),(R Z6908 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3420,(R (R Z7768 u54 54) u118 118),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R Z7851 u54 54) u118 118),(R u65 Z25 65)⟩,⟨Z705,(R (R Z4900 u48 48) u112 112),Z705,Z705⟩,⟨(R u88 Z1647 88),Z6110,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2632 113),Z6981,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z185,Z3704,Z185,Z185⟩,⟨(R u22 Z882 22),(R Z5479 u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u108 Z1864 108),(R (R Z6288 u54 54) u118 118),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2927 49),(R (R (R Z7126 u30 30) u54 54) u118 118),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4024 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5704 u48 48) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2133 u106 106),Z6578,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u108 Z3113 108),(R (R (R Z7292 u54 54) u82 82) u118 118),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4576 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1407,(R Z5886 u82 82),Z1407,Z1407⟩,⟨Z2354,Z6814,Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R (R Z7665 u54 54) u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3560,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z721,Z4989,Z721,Z721⟩,⟨Z1730,Z6148,Z1730,Z1730⟩,⟨(R Z2673 u20 20),(R (R Z7025 u54 54) u118 118),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3774,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5525 u90 90) u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1920 u102 102),Z6420,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2978,Z7160,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),Z4140,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1274,(R Z5758 u102 102),Z1274,Z1274⟩,⟨Z2203,Z6663,Z2203,Z2203⟩,⟨(R u127 Z3164 127),(R (R Z7397 u54 54) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4660 u48 48) u106 106) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1447,Z5984,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6852,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3317,(R Z7702 u30 30),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3595,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u79 Z743 79),(R (R Z5051 u48 48) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1789,(R (R Z6190 u30 30) u82 82),Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R (R (R Z7051 u54 54) u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z269,Z3848,Z269,Z269⟩,⟨Z1063,(R (R (R Z5573 u48 48) u90 90) u112 112),Z1063,Z1063⟩,⟨(R u104 Z2006 104),Z6463,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z3018,(R Z7219 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z465,(R Z4376 u90 90),Z465,Z465⟩,⟨(R Z1311 u30 30),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 Z2278 108),Z6706,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3215,(R (R Z7488 u54 54) u118 118),Z3215,Z3215⟩⟩,⟨⟨Z618,(R (R Z4720 u48 48) u112 112),Z618,Z618⟩,⟨Z1494,Z6030,Z1494,Z1494⟩,⟨(R u113 Z2529 113),Z6891,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z7744,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3644,Z152,Z152⟩,⟨(R u15 Z763 15),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1845 104),(R (R (R Z6227 u54 54) u82 82) u118 118),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u127 Z2852 127),Z7101,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1153 u24 24),(R (R Z5628 u48 48) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u104 Z2081 104) u112 112),(R (R (R Z6528 u30 30) u54 54) u118 118),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3073,(R Z7253 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R Z506 u90 90),Z4432,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1382,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1382,Z1382⟩,⟨Z2326,Z6742,Z2326,Z2326⟩,⟨(R u63 Z3242 63),(R (R Z7621 u54 54) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4832,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6070,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6916 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3445,Z7793,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3505,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z709,(R Z4952 u90 90),Z709,Z709⟩,⟨Z1659,Z6122,Z1659,Z1659⟩,⟨(R u113 Z2636 113),(R (R (R Z6990 u30 30) u54 54) u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z194,Z3719,Z194,Z194⟩,⟨Z935,(R (R Z5504 u48 48) u112 112),Z935,Z935⟩,⟨Z1879,Z6302,Z1879,Z1879⟩,⟨(R u113 Z2943 113),Z7131,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4034 u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1235,(R Z5723 u102 102),Z1235,Z1235⟩,⟨Z2142,(R (R Z6595 u54 54) u118 118),Z2142,Z2142⟩,⟨Z3119,(R (R Z7330 u54 54) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1418 u20 20),Z5943,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2358,Z6820,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R (R Z7683 u54 54) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3569,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z727 15),(R Z5003 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1754,Z6158,Z1754,Z1754⟩,⟨(R u84 Z2688 84),(R (R Z7034 u54 54) u118 118),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z244,Z3800,Z244,Z244⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5535 u90 90) u106 106),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1931,Z6435,Z1931,Z1931⟩,⟨Z2987,(R (R Z7168 u54 54) u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4174 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1286 u90 90),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2214 u44 44),Z6670,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3177,Z7422,Z3177,Z3177⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4678 u48 48) u112 112),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1469 u30 30),Z6000,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6870,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z7719 u30 30),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u79 Z747 79),(R Z5105 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1808,(R Z6196 u82 82),Z1808,Z1808⟩,⟨(R u63 Z2811 63),Z7062,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3859,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1071 u86 86),(R (R (R Z5583 u48 48) u90 90) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2013 104),Z6483,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3037 63),(R (R Z7227 u30 30) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z473,(R Z4400 u90 90),Z473,Z473⟩,⟨Z1345,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1345,Z1345⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6713,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R Z3224 u118 118),Z7577,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4747 u48 48) u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1499,(R Z6036 u82 82),Z1499,Z1499⟩,⟨(R u113 Z2533 113),(R (R Z6899 u54 54) u118 118),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3394,Z7756,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3665,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u79 Z786 79),(R (R Z5188 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z1851 104),Z6243,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z7106,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 Z1159 88),(R (R Z5643 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2086,Z6546,Z2086,Z2086⟩,⟨(R Z3092 u44 44),(R Z7262 u82 82),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4462,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1389,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1389,Z1389⟩,⟨Z2330,Z6747,Z2330,Z2330⟩,⟨(R u127 Z3249 127),Z7631,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,(R Z4859 u102 102),Z682,Z682⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6086,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2575 113),Z6936,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3455,Z7804,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32069 ok32069)
