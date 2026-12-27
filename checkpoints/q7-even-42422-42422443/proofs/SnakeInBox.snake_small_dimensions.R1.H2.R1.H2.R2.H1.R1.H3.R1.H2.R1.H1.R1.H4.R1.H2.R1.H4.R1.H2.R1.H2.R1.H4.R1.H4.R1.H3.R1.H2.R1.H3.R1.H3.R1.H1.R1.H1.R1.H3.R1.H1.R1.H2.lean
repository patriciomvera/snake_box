import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s19048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565599039546) (lf 57349) (lf 57349)) (node (lf 1974447) (lf 118758262374436) (lf 1974447) (lf 1974447)) (lf 136904298930391) (lf 3260709)) (node (node (lf 5033271307) (lf 1080962874132299828) (lf 5033271307) (lf 5033271307)) (node (lf 138001394393267) (lf 1998964) (lf 138001394393267) (lf 138001394393267)) (lf 1613989) (lf 3490145)) (node (node (lf 7748434236364146507923) (lf 127552476479496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 110514274869385) (lf 134155183489116) (lf 110514274869385) (lf 110514274869385)) (lf 1675405039931916340) (lf 109960827043856)) (node (node (lf 1319067) (lf 93468420816916) (lf 1319067) (lf 1319067)) (lf 14631485651) (lf 2105583) (lf 1080987063388209176))) (node (node (node (lf 2483101701) (lf 112163608428616) (lf 2483101701) (lf 2483101701)) (node (lf 102266662445202) (lf 9002902914162754109482) (lf 102266662445202) (lf 102266662445202)) (lf 138003542139091) (lf 3424565)) (node (node (lf 42333143932939) (lf 8265060189303468556360) (lf 42333143932939) (lf 42333143932939)) (node (lf 105565801365684) (lf 9002902924058358759484) (lf 105565801365684) (lf 105565801365684)) (lf 16712016073) (lf 3441009)) (node (node (lf 5838675991) (lf 127552476479496) (lf 5838675991) (lf 5838675991)) (lf 113813212455051) (lf 66528440393833) (lf 9150503874056812068880)) (node (node (lf 6509830161) (lf 7231970434992514236436) (lf 6509830161) (lf 6509830161)) (lf 51133264076821) (lf 17249018081) (lf 900815587817930780))) (node (node (node (lf 13221798021) (lf 136353267253326) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 115460666966066) (lf 99517816152213) (lf 99517816152213)) (lf 53332555767837) (lf 3260741)) (node (node (lf 9731956875) (lf 9150593984532266614870) (lf 9731956875) (lf 9731956875)) (node (lf 11953868501719538221060) (lf 134153572876356) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 200118633341004) (lf 3219847)) (node (node (lf 1269787) (lf 90169349013516) (lf 1269787) (lf 1269787)) (lf 59929625468941) (lf 2056379) (lf 13690830872)) (node (node (lf 1368103) (lf 115458653700116) (lf 1368103) (lf 1368103)) (lf 135804250415303) (lf 3178765) (lf 123151745450012))) (node (node (node (lf 7305658333200028598407) (lf 7084369478396991160372) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1396180759362191382) (lf 118760409858116) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 1153045214430691488) (lf 3293523)) (node (node (lf 10805715081) (lf 81372987424776) (lf 10805715081) (lf 10805715081)) (node (lf 113263121064070) (lf 9003056051943247773766) (lf 113263121064070) (lf 113263121064070)) (lf 1657386792662171752) (lf 79166716444688)) (node (node (lf 51129237020685) (lf 111060070252556) (lf 51129237020685) (lf 51129237020685)) (lf 131405532717255) (lf 16443482301) (lf 105558753935384)) (node (node (lf 12483674283) (lf 7969759141945038684196) (lf 12483674283) (lf 12483674283)) (lf 66526963769431) (lf 3473689) (lf 105565196386356)))) (node (node (node (node (lf 155659) (lf 12482936890) (lf 155659) (lf 155659)) (node (lf 1974465) (lf 134151425392676) (lf 1974465) (lf 1974465)) (lf 123159866687688) (lf 3211559)) (node (node (lf 9597722763) (lf 8265006136212335362102) (lf 9597722763) (lf 9597722763)) (node (lf 1126003273486450842) (lf 129756465823826) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7047274567) (lf 3228003)) (node (node (lf 46732801155093) (lf 7305793433487435923464) (lf 46732801155093) (lf 46732801155093)) (node (lf 119310502109321) (lf 8117540285406610391122) (lf 119310502109321) (lf 119310502109321)) (lf 2007221) (lf 117657408552976)) (node (node (lf 1269903) (lf 97866467393556) (lf 1269903) (lf 1269903)) (lf 51133264076883) (lf 140754267586798) (lf 12214255644))) (node (node (node (lf 4630618117) (lf 119860189937736) (lf 4630618117) (lf 4630618117)) (node (lf 33538661834773) (lf 118758665027626) (lf 33538661834773) (lf 33538661834773)) (lf 1126020867820241098) (lf 3506487)) (node (node (lf 9887797112474236461060) (lf 1080973869248577608) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1441222253865304096) (lf 127555966140476) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 16712081641) (lf 3539313)) (node (node (lf 12282159239) (lf 9002983960264349253640) (lf 12282159239) (lf 12282159239)) (lf 119860459298954) (lf 13872496543863466164312) (lf 105557411463192)) (node (node (lf 15101075617) (lf 7305793440084505690132) (lf 15101075617) (lf 15101075617)) (lf 64327672045637) (lf 3162371) (lf 963869282075574300))) (node (node (node (lf 2617319431) (lf 16643981396) (lf 2617319431) (lf 2617319431)) (node (lf 134702859460773) (lf 9003056040948131495986) (lf 134702859460773) (lf 134702859460773)) (lf 15101305051) (lf 3293511)) (node (node (lf 13892706439) (lf 76974940848136) (lf 13892706439) (lf 13892706439)) (node (lf 13758931077) (lf 8117540277710028996676) (lf 13758931077) (lf 13758931077)) (lf 1957999) (lf 3506559)) (node (node (lf 3959644179) (lf 107761535320076) (lf 3959644179) (lf 3959644179)) (lf 130305886871693) (lf 16846332093) (lf 16107044888)) (node (node (lf 12282290311) (lf 129752305074196) (lf 12282290311) (lf 12282290311)) (lf 118211661586583) (lf 3326221) (lf 98967723868206))) (node (node (node (lf 13745036271621) (lf 7527136372163099492404) (lf 13745036271621) (lf 13745036271621)) (node (lf 100617260679318) (lf 134153572876356) (lf 100617260679318) (lf 100617260679318)) (lf 942183) (lf 3408215)) (node (node (lf 3422724115) (lf 9002677715489687502856) (lf 3422724115) (lf 3422724115)) (node (lf 48933166964805) (lf 127556905664586) (lf 48933166964805) (lf 48933166964805)) (lf 1153054011731837160) (lf 79170474541072)) (node (node (lf 85837127537679366701088780) (lf 129751768203276) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 113813011087502) (lf 1153058959936684220) (lf 918844280247222296)) (node (node (lf 1433647) (lf 9002812838871671652388) (lf 1433647) (lf 1433647)) (lf 66526426882073) (lf 3440925) (lf 117659824472116)))) (node (node (node (node (lf 1204357) (lf 112163071557696) (lf 1204357) (lf 1204357)) (node (lf 32439284424723) (lf 107763280150566) (lf 32439284424723) (lf 32439284424723)) (lf 136354476007624) (lf 3244331)) (node (node (lf 11476787339) (lf 9150566947541339553850) (lf 11476787339) (lf 11476787339)) (node (lf 35738222026805) (lf 129757136912476) (lf 35738222026805) (lf 35738222026805)) (lf 66528037642343) (lf 3211625)) (node (node (lf 98966046916740) (lf 9002893888271801679880) (lf 98966046916740) (lf 98966046916740)) (node (lf 1044953874296258696) (lf 9003074076237361938520) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 7986896951) (lf 136349106503696)) (node (node (lf 2214830105) (lf 111060607123476) (lf 2214830105) (lf 2214830105)) (lf 51132995625029) (lf 8657969249) (lf 13690830876))) (node (node (node (lf 9463472261) (lf 13690896460) (lf 9463472261) (lf 9463472261)) (node (lf 64324987412501) (lf 103366038880306) (lf 64324987412501) (lf 64324987412501)) (lf 1810525) (lf 3408193)) (node (node (lf 918813498284261508) (lf 9150593976835685220424) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 140750441906336) (lf 108864805060676) (lf 140750441906336) (lf 140750441906336)) (lf 7315742795) (lf 3342709)) (node (node (lf 13745439023113) (lf 81373255860236) (lf 13745439023113) (lf 13745439023113)) (lf 59928551710789) (lf 1153058410315284712) (lf 123151744991256)) (node (node (lf 352291) (lf 8117450179329202356244) (lf 352291) (lf 352291)) (lf 102762974726248130400518164) (lf 3285391) (lf 105558753935388))) (node (node (node (lf 9597689991) (lf 123159932829786) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675319574676) (lf 115461338054716) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1843297) (lf 3342667)) (node (node (lf 1224996691971784716) (lf 76974940848136) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 98531217821735768226848834) (lf 9003056050843736145988) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16175194319) (lf 13690830883)) (node (node (lf 12550627467) (lf 127552744914956) (lf 12550627467) (lf 12550627467)) (lf 990904631520952460) (lf 17248985325) (lf 864790088797028376)) (node (node (lf 1908903) (lf 9002956945263654748180) (lf 1908903) (lf 1908903)) (lf 1108004270018969750) (lf 3490065) (lf 112161863598126))) (node (node (node (lf 9740205143287027277828) (lf 8043681235024925491252) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1107986125593821334) (lf 120959835799626) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1941737) (lf 3359067)) (node (node (lf 10403094675) (lf 7969732104954111623176) (lf 10403094675) (lf 10403094675)) (node (lf 48933166964745) (lf 127557442535506) (lf 48933166964745) (lf 48933166964745)) (lf 7718199347) (lf 864770297587531792)) (node (node (lf 85837127663781805736230924) (lf 9002983962463372509196) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1728595) (lf 1056891) (lf 1117002666804314136)) (node (node (lf 16040452267) (lf 120957285662756) (lf 16040452267) (lf 16040452267)) (lf 66526426865737) (lf 3408159) (lf 136351522422836)))) (node (node (node (node (lf 80273610948740) (lf 119859653066816) (lf 80273610948740) (lf 80273610948740)) (node (lf 100617462112403) (lf 107763548586026) (lf 100617462112403) (lf 100617462112403)) (lf 12765561280206010400794) (lf 3457327)) (node (node (lf 13624500363) (lf 8855446067257749012544) (lf 13624500363) (lf 13624500363)) (node (lf 106115557187765) (lf 134156257230956) (lf 106115557187765) (lf 106115557187765)) (lf 1621361843598311496) (lf 3244397)) (node (node (lf 12080816260) (lf 111059801817096) (lf 12080816260) (lf 12080816260)) (lf 99740291233317385855918146) (lf 16712130743) (lf 810727103401459728)) (node (node (lf 2214797329) (lf 120956211920916) (lf 2214797329) (lf 2214797329)) (lf 46734814781461) (lf 2105585) (lf 14630469660))) (node (node (node (lf 11074117765) (lf 131955086458956) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 107764085456946) (lf 64324987297813) (lf 64324987297813)) (lf 51133398294605) (lf 3522881)) (node (node (lf 112159850864772) (lf 1008923970718318676) (lf 112159850864772) (lf 112159850864772)) (node (lf 680003) (lf 118760409858116) (lf 680003) (lf 680003)) (lf 62129722712141) (lf 3449251)) (node (node (lf 10330573015638421454868) (lf 7969660049559096819724) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 59928551710733) (lf 1153058410180968664) (lf 12214255640)) (node (node (lf 160531180961796) (lf 108861583835156) (lf 160531180961796) (lf 160531180961796)) (lf 12618104419557713690646) (lf 3211529) (lf 112155823800348))) (node (node (node (lf 13355835527) (lf 136354475212896) (lf 13355835527) (lf 13355835527)) (node (lf 30239992635415) (lf 134153036005436) (lf 30239992635415) (lf 30239992635415)) (lf 1585337444088872992) (lf 3490127)) (node (node (lf 9731956873) (lf 6051198663690790535176) (lf 9731956873) (lf 9731956873)) (node (lf 118211393167559) (lf 118760544075846) (lf 118211393167559) (lf 118211393167559)) (lf 1974385) (lf 688195)) (node (node (lf 33537051025429) (lf 7748515293456293724172) (lf 33537051025429) (lf 33537051025429)) (lf 1695823) (lf 17248919741) (lf 1008905279020367896)) (node (node (lf 127554490237064) (lf 9003001981259928535060) (lf 127554490237064) (lf 127554490237064)) (lf 48934106603593) (lf 3326229) (lf 123156980039726))) (node (node (node (lf 13490069641) (lf 8265060178308352278580) (lf 13490069641) (lf 13490069641)) (node (lf 67623924949035) (lf 1769560) (lf 67623924949035) (lf 67623924949035)) (lf 1941701) (lf 3375457)) (node (node (lf 14161207443) (lf 107761266884616) (lf 14161207443) (lf 14161207443)) (node (lf 57729259970569) (lf 127557845188696) (lf 57729259970569) (lf 57729259970569)) (lf 1675405039932162132) (lf 98965710602256)) (node (node (lf 221207) (lf 7231862348601457147924) (lf 221207) (lf 221207)) (lf 102157552558725185994768402) (lf 974959) (lf 131948912214040)) (node (node (lf 131403384971407) (lf 9002857874867945439268) (lf 131403384971407) (lf 131403384971407)) (lf 53332287234073) (lf 3522847) (lf 12214501430))))) (node (node (node (node (node (lf 155653) (lf 109963645616186) (lf 155653) (lf 155653)) (node (lf 12953444497) (lf 120957285662756) (lf 12953444497) (lf 12953444497)) (lf 136903762043081) (lf 3309861)) (node (node (lf 2885804043) (lf 8265105214304626065460) (lf 2885804043) (lf 2885804043)) (node (lf 138001260109979) (lf 118761349382226) (lf 138001260109979) (lf 138001260109979)) (lf 1099008067021340836) (lf 3514795)) (node (node (lf 1220629) (lf 129751499767816) (lf 1220629) (lf 1220629)) (node (lf 128107668906183) (lf 129757942218856) (lf 128107668906183) (lf 128107668906183)) (lf 2040053) (lf 112159850332176)) (node (node (lf 1319063) (lf 93468420816916) (lf 1319063) (lf 1319063)) (lf 119861130453138) (lf 2056439) (lf 1117015860944044056))) (node (node (node (lf 4630585349) (lf 113263120072776) (lf 4630585349) (lf 4630585349)) (node (lf 102266796662930) (lf 111062083518506) (lf 102266796662930) (lf 102266796662930)) (lf 138003542139083) (lf 3506485)) (node (node (lf 42333143965709) (lf 9150503904843137646664) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581121) (lf 115461338054716) (lf 1581121) (lf 1581121)) (lf 2040041) (lf 3457393)) (node (node (lf 3691175955) (lf 129751499767816) (lf 3691175955) (lf 3691175955)) (lf 119860593524939) (lf 66528306077785) (lf 1008885487811330064)) (node (node (lf 6510092321) (lf 103364025614356) (lf 6510092321) (lf 6510092321)) (lf 64327403610181) (lf 17249018049) (lf 864790088797028380))) (node (node (node (lf 7231862348606289805445) (lf 14362001492) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134702322573477) (lf 127555295051826) (lf 134702322573477) (lf 134702322573477)) (lf 53332555702301) (lf 3293509)) (node (node (lf 13892722831) (lf 9150666047623862812768) (lf 13892722831) (lf 13892722831)) (node (lf 11953868503918561476612) (lf 7969939303522319876164) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 1974509) (lf 3416479)) (node (node (lf 1946378259) (lf 91268860657676) (lf 1946378259) (lf 1946378259)) (lf 121509793849541) (lf 16846119099) (lf 688152)) (node (node (lf 10847144907794593103878) (lf 118757188632596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 119311441649815) (lf 3195149) (lf 131948912214044))) (node (node (node (lf 1122313) (lf 7896026217641687826484) (lf 1122313) (lf 1122313)) (node (lf 100617327796375) (lf 120959433146436) (lf 100617327796375) (lf 100617327796375)) (lf 140752589652128) (lf 3342675)) (node (node (lf 720655664502898824) (lf 7748299118475156291592) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 117661167575174) (lf 115462277578826) (lf 117661167575174) (lf 117661167575174)) (lf 1657395039200723052) (lf 9663873040)) (node (node (lf 51131384569877) (lf 115458116829196) (lf 51131384569877) (lf 51131384569877)) (lf 113813078204559) (lf 15906611389) (lf 1008911876090232856)) (node (node (lf 11678343306) (lf 6936777502612443775012) (lf 11678343306) (lf 11678343306)) (lf 53332287348761) (lf 3490073) (lf 109963242962996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123157785346106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1974417) (lf 8560262117887677497380) (lf 1974417) (lf 1974417)) (lf 136354476007638) (lf 3227943)) (node (node (lf 10403029131) (lf 8855301946572114755638) (lf 10403029131) (lf 10403029131)) (node (lf 1126003273486385306) (lf 134154512400466) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7047274535) (lf 3260771)) (node (node (lf 46732801187861) (lf 107761266884616) (lf 46732801187861) (lf 46732801187861)) (node (lf 1044953874296258756) (lf 9002984000946279481426) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 2023543) (lf 119856431841296)) (node (node (lf 1237135) (lf 9002812830075578630164) (lf 1237135) (lf 1237135)) (lf 48933972369477) (lf 8658034801) (lf 12482723868))) (node (node (node (lf 2483200005) (lf 123158724870216) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299827) (lf 120957688315946) (lf 64325524299827) (lf 64325524299827)) (lf 1126020867820241050) (lf 3506491)) (node (node (lf 112709673787531) (lf 1117002666804412488) (lf 112709673787531) (lf 112709673787531)) (node (lf 1441222253865304096) (lf 129754989428796) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 16175145161) (lf 3178869)) (node (node (lf 14429642887) (lf 8707908112678497615880) (lf 14429642887) (lf 14429642887)) (lf 119860593516682) (lf 13872528070710259417176) (lf 109955994845208)) (node (node (lf 123158188531856) (lf 107762072190996) (lf 123158188531856) (lf 123158188531856)) (lf 51132995510293) (lf 3187075) (lf 1008905279020367900))) (node (node (node (lf 4764803079) (lf 123159664394326) (lf 4764803079) (lf 4764803079)) (node (lf 134702859460757) (lf 107764756545596) (lf 134702859460757) (lf 134702859460757)) (lf 14832853197) (lf 3162443)) (node (node (lf 13892968591) (lf 7231754255613330292744) (lf 13892968591) (lf 13892968591)) (node (lf 112163609419908) (lf 8707836088069808390212) (lf 112163609419908) (lf 112163609419908)) (lf 7584211023) (lf 286748)) (node (node (lf 6107389979) (lf 1146892) (lf 6107389979) (lf 6107389979)) (lf 121509793800333) (lf 16846266589) (lf 16643981336)) (node (node (lf 100067236438150) (lf 134150351650836) (lf 100067236438150) (lf 100067236438150)) (lf 1108004270019068102) (lf 3375377) (lf 100067235512366))) (node (node (node (lf 40133852274697) (lf 864790090139303988) (lf 40133852274697) (lf 40133852274697)) (node (lf 135252212596902) (lf 1622086) (lf 135252212596902) (lf 135252212596902)) (lf 942187) (lf 3424599)) (node (node (lf 5570207763) (lf 90169080578056) (lf 5570207763) (lf 5570207763)) (node (lf 57729259987013) (lf 129755928952906) (lf 57729259987013) (lf 57729259987013)) (lf 8255348851) (lf 1008885487810838544)) (node (node (lf 85837127663781805736280084) (lf 134149814779916) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 130855776895118) (lf 1153058959399813308) (lf 109956800512024)) (node (node (lf 1360147563759878158) (lf 107763145932836) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 53332287332425) (lf 3490077) (lf 119858847760436)))) (node (node (node (node (lf 1138823) (lf 113262583201856) (lf 1138823) (lf 1138823)) (node (lf 92487031301390908245950482) (lf 115459861659686) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1794139) (lf 3309867)) (node (node (lf 13624270987) (lf 900825484228100160) (lf 13624270987) (lf 13624270987)) (node (lf 35738222026781) (lf 134155183489116) (lf 35738222026781) (lf 35738222026781)) (lf 62129454243913) (lf 3309929)) (node (node (lf 10000416900) (lf 108860778528776) (lf 10000416900) (lf 10000416900)) (lf 1044953874296242312) (lf 7986798679) (lf 7084360451406527102992)) (node (node (lf 2214830097) (lf 1212436) (lf 2214830097) (lf 2214830097)) (lf 64327672045651) (lf 8657969217) (lf 13825064988))) (node (node (node (lf 10000343173) (lf 117661435084876) (lf 10000343173) (lf 10000343173)) (node (lf 33538661720085) (lf 1458226) (lf 33538661720085) (lf 33538661720085)) (lf 53332555817045) (lf 3440961)) (node (node (lf 918813498284261508) (lf 1008918473160163404) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 565315) (lf 9002902928456405270596) (lf 565315) (lf 565315)) (lf 7315742763) (lf 3252619)) (node (node (lf 18143619751945) (lf 7231790286609372577804) (lf 18143619751945) (lf 18143619751945)) (lf 42336231399437) (lf 1153058410315284696) (lf 131948911755288)) (node (node (lf 417827) (lf 8560172037099036901396) (lf 417827) (lf 417827)) (lf 1761367) (lf 3293443) (lf 1008911876090232860))) (node (node (node (lf 10134560903) (lf 131956025983066) (lf 10134560903) (lf 10134560903)) (node (lf 1098977826827436180) (lf 118759872987196) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1585320401323098144) (lf 3359055)) (node (node (lf 1224996691971784712) (lf 7748263089678137262088) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 98530627489893313900199942) (lf 9003074065242245660740) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16175194287) (lf 13690830915)) (node (node (lf 14698111115) (lf 134149814779916) (lf 14698111115) (lf 14698111115)) (lf 1062962225558880396) (lf 17248985309) (lf 900818886352863256)) (node (node (lf 1351817) (lf 8117540251321749930004) (lf 1351817) (lf 1351817)) (lf 1108003719927611542) (lf 3522833) (lf 113261375242286))) (node (node (node (lf 13490004103) (lf 7600977391653600460852) (lf 13490004103) (lf 13490004103)) (node (lf 1531963) (lf 129755928952906) (lf 1531963) (lf 1531963)) (lf 2007273) (lf 3391835)) (node (node (lf 12013707411) (lf 8560027915313891016712) (lf 12013707411) (lf 12013707411)) (node (lf 57729259986953) (lf 129756465823826) (lf 57729259986953) (lf 57729259986953)) (lf 2007157) (lf 900799095143366672)) (node (node (lf 270363) (lf 9003056020057410568204) (lf 270363) (lf 270363)) (lf 50033618231379) (lf 1056887) (lf 112155823800344)) (node (node (lf 11745419407) (lf 127554355527716) (lf 11745419407) (lf 11745419407)) (lf 48933972287513) (lf 3440927) (lf 105565330604086)))) (node (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (node (lf 102816619585683) (lf 1392682) (lf 102816619585683) (lf 102816619585683)) (lf 12765696388745191374874) (lf 3506479)) (node (node (lf 7453250302387237781643) (lf 9150593972437638709312) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12953559227) (lf 107764756545596) (lf 12953559227) (lf 12953559227)) (lf 1621361844068098120) (lf 3342701)) (node (node (lf 1677910035) (lf 8560199052099731406856) (lf 1677910035) (lf 1677910035)) (lf 99740291179273090748661770) (lf 16577650871) (lf 7896017190651223769104)) (node (node (lf 4362346521) (lf 127553281785876) (lf 4362346521) (lf 4362346521)) (lf 64327135158293) (lf 2105569) (lf 15033171996))) (node (node (node (lf 13221601413) (lf 136353133035596) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950764785684) (lf 108863597101106) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 51133398294557) (lf 3547567)) (node (node (lf 3154255887) (lf 1117010363385823316) (lf 3154255887) (lf 3154255887)) (node (lf 1613893) (lf 120959433146436) (lf 1613893) (lf 1613893)) (lf 200118633341034) (lf 3506553)) (node (node (lf 10330573011789929414664) (lf 9002677717688710758412) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 59929625468997) (lf 2056315) (lf 12482723864)) (node (node (lf 1315079680977813508) (lf 8560181044298291658772) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 119311441748167) (lf 3227913) (lf 981896874993221660))) (node (node (node (lf 11208417415) (lf 136355548954736) (lf 11208417415) (lf 11208417415)) (node (lf 1396146124410372118) (lf 111063828348996) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 141302345474265) (lf 3539279)) (node (node (lf 88520417976457) (lf 81372987424776) (lf 88520417976457) (lf 88520417976457)) (node (lf 113812943986823) (lf 127556637229126) (lf 113812943986823) (lf 113812943986823)) (lf 62129856946281) (lf 14362001475)) (node (node (lf 33537319477261) (lf 9002893890470824935436) (lf 33537319477261) (lf 33537319477261)) (lf 1504262753983479878) (lf 17248788669) (lf 1080962874132037656)) (node (node (lf 1400875) (lf 9003074038853966594068) (lf 1400875) (lf 1400875)) (lf 66526426882133) (lf 3375385) (lf 131953073193006))) (node (node (node (lf 900799099506311300) (lf 8855355988668131672116) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11585104750433446215706) (lf 1802332) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1941669) (lf 3408225)) (node (node (lf 12013756563) (lf 1114120) (lf 12013756563) (lf 12013756563)) (node (lf 57730333745161) (lf 129756868477016) (lf 57730333745161) (lf 57730333745161)) (lf 1675405039932162100) (lf 100065222246416)) (node (node (lf 221199) (lf 90169885884436) (lf 221199) (lf 221199)) (lf 102158438002440724053245970) (lf 1720445434587955310) (lf 136347495596056)) (node (node (lf 1071952929991475342) (lf 8560181053094384680996) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 66526963769369) (lf 3178789) (lf 117659958689846))))) (node (node (node (node (node (lf 90119) (lf 112162668904506) (lf 90119) (lf 90119)) (node (lf 16174817455) (lf 127554355527716) (lf 16174817455) (lf 16174817455)) (lf 136904298930377) (lf 3326245)) (node (node (lf 2885902347) (lf 8265123228703135580212) (lf 2885902347) (lf 2885902347)) (node (lf 846779546229620890) (lf 120960372670546) (lf 846779546229620890) (lf 846779546229620890)) (lf 7449944167) (lf 3539297)) (node (node (lf 29139004497941) (lf 134149546344456) (lf 29139004497941) (lf 29139004497941)) (node (lf 119310502125705) (lf 134155988795496) (lf 119310502125705) (lf 119310502125705)) (lf 16712114357) (lf 113259361976336)) (node (node (lf 1319055) (lf 7969759133148945661972) (lf 1319055) (lf 1319055)) (lf 14363025554) (lf 2056431) (lf 11677319196))) (node (node (node (lf 1409392645) (lf 13422461000) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 7969903260431649685546) (lf 1482805) (lf 1482805)) (lf 121510733373595) (lf 3359031)) (node (node (lf 9887797105876965343236) (lf 927851480038883400) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 175926223011872) (lf 118759872987196) (lf 175926223011872) (lf 175926223011872)) (lf 1908937) (lf 3482023)) (node (node (lf 12282159251) (lf 134149546344456) (lf 12282159251) (lf 12282159251)) (lf 981897982156300426) (lf 113643749955258445950943320) (lf 229400)) (node (node (lf 12953329809) (lf 7969840197942238478356) (lf 12953329809) (lf 12953329809)) (lf 48933972254741) (lf 17248952545) (lf 900818886352863260))) (node (node (node (lf 1006706695) (lf 15033172052) (lf 1006706695) (lf 1006706695)) (node (lf 134702322573461) (lf 129754318340146) (lf 134702322573461) (lf 134702322573461)) (lf 51132995575837) (lf 3342661)) (node (node (lf 11745222795) (lf 5460866824533992112136) (lf 11745222795) (lf 11745222795)) (node (lf 13758963909) (lf 8117513256112264724548) (lf 13758963909) (lf 13758963909)) (lf 16175177933) (lf 3359103)) (node (node (lf 3959660571) (lf 97865930522636) (lf 3959660571) (lf 3959660571)) (lf 112713566560397) (lf 16846332141) (lf 14362001432)) (node (node (lf 10847144912192639614982) (lf 120956211920916) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 135804250415255) (lf 3244301) (lf 1008926169741606940))) (node (node (node (lf 13745036271623) (lf 7379535397975390371892) (lf 13745036271623) (lf 13745036271623)) (node (lf 135801968418983) (lf 127556503011396) (lf 135801968418983) (lf 135801968418983)) (lf 140752589619360) (lf 3391829)) (node (node (lf 1543675923) (lf 7969660047360073564168) (lf 1543675923) (lf 1543675923)) (node (lf 117661570228358) (lf 118760812511306) (lf 117661570228358) (lf 117661570228358)) (lf 1657395039200723048) (lf 810727101253746704)) (node (node (lf 51131384569869) (lf 118756651761676) (lf 51131384569869) (lf 51131384569869)) (lf 131405532684431) (lf 1153058959936815324) (lf 1080969471201902616)) (node (node (lf 12483649674) (lf 97867541135396) (lf 12483649674) (lf 12483649674)) (lf 66526426882121) (lf 3375389) (lf 112162266251316)))) (node (node (node (node (lf 1106053) (lf 131953878499386) (lf 1106053) (lf 1106053)) (node (lf 131954281660560) (lf 9003056033251550101540) (lf 131954281660560) (lf 131954281660560)) (lf 136354006221000) (lf 3309863)) (node (node (lf 11476770955) (lf 7896125297933001785398) (lf 11476770955) (lf 11476770955)) (node (lf 1126002723126591642) (lf 129756868477016) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 6912794663) (lf 3342691)) (node (node (lf 83418980840614172431630340) (lf 7748515291257270468616) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 972888033719779464) (lf 9003002015344788996178) (lf 972888033719779464) (lf 972888033719779464)) (lf 8121147479) (lf 123154966773776)) (node (node (lf 87971266216078) (lf 103364025614356) (lf 87971266216078) (lf 87971266216078)) (lf 64327403610195) (lf 8658034785) (lf 12885426204))) (node (node (node (lf 4630683653) (lf 131954818023496) (lf 4630683653) (lf 4630683653)) (node (lf 29140480991253) (lf 127554758180906) (lf 29140480991253) (lf 29140480991253)) (lf 1126020867820175514) (lf 3350935)) (node (node (lf 112709673787525) (lf 8265105225299742343240) (lf 112709673787525) (lf 112709673787525)) (node (lf 175930450911264) (lf 134153036005436) (lf 175930450911264) (lf 175930450911264)) (lf 16712016073) (lf 3277173)) (node (node (lf 14429905047) (lf 9003056017858387312648) (lf 14429905047) (lf 14429905047)) (lf 1679437) (lf 13872528070710125199448) (lf 112155286536216)) (node (node (lf 303139) (lf 7748515297854340235284) (lf 303139) (lf 303139)) (lf 64327672045589) (lf 3195139) (lf 1080962874132037660))) (node (node (node (lf 2617368583) (lf 131955757547606) (lf 2617368583) (lf 2617368583)) (node (lf 846776247694688404) (lf 111063291478076) (lf 846776247694688404) (lf 846776247694688404)) (lf 15101305037) (lf 3244363)) (node (node (lf 1187857) (lf 7305541231908302716936) (lf 1187857) (lf 1187857)) (node (lf 1630279) (lf 9002983993249698086980) (lf 1630279) (lf 1630279)) (lf 7584210991) (lf 548892)) (node (node (lf 12550627475) (lf 115458116829196) (lf 12550627475) (lf 12550627475)) (lf 130306960629901) (lf 16846266557) (lf 810743593928343576)) (node (node (lf 1368229) (lf 7969939277134040809492) (lf 1368229) (lf 1368229)) (lf 972895731106496662) (lf 3440913) (lf 105564793733166))) (node (node (node (lf 9740205138888510980100) (lf 8265006135112823734324) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 135252212596886) (lf 134153707094086) (lf 135252212596886) (lf 135252212596886)) (lf 942115) (lf 3473751)) (node (node (lf 5570453523) (lf 7231862342004387381256) (lf 5570453523) (lf 5570453523)) (node (lf 40136939708425) (lf 118761349382226) (lf 40136939708425) (lf 40136939708425)) (lf 7852679251) (lf 9663905808)) (node (node (lf 85837127663781805736280076) (lf 8560235083095773691916) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 130855776862350) (lf 1126034063100707004) (lf 963880277192015896)) (node (node (lf 1360147563759845390) (lf 1343524) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 66526963769429) (lf 3522845) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 12885590080) (lf 1204359) (lf 1204359)) (node (lf 92487031319405306755432466) (lf 129753513033766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 51133398278219) (lf 3359023)) (node (node (lf 11476885643) (lf 8265042170506912530496) (lf 11476885643) (lf 11476885643)) (node (lf 33539064504349) (lf 129757942218856) (lf 33539064504349) (lf 33539064504349)) (lf 66528037642313) (lf 3178861)) (node (node (lf 12080816274) (lf 8560181037701221892104) (lf 12080816274) (lf 12080816274)) (lf 1663051) (lf 7986667575) (lf 7379508356586416799760)) (node (node (lf 4362346525) (lf 115458653700116) (lf 4362346525) (lf 4362346525)) (lf 51132995624981) (lf 8657838145) (lf 688156))) (node (node (node (lf 13221568645) (lf 119860458373196) (lf 13221568645) (lf 13221568645)) (node (lf 64325524299813) (lf 103366038880306) (lf 64325524299813) (lf 64325524299813)) (lf 53332555817037) (lf 3473729)) (node (node (lf 112159850864778) (lf 8265123241897275113548) (lf 112159850864778) (lf 112159850864778)) (node (lf 581699) (lf 111063828348996) (lf 581699) (lf 581699)) (lf 7181262891) (lf 3375481)) (node (node (lf 48929945329673) (lf 81373255860236) (lf 48929945329673) (lf 48929945329673)) (lf 59929625469003) (lf 1121531563521933528) (lf 11677319192)) (node (node (lf 1351717) (lf 8707745989688981749780) (lf 1351717) (lf 1351717)) (lf 48934106587207) (lf 3318163) (lf 109956800512028))) (node (node (node (lf 13355786375) (lf 136354072559706) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675319459988) (lf 127555966140476) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 12987084341976316444704) (lf 3440975)) (node (node (lf 1224996691971768328) (lf 8559919828922833928200) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 98531217785703672605851654) (lf 111063962566726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040714415) (lf 13825065027)) (node (node (lf 14698373275) (lf 103363488743436) (lf 14698373275) (lf 14698373275)) (lf 1062970472097464460) (lf 17248985277) (lf 918833285130780696)) (node (node (lf 1908901) (lf 8707836061681529323540) (lf 1908901) (lf 1908901)) (lf 1777753) (lf 3277077) (lf 11677630510))) (node (node (node (lf 9731907717) (lf 918833285667848244) (lf 9731907717) (lf 9731907717)) (node (lf 33539064487979) (lf 134153975529546) (lf 33539064487979) (lf 33539064487979)) (lf 1908933) (lf 3539291)) (node (node (lf 14161191059) (lf 93467615510536) (lf 14161191059) (lf 14161191059)) (node (lf 57730333745221) (lf 134154512400466) (lf 57730333745221) (lf 57730333745221)) (lf 66528306159701) (lf 79170474573840)) (node (node (lf 270359) (lf 6567779561946705330196) (lf 270359) (lf 270359)) (lf 63227757748243) (lf 1056879) (lf 117653516222488)) (node (node (lf 16040452263) (lf 129753378816036) (lf 16040452263) (lf 16040452263)) (lf 66526426865689) (lf 3473695) (lf 109963377180726)))) (node (node (node (node (lf 872488965) (lf 131954281152576) (lf 872488965) (lf 872488965)) (node (lf 102266796671155) (lf 127554758180906) (lf 102266796671155) (lf 102266796671155)) (lf 12765696388745191309338) (lf 3162419)) (node (node (lf 1155085) (lf 9150666030031676768320) (lf 1155085) (lf 1155085)) (node (lf 12685107381) (lf 7969876248729490063420) (lf 12685107381) (lf 12685107381)) (lf 16712081641) (lf 3285391)) (node (node (lf 1677910023) (lf 115457848393736) (lf 1677910023) (lf 1677910023)) (lf 99740291233316286277107722) (lf 136356019486902) (lf 8264952072126085890064)) (node (node (lf 6509830169) (lf 129752305074196) (lf 6509830169) (lf 6509830169)) (lf 51133264076869) (lf 2105537) (lf 16107044892))) (node (node (node (lf 11074183301) (lf 119860592590926) (lf 11074183301) (lf 11074183301)) (node (lf 103915996995733) (lf 9002902918560800620594) (lf 103915996995733) (lf 103915996995733)) (lf 51133398229021) (lf 3195205)) (node (node (lf 5301739535) (lf 1008926169741606996) (lf 5301739535) (lf 5301739535)) (node (lf 46734412161093) (lf 127556503011396) (lf 46734412161093) (lf 46734412161093)) (lf 1639371844329750604) (lf 3539321)) (node (node (lf 10330573015638421454856) (lf 90169349013516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 51132458639373) (lf 8255135803) (lf 12885426200)) (node (node (lf 1482917) (lf 111060607123476) (lf 1482917) (lf 1482917)) (lf 135804250415315) (lf 3293449) (lf 1008918473160097820))) (node (node (node (lf 13355901063) (lf 7379508373079091216430) (lf 13355901063) (lf 13355901063)) (node (lf 1396180759362289702) (lf 1605700) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 123709890961569) (lf 3162451)) (node (node (lf 9731940489) (lf 7231790284410349322248) (lf 9731940489) (lf 9731940489)) (node (lf 118211393151111) (lf 129755660517446) (lf 118211393151111) (lf 118211393151111)) (lf 70926084186217) (lf 16643981379)) (node (node (lf 51129505521677) (lf 108861046964236) (lf 51129505521677) (lf 51129505521677)) (lf 1504262753983479822) (lf 16443613405) (lf 1008908577555300376)) (node (node (lf 10994736874783047434250) (lf 91270471270436) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 48934106603545) (lf 3408153) (lf 136351119769646))) (node (node (node (lf 1138699) (lf 981883680853753908) (lf 1138699) (lf 1138699)) (node (lf 103916399648939) (lf 1900648) (lf 103916399648939) (lf 103916399648939)) (lf 2007237) (lf 3440993)) (node (node (lf 14161240211) (lf 115457848393736) (lf 14161240211) (lf 14161240211)) (node (lf 119310502125765) (lf 134154915053656) (lf 119310502125765) (lf 119310502125765)) (lf 13724918087124272185396) (lf 102264245534736)) (node (node (lf 188431) (lf 7969732111551181389844) (lf 188431) (lf 188431)) (lf 102158438020455122562727954) (lf 2105595) (lf 1008923970718318616)) (node (node (lf 1581231) (lf 111061680865316) (lf 1581231) (lf 1581231)) (lf 66526426767385) (lf 3195173) (lf 123157516910646))))) (node (node (node (node (node (lf 155655) (lf 113262180548666) (lf 155655) (lf 155655)) (node (lf 1581201) (lf 129753378816036) (lf 1581201) (lf 1581201)) (lf 1117015867454570696) (lf 3162407)) (node (node (lf 5033517067) (lf 8855446060660679245876) (lf 5033517067) (lf 5033517067)) (node (lf 1126003273486450858) (lf 127557442535506) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7986815079) (lf 3162467)) (node (node (lf 46731190542357) (lf 103363220307976) (lf 46731190542357) (lf 46731190542357)) (node (lf 128107668906181) (lf 134156257230956) (lf 128107668906181) (lf 128107668906181)) (lf 16712114357) (lf 9664364560)) (node (node (lf 1269911) (lf 6936777493816350752788) (lf 1269911) (lf 1269911)) (lf 14631461010) (lf 2023663) (lf 12080021532))) (node (node (node (lf 2483134469) (lf 117661166649416) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834789) (lf 115460130095146) (lf 33538661834789) (lf 33538661834789)) (lf 138003407855771) (lf 3424567)) (node (node (lf 9887797112474035109892) (lf 963880277192114248) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 175930450911292) (lf 120958896275516) (lf 175930450911292) (lf 175930450911292)) (lf 136905372803273) (lf 3506545)) (node (node (lf 14429642899) (lf 9002956938666584981512) (lf 14429642899) (lf 14429642899)) (lf 113263389532298) (lf 13872528070710259515480) (lf 98959536390168)) (node (node (lf 15100813457) (lf 9002857866071852417044) (lf 15100813457) (lf 15100813457)) (lf 64327403610133) (lf 17248821441) (lf 98961684070428))) (node (node (node (lf 1543577607) (lf 16107044948) (lf 1543577607) (lf 1543577607)) (node (lf 103915996881045) (lf 134152364916786) (lf 103915996881045) (lf 103915996881045)) (lf 123709890977997) (lf 3162439)) (node (node (lf 13892706443) (lf 6051162634893771505672) (lf 13892706443) (lf 13892706443)) (node (lf 13490495621) (lf 9002956971651933814852) (lf 13490495621) (lf 13490495621)) (lf 1941709) (lf 3383707)) (node (node (lf 6107144219) (lf 103363488743436) (lf 6107144219) (lf 6107144219)) (lf 121509793849485) (lf 16846332125) (lf 15033171992)) (node (node (lf 12282355879) (lf 127553281785876) (lf 12282355879) (lf 12282355879)) (lf 135804116164807) (lf 3293453) (lf 1117024657037197340))) (node (node (node (lf 40133852209159) (lf 7379562419573154644020) (lf 40133852209159) (lf 40133852209159)) (node (lf 135801968418967) (lf 129755526299716) (lf 135801968418967) (lf 135801968418967)) (lf 876647) (lf 3359063)) (node (node (lf 1812111379) (lf 8559955857719852957704) (lf 1812111379) (lf 1812111379)) (node (lf 1646665) (lf 120959835799626) (lf 1646665) (lf 1646665)) (lf 1657395039200706664) (lf 864770297587499024)) (node (node (lf 85835946946058649289785356) (lf 120955675049996) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 130855776895174) (lf 1153058959936815292) (lf 1116998268757737496)) (node (node (lf 102266259726474) (lf 8560090981101837107236) (lf 102266259726474) (lf 102266259726474)) (lf 48934106505241) (lf 3391773) (lf 12080283700)))) (node (node (node (node (lf 1138821) (lf 109964048269376) (lf 1138821) (lf 1138821)) (node (lf 1466419) (lf 1359910) (lf 1466419) (lf 1466419)) (lf 1117015867454570696) (lf 3162411)) (node (node (lf 13624254603) (lf 8855355989767643299894) (lf 13624254603) (lf 13624254603)) (node (lf 1548349) (lf 134154915053656) (lf 1548349) (lf 1548349)) (lf 1908841) (lf 3178857)) (node (node (lf 83418980840616371454885892) (lf 7969876220142187741192) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1044945627757707400) (lf 9003002018643323879512) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 8121147447) (lf 131951059927056)) (node (node (lf 1318945) (lf 107762072190996) (lf 1318945) (lf 1318945)) (lf 48933972369429) (lf 8658034753) (lf 13422362652))) (node (node (node (lf 4630814725) (lf 136352864600136) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412517) (lf 129753781469226) (lf 64324987412517) (lf 64324987412517)) (lf 1126020317460381850) (lf 3375425)) (node (node (lf 79174300680324) (lf 9150548940839411433544) (lf 79174300680324) (lf 79174300680324)) (node (lf 12953559201) (lf 9002983988851651575868) (lf 12953559201) (lf 12953559201)) (lf 8255283307) (lf 3309941)) (node (node (lf 963870385950048390) (lf 6051198665889813790732) (lf 963870385950048390) (lf 963870385950048390)) (lf 51132458688581) (lf 136905775456473) (lf 5637373976)) (node (node (lf 319523) (lf 7969876226739257507860) (lf 319523) (lf 319523)) (lf 64327135043605) (lf 3219847) (lf 900825483422728220))) (node (node (node (lf 4765048839) (lf 136353804124246) (lf 4765048839) (lf 4765048839)) (node (lf 1098981675319574692) (lf 1540156) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 123160135155916) (lf 3293515)) (node (node (lf 1224988445433233416) (lf 7453115184498247565320) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 47834058006599) (lf 9003002007648207601732) (lf 47834058006599) (lf 47834058006599)) (lf 7449731119) (lf 13422362691)) (node (node (lf 14698111123) (lf 120955675049996) (lf 14698111123) (lf 14698111123)) (lf 1062970472097464516) (lf 16846135485) (lf 837768490630152216)) (node (node (lf 1368201) (lf 8117513229723985657876) (lf 1368201) (lf 1368201)) (lf 1108004270019068054) (lf 3457297) (lf 109962840309806))) (node (node (node (lf 9740205143286557491204) (lf 900818887158333492) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 135252212498582) (lf 1654858) (lf 135252212498582) (lf 135252212498582)) (lf 13060808272824844697634) (lf 3490135)) (node (node (lf 10134659219) (lf 90169080578056) (lf 10134659219) (lf 10134659219)) (node (lf 57730333745223) (lf 120960372670546) (lf 57730333745223) (lf 57730333745223)) (lf 7852679219) (lf 810727101253779472)) (node (node (lf 85837127663780156267462668) (lf 9002956940865608237068) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1071970524325265550) (lf 1153055660864929980) (lf 1008916274136809496)) (node (node (lf 11745452199) (lf 115459727441956) (lf 11745452199) (lf 11745452199)) (lf 53332287332377) (lf 3359007) (lf 131953475846196)))) (node (node (node (node (lf 1204363) (lf 117660629778496) (lf 1204363) (lf 1204363)) (node (lf 102816619602099) (lf 134151559610406) (lf 102816619602099) (lf 102816619602099)) (lf 12765696388745191374922) (lf 3440943)) (node (node (lf 13624369291) (lf 9150485886046581620800) (lf 13624369291) (lf 13624369291)) (node (lf 35738221977629) (lf 134155988795496) (lf 35738221977629) (lf 35738221977629)) (lf 1621357445551800392) (lf 3195245)) (node (node (lf 98966046916740) (lf 9002902895471056437256) (lf 98966046916740) (lf 98966046916740)) (lf 50033081294923) (lf 16712130775) (lf 7527082309176361648144)) (node (node (lf 6509830173) (lf 118757188632596) (lf 6509830173) (lf 6509830173)) (lf 64327135158341) (lf 2105593) (lf 14362001436))) (node (node (node (lf 10000375941) (lf 123158993305676) (lf 10000375941) (lf 10000375941)) (node (lf 64325524299797) (lf 9002857882564526833714) (lf 64325524299797) (lf 64325524299797)) (lf 53332555816989) (lf 3506497)) (node (node (lf 112159649513604) (lf 9150666036628746534988) (lf 112159649513604) (lf 112159649513604)) (node (lf 614467) (lf 115461874925636) (lf 614467) (lf 614467)) (lf 1941613) (lf 3424633)) (node (node (lf 84628054144109948558278664) (lf 7748299120674179547148) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 51132458688525) (lf 1153058410315186392) (lf 12080021528)) (node (node (lf 160532187619362) (lf 9002893894868871446548) (lf 160532187619362) (lf 160532187619362)) (lf 12618104419557713788950) (lf 3178761) (lf 1117002666804314140))) (node (node (node (lf 11208351879) (lf 131956428636256) (lf 11208351879) (lf 11208351879)) (node (lf 1499191) (lf 129754989428796) (lf 1499191) (lf 1499191)) (lf 1585337444088905760) (lf 3457359)) (node (node (lf 9731956877) (lf 8707493781512778776584) (lf 9731956877) (lf 9731956877)) (node (lf 98531217821732469624815622) (lf 115462009143366) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 131957436039342) (lf 688163)) (node (node (lf 981886983751221386) (lf 107761535320076) (lf 981886983751221386) (lf 981886983751221386)) (lf 1062970472097415308) (lf 17248919773) (lf 98961684070424)) (node (node (lf 1908873) (lf 9002983966861419020308) (lf 1908873) (lf 1908873)) (lf 53332287348821) (lf 3293461) (lf 117659421818926))) (node (node (node (lf 13490004101) (lf 8043699249423435006004) (lf 13490004101) (lf 13490004101)) (node (lf 32439015923739) (lf 1720402) (lf 32439015923739) (lf 32439015923739)) (lf 2007277) (lf 3318163)) (node (node (lf 12013723795) (lf 97865662087176) (lf 12013723795) (lf 12013723795)) (node (lf 48933166948361) (lf 120960775323736) (lf 48933166948361) (lf 48933166948361)) (lf 66528305913909) (lf 95667175669776)) (node (node (lf 270351) (lf 6936714443421567451156) (lf 270351) (lf 270351)) (lf 102158438020456222141603906) (lf 1007735) (lf 123151745450008)) (node (node (lf 131403384971431) (lf 103365099356196) (lf 131403384971431) (lf 131403384971431)) (lf 66526963769417) (lf 3490079) (lf 112162400469046)))) (node (node (node (node (lf 1409359877) (lf 136352327729216) (lf 1409359877) (lf 1409359877)) (node (lf 100067639189650) (lf 107763548586026) (lf 100067639189650) (lf 100067639189650)) (lf 121510733439179) (lf 3391797)) (node (node (lf 42332338626571) (lf 918844280784126024) (lf 42332338626571) (lf 42332338626571)) (node (lf 12953559221) (lf 9002893916859104002108) (lf 12953559221) (lf 12953559221)) (lf 1974505) (lf 3375473)) (node (node (lf 3691192343) (lf 118756383326216) (lf 3691192343) (lf 3691192343)) (lf 120410416455883) (lf 2039929) (lf 900799095949033488)) (node (node (lf 4362346513) (lf 134150351650836) (lf 4362346513) (lf 4362346513)) (lf 64327672078421) (lf 17249018097) (lf 16643981340))) (node (node (node (lf 13221666949) (lf 131955220676686) (lf 13221666949) (lf 13221666949)) (node (lf 134702859460787) (lf 9002920932959310135346) (lf 134702859460787) (lf 134702859460787)) (lf 53332555767885) (lf 3227973)) (node (node (lf 5301985295) (lf 1117015860944044116) (lf 5301985295) (lf 5301985295)) (node (lf 11953832472922519257092) (lf 129755526299716) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 200118431989836) (lf 3187075)) (node (node (lf 10330573015638421438472) (lf 7231862344203410636812) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 59928551661581) (lf 2056411) (lf 13422362648)) (node (node (lf 1351813) (lf 8560199058696801173524) (lf 1351813) (lf 1351813)) (lf 119311441748119) (lf 3326217) (lf 119852807913500))) (node (node (node (lf 13356032135) (lf 8264952088618760306734) (lf 13356032135) (lf 13356032135)) (node (lf 1396180759362289686) (lf 115461874925636) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 140752589652184) (lf 3277139)) (node (node (lf 10805715085) (lf 7305577260705321746440) (lf 10805715085) (lf 10805715085)) (node (lf 117661570236615) (lf 134153707094086) (lf 117661570236615) (lf 117661570236615)) (lf 13577380161132323242088) (lf 109956800512035)) (node (node (lf 33537050976269) (lf 7748524300655548481548) (lf 33537050976269) (lf 33537050976269)) (lf 1504262753983447054) (lf 16443613373) (lf 900825483422728216)) (node (node (lf 10994736881380117200906) (lf 93469494558756) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 53332287348809) (lf 3424537) (lf 102266661453876))) (node (node (node (lf 2885787659) (lf 1008905279020630068) (lf 2885787659) (lf 2885787659)) (node (lf 103916399648923) (lf 1933420) (lf 103916399648923) (lf 103916399648923)) (lf 2007205) (lf 3473761)) (node (node (lf 14161436819) (lf 120955406614536) (lf 14161436819) (lf 14161436819)) (node (lf 128106595147973) (lf 129757136912476) (lf 128106595147973) (lf 128106595147973)) (lf 1675403390463148084) (lf 105562780467216)) (node (node (lf 1288047087359016974) (lf 9002749779680795328532) (lf 1288047087359016974) (lf 1288047087359016974)) (lf 102158438020456222074355730) (lf 2105591) (lf 1117010363385823256)) (node (node (lf 1433745) (lf 115459727441956) (lf 1433745) (lf 1433745)) (lf 123709622509769) (lf 3227941) (lf 131953610063926))))))
set_option maxRecDepth 524288 in
private def p19048 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69c23144e782aa150c21644e189ce15d42704bdf832a2f762c982aa97b7174431b4bd98b2a0aaa5ebc6810c352d962ca8b6505552f5605e835c97a72c940694bd18d1a13925e7c08f016d2e9629f842c8d5318e43544b9196e211625c3c5e30c6d2e0e22b8b718d021a9a364c6c901a52dae5e58b69964e034a5adc5b30cf101460288053031915ee0bf857a968b034427186c98ba61aa2363c4d109d11b1616c83d08d8702f406946bf81fe088235cc037015d18fe159863e8a4b0fb429246b385e62e42356c02116b51a964e68ba48c23163430840a9804a02a2351cb6b16d11a760118b868d2306b45c1468385662dc233bc2b50d2119660158b4481b700c406d41df8362077a0eec1b103b918ee0cf8b1e85a30ad416842d7856a0b5a0e2c1af0389070e0d781c286370adc18d41b7835a06da0ddc1ad037508560d98214857f0acc15f42c385660b0a1bdc2b906f50b4e15a82d285ab0ad416a437785720dda1bfc2b906fd0de615c83788be718ec2f946398c7618e22e9c63b0ba505fe341817e8bd71a0c2f5462d8d0619622e8c6830ba1178e34185e28c0b18b430245c98c5a17222dfc62d0b7d002e33b800a8b8f19dc2e346618cee1982346c6a50d45195e35286568c331a9430c46218d721882335c6b90cd519ce36186728ccb1b0c332461f8d86187a344c6c70d1116ce36385b28ce31b1c33846678d8e199a329c6c70ca5189636386248d171a74356464d8d6619322e2c6b30b8917e635f85f88b531afc2d4465d8d7e19722bdc6c90af51a26362857a88df1a2c23746878d1211ba2fcc68708dd17de346846e82ff17dc0bf45f58bea05fa2f9c5f902fd17be2f9817e8b6717bc0bf400b8b66002a2d6c5ad001516a62d4800a979b0d5c194431d856e0c7218cc2b706310df615c837c96270e945894bbd83462ef25e5c1a116f52d862ca8b60810f12d40434b5d856a2d725e4c139178f19f42efc6b90bbd17c62f8817e8cdf1a0c33746278d72189a02bc05703192f1616086af8c861aba5e1c15302312f0602f82e4977f15041114835906a2ea2160c2b305812ef62ca8454939b27341c683a7074626b24e6c9cd07360e5c4d749cd939a0ebc5614bbb88822e725dcc19505262ede0a2816a976b0e6c5624bb38b1a0fb42208ba90bdb065c342816b0c7617b25cec1a317392ec61b9841a975f15041434bad87ea0fb41ed877c8a4b16343088525175719f435bc6b90d6d2ea60cb844108a92e9e0f781e0974b26dc566838f158d2e8e4ec8acf07322c325d0c57f0b0615925cfc0ff07092e762ca845516c60aaa5cdc14706e610625ccc0f5070d084e0d98212972f03d41c24b958a820a225c9c59d05612e46244804b093201bc349c6930b7b19dc2de4b8f817607b25c6c54105152e2e04c81e4971306c403f81de915b0ff445648b187d20f8c1f388b0970f0be41604b85807a0442043c1b1010e077a321c6770c852e0e075802b04720e6c5a28b818baa04322ebc6770bad176631685d896ff040c1284615821605aa308c3ed08a9173e061836a8a23169c0d482b083b7169c23141418342164426680bb04e619e433f86c70d4a17bc30a86c50b9e1a8c5be81ed01a2034c27184e503b6122c024807f003a12cc0ef86130c2219dc35985b30d12182c005846f038a048c288817f0af6050429d828a96fb133405d81ea96f7164422b4b79896606c403f8b5103ba183c2fd4b758b4e2dd25bbc1fb0126032c193461d8d7e18725bac1a908c92dce06180e28a7314e431e4b7180460afa5b7cab9067e25925b6c62f157f1b1c30a48358cf6179e36185e6817310dc41a40b5816a003c05c4ab596de2afc5b68ab496df2dbc199833112d12dbe575833f12c105ee0bd80d096db0ce419889569637032c58d4923811e0ca2468c90b12460cfc4684b6b96d62afc19e896896d70cec1a0895696d3259c57f833f15752d9e0d18b6116cb115c5b1c6370d031a0c3404b6183460ab25afc0ff043d2d76246804f05ad2d6e0dc86c180da16e62fe85398d8216e229ac5390afe14d25acc5990ac92d5e34c85fe8bb7199c36385da96ab0d0425f4b53875a13fa5a8c1ad004e06ea5a7c4b109792d3601880dd01652d2e25984bc8c7f0afc25f863f0d331acc34c40db81b602ba2dac6430b6a2d2630181b88b6316c435684fe968f146c096826c968b08e40dd4b438a3604b41e74b41832e05fc22a85ef0d8e19e22eac6010d3a1752054c161068202a259fc52b0d77178c34186ba823314fc21541158232004408a4b3d89620cd425f4b3b81320c9a59cc467092d2cde04681ef03c52cd607880ef03192c6e26a836a8adf13541b7456d8ada15f42b7464b848a2c6a324c6770c91191e35f864a8b5716ac323460f8d7e183a08bc017022d197e2d8865e8d23122416a45af8b5e1a42327c64f0c25182636086089667008400e8940966303cc08b464f8b6a193a597c1d514f9181e35f8606965b122c24c4b2b8a1a0ee2594c0f5022d2c9e33f8b258d4a173a591c12702560062590c129024a006258fc0bb01a52c761f783ed07ae1dfa58dc0f3043d29c658d8a63066629c258dc337067a296a58cc3a907222a2a0dcc1ad03712c5e51989ed044e293a58ac037022d2c4e1c5839d139d231e4638b13003a00844974b13918e236401388c4918f007c012802b118d) (ReplayFast.packedGroup 6 0x236c00389348143122c02481c2800f27244bd89cb037217fc34c85fb035a0ae42768007137a12c419c85f9097a124c44f400789da06e42fd865d0b560ca4193841306b20df41bb800707660b8c05089b886df08bc4c4431b810212c418d40678036003c006836f00ce23bc27680eb057206b411c83cb11ae18241bd837d0766104c1718329119a233c24484b10b6211ba304c2391912198a1e5c23909da324c5a8406780ce0f2a16ac48905e6012c16a406793da03ac15c81ad0472019c0dd43cb89da0f2c64f893c8bb315042b345ad8916310a1e5c23912790dbe1b7896a86ff1224179849886df0dbc58343798c1216b21b7c925141203ac00d800f001a0ae40d681b90bf6180c323865d0b7a019c112822d04660dbc002804b14da0b84171835907660dec1bc846b08260ca453a831b86720c6a1b7c65d0b56006c008800f001a0ae42d4807f01020dbc110837f05e60f2c17183b306f2104c1948a748797288413e8aa086ff227c04f806c86df003c0068a3f06520c9c209835906f20ecc1718a3d01430bcc33b40678c06175c08680a100ce2092050c0a110610b4600d8011001e00344e382d1160a13b41b78a0b035a08e4649865886df2814169c4ed01d606b411c86590bf6180432e868b06f613f41d9851f08190b461ea837105a20b8c1d98b4305a625cc46a813506dd0b4e075837f026a0b4a1bfc0eb06de28341bf8b8116a10dfe112822d043e29221b7c0eb09da0dec33185d9021a08941188239043e279a168c2d113f62b8448a81350d210b4607583b505a20bc4169c92d11e613b40d6837b191e1962168c3b507aa0dc436f889f114e1dac09a892b125a23cc46a833905a2180c32c42d1876a0f2c1e6858703160b44193876b137e04d448d42d18cc219241ac836f05a60b44194800708d2104c1bf4cdb8a12159a66cc09701320a2a62dc51b18b5335e16f82e500aa0c4a66ac41f1731334e2ca845699a300bc0dd4ccf89de06ec109861d0bf530ae0ca8c2a999b13bc27f45d58baa043a665c02f0371079e2da82c280fb01f40f34cc98c721af2663c58f0a4e1af431c82ac998b163c1564cc3806e330607a8112997f181c0e14c8b8062322a058c011002e02c265ec011002e02da65dcc890d6132e627684fe996f0d244914cb589662d52659c41506392d5e5ab84bc99630bcc6504caf99321a6a656c489092d184e30985c718e932ae01182c10a7201b2654c6270bdd19b628285308caf195c3364ca781e6088a652c6bb0271328e20f83809943012c0374c9f992606ea25cc4b90bf1327603f80a4993716bc24b4c998c0a06e2635cc6b16a531263128c48992f094c2b0824c992b304c0dd4c938b621802648c1d1062116e62dc81b8814317ec30185a90bae02840874c8f8cc2180a646c05f0395322e03d80130161322630281ba990f18140db4c85985205aa641c6030b8e029a640c3bb18ff01541714c7d8c52178c09c4c7b8c021a2c27d4c7981fe088a63bc699097d12ee34c84ba8b8b17140524c7580fe029a639c275171312cc5c445c58b8a17fa638c2f30912012c16b45d58baa06ea637c3bb172d31b61dd830305c531ae345860098d3133427148b187d222c2633c6250c5d31964c98a81047227b20b6c0a3032605b2631c4cd09c9305e05f8c16987b068405e8c3d08b110ae0aa8543085530c62cd8c3097b72f6c15641db8352076a630c1a708c9317e31c8b60984f068461348b983421162458c1210a1a0eda2fbc6050bed08665908019043209b2456c11f0a1e09823bec3e907ea22e23b7c8ad0f061dbc1f2877c915b22c445688c098bb216441583fd0e8d3166629877b07d61dc23bfcc5907f21dfa62dc12d07a5316662c88af07f61db262cc3e107c61dc23bfc3f707be1dfa62bc50d0a4d1fee08f81210ff5301e08f8c0681f303f407c818c98ab0fe41f788aa98a70fdc1f6876a911b047c090888c98a31d0c2208724980f16340ce83fb180d308e0358c22989f071c0fd4c4d89aa032c1b64c4b8d5e13e25ecc08d03c514f60d18bd8829714f40a54c498c5e0ab234fc6890d3d2fae0c985d10bd62faa623cb2701a1308661080d0988b00c40574b5b87c604845ad8458988701240e24c4180d604f261fc03300f530f61ae8c3b8cae19fa61cc12d07a130de18f857d0b0210b40c4836a955f077c024800b0c2518f62d7863c953b02640f149a5955e26941d78a9c986b00d41654c338bbe18cc1564be58a7e2f92618c44d08c530be0c082b0985b041c0b44c2b855605b4614c5eb0c6d309e05e80d0984b2ff41604c23823e04f2610cb250be91a7e34f84e297ff2ffc0694c1f8afe160c2b54c1d897e17262e4869a9837166c2a0856a98330c5c60bc4cf06b9305626781ea98271264608c5af0bf9303e31b868108b1303629f84490ad52d1605d84cd1689302e03580d28b8716bc2e14b6583462d92604c1a3051e2d925c8cb9109c5301e22c8bc7027930162d78696980700ec1654c018b3611342ba4bff8bbe17325fec6050c892fee593845897f32afc2e54bf785522e1c09e4bf5817e0d7a5f9c543085d2fc6083813897ab132c5ea4bef817a0d7c17984e497db00dc05845f18ce21792134c5e70be1052e0a5841c8437086c1344beb82f605b25f4c12102792f9e0c480e297cb0c7c2164be396a22f865ab84be8aeb)) (q (ReplayFast.packedGroup 6 0x337e01b8c07816e005c089466f8cde18da5d9c1210a1a2eca029c053025d2ece1fa8d269117301c44546b5820e2eca308c11f0a1e337a12fc25f0c52189434085e30d6a184409c83ad0a4d335e66b830a87d70fbc1f5873e9a5b18b431b4d2b8536203267dc677089d05ae0c882a90c6618dc2ef85eb02d5329608f850f194933ae0c183ce85230a443c382930fbd0a4614b82910f15213e0a881e28bdf33ac2f7452d8a5a1d2c67d88588a5b14b442788449a53051414a8614978f1014630416b82d604e209bcbc7026d2dbe59a81128d771aec58e43f187e220bc3a583f310910fc61f883fd07ea20921f8c73f07e21d0a546cb6f1519349e08484f71949349601b8112979312b429b484f8a5a33ec3a143e587de06740838bc917510f6642783e507b22122427c84307e2213a691c3f9108934862f687370e86042c392452d87ea0fb43a345298a5a15cc2944d1f8122078a68ec385085d346e57c8ab905d62b6250fc19d023e287a5fbc12117ed346653e8a6b05d62972652cca50a4d345e2c684589a2b028c3c74a1f9792114a440c217168d1f0e51682f9143d06a60d48c308f5b158c0ed46a18f861a843d647c3820a041c44046a182121f0a2f6c5ed0d421e1a2f6c105020e1f9a22bc5ed08ad0dbe1b78a0912f608c44f244df892a137a689c105027134462c085870a61343e14d829f044134361b983b69a070ff40908d029a17085c3304271842e19840c382709a13047c12f4429885a10a40a783849a0f110c45b4d05970e2c72681c2cf165534062c8845899ff047c09c4c37892a30da67ec449085930de1fb8c36858700bc161489787f20fec44b4c378b2230dc22c4cfb87de0fec4244071804201c267cc2d909ad33de07d818c99eb030c045808f169231641b44cf382aa05341c34cf180422eac179804b0d8133be096826e99b7100429b4cbf997e17ea64ec01500f512ee1fc88b882e700bc0b943d1897617fa13fc18307a105e652e88fb05da29aa0bac0fb04fd03e607c838682e716d45c24171804e0b4464e416f82de05cc0b8413f8b0a160466d413b827e05d409d416b82f205aa676c23919d133ae313825e99d30ebc4954903952a240c17c8a6697ef066c5fb4ce7811602ba49ec58d12793396225856499c705541464b3f8a1e2cfc5d64c9f8b1e066c64f492d855233242954917922e24b4175891098b301741e182e284ff09fc1104bd197a23162670c19d07f6143c08f858d08b219f466fc5df0c4e1adc12f81390462149a66ec5850b0211342b2457b8a1e047c2bd4ccf8b1a06741fd8458922b003448a4b5d8c1a19245ae4cb386720d7229ec1a30a79308e0078c22993f22b463382a891db16042c38507094614c216bc5ab05ad137e2c584de8d7b007c47642618d6a1af4312863904c205d41544c5583363152649cbc908b1323e16783b89913042409c4167827205e40b34c5587f614f2623c44910a514f62ca8c0f0a791a4e349806c988b005c057493d87ee24f422c4c39838e09ba350c1090f291a0e287852a8a73008c03685390d05137e28784df0a561adc3504c378cfe1a3426f4c23802601ea60cc0f7043d305602a82e08c1303ec10f42bf8c120afa5fdc10f0012029a5adc19d16b52d8e0cf8b6297df08bc6674bad8332308a3c1cbad0f0529d60d08a7497cf03746224be5853e1e325e8c3fb18a92ef605f8c18973710ec5cd4b6782522d9a5d5c02103711a762258be485670acc34e4659835a19625c2c02f057d2e0625981dc96e3107c1944b6d8a3630e212fc50f04bd016602c818c96cf07241374b63854a2db45c7490992122d8c5b382f315792d8e5b1890a92132dc45b1890896e32d9c55841c38916070a1b7c36f045a08e4523436f86de272a5b3c2f905da2b6a5b1c92105d6244a5a4c0c303192c760cd81388f6306540cf819b0dc11d863d88b1d10d604143b04b1d8216041c3a847b18e521e8c08487b091830dcc21d89ce8f072c743c18b1d07ba2302550c4cb017a18dc31a85d10c5a1a345f780d2888f111c18f8c3708c606040c2842d0b0a0daa53ac0bb188e2f2a536c59516cd169e05e84cb06bd11860d485a708c1292604b8425065124ae017892a811b02340f24a3f8b0216142b24a3d832e05aa2eac02b0ba928861cd84fc941b005c00781129417122c24b49fb834616541568b631779279e05e81a117f6034a4dfc027037125ce0798245044124f65d5852a8efb0fec3be492b85862ff4668491b81320caa48ac013015d23ce009832a91df09f415041e7805e079a46bc0bf182923560cb88cd08ad233e2dc82ac919b2dc4272489f8b260a9a2dccbd10c6901c62dc80708dbf03cc5c2469181ea0e0a320c4ef0b630b042d886408cef150c0aa828a8cc7017c1714661853a2e5231ec59f0a6d182631e84968ab703e41c2437b83022f9a086c5d70cc204341f4837a866f020419b8cb285a3171c5a442c78b0e13a2020cc110371001e01d8035008200fc23e847905920b1c23a8007001a003c00d82d107362a02249c55b0b110dde040833901490b464e388e1126a0b444e5897b137a0ca419381b90bf616ac1ac82d507260e341bb89b88797104428b840886ef0b8c1b18361138a270c212842307860f040c6858908ba165c20842d1939225ec19c84b100cf2f840dc40078036003c00682d100ce) (ReplayFast.packedGroup 6 0x200c48f8c01111202ac19680cd027e273a0fbc4df0b0a16040fb85090ac907de10581ff0156137c05b88030c120b140fb830c8c1306f405b8803123e300444481ff0156137c05b8803065a033430483430f65226602486c08f6708944b28afb0f66226409fc13f03c11ece0b887b3003a23c244cc9e111da2892304c32d019a0d4c54e89ce83ef230c26b40ad83ee078a055c0b7015a02ac26f858703fe082c06b860903a2229c0e5805f11321df248fc5810b0e341a304c4df016e02ac05680dd01ae037c2c28581123e075430484730ac91b0601086c1037526361b084d68c13247c2c38609053a229c6648b6f192d247e0de81d891db12c45f1480391da200a461c36106a5200e05b8c01100601e4208489b8056237244cc34506d2135a401c0b71802104425280b7180210440ff820b058a314a3d9c4b300fe3074052477d837a14a6284848284d709ac40743d987b214a2398cd490f6502de47680b68b73164446642a78b2616e45ef426b8f1e0a4c40140b7816e030c0abc1ff0416135a05bc20b040e137c05b81cf00ea01e406e81d70e62055c44d84111131055e6a485850b02161c2088889059604fc3be828f02ae18dc340891f0aca13cc11f826b118620ac42c86a3054d230e44488c2923f0a3c4448431173a2634415477d8b0a16042b584310ef9201640287908e6302dc07081d300f201d40e785810b0e31842318b6f081a33bc398891f0ac233241294a298b2605ae083816a923f3324126473189be04fe14e813e8d6b346441040b78416081c05b891f051e0a74398881b053a0a3c35a47319a92055c31b86810e622e445148443087e1e52514c59508b228a4220883b18aa1dca5c8c8370f361114422473196ca055c31b8d490f3614b439888588d6b1cf45f28815103e20040a286b48e631d1c42281070e612d2641d83fb0e8128f60cd8766923f137c09f47b3923e1eca514c7bd0f720fbc3964805852620124e7c965145205c4500477d939e1df455249cf94da1e6a3beca6d0ef91dc62c78bad055902de05b820b03fe137c2c081a718c2038c2318449027e158426b892306d20bf418187709157334c3ce40b7816e1db444488aa9137226c40f498d89920a3c5ce81570c6a2164346858f111e215a457cd01092a2332455c0b70eda2d9a447c49509c91dc60de84828edb069c07145298eda1dc445583dd115d0a9e2c782a70c661adc2948527092a143c44740b7816e2276208888914f1226640f8899101d226e61b875f186e0fdc3b14899903a125457c41579a922d244c640b783fe037c10584df0a121604231844918c216142b3829d09ae248c67a8369016e31640088156912f273c1cb89b0912b051c21b8a3c91132f4462e47678b260ab212ec50f04b91d966078b608ebb03cc08944df898e082c476875d03fe081c25b84c909be1d9403c84b708e213243b2847918a51d963b2881f1036247c2c68b911039137e26f820b08e214240ff84d7037a16040d38463112e2dcc2b18d5289bf082c238847911da07fc0de875d040e12dc264889500c601e444b84df0ecb222461b87290ec6065c3b244df89be1d9c44e889b033a222e2c88b9089bf137c48f87650b1a2e44445489781c207fc10584d7018614240de858108c6158c6a8489583b2072c02f830f1212203a444c767112e226a26fc8991112137c44a4c3787f60ff444a47658eca30dc3af4c2d832230b245dc5810b0e19b23bdc8bb07c61dea683c5050a65334e149880c8efb0a4c40543e18efa0f823aec4c70eb9314e187831319f2102a1f0c3e10eed103e2078a78909f2ebc4278b948e63163c0b587308f8f060c0c580e28ebb082c4768d4f040e12dc2648d490eba1f1c4c648c38b2a11623e3c6350d1a314c461859509c6341c3e3498d9a922632629c6370c6a1a043468cd311873534461498d855a164c42d475d9a9e07fc10584d708e211e4476875d00f226323aecd4f18a51cc634085eb08aa1d745dc873098a723b42088c5314f11da61fd8768931b0c3c4c683129aa709540ec824f006e098c04480b698a731741fd8c529a9f082c0ff8581034e30040de84d70a12030c23185631aa2353c5b94d5180ea2dbc12a4d4f837a337c12a4d4d8b26138a6a5c73f020e20926a4c91f033606543984cc981ee088a304c5850b0211c4239856686670ccc5374287851618241434bad999214a252bc3fd1759013e02781c4949b292c52b83311499315e6648c569a8f08cc4e546f1833606443784d4594fa148c540405b81ee006202bc05b00ae072a6a1c0ff070d350622485649a7f2b0456f82ed124934be10b8d2f051109fe13f8464925b143c4964d3d806201ea69dc18108c5018616e806082cf064408281669a730b6c0304d37830609ba69acc11036d33de1758cac81ef03dc67b4d33952a254419f8a6496cf104453c4b498b1e0aa256cc479061d096e08f825a94630eec187498d85b2102a496c58f1259016e02d81ca923f068c0cb819d0e51229e5b382188ee30fd41f488a68edb1dac3b683db0ee1224648f8ab905da2b623bfc91f15720be457c463194b226341188a3082af055c5a4461f8c3e18c23b7c77f0edd1ece3b181910f65218e0a381451121022e28688628113022c044818c8eeb02540c643e187c21dd2698c73102161d62697c18704d9349e0068013016d))) (q (q (ReplayFast.packedGroup 6 0x1d9a6d4c19b19de2c726d3cd250cc12ffe620806b17fd36962208d289b471464336c5970cd92fe631d8bf9171d36862c28568979316842028bc884bf06742c6850f023e097a0d2c1a50561367e28785269b3b102c53c494f94e2253a59fc58b092a2cfa0b5c58f02d5366e226834e992706746494b6983422da26ccc4cd07ed365e16a8b2a9a2f0e3c5624c85871226b2545cd1707460e2c5454c17990a305a6cac0a314e917de0d684b10bee06ea198c4b1066212f2683c5971a0d013e246804e93af275c1cc8b0a9b2714c46c8c5830acd2e761ea8b9c9b1f06840684d8d8b3e12a4298498b944e0e644c14987930e262a587c1a109c522be1988ae687ef0fdc45749e9880a05624bfcb0915920e5c587456f819615ba07dc2210d7e03ec08c497592ea08d44c5497593d225fc115897493d308a411b89e8950f155c2a585889337266c5328399150d362e55c8afd075e270a3b4c76913951efe21a8443087e1efa6c1c51718fd326e2688c148e671a84399810b0eb52d265a48836953f03fc5a149a7866229ba2dac02f0b6926962fe8467193516d62da82c09343269454f89a10746269a54fc3a5074e2a7a062c0c5012e06322ecc59d0bb1345e52f838d14d12c464db839f1361276e58889d50746276a588c3a5075e2c42052c0810149030606180c1064d085627782149a2b00a415fc48b057d05662cd844d08bd043e0ac80e7021d04361c7810c995f13441724007800e0b2a654c5a10802318232bc1a11a2d0ede28683e90242132c05e835d0cae0eda5c4c41f1a85184e3098b8898e70b646b6437580960ae42d585a906ea31c262ecb4703952d1668a87008847108c194465d88460c8a1bec65d06f928de20f8386930f08bc11a8239130d262e4c5822d046628da4c5c9a7044e262a4cec11f1952342231ac19301462d120bbccaf1aed035663982270c1e17ec5a840cf819e05dc06a452b8b1618cc31a86b70d1a31742954665823e17ca1d8c4550762199433d4775880a2dd2048c0910ee911661fc8458919b13342c888cd1171200e4ce839914cd1986330880292d7360c4b54d899a86316a6c3c309186936165a3840c91630dcc4584c33833630ca109c0ed0425360e560833f160d360655e833f160535fe4a5833386662972691c33f140d2a0e5418399132d2bee57d8ae50672259235dc58f02421aec6914d7d804a057c0534d7b96ae26fa6bcc2bb0d4535de25984be81c7074c0714cbb997632e265fc4ed06f9304617b81728ce72eac608837e8cd332fc0dc441b8ae615c41b983b7083619cc33444c5898a13a26bac59b0892117a0a9c4490231053e0a9814e8bdf00c42f74d738b3213a2121c243051135c6082887e99d705542a182888d8b16042bf86c4829f053c00c4c29983a145c67542a998520aa26b7c53f085d2fce0aa8bf29a770a7c1584c0f8b36112469d8c0e9adb030c1b64d6b85ce10426b4c0551a79359e01c80ae99030c146404d658b3631826b1c59b08bd35862cf84e8969b023c5a64d5f802a044a6aec03f1661356e1828c3e97db023c5f640b3811e02ca6acc3ff16e9355e06e8c8a8bdf023c00c44f1802a0e12267c5a508bd0526307808503be05242d4421389e2084a18ec4b1063903a600e806c817f02fc26740e581ce039407485ee9aab11240ed4d538a32162259fc3fd167d354604c83289a9f017c1704c578a2e14c22cac58f18ae0ab2146c5410519068e2ca81a28bb7041c1ee81390bb60eda3b2c5930347068c3b24d4d855a05f431985df188135262cb8bdb879614c2547c19f17b529865418a8f072e2982691c50d07d214aa362c2d90d8a062c1b64bdb97b6034a67ec1210a1a163c15686330bbe19ac35b8b1d11620e6c2934b2b82420fa45954c59841a032c26a8c58988306646204cef970e1d9a669c59d0cd922e62c888b899a30b646264c5d8af2139262ccb1b184b2e2c0fd4c17833e0aaa447c58b111d133e2678c17184a07b23b8c19f0ee13156265890c98a700fc1654c37853e1442457c58b115d235e46b8c17184b18b430d4c1d8b42119246ac59111a91bc652e82f514f91b7e0cc86f08483090436f4c0f8a7e33f25fac4cf17e92f1e2d08bc697fb146c67742d387360b4a086c0eb021916e62dc8d0097c709342af825297bf158c2ae825497bb29fc45fc94b067e29723c1c58d08a904de0ce81368ef70cf44a543e18f060f843bd88be97a31d0c6918824979f1d0c42283e310850f5e1eb83ef0e892f161a38bce900b20144084bc397862ac41778abc97870bd41748ada975b2ae419e8964973b1a944e683a5071627425c8c03316dd2e0e09e8ae1970e0a924b0c361182922f61978960887b10f422188bc92b30e6c4ac4a25805a0ebc5e2850093c32bc456b82f31239273e0d38b7289c716445c184e291d323a43b34927842e2eba48fc2f300961b0231fc33f0c7d24364748bdc91e3141420848ed85f20bb457048e98d523532471cbc3064d230e0d2829f1725228e668802f1849200e4c7899f072e26523e1ccd117fa2e123d9c2550eba093a330c661075e1da61cc8a8a8cc329a41cd8a5e8c13182446e88e3072e23a2304c609075e0e64493460992220e6c48644df82aa1982186ca5d11f60be453e41f78ed2228a09fc7c311e902de4838aa905f22a6a055c1ff03ee074c03c84df016e) (ReplayFast.packedGroup 6 0x1cb608581090e5910be65784e8846325d41184419828e10620a7c14f085d2b1e1b985da94e30cb40b943c987920efc185494f96860c1462d48979746225c1d68ac6917b29c44a788bd1999105660981b881f3105407c4ab9957228026d8c5970a6136be3b5886f020a1ed26cfc4770a6904ee082813a99fb21fc4fd886a8707107c1c14ce9958205cc5044b2d93da319452e8a8119d2264a020c04116592ae60b98ab897e32fc454e4ccd94e22522499c02f12652a9e2cb856892cf2a9c4b3815f1389137e10b84de991302ac5434c178b1618d2211c4230b11086628c821897e3313459d492f805224ba499c027005624ca585c83b0e8220444c3883692cb270c4b2815f15490e461c88b0a93a7163c4e94b5183222d425e8c19d191127660cd89d887b7066c1ed45db8322176a5dac58f1b3d086e26a8dae824b049410d4bad8b3a3332333c58d0ccd2c4620f83430652005c1c34ac980ee01cc00c446d8326305a1bac46d06e9276626688e8829306c40a443db87b633f22edc1210bb505ae1fa816a8d770fa435d49a7934e29fa4d7c39d13b1237e4d788df162126be5648acd075a26ba4ecc3a313b12c8e52e8993075e2a02212c42506a52c86590826c958f0e546da8ac695ef27b42da8a5c943f29fc52e833b14f526ce4d989c490c32eb457b47518ea2287c43043cf96460f3a5d1cba31b622ed444b484b9056068c407432584a60a741114097812e0c921f9c2ad10350f7e5c183df10961d1a1f5cbd107d61d1c1f9882a9537068c42c484b87be0f9c42547fb8b0a15aa09cc7fb02711d160c88bf087bf2e0c1ef83f90e8925565558955067e2a6a682c53d0fc12e0e39f882b07c6209a2a1c42b173e150a2fbc2b70bed2dce363832a916b066c682457d8afa1614274409b830e026c59048b3829e346a3dfc017064d0dee08f8b8280b30dec5b980588f7b02e445a88b308761ef205cc7bf017137162058312925f00b4497477b8ef629ea163c57f058d370e59a8d24884b0cac21283569b83146c2054dbf8fe21d541fd88789b7b1a0c2274c7d81121ae2456c11f18fa22b24ecc8df13b136ee082899899c7145c6834a9f953e2d1a3bcc2f714b9150e2a18ce28e67168c652412f802604ba02cc05905c90c86190836a8d431a8439987789b730f0420544938a9e124a6dbc40305c9049e5af81269b6b0eac44b4db1912e0ebc5d14971875e25c25edcbdb082125be2818d1092770e641d7896e926f24cc49d8397126d26ee4dd83ab075a29a24ddca6313670ebc54948e78752266246fc3a5074e0e8456742eb85d626cc47382ed13750bae6d882f905d6237a6d8c8dd05e626a26cac8fb14fa0bcc5354c8393322a4c1cd8a84885b053c2164137826e11625fdc50704a52b2e4ed8aca825f005c0974aad87ea042409d451d8a3a162252ac54d0ab21622529ca5914aa148c52943c3861e0f0c18946e98dd2160c33646ef877635bc22746e98a0a165c2b346878b0615f42984427884e2ab232fc0df01ae0632326c64d0cbe1b9408586e08cbf041c08486ee8c9b1ba438c81050de911be30180250bae171c5fd42d1990606ea052c02705a202921e6cb230799029601380a4884f08e44d14415884e1622004c4b1056e1054276868708de193432f8008829b05440a680189a37025c1944bc39786346a4f1c29b153a19da4c3c9e3199d25de33b8d428463261c11889769a5f0e6c4924249842e0a641244d2d83de2a724e8c2f9114526de070818c935b2ff45cf4897912e26dc4e883a9135926de1c88393136d225e44b89d8999b150414d856897e30fd45f84ca58a2e100c29b4b51820e0fd465242a9832a0a4c1548bb88b8b2d4401385c4891b12342fc4cbf8bfa16bc6564c9580423252204c4ad081130be19f81728f7700cc598411180660442004c31d001232fa3dcc22f1999045e0078116817302e43dd84330f71199e1f68ba885130b2c00682e08493199c697826d0afa30ba121c2490485049e6d88127079905560aa85430cee0a2454e8b5f17e53396171890898eb14fc6724bf78b8231d2299c5170a65274e1f48bf69363274c58989b096d702ec5b54bcf888636521ebc11f0242070a02ecbcf07ae1d1c1ee884a80b3017402c4beb81462faa62fc1550a8610ac5cf828893f334b451e49e398be1a12118c9f90462278a6d9c0c900312dae0d08b6a9b632db410f46838a7e159a130c58f0d06143c1304d0582122d761ee81211a0a0a92364c19900d61b244474b29807e2ca20e1cb5d009d01f630381c30b5207a403e4daf83a207ea644c3ef19112e0e0cd8b829b4b067c1564ac5832e36921cfc39f158925d6147897488b3067422c4c5d80be317269dc24b022934e62d18d3a985310046144927853a249a22bc19708ad10f6222843c991f032469c46838b1e1a0a606c59b18192dee0cb8b7a98ab18dc1524c2f83060ac2146c28d05412e7605e8a8e9543067c2c98aa09563067c3b349d7861207624e6c19f18a91d961fc8764922714fc2b446678b0615fc14c8c2f05110b3e16786530cce0d7c2bc8c8e9217135419348918776198a352c3ab07322a12178c9cd0d4a2e744eb42e99122242c17882e91225242e48582f185e20bdc5584ac587460e345624389873e0e741c48ac69b5b25545538161134536ae3d882a4919f164c4674aa19542)) (q (ReplayFast.packedGroup 6 0x297a2eac115112d14de2d084050a6d03ae07583950ba92b0669a8498957b12b429a4abb83a2073c1894335807e1eca004c3350011025e59d809687430f541d0425f87da097a4b8c5a112e1176614d85d88437032c10d407d835e01f246fc8df1b151bbe1ff86ee826f0fe409b40098726002255bc4d5018e0c82482c3fb0e4923f626380fc85b724141c988fc818f0b6c063445b83a6116a559c22515150b4601382d092cf30e40c58c4e82c7058c4b349a181de0f4a43fcb1914d1217e3e18a5c85072d1c20540fd81fa06f4141885f08f221fc01984710625217e07e81bd10bd026e04d826c90bf217c141803310ff1ecc07e485f88e211e4187828318de11e417389a0909f028c383475b909e0782370c6e1115a1d3639e81a30e8d1b863f981a30ff90a0e07e847b04a9063e21f812f065103f608a80fc82cb1354065828281fb03f4288875701fa12dc0fe8b9310be05940c787ef13621f2231ac19d0dc105963f8885f0b1a36fc0b283fb0e4e1d6c31a874c8eaf11ec21340fd88f603f222dc1d5061d03f623c80fc845b071c10640fd884e1d5c3f387a3045a19845af8387070203f41ff8b9508b60bc614887e0845b1e8c11682f08f47166c2248912845b166c11688970ad214fc6a1422d889208b2178cb4707021982116c7f1016a350c49b82f107fe1e8c11680a30fc91d5e3f88b230ead07e60fc8d1e887f346c6e28328872310fc1c8887e948f071c5fe4a09872e32e24d0caf712ff2d14540497799a2102a4adcd4514f108d6540823513d904a603981c90252323a4acc4a5128311e4189493b8396076247cc1d117f91e9e05187a691b30c3c64681d8855310ec154487990f20eb41c989c0910f221c012802b1281221e4bd80271269058e0b18dac8f5325ec4ff839b14111e8e3d4872707b61e8a43cc9cb15ea0e545804673923a27fc56b867315e110e66a78b1b08710f3607a83cc8e3b004464e40f9877e0ef407c40c7818e0db21e7ca0d19820f3a190c019018e0c82117c4ef045e31ec0db4465830a1192389c59b0ae9022e287808a8c6326ac4e382f911c108b6389871882cb1fc438e83fb0dc9058e0b181651269089e1168233044e2622114c2290c61217e3f8885f0f56221c43c8c170e39149e2c6852688b704544d0442388b6108a27dc023005a236221ec52309f510e63318b43191902e605c8439087908ae1dd8b9e845308a44c48237148d08a6114822b1395024e04983268eff23e43bf428385061622492c22912f5238e1b0830e90fb135c2c440c7818e36ca43bcb0515820be4492486b8b0236823dfc8e3064510a61c083850f7e10a238dcc4b05811c4e372871307b61c6a3decabd15e20e5c58247578eae21ac4c3887e8507063414189ae8cdf0eec1c044358a5628f21cfc66f16550e261c4839e872321f421a887487130e241c883a912750e461c48391159910fe21f8877086621e2270c4e10ecd10f605c843d0f791f1633b8d430f890e7e4bf839f159e0e2c58647c599e60a1221cc7bd087211143e24885872e2aea354c393156d10fe21f84391109138635484e092770e4c561490b92ee31e2062cb77018a242a213c427195e282411b897a922f0c9c45e48ed922e23b455982f315a124de49b893b12b2256a5abc7cd17ea204a5a2ca5d072e29da539c70d01461e6a4ddc44113f5267e0088c44931f2d1441049718a2e336a480c3c10a3922be5c6826b128d04ae095849f0c7b11ec0ec412b893e0764095863d0416136448088ae8c7b18f4095c49f065a13640ec88af0256082c6b3808f1b3524e65798399139118f610580b48257130c49c863d0b3e25bc27440618256018249cc4a90c7924a62598b5691cb23941d78928819325c449c406181920182473c9bb131e239c4cf46ff8dfe068c38648af861a29ca31ec8af0c7a2d9a04dc18b013522be26188ae9b8b024c0c64b83914627b2457cb83115e2f7268ac54105412e0e25588af05ce1364539ca7d14ba283c68a894a94b71e3405186fe812f2e3433b8096884b2ff4205428b86a63364212828a915f12ac5398dc4865f0cbc52d833b115d29ce25581d904122e0a197ca6715220cbc5394b8384160f0c0d58dd08dd7064c37546e18342065c370480390062a22545ca5d0f8627b24f8ca630f8627c2480cbdd1b9200e4059463d9516240447c83d51ba618f428b8b829ba72a2c4444dd18112359a545c3d50626240625484ab11110c96192825491f3240453282fb11f1240617a82f71201296e531833514b529865458a6096af2d5c0dd48db920a08e446d4ca7849e329c12a4dcf801a0b8a6e6ca7f14f60d044a54dcb94de29fc19a8a7a87a30f440dc4dc9934e29726e3c33914dd36d609a89929abf166c2b1845e869b0d3405a4a35946a28ca612c4b31af515be26a856f0196309207cc0f90319351e53f8a1b16f2252a5b2c3a3131e0e9c53448a196ca20420fdc4d5019607ea0fbc1f71141345e0068d5e87470e8c1d2899e935b26b463c4c859a4a283407880ef0cbe1ae211ac235149d2c4e0f881e2946b2a0411789ec9363133444549af81ee08823bdc77b14b90e8658989af074232124d7cb131a2e26c246fc9af11bd08b651a822d134533364ff839912f532be11a8d46884f109c4fb443d887a1f02609c79b028a202a5d1c3a715e925d640a8a6d1089) (ReplayFast.packedGroup 6 0x1e54068827e886b10d4376849d01a2082c3ce87970f2a0f74103878d033628f45c38be8893b10d43768bc70f1e081c3c6819b055a1e14105879d099a168406887970f2a0f740908a3d0c6619ac467848f05e62eec2984435886a11962028abc886b0ab43c280bb033203443cb879507ba04845ff878e882f02ec26686c8855b03443cb81fd0f1a0ab41ed879487fb164c5ce42ad855a1e7c20280d10f2e2af428287950bda04541ee8996855b03443cb878f07ce07fc37681fd0f1a048462085df0c662ac4100879c840b03443cb80d387ba1e52068c0d10f3e034c3c785171791034e068879f01a632a437640d381a61e74068879f0802145c2d0804f183a2dd422f8c29030a1e3421883710b122a8429d84210f261e641b58315082e19d431c8a3c81a703443cf804f0802145c2d0845f0b12152c24e84e881a303443ce85a501a5034610280d10f19034e069878f07fe31843768199009e0b3c3c98b750f1a163c15686370c5a03443ce83fd059a2fd4100878487fb034c3c783ff16ea1e34068879d0b1e013c1678793173a018c255831081a3013c069878f059e1e4c1ff83fd01a21e42167c3ff05b21b14232836c81a3132c06882ce87fb034c3c783ff02b10b3e6b286ec840b034c6ac878e81a7034c10286ed014e1e3432484cd187108161fe820b0f3a12542668785086a080c3c640d381a61bb4105879d092a0b3a069c06b0332029c3c680d30f122cfc52b879d0bc2081459284e5963e1e12069c537014e1e3406980bb1871034e053878d033201ac36480d30f3a172c1028abf1895029e0cc806b07fa163c6a68a8e809f1324027878f014e1e7c272879d0416134426986ed0f261e14392806b03321b0c2e685cb0bbe19ac55f8a571a062e3c3c487970a6f07045fe44e58e4a139437680a70f3e1324027878f111e1a9c2e8806b03321b2436180bb18dd1396053879f009e1e3c24a84c90e4a0b3e103878d0336233a108c0bd0d860b3c2e540a7894625ba027c5810e4a013c1088795014e1bb463083ff04ff17043cb40a789ca1e74392804f014e1e4c26480bd0a6e1e5c1ff827f16ea0b343c689f906bd14de392804f042213942d4879c81a302f40cc8a3d11d218dc2e8862d19660342272c7950e4a013c27284490e4a013c05387930a6e1e4410883f509a61e143cc8323062e2ef4572865507fe19ac45887968a6f1c94027844d09cb0844392804f0b02076c22f878d07fe0f6c3cb42118f3e12b43cf85870e4a14dc02740a7838a0842027c79b009e13943cf404f8f36013c622879c809f0fec2f986ed117219fc0538b25009e309a108c35904221e6c2e180a70dda17cc39245c38f3e1c94272c4e50f29084639284d10f3a1e5c108879f0b521bb43ca85c187b6170a2d4c1990f2a0f6c072421189a213543ba41c585b209fa072c58b0f1a1e545d9878717ca1442053c72503321e4c26a8785017613443ce84c90d9a1b2c4c383fb199e1e3444588cd0cf219fc2488abf164a2df45c78d8f01a60d7403f84b3003a012405386130b82181c2d48149038a08444ce404f920a06844f386c3003a02f42c684c90d9a1b2c32b8c3d0cf2020455f865306be012c39289870f1a0d7405385c10c0e16a408d804f01ca324a027c4c9009e07f4625cb8f0f09279e592867f199e1c92272c45109ca312c3ce44e587de147c27286ed0be717cc1f787948be7081c0d1c1a30f19170e103878c89cb06742c884c90d9a1b2c45c888b0cf219fc3428abf0ca62c9434684e502461e1426a879313ce30f42d38c2700d20ce4040837f0b86029a091c19d01762e3c5be8d8f01a6012424584b3003a01fc03584990d1e181c2d481491886048c2f94c6f8f0a13543c94c4b8f3631143cf85030b0e3632622c98704121e3213fc5810b0e0ffc13f4775978e1dd4106435d86ba1926104879c86bb1c942c683fb199e19f431386b706ba047c670850f1a12324c3c38527041e040c279829f04a10d760fe878506ba081c376435d999e19fc592819d0176034c0328d8f0f121a3433c8653157e19f433583fb0b1a31a426688cd06720d740f68491038207145fe860d0f2e19246cb4c3983fa1e12004c48b00111a4620f86908b8b286c4a5807f0b89077e25981de925f24cc49747fb8b021fea454c23d166122960e6812a912701ac3a6471f9152224c45289cd0e3d05a60c980a302d12f862c68be0982f12544924a39908e125442448f791ee290c17c8a3897c3164442d493d8af224f2561c39115852436266890c9777142c1dc491f92f626e44e3891f11c12a6e17083ff05c921e643c8c82924b2a6c40f42f1905e1fd44078c9f0e7d0a46148892505e128c62058a3108212e56543844f077a35ba349c693093116162c085850acd2dde5f089be96cf15045a2c59b0acd17164a585c513d90c76040831c9677264c52e839914ed2c366c48b4695a3017c18181d8959f294452c839714951f8617887e70fda1e1c5dd87e0850b0a341424acd94c61a944cc4aab8ab2153452a81f510f90bb617689b893ef1e3c14b880e924b200414a878c8dd7198c0fd82de8a5712542954227844e279449289f68c3f064437542a58c3e0a923f9c7f313f61ff24b4c9691392057c555412796da049a214c4290f7d2b0e3f089fb0fd9297e4cf8d248f63205429e88448e531ec43944395872a)))) (q (q (q (ReplayFast.packedGroup 6 0x259c10641018352131c226847d0ada166c2b28541054209841478a3f174231d424082c9058a11d4600845f08c615f41ea80910302060c0c2866d081a0c941aa81010642350c43c4325933e0c92190c7f90dce2124496881485e3308c0ec42dd8aca15042b681a905410aa63f8886f0f4a21c443288670ea6163c08382a882030bc41b6866f05ba040419042f18656004c00b82e105b70e1c1e942618592131c226847d0ada22a42cd8c75173215942a0828f1742120416284750352300419682a114be089413f8a0d0226345c61f81e5164203bc1f88a79081a0f4c170835516e6083462c81e903820bc413082db0b8a27cc50e8a9516f225422e2c5c50dd90b6e16d88fe8b8b01ac2e242618ff21b9c424826110291bbe4a1833f14291a9e10784f316fd0eae1d586a68ddb1d2c24a87488dcf28e441246cd8332302a365c19119fd1b261fb849512791b162568ca48d8705cc52e46af8d5e1dcc39687548d5f0414083887487fb21a443d887307fa1c5a354c2e719c907e66268a9d03f102ce1a280b28d4f0ea44e5469393ee1f8a347c19919de3102341c4711a2119d612f804e8cc70b9c1f8465788fa0c3a32acc331639024604886df0e51149e28785268ca3066c486464f8092008c24582f90d2512d60fd8c14866f0eec1c24087896a021c32783368c830ebc320461f85f214ea040c33901010e0e1dd83828b930ce45a7453b805a0ebc2d843838706005c5b840818962020425f85c91af906560ca8cc485db0bb447044a99aa233ac5c5449980722f12246c2b5091910d627f86af05650f7e444851707bd0b5e26681ec800312241e284150d1e000416b43c589120bbc24c4267869602d2086c10d0cb107de0fb844f08220f2c2cb84930d0507de2a9854707961622086c6010d16180c015823909da043429d40e5887603920c9c59b0325078e15d892e832f065c30f41e1867e24e2063c00d018d064e29f8d40825f12a445d40918322064c0ca86e680a702440298d648123131c02984770122075c29a809580f22272048c05308ee11c44a084790efe024429a81ff153a29e46bf81f6812307fc5ec405383fe04bc03c8091025e078c0eb809508ee005c2cb849d18ae014c21a412f825e078c0098471039618f2048c41101221c4a097c0910e2611dc238849d1b8211dc1ea8bd9012207845d681e3012a342c08b847b153a2e94263812f11de109c561412f8f8e09b2048c47117b2347c23b809103c6158c3ad8095025e1db400b8a9d04ce11e4187854b098e113c3778d1c84cf158c5ec8d1f08ee02440f1875b012a04bc3b6855717b504be0eb8079086a04b41338db1081902462b181e303c22a743ad8091025e069c5cf8bf3098e113a048c1e3002e158c3ad8a9d0122322410f4091812a161c1e284c70122069c5ca46498f5a144231dc02100562382119c9c30466280231bc2fb1231184e44986fe876f0e6c1db40af803602bc463460b93da079c52e45f38b362a1c231442f8b4a10ba2f0cb750419174664c86508b9b00c4059416382c6013a2e5c2f91239170e2e1887f1525170e2e188851509170e58c86a8843308646c24127824e2e7a0fcc36703f20da22e0c1ef03b116a64dc839b15bd06962ce81a4839301e418940f781ee33240e48263011116560c881950e7916066328a8a8083009c020457997be109c33087e6829b05345c6457394fe371c4a5456f87de20d4562412f825e024229dc4ed144114de2518da28a33128c3434513885617fc0dd403784aa093c01b875c846708cc55244e5867e14e2255cc5d0cc5129e0af804e876f007c1bfc23919750b561bf8cad05aa31c41db8ca080f700d402a830100f50bce5d582f3197d127628c8db08887074c452443581b226da215c6991aed0fa624b8c051695088e5eb8b7c839300640e4822286f315fc6c8435d87c23672167cdcf05950b3610682ad83e60762151c4a304ff1a1c2b242779046203c38089cd1059097e4278830840b11142218844838b0e141c441a38ade0832091cb5f08560872073c1c5059d03960a38bb081a714ac558404f809e1c92068c67f02fa2f4a027c04f0f361e541f781a304120344376804f0f361e541f7819d0d9a1b2c3ce8591117219e433f8685157e2c9434680d303fa1e1427284cd18d22e3c4668b7d0b5a048c259860b06ba31da069c04f0f360344376879507de22e433f868d164a19e455f867d0bbe1a142c882a3033a1b34365811f01a61e1c5f281fd0f0a13346348141017623345be878b0b66048c13b825e81a7047c5e840d1809e17cc3cd404f809e0394042c1db0ac21442027c0e509e60ab43c280d10f2e04843c683e90f3e09fc3768205009e1e3c0358c410bc22c9431d404f8f1a03443cb80e509e60fa43cf827f0dda16840278405010a2ac43ce84cf094e1574274408581a21e5c07284f30f1a0fa43cf8405040a02140cd81210c66177c3358be90772018c16684ad06210216156878501a21e5c07284f307d21e7c13f86ed0176066c09086cd0d9615cc2bc85130a2a369431986370c5e177c0bf8abf171e07ac04280d30336048458e8be901ce0194034837918850fa60cd83e90b2909fe072820b0f3a03443cb8bc70f1e0f9c28280d10f2e04842f68da881cb09fc376819901a21e5c21a879f0f2a0f6c3c6820901ca1e7213fc4350f3e) (ReplayFast.packedGroup 6 0x35fc41040e3997a0e1c6d340c18ac614442ae87a3037a248c5248d51115d00f62618471037a158c2ab855d013a049c62b839500a6069401e847908221e8c22e882106660304524832901c62e345068255084e0aa201ec55d0ac606f4261855708e2049c62b839502b604e40f48325007a01e41ff8479146219820adc07905b22b6209cc55d0ac606f4261855708e2049c62b839500f2135c54383c115b100f6029854b0ac60ffc67d844f0aae157408a8d17141a02ac6448c73077a146c1938ca7007a053a093c2cf074215742388d11037a158c2ab822507ae11e41de812714b229445678a4b09da00a42d841278aba11c41d083d7020612741ea81bd0862063c4c78405009e11bc0ad84530cfa177c09c812687af08942ae851f037a158c4c982550902129c52c8a2514950e8604e84c3037a158c2ae8059072b03f44c7405988e21034205807908ba016456c437f92020c3a1acc1150ec2264a0dec47105ce06f423c85630aba34641868337190231fc60a845d078217cc1b28b9108f615e20dec1bd08f20cde3788a78837b35ac17384710aba36c423c8d191b060c320c7c55d0ac61a0c54385170a16165c2a58d53037a0cdc0d387a3031e11e402785cf05be0d641aec4711a310d6639f8827104a2b1c4144337837a15743418a8707be0f2c53c41bd8aba1a0c2cb854b1aa62f1c2b1805319f6157416781bd194d0c6e08a8992859f0454690899285132b34352839482ff05e4545415d82ba2d54257817e850300bc27d41f7805a00ac35e40f798d61962040c58905020882007c0b501ba11d401d800d090211f460380b5019a003c6328d21123d003e12a80df01ae00ec14e81d901ee094a006c479001e003457982fd000d003e17e83bb059d003617e8c35001e0bf424080070596003417183bb13fe11f417e84811806001c14483590596003417183bb0782314c463896301022b8c1b0849312c60cdc43c835d15dd02062e8831a801f0bf400382cb001a0b8c1dd8aa305fa001c62982cb001a0b8c1dd89c108fa0bf460180070596003417183bb0782003c14484b712c60204571836106fe2bbc21181f686ff12dc218856c86bb27044ff842115e90cde577834112c50b1e2618d6508e2358c0ac82c70a6a0afa163c59b0aba117a15fc55d0ac603f213dc49f041902ce01d80b282ff05140bf862b04f50a9649a89ab067e2722131c5450aa216220b3c8db11d5055e0ab81670e55067e0cf81990e79095e5768afd0736270a11dc1211a19084624084428407151c2a98588839304840cc806b0421070e0c88d1282eb0ffc6b24043822a010a0b3c10702161d4a0abc10702121e92091c493054504366a9893a81f7308c35c40db93262a040868a7681731c4437d85a10e1902be010889a80a300ac1bf4031984600c469e8ce701b60142048c33f03cd021e04885610a06021c0578d0f08c22a7c1ae40af847e0244057847d08e6021c0e488ef017208341168a4703f6335a05cc0910a06021c05c8561099e073c5fe835c81730244057847d08e60c4a057c503012229e411f80af0ac22d7c325847d0742198c41240af812202bc1ec8a78815f024411f85610a362d0c5b683eb01fe1afc1c384e706c2055c28d83eb01222db411f8b430d7e158407f838709ce0d841708013064e157c23e80af06ad024604885550ac215d405c8091010e08fc0ba807901f611fc32f8263023103ee239809100f215542b085750416021c11f80fb0a06195c091840b0a3633e41f5412384060a8207dc23f0ac202442aa857505361cc403c855f051e083c279865705fa0d5c35181228173140c20840918ac208fc2af809101f625cc23e80af0542076c1ab86a3009e1d043f280b91b7502462af847d0ac202bc11f84f306ae1a8c14d828f041e0244091c04f0e821f944088105054a08ea043c23f043a087c0b3855f04fa005c139856102462d7c3258d210dfe021a0b3c23f183205d42af865f015d049e3a080a30dc502be23e899f122a02d42b080af0bde0d3a057c23f0e5a267c14d821f015e08b423f811988e60762057c23f0e5a267c10f8915016a0a6c13e847f013a05d42b08555051e13cc26c850308e60b1c1f584c909a6134423e8b15069e023c2f78b73015e04642a183b3024e0c3c19b8312824f095c196820f05c2242409383d502ce1fc4437875310ba1c5443387a50ee2163c083865516c60afc1eb89a882cf070c0b3823b021604143b541678c4618842f585e30c66059c6d5875e83871bcc3db872b0f6a1ebc3d0877102122d8c15f81c313510b1e23982c68e5b08fc4cf82208dff11f45e646c5964e22e22a4cd6d0dfd0fae2aa85490b1101761f586c500b90a8e2cb82a28e531a1c553472587aa14d444445a18b1a1b8c08f804f07ca1c1a237ca73106d10860b08659047211ba1decb9717320ef421085888a6710042d085328ddf1bbc508471788ee36c22bec57d16b11bfe626820c8dcf242400389e0887f10fc45e417d83ae2f0a09ec06b033219f433f85df164a04f40be86cc8b8b0454082899287e302d433a894a86ab1ddc6b887c0864b07fc3ea432183ea0832178c56d1a2a159216ecba10cd90b262cd82dc810f26044cc89951262021c4c8410188ea131c226859b08fa15942be8541174215b424082c9058a30040d482a1020208b417888a684c3)) (q (ReplayFast.packedGroup 6 0xc3898b0b009e081453d40138026079437540ad982a11c46a7863c815702f441c8847025a1c3c05a843f015620b40a882bd186a255a055c0ad015621343a4884702420f742028a7882a3013c05e812d0e1e10fc05a8749108e041c41c882d057a01ac4658c53118904b6055884d0e92211c096881d02d205443f74169852e22d20a8c0bd1072211c0568121178e20b415e804f088a1d2408380ab109a05443ff85151326176c6298373188e298a0a8c537015904b60908c37009e1d244238107017a0454103870f016a10fc49a4121817a20e40278847088a215c0c7820710ae02f441c804f108e11143a48107015621341ee81910e1e10fc229867b0cfe179c592817b02d102b602788470e9202ac4268121015a215c5f083e4815b1d2442380ab109a216c1ed881d0a1a02f441c804f088a041c1ee8191024202b43f78115038613dc4e585db0bba11dc1b985e710a634a46958c0c815b1d2442380ab109a0f6c05640bd908e04b40a88857017a16343a4819d015621341ed8bb3103a1fbc2ce829f032a14fc263856a832b1d2405e80ab109a147c0a8840b025a215c1f1885306e610cc1c08b08825b02ac42680bd0a1a1d240a8885707c60674218844b0f06211c429867d0cd6078a05ec0ab109a1d240a8885707c6048442d81950b46013c05e880d053604b4218844b108e214c0a3841b175219f433c866b0ce20392096c541009e1d24055884d0ad2141442385ed022a317c1c088c110a502f642d804f032a168c055884d0e92054442b83e30242051405e812d0fde0a7c28281c9108e106c429844b122504b60278145032a02ac426874902a2215c0ce8121052a081c0fe870f0fb6211c05d844104d2185205ec04f0e92054442b80bd0fde15bc42340bd90b6013c0a281950b4602ac426874902a2215c1f1819d0242230c69c829f0a0a1c3c0c081c908aa2d0433e8679017a19ac338883f0d3a04b442941c9886210dc2b4853f10a506560a88857009e063c2208846831f118440e415182a220b43a480ab109a27a40d4885b103a0f6c4234151815621343a4812107ce013c60081a90e1e20740e4883f088e214c4238147020e10ec20d8654825b039442340ab8e92013c24687ef094e02ac096881d19a60a7c2388138825b04b442b884707de26ea096c7ef0a0a14ca055c847031e215c42d848d0fde013c08383f501561ffc36585df0c660654056cc37103902ae0c788570b36216c253848d0fde013c0568c37103a04b421d80ab10a504b6455816a815b15046858271124e16240a880ac815704b442d804f031e215c2cd84a7091a1fbc29f84df0b12203426480ab0e1e291c13787db03822e3c30d8abf0bd618bc1248445107206a40ca881c8493013c0a28107185a2ee421f81a91039063e42d84a7091a1fbc027845107f6211c22081070cce19f433c867b0d0a177c33885e70c722d8440e859d053e1b2c3ff824911860ac4406870f030205140b48c2d1072063c0fe88530a7e1a7443e418f813a104c1248b0d11862d1c406870f1a86052c21f8b43062a063c17e8410894f013c28d85170ffe216c08f84a7103a065431985df0e8a211a253c51b0ffe145c24687ef009e0a7c253851110ad129e08f8be107ca211a246c225059d11864fd884707de1d2222ec5670887000c2b4443f80b220e21ebc3d70fc90da6157820c86cf0cb405a88bc83170d9c221856306d206245d2818b030a313423c82e7041a0a7c22d843f065a063c63e8580887f02d421f83948887000c435443583fa1f52213c47d08f2064a0f5cb8f155e07aa072c0e50aee078a1e6c0170799056e688815a877b12040ec43938a5a29e214bc297009d08ee41c870310421f4420b883a80a30e4c02841e387ba08ea0e4c3e70391031e0d7848c804b078c01240af805e02ba00ac015018d0c0e1bc85850ada0ef420583d30606120a13fc59704fd108e02a8ad081f303e42ad40c98746032210fc21f04ca0202210c239152d0f7e02c871087af016437c4395809e04541ca43a1880a0b1a1cac6af13250df61ff82c6869b204441d883310620f6c3a043338b6a0c9653c83a513250b4e0018712855306ac0c6423796ca29e20decacb13b626d41d38ad2834b0b4c53b418f86a2000c1a9415b8b3e1312012c933127e00944bc41579b6e0b8209ec3f9027a12ea09cc4a30dd1049e2c7858b1039038e68b8c6c818317d430c81ea80b3028c027403d895a127201bc1571b5d000e26381bd005a000c4c7834d1295000e016855d08e2000c53c8d650e4900b62ae8471000614d4261856301fa01e44ac400388f2157401e803712a611c44a880c1098606f42b18949005a253407184ed072e264c02c80fd0a3e101427c871b089e1aac001841306f9016603c81151192089421a402d806e00f44a480c1098611c40de85630aae157401680fd00b20ffc093402d92a6344462b83bd173e264c4a28229005a1902093c44f083e158c01e8037128e014c0d287c51afe201201bc0c108e2155c2ae80b508f232f403c8037070a315c1ff8a30806f158c2ae80b5018232f4692875700f20694693847907aa11c433080370f4632dc3f3830f0156173c54d4037997a34943ab843119fa11ec01b40e392a6251c4a4894d046e13b429d40c188f200f423885570aba2f6c0de85630aba1e8c060882501c6) (ReplayFast.packedGroup 6 0x29ec16ac3431b0d0b46105807b14b9053e16082e70422130c10582bb1a32015464d84e91ac216945ee83370c16356c59d83bb029d0b0610884c309b2252c16082d10576348c6c08ccb0bfa16bc50581cf0ddd0b46160832d042213644a58a5d14fa27b401381b90bfa11f46c385af12b6126a160c2110402252c16884c309b20b045028b031af612c454e8ae885830b5401381b90bfe17f434c85af1416125c23384bd05810b5617f86970b5e282c16a42ff940e2d3c54e89fc85a3084426184d912960bfc0138a0505a2277a17fc2ff13be28bc51681b9134a35ea17fc2d1140a309458142d185a2281c1f4848b05ab073c4ee42d1937e17fc2fe86990b5e2d2c50582c1839e285215cc4c309b229fc4f6892914350ab61228114843f13446b94037822a00dc34989a281e708946328a35046a03cc10f42a994ba25fc5c142958b8620c2139c3050b120f0463f414182820f84430883082c7157c0b1425d844a045212cc0a30f4904764b6895f0d66234a08dca7d14d60bbc53c400b82360474005423b98ce097210cc38f071a272a10ac2f914b907ce0f9891111ba0e9c4874139827234fa109c877075e18c20f9c3a311c9072e196806305f6072c006834916221b9a0e5c32d15f62c440038aec83932724579805115fd067652e8bdd033906ce0af899282bb03344f6894b014a29ba084c10906a9053e3b7840e828f2224202402380460b02093c8a1106d03d62c98127103d03c653c83370ef20652068c06b01a100fe52e8009009a11e4527803f01e203d45a284810f66072207aca5d0012013423c847501e20de46d8856d086203d44ad885914da207a07ac03f05fa044c66089a1081503c62b68511058a0dca077cb3907a10176103805c809b297424089ed14ba002423e8481046a013462980ed065a0d0c0db85ff0d3212fc2588a6e81db11e453f404d88f211f42b6400994ba0024076804d14f203bc01f8c531152345c08a8a0d0432072c0f981fd16de04040d540ef807e07fc4548d17022a283410c81ca81db297423c8a5d001203b469d8a81022a091c4f681d1022a321411e8247044a0bf418482e7009a040c07781c1036e17ec30185fd0b5618742de85af01e22b044a5802714fe23ec5198a6b196233c42778199115a17dc10982d481e308ec581892115b6290c59982b509de17e42fb84b315d234b451640ef94d6122453e40ed8012297453c804d88fa01341ea81d112b50136026847d07aa03b2026c04d05ce11d423e83d5007e0b2c39283d9022603d41e683cf087215fc1a1845e81db074429a404d88f2073c1ea804d01da0f6464883d507c2283468b83d905fe2f0421782c501de2c6c6ba832881df2f041ea83e1052a1782076c3d5007e03b41e6811281db120423a83d5051e00fc02f80ed1152330450683cf168e15fc2c183e5105e117c2188b75007e0b1416c8327029e215441d804f0e22207c4208317028d03b64548113168e317407780f107ca0ab40fe82a8809b34ec1ea84750a69002652e8009141e120469d847501da013454083d512b608f4112803f13da057427684ef148203d41c281b305de28ec1e383ce836708942458ac082bb10f464386b0809b120469d83d508ea01341c440ed88ea29f2004ca5d001201f623e8a8080132974004804d847a3572004ca5d007e01346608115048e11d453c823b001e11e41a5834514f629f45078a7714fe0024537404d94ba10cc51984f308ea120451a8b29051e06cc2778a0f13da252c53e8a770916009c15c80ed0376108c5f785fb0bfe314c23c82590c3a17e434c832d14fe085425984b104e6286c537807d068600140268a7b02ba0b42219ca5d048e27b42198027129510ce519824708ea29e44eb84ef044a06ec2ff869908ea314c23c8a0f129629f453f848b0bee29bc1a18a7b196a286c14e8b8a884707641848a78883b2cc451a441b97aa30ec5e54405924a212c364881b0ece14ac49243f185ee29e218cc41306310e6e5828af10736271a1f7c255059d0f9e64a846909f90f960ec81ff19190f762d48ad687b729e41cfc993071e2e8a1c4c53512b628d43f843738b3a36f21a4c95d15ba0ce456a41099a62041c08487aa856336d453c415f9296057c527429997d6315214bc08f1acd0a26144899283ef07dc4bc426f820e264a0e2c8f9081506760b989ec828307141c480f511bd04e61d782ec826f25544918a4c80bb0a5c422813701560b3c14b804f027210d42d185910e8602ec02e88430db21b5c45c8b5b028a202414c8140827302ac3a18137059e145c13781fd0faa04e41ea8d06827302ec45c867f164a1b344124137886a1bd414b8723033a0a7c05581370272131c418429783520fc209bcbcf0e0d03460d0845901a204da14ac0c3034e370c5b78033139d09c608a86a1132509be256873284d30d2405a42499a96013a11dc1ad03662792102c2c7080a23f20e4c5410521070e2cb84a31b25067608a864d132506560eb88fa8323074c4f6418f97ba05ee001877a82db066c1cf8cc4828f051c051816d185617942b88671083905a668b8c3e82af0cb448b4151853e14444784121877613c4636411184761d02086c71d022102f6653821c802b131c23b807912b211c405e86871a2201e423d8479061e165c2388079024200540ff810c8243108c0ab40bd840e))) (q (q (ReplayFast.packedGroup 6 0x5438640b3802a1b8a054c0150e21029600a86fc8143005437b4095802a1c0203cc0150e4101d600a870a80e30054384406d802a1c0a02dc2250b89014e4f5823914d1011e01180aa808b2a741464041866a095201dcd49082100d615283af12d5007e2ca804e802b007c597801f006a23ec066848f039a283c024803b14ba0c343278cab002a29e418983f50e7d005628f801f039a283c10380148077120400f401587aa005200fc03511f6007c17381ff008229f40ec830d1b2a0bec255805f1a9e29e4061804501be00ec67a805a808b27b400f80350082365418688fb14fa0bec53c800d065a07fc066894b02e2029450d8a9d14dd01064f6801f006a23ec06684731502010415d82f702f229e4022894b031e2cb40f380a5075225fc5378a7b07761a42022c03511f627b400f804105ee29e415d817908e62a0401080d701be0b040dd86010d16011c196804508e237241c18a0914ed011e15d892b1b862c8a022c471143d010623a8a5c803f010450781d10082007c53e404193da00d447d80cd038222640ec822508e6099a00fca0f003e081c28f803511f6082c05580cd13da33c401081b90d5a29ac20a85fb0c0601c40028045008e119c24284870c1e171c0208a1b03ba07b430b861b157e19ac316862f06be28f4409880f05b22f1c40b881b07c60ee2020c0cd00a634b453f8a6f06ee2cdc4a5401f840e283c0e6803511f6082c05580cd03fe27b467886ad00e2011400f8a3d0c5e2afc16b87dd0f9e261c0b687d902ea1f5a00fc81f0f9a203c26681ed0c2e186c33586810c5a2cac6678b57102e039c40d4015841602ac24a8a790082123c07a8035019a070402481d9003e01d42db85bf00da1914407801514fe01e452e830f09ca14e415989a712960cb450f8383190a2cea03cc035091e0ef2036c607014201e44ec401f8082033403680e9003e252c642899280f3136c51e86330d6e189c317819b035e124424a86070b5a047c28786111a122ed46d4868909de12bc30f80c70bf2297453582fd0d9d01d610580ab092a29e43a6873f002a0ffc53f8713180212041a688bf0932372201ac07903ae018c01a8041012a01d423c8d191b0636c203ac09508f20254031804101ba01d401a807903ae34646c180a906a2258413140a980060256031804101ba01d401a807903ae025405480b306ae34646c18961040502ce23e8094815311f41a9409580f200d404a80ce80eb01d403c81d700c6010461a8d1880eb075c01a80791b0636c406e81d7006a01e46c187170152081c04a80b300ea03644b080e104061a8a070c74110221d9441b40d981ba074c0eb803500f2360c38b80a9156a0572054c00d08fa14d204ac07503ae00d44b88079015231fc68c407580c6010201ac09505a6037401a80d917ba025403a81a718022dbc418804f04de1d0201ac035015201e40eb80b314fa081c4448c16815301e46008c34806b02a406c80e1166a00d408940a980f209244c9404181f60aec47d8079009a037402081b3009d010647d81cf01ba075c0e9828f0152147c4a589ed14fa010450740a991f601e407d820703fe073c15d804d03a60374443894b016603344f689930e7e03bc407882f0372274c30188270b8e2ff41bb80a90fea29bc53d837b162211f406d40fb91f601e406e80b303a607fc103873f0f9e203c0ce84b713b103be39f87cf0ca2203a067c1d7017f352429a40b3841604b2018c0dd006102c608387d4813b0884113402f8ed20e5c1d789c08047127c01140278572280a011ca7d0402008c4a5814f005e136410f802707a2008c4a5814f0682087c09584c3091e03bc4df85fd0b5e297408d84d908ce12cc24b88f514560b9c17981ca805f087c011894b137e17fc34c814f09b21302011c0b314ba087c66586030c86082c24780fb013a13640a785ff0d320cc407780bf067600bc19680b1042229745118a2b11ea04fc51b80230732289a05fcccb0bfe1a640b98b4b027d02762cc848f00c602cc52e84d9043e332c2fe85af0412130c10584e90d8e132404e87d310261c145fc8a0b05ce326c68c409d891e130c27484c90166297426c821f199617f42d78cf7029e17fc34c833100c60274105835b0cb6174c06786f711ae02fc5a58a0b065a0b9c64540fb81662974077821f029e123c10584d9199617fc34c82d105fe05cc5a582e7027e03ec4c142ff94ba130c105832d06760cbc5f689c485a302cc077820b05a20cb405a42d194ba087c66585ff0d32053c247820b09b205cc1688b4b027e0d1c2e642d1969e2d2c51140b388fa02ca160c22504cf045463240b38166099a15cc9b30b69099e24784c30af9084625983d0816702cc10f820b04ce02d45388a5c81670b9c07782c10576013410580b3042231941338993043e084401584c31b960ae2160ca5d05f2123c68c82e7041635a447d40ef97b2087c0a7848f09b203bc54e821f025613640a7894b137e17fc34c85c914ba046c48c82d105e60b0456a42d18c6e2b92160c4d9001a0cb4260421f842227b2077c94b137e17f42d7802701de29f20a7c4c314fd04ae24f82bb0236130c4a5812b029e130c1738d19043e353a0a7cc2f14fd046e24f821105820b9c0a7804d110e297426184d905a227b453f8993023606e423e860118ca1a2c1e8847d150211ac2588b5314de) (ReplayFast.packedGroup 6 0xf420081010596001c6c38741084e02d4006801b00b20e0408e40f9845214d2051c2f7151900ee0688127007611d43a08a5d057a1cbc05181f4807703e406881270e82008c01d840105ce070c095856308920e0453b8007025f02d45ee412b8b2e08a429880d1024e1d045d080b508f21dea093c229024e127c0ad4127803e08a42cb803b089a0424247827106b2138425b82f0821308a4263827e807703e406882e703860a3c114804f02120f2c01d848f024e10c424984c902560a9c3c0412b81a2042460481c2824f010c091c229054503e61148535022a034423a8743045208da068c0d100d608a40ca853481cf01644a540d181f20f54068806b01ce070c147804f00ba206c570813a81f3100401180f90a5e11d40eb82e70386037c09181f10dd605e207cc40107aa008c114812701f2368c09584c7089a0b72095c0b51296016444680ab0d1e204207cc1c30542150407c82290b2e04aa093c1c30452165c11282a10a82049c095c44d098e1592093c225016a252c02c839481a3114417381c3051e0fe429e8a7910360424027805d0452165c068849f17b504263b18743009e1cc402e83d50086070c14782290b2e110408584530cf6179c0b788950146049c63a881881a3041406885910155017601e83d50086070c14787ed1a0a013c0e1828f0452082414d80ab0fbe0a8c2c881450862348422b403d807a0f540e1805d0796048a02ec1c30992161c027829f0e620a3c097866d0156123c2dc82a7103500f601e80230386013c14e829f07aa010c147805d08621ec405587310212114c2c8867b0d0a179c31c82ab0e7a20040838bb68213206c514874680bb08a4250827e807b12b42cb8229007a14c4285804304fe10c4104805d0fda100c3f4873707aa04ac229867d0cd608a42cb81e301f231d43f5403d88060f540e1828f045200f4133810919fa09a429e875084d31cc4441875916ba21b2133c043045210c41514109821214f43b041c38452165c0e1851908850946357804e82ef27544be8177130908a628282ce843f082402e412387d6048a07ac4d901e908161028042843b1924021421b96ea010a108c3a10085082e1be8042840f010c181400185de00020d1c9010b11048e52a8122832f0b9c37340f7847203da0bec17d05d106366998a5d05f223420c5ca5d10ee1ef41cb85ca83131b146c7401380260b8a078c32d08f203c20b1c8e7172e170a0aac1550abe11ec26380b51296099c106415588f611dc11a84c701f101ce68c8073061903f60eb813881f302d40c440f1946a05fa049c4c70126000c6b140c58436082a04dc2c7008501ce02a81aa8087131c021405796d222e2021c0930086075c02b803b02d2157405a816280af11dc021807703a6015c112841d18c9015e0218057169a252c261804303ae000c04d854d01260c1402b8bf1039e083414f829d01be03740cb80c508520efc3df40578006010c03b807303ae026c2a6842d00ad026e261872901f9015e02b8b9908f202d410340578986024c021830503160b9c23c81d318ca0aa402182e708f2074c6a1838717c6005c65e839102ae27c2021c47108ee03c4021809b0b0615fc261809308f20634201849d0346037c02e805701f215a45c9844f030205541088d6f13c611ec6534211973e2e5c1284155889e02d408a8155043a08a40c4c20d129503e626180df0ac6087c14f80f90ba9015e24e8189030a015c31e41a388f607f407880430136160c2bf84c303461174049804301e2026c2bf80b508f2037407c8563040f1dec14a418d88f606340fac0b5129506360ec84c301e203f404984790086026c2bf818d01be0a7c106804301e506360ec85830afe071c1bf409b89861c5c23b8a5501f9010e0788471098611e42c3847712de03f423d81d91556238c1038201175a2e9c14f82af03ea02d418788d906ca26bc021809a81e302d44a5847914ba03c419e800314f503c62388479061a2082049c47908ee11c46cf895b012603c44174141842220ea049c47108ee256c05a84c31b3e11e41038093117a20ea049c95900ee11c423c830b00aa130c6cf820708ee03f405a88b302821efc0498cd707920634157877b16150506261820708ee02d423c82d90281098e0618441062a0c7c03a8b9b083201c41b8840305b2316c00a4139827229720b0cccf0cfa1adc31383fb0b1a047c68485270d4e324a075c1d313da264c0e98c6501d629dc0288a7a81d72bd458080eb02c200c44a541f7956a328c35140af850202bc0fb426187821dfa05cc02b0a25005600a80b884bf00541344249802a0a5a0b4c01502d1081600a8204831700540c5422d802a0d9a086c0150219087e00a8368822300540884211802a0f7a106c01507ad082e00a827a840f005415f4201802a0c820ffc01508dd07b600a826083bb005433a41cb802a0ff20d7c015045906ae00a8c3e834f005430941a3802a0b3203dc01500f5066e00a825e832f00540d14175802a09da0b8c0150e3d05b600a819681fb005407e415d802a1c720a7c015131d04b600a899e8257005431a411b802a296a089c015122903ee00a8d6681df005432640e9802a3162073c0150dbd038600a8c22816b005405a40df802a083206ec0150355036600a871881af005438a40cf802a1b92066c0150e0d031e00a86f88187)) (q (ReplayFast.packedGroup 6 0x1cc4370892480070064001847702dd000e049847908f600c402180190a220344626815506ba010c2888225149e2a2c001826b065a025c116403188e200c401f80190086144401b403f88ee11ec00c8471044a00c412782550456013415d82a8806311e402180190a2203440568b1b04be252c0188477098e083423d82348063006423d850900e60952016c18b1255006610e80d10062082c108855f005a313458d8361003215342ac851c805b11e4018803f098e082c0168163106100fe105832d016a00b402a88bc806311c42af8051007e034414784b70ac611e4018830d00fe1bac1dd83c114aa13544bf810880ff034401f84790ac600c4186828f096e313408e403181a2073c0e9803101c212d40fd8d1902aa055c55940519abe010a01fc0d108e200fc23c81d30abe03840f2827d146a00c42388a5d02f627b4545892b00e62c8a01fc47b0b8100ae52e8af702e62cec1968a1f07063722007c47d1502120415d803f13da003c1a2832d069611e40288475011601fc01589bd167a1a6c3028c65036d00ae01580f708d6019a045c9c915d62bfc58183ad047219642fd86010c8e1a2c023850109fe1ee42c5852108d613ac522869f1a86132c18c4051801e0d2c23c81c9001e0d2c1a2832d00fe014425880670c760c240754051937a0144571407f95ce2714258802b00cd01de60d808c80c30aec000405f889a094202ac54d0851007600e82d6804b1fc41ac808b198d008e284801788e600a411483470686112c19680230ac201fc00b8077040611fc01282e3078201540d5888912ca013a02ac2e3078202dc06b40258052112c114807f002e009423f8343065a008c02a805f00c2101c3b7877f157101de1b0802591e60b8200bc02906860094189807f0452008c00b80f11b72080a00bc5610aa600a4225807f068600941a380230a8e157423f81fd062608a400b89771235005e1ea822900ee1f8400b84d506c6313c0d1407785162e345d7828703f606040c3826502c9009603f8029068e0d0c01185610aba08a402a8305004a14b4552809903fa0a4403b814c813300a41a3807f0aba08a42a985470046112c1a180250132246c5898cd10a3a07f400c402588fe0c14114832d153a0454690852d004a05da03fc10b00520d0c1a3844b0046151c2b0855d0862018c68c8229062a032c027816d026e0c2c06388450fda214404e880b0f8a01fc143409d829617c4694401786560a2c00b81170139031e1ea816d01960c540ad84550cf219ec33885e70282033406382631a520a2c05241418cf219c4023841b16d60504626883d0516052c40341418cfa177c3ea87c90fba2ab439a4137808e0254415841b16d6208c62687ce821700a41a1832d004608a4187847f08220c3c68c80d791122ae2014c0b5005102de13086a8805311cc04282290a12154c2b0841f0046151c2ae843109e600a4193847f016e080c285847d01ae252c0858047009e07740a081ff092a05b4292410b929608340ee814103fe053c1f682d90a3a2c5c13281d904e61eec11940d788622fc468c8677009e252c0cd816d041a050406b814f0cfa19ec18785df0bce018c5568d290e7502de2648047009e14b44a5819b02da08340a081ff0216162c1fb84e3076230bc08a8ccc80ff253c2054029802e336408b82211296013c1068969044e120452e8029067e20c423984a9131612cc6bb807f0c7e1a5430781d303be23dc13a80b6810b113c011c5610aba11242268d51010a14245248329171a005c08b847d08fe027414881370fc90066011801882df008c1024111804604420adc02317c1052601186a08287008c2a4413b80460802095c02303d904a601186ec824f008c0e54125804606ba08ec02302e90426011817081e3008c4c640ed804622da074c1ad09122eac17984b90bf5037e05d8199133902ae01180ab106e1f4403686d100161d0206bc023009e02ac5bd81fe819707e448d403d844a00f407c407d864a01ee52e800191f6074c47d80ed00fa29e423a8a7d13da01ec026830114d6032c00083b3076a2e5c53b407b88ea01ec065c47d12b501ee23a8a7d13da264c01581b90bfa16bc53c83c500f629aa03ec0cb00fa27b416a8309009a264c53d80f71b0e11ac196834516ee252a065c47d1502037c4c9847501d232046c38a7d13da29bc53581ad0cb20adc25884890bf617e432384ef1466350c0e78413135a035c06584e681d30c2406f8993034a27b2073c2391325037e184816881af0ce418e406f867e252a034c25901ad01962c9846c8017133405d81a11a02015c4d888cd031219e4342806500d22afc5be8b8f096601fc005814900de2fda005c6650b6616b4005860c80df02ec037401d80920072037c145028607aa00ec01d00de10ac2dd40cb8696252a00cc12909aa032c0e38c4f163603a404c812500322b2425281bf0b81034601180de8077016400dc32d03e9001e11480070a6a001c01d8225007a04742268108800f034400380b501cd001e00d812708020b9c0958d1705c6070c01d8c8502d2091c11e844d000e08a407883568257006c2268127080200ec068800704521d0c44b8b9f03aa2fea093c01b02b2047605a80d101cf039c3a0401b8076001c112805d093e070c14e8ce305ce07440be80e905bd001e23a803b044a0344173851f01f2) (q (ReplayFast.packedGroup 6 0xd4c2088a3714ba24ac02887c280d303845f38507008606d4012832d14ba0d5c1a981e7171200ba028c05105ea2a0a00fc1fd00d1007600380690166011c3a3801f05ce31442668b0f14ea02ec5e58b6b0cf22afc00e8b7c80d3034403480070fb101a6034804b038501a63ee80d10e6a0b3c14f8b930306167402780a10b1a04f41fd8a7908a21f3c036828300d202c44c9406984820914034406d80da1cd2038c11507dd01b60b087ca80d3010410340659a7e33a202ec6d3015500fe21089928073088c45c4023805607540038023007a0b3a011c0070086017403280d10056037401f8b0b00720d5c1a98a310862008c4bf897480730c3c089812d01f600e455b808907860b92032c32d025d0176240802b809e001c021803f07aa00ac183800f03b20344092813b038207bc02e8015129600c402c89ed0e9a286c53f8105017100ae0158037800e010c01b405d800e165c02e822901e500ae05a803f190a001c02182e700ca0c3c01589ec80cb0cb417384730b01017e14d81c280ab0b64162830e809b17645c985410302090a025c29f059d011612782ce8077075411480be806b27d40738a9880530934167402584a60b3a00fc03b0165005e02e80f8802300cc47d400d8e8201b40888821107607f40538810800f0034080844d00060d5c1a7808f002230c40c081a9000e0b24150824917ce11cc04382850b820112008c007063600342268007002205542b64011801a1134008847718350046003800d020211340e1801102b206a43b080ef0292045461881850306007c263847f069e30343fd8c1f011e0cac1b6866f002e04b4110401789e60f5413682270fe2009414480d307fe21ba008c15506ad003600b847d002e001c00681151ac610c46ba8b7500aa004402788111062017c3a0802903862d9c032402988620a3c0b589cb0902270c10c89c112f6350c11789888023003453c800d000e004400b8481022a35d40148d43016a0dbc4a587a701b100a6240811501b627b2008c035001a005c00381151ac635d45ba805500221614014828f090210c46a18b11009a012c57d8cbd070d013608a836e8097007c3f8835907ea033c14c8726802300d400680170902166c00381151ac635d45ba804d00aa012c1c08d4316220e1c0088cbd08ea0b2c57d8311078e1624249854104621fc41ac83f514a61c9c149874e80970034003811507b500d600b800d08ea03e2014c257022a0e7a00bc055025e005c0068007022a08dc4184017800e00346b18055002e02d455a8394801b001c08a807500e201540068a5d005207840fa4029801a01c402a803500962ad401486a2809701c402a8cbd070e112450f4035801a001c08a807500e2015405a803514b9003603b8007022a01c402a8481001e252c03c800d1a8611f41c0836f07fe01a2006c00f1296001c08a804d0902231c23a800d00ee01d4038805508fa1ea41cd83dd00fa012c69788e080970ad4025807b175603a42fd8375013e1ab203ec2b50ce62bcc48e8af509ea03a203dc9c9160e0edc579407988fa064a03bc07500e2013417382bd14ba0b2c23a800d0022065c213838680eb02d40ee894a80e724dc0f08a5c80e3001c1ca404d806601540038d57021a01c46b18c35009901c602a80711b0e001c0868d57009901c62cd8463030a076c0ae80e1000e04340e98d5700c6015403881930ada2e8451f832901020dac1b78dcd024d01c623e86a3072901560aa8007800601cc03b8055000e0214114856109e602d4218851100e2013c2b9804701ea20c43a0834d107622045a887f680e308a405a806508fa2ad2003c073016a01dc218805500f22d14147829d053e001c027894b03ba016408d807501660294083816b177202a42f485e50a6619ac33880e500e1001e032846500da001c410407980f201dc2a7807b0902010203dc4a50ef901e603b854f0386150403980b50862015403c84750a22019455a865d1aa20312032c83100ca1d0203cc0770a9e070c2a08073016a10c402a8079141a314c1948ab510621d04288806480f301e40e9825480f30954240830d016a2f744104065809e041c408880502d603b403c886300c901de2cd84630306358c0398055016a01dc1ff807b0d462084284883100f601f433785c280fb2e841e98d19173203f203dc47d059600345d0801105b501de6b18123081a076c0918073016a358c02a8509147e0d3435182fd02860c8c2b94073820211341a783570352166c642812d049201dc284807280ef2e2c14e807680e733745d0856504a604ac5df4055981e015412f8509032501562cd844908c606040a98d751aaa01540018193045201cc1ff847d03ee0d32039c0030b3611242318d75032611cc11480550302054c206842707761a8c35a405588920404001835680a3271c1d28af88067018c03d819105ce00cc01f83328067074c4f6803300c601ec173825d114500ce031807b007e29e41c5839d00fa0aec0e9809b05ce0144112803313ea2a4454487c31986335455a4033844a018c03d803300aa1f0c66189ee80ab0cb466f403380c601ec15d80330f8630bc55a8d7919aa2532019c033198227ba028c063007e045403e403f83a627b401f832d06120b9c361404d97ba264c418804f02be1584591403f816a0c14184800308b600de173819c8063) (ReplayFast.packedGroup 6 0x1c00180050186011c00f8001001202a4005800d012a36640b6804e80170fec53c400980060004023801f099a0014061804301f2048c027848f08622352000c003003e0014061804700020024054804f02da016c6cc800d0129002600183d5008e00140618591008600040e18123009e017c147843102da029422a81450cf6179c30a821e800b000c002801f001a000402d804e800b000c005801f0176011c00088890012056c45c80570cfe013c346800500b61cfa005c03b000209741148c648003001c0004005808e004c6314001808600040ea847303a2000c02580510bb20012000c0170a5a000453c4009808e20ac3a3841710b100060018001039a007c00b84110012109400a4009801a005c02381d307aa02ec004818900b2011c45c86790ca619f433580390362003c00582b50dba169c59586d500aa1b6a004c0170006011c42c858b001a066405d84cd0086012c21280090ffa304c405811f01be15ec13c80c08007000c0ea80008007000c00c80f90007000c003800103a60f5400888fa802701ac094400f83d200ca006c1e90039002602682ce800b329c16740038046001c07c8392800327b400688fb000629fc002800100121b0a000c00100120fc452e4001800200160028c850012063a000c013000a074400482cf044a00040f4801b14ba24ac0078473142e0e5c0718a12801f0084024800f0cd1006e00482cf044a00340da817e8003004c00081b508e6011402580d080270014642800d0012006c0c68013185e252a00dc0090d86006c0da800d001200942e082151552000400688f7027e03544a5402585ce00040da8045059e0544068401b800a002464288bf059e0024112885f000a06d400681d9059e092c004822505ce3464448802d14b9004e52e80098576001400081b508fa00240224005800a06d4000802508fa0ac40da800d0002009408c801303a20034189873e80270034239877e801f119c033400580420b3c11281bb0c06190c0078005002600bc00282cf044a06d400080210376180c321800f0026325c6bc4013857606d4000802508e600344818b84801f0014007833f0035003e00282bb00420b3c11281bb0c06190c5c281b500020094239803e800b29740da8001000a012c0144005836a0004012800d08e60b3c112800f01a100061678013000a00040da8c8508fa095200cc0070725004e0278013048a00040d94013800206d40208004800300640da800508ea00340ec823f047a0a3c15d820f002614d4000899314f204d43a5802703fa00745ba8888804f011c0e081250e7a1ce411d889e80270a7c11280d1036a001423a800d001f17040f4800f1a8d00460d3884a800b004c00284730022014a009c013004e07f4008800508e606d412a820f006200d40158c85006d00d6173800700d100c600881c28027001447c8217004e07f40088473036a0954081848f0062070c00984a5105e203c39f86bb104d004e173801302f900c647c8007007900ae02380f5012a1fd4407882f0e7e067c6248d08800b0b3c01381b5001a07640e385c103fa00441078005121600d4122805d036a00340ec81c714c2070401881b50055017601a8245036a003401385c1002207640e380051216062a01ac1b5001a009c2e0801103b2071c002890b041e00fc0da800d03b2071c0e081fd00622aec02383d5000e010c39882891336200c21884dd0e9a1fcc12d86290c4a1a043178d0107e500c602380950fea203c39f8ab118ce096a002c225004e07f40028103048a00d40da800d03b2228c0db86010d16071c0e088fb14d229941f3851f0062148c53c403187aa001c0184035801a1d0c47d806b019900161128027036a00342e081e900220fbc01a803f0e8611dc0da8225114606dc30185d70bf6183c00680af143223ec4c98a6716f22e040988133021e00140418c210d8100fe006830c806b00344838aa913a2292a013c027007e192c008803501a2086c2ec81b5017900d601a80270022034464284a30a2206d401b841080a706d4038403f806a07442398011007e034410d805197260de469b403f81a2128c28881c4807b10242054035804e0ab40da801101a214440218482804f0b3c00881b507de11cc0688511008606d42944011802208f408a4011810e0b3c0138011044a02d4196803d14b9009e0138a5d002200bc0b94027859e0894006801114ba009c017892b027204843304027801a009c109892b005f0cb405a4027801a06d40b382f9007d004600681b50022059c0018993006a08e40298953067e009c6088a78804f0cfc00681b5185e024403282f90cc2048454b40118006009c52e802f007a028c00888a2807b08dc495402f801a07cc468892a804f000c0138a5d0f86228c02886a2804f29740da800d015e06ec3018643004e00f41768121005e0a94495403d94fe01bc00682c319da34fc090802e804f00640da803d14ba1f0c45183ab004e014655a8b8900e500f652e803d001a084c699892a807b003417c818d001a079c30480ff070a0eec4768ced05d500460648c2f03790036167806300220032019cb4900b900360b48033000e014461a805103ae297405a894b007a053c0ee82bd00190146028806300c101460708be700a101a63988147008d0146034815d03ae0894196804306ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19048 : (runProg 6 (evenMask 217) (s19048,get4 s19048 0) p19048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4291 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [27, 39] [30] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h76 h78 h84 h86 h88 h92 h104 h106 h114 h126
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6465 u28 28) u40 40) u92 92) u104 104)
  have u95 := (R (R (R (R Z6466 u28 28) u40 40) u92 92) u104 104)
  have u47 := (R (R (R (R Z6467 u28 28) u40 40) u92 92) u104 104)
  have u111 := (R (R (R (R Z6468 u28 28) u40 40) u92 92) u104 104)
  have good : Claims4 f s19048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5352 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z7273 u40 40) u104 104),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,Z2274,Z3493⟩,⟨⟨(R u1 Z201 1),(R Z5569 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1480,(R (R (R (R Z7672 u28 28) u40 40) u92 92) u104 104),Z1480,Z1480⟩,(R u114 (R u113 Z2577 113) 114),Z3762⟩,⟨⟨Z455,(R (R Z6826 u28 28) u92 92),Z455,Z455⟩,⟨Z1848,(R (R Z7829 u40 40) u104 104),Z1848,Z1848⟩,(R (R Z2991 u50 50) u62 62),(R (R Z4789 u22 22) u86 86)⟩,⟨⟨(R u79 Z742 79),(R (R Z7070 u28 28) u92 92),(R u79 Z742 79),(R u79 Z742 79)⟩,(R (R (R Z2130 u97 97) u106 106) u121 121),(R u127 Z3250 127),(R Z5051 u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5373 u22 22) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1286 u81 81) u121 121),Z7460,(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,Z2327,Z3566⟩,⟨⟨Z256,Z5757,Z256,Z256⟩,⟨(R (R Z1547 u78 78) u86 86),Z7704,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,(R u114 Z2687 114),Z3828⟩,⟨⟨(R u15 Z519 15),(R (R Z6866 u40 40) u104 104),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1901,Z3073,Z4874⟩,⟨⟨(R u15 Z767 15),Z7118,(R u15 Z767 15),(R u15 Z767 15)⟩,Z2149,(R u127 Z3296 127),(R Z5092 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5395 u22 22) u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R (R Z7612 u40 40) u104 104),Z1322,Z1322⟩,Z2361,Z3637⟩,⟨⟨(R u79 Z328 79),Z5858,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1736 u50 50),(R (R Z7753 u40 40) u104 104),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R (R Z2779 u22 22) u50 50) u62 62),Z3868⟩,⟨⟨Z618,(R (R Z6910 u40 40) u104 104),Z618,Z618⟩,Z1944,(R u127 (R u126 Z3154 126) 127),(R (R (R Z4943 u22 22) u76 76) u86 86)⟩,⟨⟨Z917,(R (R Z7152 u40 40) u104 104),Z917,Z917⟩,Z2223,Z3372,(R (R Z5174 u78 78) u106 106)⟩⟩,⟨⟨⟨Z139,Z5510,Z139,Z139⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z7647 u28 28) u92 92),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,(R Z2503 u111 111),Z3704⟩,⟨⟨(R u88 Z396 88),(R (R Z6741 u40 40) u104 104),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R (R Z1814 u97 97) u115 115),Z7795,(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R (R Z2882 u24 24) u40 40),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨Z689,(R (R Z7009 u40 40) u104 104),Z689,Z689⟩,Z2015,(R u126 Z3222 126),(R (R Z5005 u76 76) u106 106)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),Z7197,(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,Z2248,Z3436,(R (R Z5329 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z7277 u40 40) u104 104),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,(R (R Z2290 u76 76) u106 106),Z3500⟩,⟨⟨(R u65 Z221 65),Z5604,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1496 u95 95),(R (R Z7676 u28 28) u92 92),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2597 49),Z3769⟩,⟨⟨Z475,Z6839,Z475,Z475⟩,⟨Z1859,Z7833,Z1859,Z1859⟩,(R u126 (R u114 Z3009 114) 126),(R (R Z4793 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),(R (R Z7100 u40 40) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2137,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R (R Z5075 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5377 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1294,(R (R Z7469 u40 40) u104 104),Z1294,Z1294⟩,(R Z2342 u111 111),Z3578⟩,⟨⟨(R Z273 u22 22),(R Z5771 u106 106),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R (R Z1629 u28 28) u31 31),(R (R Z7715 u40 40) u104 104),(R (R Z1629 u28 28) u31 31),(R (R Z1629 u28 28) u31 31)⟩,(R u84 Z2691 84),Z3832⟩,⟨⟨(R u79 Z555 79),Z6877,(R u79 Z555 79),(R u79 Z555 79)⟩,(R (R Z1922 u97 97) u117 117),(R Z3095 u28 28),(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R u79 Z794 79),Z7128,(R u79 Z794 79),(R u79 Z794 79)⟩,Z2153,Z3317,(R Z5109 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5401 u22 22) u86 86) u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1332,Z7631,Z1332,Z1332⟩,(R u126 Z2377 126),Z3649⟩,⟨⟨(R u79 Z344 79),(R (R Z6719 u28 28) u92 92),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u114 Z1757 114),Z7759,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2806,Z3885⟩,⟨⟨(R u15 Z630 15),(R (R Z6972 u28 28) u92 92),(R u15 Z630 15),(R u15 Z630 15)⟩,Z1960,(R u126 Z3210 126),(R (R (R Z4949 u22 22) u76 76) u86 86)⟩,⟨⟨(R u84 Z951 84),(R (R Z7156 u40 40) u104 104),(R u84 Z951 84),(R u84 Z951 84)⟩,Z2230,Z3380,(R (R Z5313 u22 22) u86 86)⟩⟩,⟨⟨⟨Z152,Z5533,Z152,Z152⟩,⟨(R (R Z1388 u92 92) u95 95),(R (R Z7651 u28 28) u92 92),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,(R u49 Z2515 49),Z3718⟩,⟨⟨(R u1 Z414 1),Z6747,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1820,(R (R Z7800 u40 40) u104 104),Z1820,Z1820⟩,(R Z2906 u104 104),(R (R Z4744 u76 76) u106 106)⟩,⟨⟨Z693,(R (R Z7020 u40 40) u104 104),Z693,Z693⟩,(R (R Z2025 u104 104) u111 111),(R u126 Z3226 126),(R Z5012 u76 76)⟩,⟨⟨Z1129,Z7226,Z1129,Z1129⟩,Z2252,Z3454,(R (R Z5334 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5364 u22 22) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1247,(R (R Z7355 u40 40) u104 104),Z1247,Z1247⟩,(R (R Z2294 u76 76) u106 106),Z3521⟩,⟨⟨(R u65 Z232 65),Z5700,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1501,(R (R Z7683 u28 28) u92 92),Z1501,Z1501⟩,Z2652,Z3794⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6847,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1869 u104 104),Z7848,(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u63 Z3031 63),(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),(R (R Z7110 u28 28) u92 92),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2141,(R u63 Z3272 63),(R (R (R Z5079 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5383 u22 22) u86 86) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1298,(R (R Z7567 u28 28) u92 92),Z1298,Z1298⟩,Z2348,Z3615⟩,⟨⟨(R Z295 u78 78),Z5784,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z7734 u40 40) u104 104),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,(R u49 Z2706 49),Z3849⟩,⟨⟨Z567,(R (R Z6889 u28 28) u92 92),Z567,Z567⟩,Z1930,(R Z3119 u92 92),(R (R Z4917 u76 76) u78 78)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7133,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2162,Z3324,(R (R Z5141 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5408 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1337 u92 92),(R (R Z7637 u28 28) u92 92),(R Z1337 u92 92),(R Z1337 u92 92)⟩,Z2454,Z3670⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z6724 u40 40) u104 104),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1786,Z7767,Z1786,Z1786⟩,(R u127 Z2840 127),(R (R Z4277 u22 22) u86 86)⟩,⟨⟨(R u79 Z658 79),(R (R Z6979 u28 28) u92 92),(R u79 Z658 79),(R u79 Z658 79)⟩,(R Z1972 u104 104),(R u126 Z3214 126),(R Z4968 u76 76)⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),Z7162,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,(R Z2240 u111 111),Z3397,(R (R Z5318 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z167 u20 20),Z5546,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1393 u95 95),(R (R Z7663 u28 28) u92 92),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u114 (R u113 Z2568 113) 114),Z3733⟩,⟨⟨(R u65 Z437 65),Z6759,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1827,(R (R Z7820 u40 40) u104 104),Z1827,Z1827⟩,(R u49 Z2932 49),(R Z4757 u78 78)⟩,⟨⟨Z697,Z7030,Z697,Z697⟩,Z2083,(R u63 Z3232 63),(R Z5019 u76 76)⟩,⟨⟨(R u88 Z1159 88),(R (R Z7234 u28 28) u92 92),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2256,Z3462,(R (R Z5338 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5368 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1264,(R (R Z7424 u28 28) u92 92),Z1264,Z1264⟩,(R Z2317 u47 47),Z3540⟩,⟨⟨(R u65 Z239 65),Z5747,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1527,(R (R Z7687 u28 28) u92 92),Z1527,Z1527⟩,(R (R Z2671 u20 20) u50 50),Z3813⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z6856 u40 40) u104 104),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1892,(R u127 Z3051 127),(R Z4819 u106 106)⟩,⟨⟨(R u15 Z763 15),(R (R Z7114 u28 28) u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2145,(R u127 (R u126 Z3292 126) 127),(R (R (R Z5083 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5387 u22 22) u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1308,(R (R Z7590 u40 40) u104 104),Z1308,Z1308⟩,Z2353,Z3619⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z5839 u106 106),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7749 u40 40) u104 104),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2756,Z3861⟩,⟨⟨(R Z588 u28 28),Z6896,(R Z588 u28 28),(R Z588 u28 28)⟩,Z1934,(R Z3123 u92 92),(R (R (R Z4939 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R (R Z7138 u40 40) u104 104),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,(R Z2214 u47 47),Z3352,(R (R Z5158 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5413 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1355,(R (R Z7642 u28 28) u92 92),Z1355,Z1355⟩,(R (R Z2479 u40 40) u47 47),Z3686⟩,⟨⟨(R u88 Z385 88),Z6731,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1796,(R (R Z7777 u40 40) u104 104),Z1796,Z1796⟩,Z2859,(R (R (R Z4287 u22 22) u86 86) u106 106)⟩,⟨⟨Z677,Z6995,Z677,Z677⟩,Z1977,(R u126 Z3218 126),(R Z4975 u76 76)⟩,⟨⟨(R (R u84 Z1020 84) u92 92),Z7169,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,Z2244,Z3420,(R (R Z5323 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5555,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1465,(R (R (R (R Z7668 u28 28) u40 40) u92 92) u104 104),Z1465,Z1465⟩,(R u114 (R u113 Z2573 113) 114),Z3758⟩,⟨⟨(R u65 Z447 65),(R (R Z6819 u28 28) u92 92),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1834,(R (R Z7824 u40 40) u104 104),Z1834,Z1834⟩,(R (R Z2986 u50 50) u62 62),(R (R Z4785 u22 22) u86 86)⟩,⟨⟨(R u15 Z731 15),Z7043,(R u15 Z731 15),(R u15 Z731 15)⟩,Z2105,(R u63 Z3241 63),(R (R Z5039 u76 76) u106 106)⟩,⟨⟨Z1171,Z7247,Z1171,Z1171⟩,Z2260,Z3467,(R (R (R Z5345 u22 22) u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5353 u22 22) u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1216 88),(R (R Z7274 u40 40) u104 104),(R u88 Z1216 88),(R u88 Z1216 88)⟩,Z2276,Z3495⟩,⟨⟨(R u1 Z206 1),Z5573,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1492,(R (R Z7673 u28 28) u92 92),Z1492,Z1492⟩,(R u114 Z2593 114),Z3763⟩,⟨⟨Z459,(R (R Z6827 u28 28) u92 92),Z459,Z459⟩,⟨Z1852,(R (R Z7830 u40 40) u104 104),Z1852,Z1852⟩,(R u126 (R u114 Z3002 114) 126),(R (R Z4790 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),(R (R Z7075 u40 40) u104 104),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R Z2131 u97 97) u106 106),(R u127 Z3253 127),(R Z5052 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5374 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1287 u81 81) u121 121),(R (R Z7461 u40 40) u104 104),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,Z2329,Z3569⟩,⟨⟨Z262,Z5759,Z262,Z262⟩,⟨Z1606,(R (R Z7712 u40 40) u104 104),Z1606,Z1606⟩,(R u114 (R u84 Z2688 84) 114),Z3829⟩,⟨⟨(R u15 Z524 15),(R (R Z6867 u40 40) u104 104),(R u15 Z524 15),(R u15 Z524 15)⟩,(R (R Z1918 u97 97) u117 117),Z3085,(R Z4885 u106 106)⟩,⟨⟨(R u15 Z768 15),(R (R Z7121 u40 40) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,Z2150,(R u127 Z3297 127),(R Z5104 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5397 u22 22) u86 86) u106 106),Z87,Z87⟩,⟨Z1323,(R (R Z7615 u40 40) u104 104),Z1323,Z1323⟩,Z2363,Z3639⟩,⟨⟨(R u79 Z335 79),Z5869,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1737 u50 50),Z7754,(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R u126 (R u114 Z2790 114) 126),Z3875⟩,⟨⟨(R u15 Z619 15),(R (R Z6925 u40 40) u104 104),(R u15 Z619 15),(R u15 Z619 15)⟩,Z1955,(R u127 Z3166 127),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106)⟩,⟨⟨(R Z940 u20 20),(R (R Z7153 u40 40) u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2224,Z3373,(R (R Z5175 u78 78) u106 106)⟩⟩,⟨⟨⟨Z141,Z5515,Z141,Z141⟩,⟨Z1381,(R (R Z7648 u28 28) u92 92),Z1381,Z1381⟩,(R (R Z2504 u104 104) u111 111),Z3706⟩,⟨⟨(R Z401 u104 104),Z6742,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7797 u40 40) u104 104),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R (R Z2883 u24 24) u40 40),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩,⟨⟨Z690,(R (R Z7016 u40 40) u104 104),Z690,Z690⟩,Z2016,(R u126 Z3223 126),(R Z5008 u76 76)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),Z7216,(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,Z2249,Z3437,(R (R Z5330 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5359 u22 22) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z7284,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,(R (R Z2291 u76 76) u106 106),Z3501⟩,⟨⟨(R u65 Z225 65),Z5605,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1497 u95 95),(R (R Z7677 u28 28) u92 92),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2598 49),Z3771⟩,⟨⟨Z478,(R (R Z6841 u40 40) u104 104),Z478,Z478⟩,⟨(R Z1865 u104 104),Z7836,(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z3018,(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),Z7106,(R u79 Z751 79),(R u79 Z751 79)⟩,Z2138,(R u63 Z3269 63),(R (R (R Z5076 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5378 u22 22) u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1295,(R (R Z7470 u40 40) u104 104),Z1295,Z1295⟩,(R Z2344 u111 111),Z3595⟩,⟨⟨Z277,(R Z5772 u106 106),Z277,Z277⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z7716 u40 40) u104 104),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u84 Z2692 84),Z3842⟩,⟨⟨(R u79 Z556 79),Z6881,(R u79 Z556 79),(R u79 Z556 79)⟩,(R (R Z1923 u97 97) u117 117),(R Z3096 u28 28),(R (R Z4911 u76 76) u78 78)⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z7130 u40 40) u104 104),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,Z2154,Z3318,(R Z5111 u78 78)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5404 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1333,(R (R Z7633 u28 28) u92 92),Z1333,Z1333⟩,(R u126 Z2382 126),Z3661⟩,⟨⟨(R u79 Z346 79),Z6721,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1760 u97 97) u106 106),Z7761,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,(R u63 Z2814 63),(R (R (R Z4125 u22 22) u78 78) u86 86)⟩,⟨⟨(R u15 Z634 15),(R (R (R (R Z6975 u28 28) u40 40) u92 92) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,Z1968,(R u126 Z3211 126),(R (R (R Z4950 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R Z969 u81 81) u115 115),(R (R Z7157 u40 40) u104 104),(R (R Z969 u81 81) u115 115),(R (R Z969 u81 81) u115 115)⟩,(R Z2236 u111 111),Z3392,(R (R Z5314 u22 22) u86 86)⟩⟩,⟨⟨⟨Z159,(R Z5535 u106 106),Z159,Z159⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R (R (R Z7653 u28 28) u40 40) u92 92) u104 104),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,(R u49 Z2518 49),Z3719⟩,⟨⟨(R u1 Z415 1),(R (R Z6752 u28 28) u92 92),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1821,(R (R Z7801 u40 40) u104 104),Z1821,Z1821⟩,(R u49 Z2917 49),(R Z4747 u76 76)⟩,⟨⟨Z694,(R (R Z7021 u40 40) u104 104),Z694,Z694⟩,(R (R Z2027 u104 104) u111 111),(R u126 Z3227 126),(R (R Z5014 u76 76) u106 106)⟩,⟨⟨(R (R Z1153 u24 24) u31 31),(R (R Z7228 u28 28) u92 92),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,Z2253,Z3456,(R (R Z5335 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5365 u22 22) u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1259,(R (R Z7377 u40 40) u104 104),Z1259,Z1259⟩,Z2295,Z3524⟩,⟨⟨(R u65 Z233 65),(R Z5710 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1503,(R (R Z7684 u28 28) u92 92),Z1503,Z1503⟩,Z2653,Z3799⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z6849 u40 40) u104 104),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,(R Z1870 u104 104),(R u63 Z3035 63),Z4815⟩,⟨⟨(R u15 Z760 15),(R (R (R (R Z7111 u28 28) u40 40) u92 92) u104 104),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2142,(R u63 Z3273 63),(R (R (R Z5080 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5384 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1305,(R (R (R (R Z7571 u28 28) u40 40) u92 92) u104 104),Z1305,Z1305⟩,Z2349,Z3616⟩,⟨⟨(R Z296 u86 86),(R Z5798 u106 106),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7740,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2707 49),Z3854⟩,⟨⟨Z576,Z6891,Z576,Z576⟩,Z1931,(R Z3120 u92 92),(R (R Z4918 u76 76) u78 78)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z7134,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2189,Z3325,(R Z5144 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5409 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1338 u92 92),(R (R Z7638 u28 28) u92 92),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R (R Z2476 u40 40) u47 47),Z3680⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6725,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1787,Z7768,Z1787,Z1787⟩,(R u127 Z2841 127),(R (R Z4279 u22 22) u86 86)⟩,⟨⟨(R u79 Z659 79),(R (R Z6981 u28 28) u92 92),(R u79 Z659 79),(R u79 Z659 79)⟩,(R Z1973 u104 104),(R u126 Z3215 126),(R Z4969 u76 76)⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),Z7163,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,(R Z2241 u111 111),Z3399,(R (R Z5319 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z177 84),Z5551,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1447,(R (R Z7665 u28 28) u92 92),Z1447,Z1447⟩,(R u114 (R u113 Z2569 113) 114),Z3735⟩,⟨⟨(R u65 Z440 65),Z6761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1828,(R (R Z7821 u40 40) u104 104),Z1828,Z1828⟩,Z2965,(R Z4758 u78 78)⟩,⟨⟨(R u15 Z726 15),Z7035,(R u15 Z726 15),(R u15 Z726 15)⟩,Z2084,(R u63 Z3233 63),(R (R Z5022 u76 76) u106 106)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7235 u28 28) u92 92),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2257,Z3463,(R (R Z5341 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5369 u22 22) u86 86),Z35,Z35⟩,⟨Z1273,(R (R (R (R Z7427 u28 28) u40 40) u92 92) u104 104),Z1273,Z1273⟩,(R Z2318 u47 47),Z3542⟩,⟨⟨Z244,Z5748,Z244,Z244⟩,⟨(R u126 Z1530 126),(R (R Z7690 u40 40) u104 104),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R (R Z2673 u20 20) u50 50),Z3817⟩,⟨⟨(R u15 Z513 15),Z6860,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1894,(R u127 Z3063 127),Z4820⟩,⟨⟨(R u15 Z764 15),(R (R Z7115 u28 28) u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2146,(R u127 (R u126 Z3293 126) 127),(R (R (R Z5084 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5388 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1311 u28 28),(R (R Z7598 u40 40) u104 104),(R Z1311 u28 28),(R Z1311 u28 28)⟩,Z2355,Z3620⟩,⟨⟨(R u15 Z308 15),(R Z5841 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1712,(R (R Z7750 u40 40) u104 104),Z1712,Z1712⟩,(R (R (R Z2775 u22 22) u50 50) u62 62),Z3863⟩,⟨⟨(R Z589 u28 28),Z6900,(R Z589 u28 28),(R Z589 u28 28)⟩,Z1941,Z3124,(R (R (R Z4940 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R Z889 u22 22) u50 50),Z7142,(R (R Z889 u22 22) u50 50),(R (R Z889 u22 22) u50 50)⟩,Z2217,Z3353,(R Z5160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5415 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z7644 u28 28) u92 92),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,Z2492,Z3688⟩,⟨⟨Z390,(R (R Z6736 u28 28) u92 92),Z390,Z390⟩,⟨Z1798,(R (R Z7779 u40 40) u104 104),Z1798,Z1798⟩,Z2860,(R (R Z4291 u22 22) u86 86)⟩,⟨⟨Z685,Z7000,Z685,Z685⟩,(R (R Z1998 u40 40) u47 47),(R u126 Z3219 126),(R Z4976 u76 76)⟩,⟨⟨Z1023,Z7172,Z1023,Z1023⟩,Z2245,Z3432,(R (R Z5324 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z5556,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1471 u31 31),(R (R (R (R Z7669 u28 28) u40 40) u92 92) u104 104),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u114 (R u113 Z2574 113) 114),Z3759⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z6822 u28 28) u40 40) u92 92) u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1838,(R (R Z7825 u40 40) u104 104),Z1838,Z1838⟩,(R (R Z2987 u50 50) u62 62),(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R u15 Z732 15),(R (R Z7046 u40 40) u104 104),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2107,(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z5040 u76 76) u106 106)⟩,⟨⟨(R Z1181 u95 95),Z7262,(R Z1181 u95 95),(R Z1181 u95 95)⟩,Z2261,Z3488,(R (R Z5346 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5354 u22 22) u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1217 88),(R (R Z7275 u40 40) u104 104),(R u88 Z1217 88),(R u88 Z1217 88)⟩,Z2285,Z3496⟩,⟨⟨(R u1 Z211 1),Z5577,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1494 u95 95),(R (R Z7674 u28 28) u92 92),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2595 49),Z3764⟩,⟨⟨Z471,(R (R Z6828 u28 28) u92 92),Z471,Z471⟩,⟨Z1853,(R (R Z7831 u40 40) u104 104),Z1853,Z1853⟩,(R u126 Z3004 126),(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u79 Z744 79),Z7077,(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R (R Z2133 u97 97) u106 106) u121 121),(R u127 Z3254 127),(R (R (R Z5073 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1288,Z7463,Z1288,Z1288⟩,Z2330,Z3572⟩,⟨⟨(R Z270 u22 22),(R Z5761 u106 106),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R Z7713 u40 40) u104 104),(R (R (R Z1627 u24 24) u28 28) u31 31),(R (R (R Z1627 u24 24) u28 28) u31 31)⟩,(R u114 (R u84 Z2689 84) 114),Z3830⟩,⟨⟨(R u79 Z550 79),(R (R Z6868 u40 40) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,(R Z1919 u97 97),Z3092,(R (R (R (R Z4905 u22 22) u76 76) u78 78) u86 86)⟩,⟨⟨(R u79 Z792 79),Z7123,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2151,(R u127 Z3298 127),(R Z5105 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1324,(R (R Z7616 u40 40) u104 104),Z1324,Z1324⟩,Z2366,Z3641⟩,⟨⟨(R u79 Z340 79),Z6713,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u114 Z1750 114),Z7755,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u126 Z2793 126),Z3880⟩,⟨⟨(R u15 Z621 15),(R (R Z6959 u28 28) u92 92),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1957,(R u126 Z3208 126),(R (R (R Z4946 u22 22) u76 76) u86 86)⟩,⟨⟨(R Z941 u20 20),(R (R Z7154 u40 40) u104 104),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2225,Z3375,(R Z5183 u78 78)⟩⟩,⟨⟨⟨Z146,Z5522,Z146,Z146⟩,⟨Z1382,(R (R Z7649 u28 28) u92 92),Z1382,Z1382⟩,(R (R Z2505 u104 104) u111 111),Z3708⟩,⟨⟨(R u1 Z408 1),Z6743,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R Z7798 u40 40) u104 104),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R (R Z2884 u24 24) u40 40),(R Z4737 u76 76)⟩,⟨⟨Z691,(R (R Z7017 u40 40) u104 104),Z691,Z691⟩,Z2022,(R u126 Z3224 126),(R Z5009 u76 76)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R Z7220 u40 40) u104 104),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,Z2250,Z3451,(R (R Z5331 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5360 u22 22) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z7291,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R (R Z2292 u76 76) u106 106),Z3505⟩,⟨⟨(R u65 Z226 65),Z5619,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1499 u95 95),(R (R Z7680 u28 28) u92 92),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u49 Z2610 49),Z3774⟩,⟨⟨Z483,Z6842,Z483,Z483⟩,⟨(R Z1866 u104 104),Z7839,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u63 Z3024 63),(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z7107 u28 28) u92 92),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,Z2139,(R u63 Z3270 63),(R (R (R Z5077 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5379 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1296,(R (R Z7471 u40 40) u104 104),Z1296,Z1296⟩,(R Z2345 u111 111),Z3613⟩,⟨⟨Z286,Z5775,Z286,Z286⟩,⟨(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R Z7717 u40 40) u104 104),(R (R (R Z1631 u24 24) u28 28) u31 31),(R (R (R Z1631 u24 24) u28 28) u31 31)⟩,(R u84 Z2693 84),Z3847⟩,⟨⟨(R u79 Z557 79),Z6882,(R u79 Z557 79),(R u79 Z557 79)⟩,Z1924,(R Z3097 u28 28),(R (R Z4912 u76 76) u78 78)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7131,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2155,Z3319,(R Z5112 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5405 u22 22) u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1335 u92 92),(R (R Z7635 u28 28) u92 92),(R Z1335 u92 92),(R Z1335 u92 92)⟩,(R u126 Z2388 126),Z3665⟩,⟨⟨Z353,Z6722,Z353,Z353⟩,⟨Z1765,Z7762,Z1765,Z1765⟩,(R u63 Z2815 63),(R (R (R Z4127 u22 22) u78 78) u86 86)⟩,⟨⟨(R u79 Z656 79),(R (R Z6976 u28 28) u92 92),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1970,(R u126 Z3212 126),(R Z4952 u76 76)⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z7158,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,(R Z2237 u111 111),Z3394,(R (R Z5316 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5538,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z7659 u28 28) u92 92),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,(R u49 Z2522 49),Z3721⟩,⟨⟨(R u1 Z426 1),Z6754,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1822,(R (R Z7818 u40 40) u104 104),Z1822,Z1822⟩,(R u49 Z2920 49),(R (R (R Z4752 u22 22) u78 78) u86 86)⟩,⟨⟨Z695,Z7024,Z695,Z695⟩,(R (R Z2028 u104 104) u111 111),(R u126 Z3228 126),(R Z5015 u76 76)⟩,⟨⟨(R (R Z1154 u24 24) u31 31),(R (R (R (R Z7231 u28 28) u40 40) u92 92) u104 104),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,Z2254,Z3458,(R (R Z5336 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5366 u22 22) u86 86) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1260,(R (R Z7381 u40 40) u104 104),Z1260,Z1260⟩,Z2300,Z3536⟩,⟨⟨(R u65 Z237 65),Z5713,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1506,(R (R Z7685 u28 28) u92 92),Z1506,Z1506⟩,Z2664,Z3810⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6853,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1871,(R u63 Z3037 63),Z4816⟩,⟨⟨(R u15 Z761 15),(R (R Z7112 u28 28) u92 92),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2143,(R u63 Z3274 63),(R (R (R (R Z5081 u22 22) u78 78) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5385 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1306,(R (R Z7581 u40 40) u104 104),Z1306,Z1306⟩,Z2350,Z3617⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z5807,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7741 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2719 49),Z3858⟩,⟨⟨Z580,(R (R Z6894 u40 40) u104 104),Z580,Z580⟩,Z1932,(R Z3121 u92 92),(R (R (R Z4937 u22 22) u76 76) u86 86)⟩,⟨⟨Z864,Z7135,Z864,Z864⟩,Z2191,Z3326,(R (R Z5150 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5410 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1340 u92 92),(R (R Z7640 u28 28) u92 92),(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R Z2477 u47 47),Z3683⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6728,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1788,(R (R Z7769 u40 40) u104 104),Z1788,Z1788⟩,(R u127 Z2852 127),(R (R Z4283 u22 22) u86 86)⟩,⟨⟨(R u79 Z660 79),(R (R Z6985 u40 40) u104 104),(R u79 Z660 79),(R u79 Z660 79)⟩,(R Z1974 u104 104),(R u126 Z3216 126),(R Z4970 u76 76)⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),Z7165,(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,Z2242,Z3417,(R (R (R Z5320 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5552 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1452,(R (R Z7666 u28 28) u92 92),Z1452,Z1452⟩,(R u114 (R u113 Z2570 113) 114),Z3741⟩,⟨⟨(R u65 Z441 65),(R (R Z6786 u40 40) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1832,(R (R Z7822 u40 40) u104 104),Z1832,Z1832⟩,Z2968,(R (R Z4761 u78 78) u106 106)⟩,⟨⟨(R u15 Z727 15),Z7040,(R u15 Z727 15),(R u15 Z727 15)⟩,Z2099,(R u63 Z3234 63),(R (R Z5036 u76 76) u106 106)⟩,⟨⟨(R u88 Z1162 88),(R (R Z7236 u28 28) u92 92),(R u88 Z1162 88),(R u88 Z1162 88)⟩,Z2258,Z3464,(R (R Z5342 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5370 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1283 u81 81) u121 121),(R (R Z7431 u28 28) u92 92),(R (R Z1283 u81 81) u121 121),(R (R Z1283 u81 81) u121 121)⟩,(R Z2319 u47 47),Z3553⟩,⟨⟨Z247,Z5750,Z247,Z247⟩,⟨(R u126 Z1533 126),Z7692,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u114 Z2684 114),Z3823⟩,⟨⟨(R u15 Z517 15),(R (R Z6863 u40 40) u104 104),(R u15 Z517 15),(R u15 Z517 15)⟩,Z1896,(R (R Z3068 u115 115) u121 121),Z4822⟩,⟨⟨(R u15 Z765 15),(R (R Z7116 u28 28) u92 92),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2147,(R u127 (R u126 Z3294 126) 127),(R (R (R Z5085 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5392 u22 22) u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1320,Z7604,Z1320,Z1320⟩,Z2357,Z3633⟩,⟨⟨(R u15 Z309 15),(R Z5843 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1723,(R (R Z7751 u40 40) u104 104),Z1723,Z1723⟩,(R (R Z2776 u22 22) u50 50),Z3864⟩,⟨⟨(R Z590 u28 28),(R (R Z6905 u28 28) u92 92),(R Z590 u28 28),(R Z590 u28 28)⟩,Z1942,(R u63 Z3140 63),(R (R (R Z4941 u22 22) u76 76) u86 86)⟩,⟨⟨(R u114 (R u84 Z905 84) 114),(R (R Z7145 u40 40) u104 104),(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,Z2218,Z3357,(R Z5161 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5421,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R (R (R Z7645 u28 28) u40 40) u92 92) u104 104),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2493,Z3697⟩,⟨⟨(R u88 Z391 88),Z6738,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1809,(R (R Z7780 u40 40) u104 104),Z1809,Z1809⟩,Z2870,(R (R Z4307 u22 22) u86 86)⟩,⟨⟨Z686,(R (R Z7002 u40 40) u104 104),Z686,Z686⟩,(R (R Z2001 u40 40) u47 47),(R u126 Z3220 126),(R Z4998 u76 76)⟩,⟨⟨(R Z1046 u22 22),(R (R Z7181 u40 40) u104 104),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2246,Z3433,(R (R Z5325 u22 22) u86 86)⟩⟩,⟨⟨⟨Z194,(R Z5567 u106 106),Z194,Z194⟩,⟨Z1478,(R (R (R (R Z7670 u28 28) u40 40) u92 92) u104 104),Z1478,Z1478⟩,(R u114 (R u113 Z2575 113) 114),Z3760⟩,⟨⟨(R u65 Z450 65),(R (R Z6823 u28 28) u92 92),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1846,(R (R Z7826 u40 40) u104 104),Z1846,Z1846⟩,(R Z2989 u50 50),(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u15 Z735 15),Z7048,(R u15 Z735 15),(R u15 Z735 15)⟩,Z2108,(R u127 Z3248 127),(R Z5043 u76 76)⟩,⟨⟨(R u88 (R u84 Z1213 84) 88),(R (R Z7265 u40 40) u104 104),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,Z2262,Z3489,(R (R Z5348 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5355 u22 22) u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z7276 u40 40) u104 104),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,(R Z2289 u106 106),Z3498⟩,⟨⟨(R u1 Z213 1),Z5581,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1495 u95 95),(R (R Z7675 u28 28) u92 92),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2596 49),Z3765⟩,⟨⟨Z472,(R (R Z6832 u40 40) u104 104),Z472,Z472⟩,⟨Z1858,(R (R Z7832 u40 40) u104 104),Z1858,Z1858⟩,(R u114 Z3006 114),(R (R (R Z4792 u22 22) u86 86) u106 106)⟩,⟨⟨(R u79 Z747 79),Z7096,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R (R Z2134 u97 97) u106 106) u121 121),(R u127 Z3257 127),(R (R (R Z5074 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5376 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1293,(R (R Z7468 u40 40) u104 104),Z1293,Z1293⟩,Z2340,Z3575⟩,⟨⟨(R Z272 u22 22),(R Z5768 u106 106),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R Z7714 u40 40) u104 104),(R (R (R Z1628 u24 24) u28 28) u31 31),(R (R (R Z1628 u24 24) u28 28) u31 31)⟩,Z2690,Z3831⟩,⟨⟨(R u79 Z551 79),Z6873,(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1920 u97 97) u117 117),(R Z3094 u28 28),(R (R Z4907 u76 76) u78 78)⟩,⟨⟨(R u79 Z793 79),Z7127,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2152,(R u127 Z3300 127),(R (R Z5108 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1331,(R (R Z7617 u40 40) u104 104),Z1331,Z1331⟩,Z2376,Z3642⟩,⟨⟨(R u79 Z341 79),Z6714,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u114 Z1754 114),Z7758,(R u114 Z1754 114),(R u114 Z1754 114)⟩,(R u126 (R u114 Z2796 114) 126),Z3881⟩,⟨⟨(R u15 Z622 15),(R (R Z6971 u28 28) u92 92),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1959,(R u126 Z3209 126),(R (R (R Z4948 u22 22) u76 76) u86 86)⟩,⟨⟨(R u84 Z948 84),(R (R Z7155 u40 40) u104 104),(R u84 Z948 84),(R u84 Z948 84)⟩,Z2229,Z3378,(R Z5190 u78 78)⟩⟩,⟨⟨⟨Z150,Z5532,Z150,Z150⟩,⟨Z1383,(R (R Z7650 u28 28) u92 92),Z1383,Z1383⟩,(R u49 Z2514 49),Z3716⟩,⟨⟨(R u1 Z411 1),Z6745,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1818,(R (R Z7799 u40 40) u104 104),Z1818,Z1818⟩,(R (R Z2885 u24 24) u40 40),(R Z4740 u76 76)⟩,⟨⟨Z692,(R (R Z7018 u40 40) u104 104),Z692,Z692⟩,(R (R Z2024 u104 104) u111 111),(R u126 Z3225 126),(R Z5010 u76 76)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),Z7224,(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,Z2251,Z3452,(R (R (R Z5333 u22 22) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5363 u22 22) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1235,(R (R (R (R Z7336 u28 28) u40 40) u92 92) u104 104),Z1235,Z1235⟩,(R Z2293 u76 76),Z3517⟩,⟨⟨(R u65 Z227 65),Z5622,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1500,(R (R Z7681 u28 28) u92 92),Z1500,Z1500⟩,Z2647,Z3793⟩,⟨⟨Z484,Z6843,Z484,Z484⟩,⟨(R Z1867 u104 104),Z7845,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u63 Z3025 63),(R (R Z4796 u22 22) u86 86)⟩,⟨⟨Z758,(R (R Z7108 u28 28) u92 92),Z758,Z758⟩,Z2140,(R u63 Z3271 63),(R (R (R Z5078 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5380 u22 22) u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1297,(R (R Z7472 u40 40) u104 104),Z1297,Z1297⟩,(R Z2347 u111 111),Z3614⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z5777,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u88 Z1646 88),Z7726,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u49 Z2705 49),Z3848⟩,⟨⟨(R Z562 u76 76),Z6884,(R Z562 u76 76),(R Z562 u76 76)⟩,Z1929,Z3105,(R (R (R Z4914 u76 76) u78 78) u106 106)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z7132,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2156,Z3320,(R Z5138 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5406 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1336 u92 92),(R (R (R (R Z7636 u28 28) u40 40) u92 92) u104 104),(R Z1336 u92 92),(R Z1336 u92 92)⟩,(R (R Z2396 u78 78) u106 106),Z3668⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z6723,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1770,Z7765,Z1770,Z1770⟩,(R u63 Z2826 63),(R (R Z4275 u22 22) u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z6978 u28 28) u92 92),(R u79 Z657 79),(R u79 Z657 79)⟩,(R Z1971 u104 104),(R u126 Z3213 126),(R Z4967 u76 76)⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),Z7159,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,(R Z2238 u111 111),Z3395,(R (R Z5317 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5544 u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1392 u92 92) u95 95),(R (R (R (R Z7660 u28 28) u40 40) u92 92) u104 104),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,(R (R u49 Z2524 49) u50 50),Z3722⟩,⟨⟨(R u65 Z434 65),(R (R Z6757 u40 40) u104 104),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1826,(R (R Z7819 u40 40) u104 104),Z1826,Z1826⟩,(R u49 Z2921 49),(R Z4754 u78 78)⟩,⟨⟨Z696,Z7026,Z696,Z696⟩,(R Z2029 u111 111),(R u126 Z3229 126),(R Z5017 u76 76)⟩,⟨⟨(R u88 Z1156 88),(R (R Z7232 u28 28) u92 92),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2255,Z3460,(R (R Z5337 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5367 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1262,(R (R Z7382 u40 40) u104 104),Z1262,Z1262⟩,(R Z2316 u47 47),Z3539⟩,⟨⟨(R u65 Z238 65),Z5715,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1512,(R (R Z7686 u28 28) u92 92),Z1512,Z1512⟩,(R (R Z2670 u20 20) u50 50),Z3811⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z6855,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1873,(R u127 Z3050 127),Z4817⟩,⟨⟨(R u15 Z762 15),(R (R Z7113 u28 28) u92 92),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2144,(R u127 (R u126 Z3291 126) 127),(R (R (R Z5082 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5386 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1307,Z7587,Z1307,Z1307⟩,Z2352,Z3618⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z5814,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7748 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2753,Z3860⟩,⟨⟨Z587,Z6895,Z587,Z587⟩,Z1933,(R Z3122 u92 92),(R (R (R Z4938 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u50 50),Z7136,(R (R (R Z886 u20 20) u22 22) u50 50),(R (R (R Z886 u20 20) u22 22) u50 50)⟩,(R Z2212 u47 47),Z3351,(R Z5155 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5412 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1341,(R (R Z7641 u28 28) u92 92),Z1341,Z1341⟩,(R (R Z2478 u40 40) u47 47),Z3684⟩,⟨⟨(R u88 Z382 88),Z6729,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1789,(R (R Z7776 u40 40) u104 104),Z1789,Z1789⟩,(R (R Z2855 u115 115) u117 117),(R (R (R Z4285 u22 22) u86 86) u106 106)⟩,⟨⟨(R Z669 u78 78),(R (R Z6994 u40 40) u104 104),(R Z669 u78 78),(R Z669 u78 78)⟩,(R Z1976 u104 104),(R u126 Z3217 126),(R (R Z4972 u76 76) u106 106)⟩,⟨⟨(R u88 (R u84 Z1015 84) 88),Z7166,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,Z2243,Z3418,(R (R Z5321 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5554,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1464,(R (R (R (R Z7667 u28 28) u40 40) u92 92) u104 104),Z1464,Z1464⟩,(R u114 (R u113 Z2572 113) 114),Z3756⟩,⟨⟨(R u65 Z446 65),(R (R Z6811 u40 40) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1833,(R (R Z7823 u40 40) u104 104),Z1833,Z1833⟩,Z2981,(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u15 Z728 15),Z7042,(R u15 Z728 15),(R u15 Z728 15)⟩,Z2104,(R u63 Z3237 63),(R (R Z5038 u76 76) u106 106)⟩,⟨⟨Z1168,(R (R Z7241 u40 40) u104 104),Z1168,Z1168⟩,Z2259,Z3465,(R (R Z5343 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5371 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1285 u81 81) u121 121),(R (R Z7446 u40 40) u104 104),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,Z2326,Z3564⟩,⟨⟨Z251,(R Z5754 u106 106),Z251,Z251⟩,⟨(R u126 Z1539 126),Z7696,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u114 (R u84 Z2686 84) 114),Z3826⟩,⟨⟨(R u15 Z518 15),(R (R Z6864 u40 40) u104 104),(R u15 Z518 15),(R u15 Z518 15)⟩,Z1899,Z3071,(R Z4861 u106 106)⟩,⟨⟨(R u15 Z766 15),(R (R Z7117 u28 28) u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2148,(R u127 Z3295 127),(R (R (R Z5086 u22 22) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5394 u22 22) u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1321,Z7611,Z1321,Z1321⟩,Z2359,Z3635⟩,⟨⟨(R u15 Z320 15),(R Z5848 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1735 u50 50),(R (R Z7752 u40 40) u104 104),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R (R Z2778 u22 22) u50 50) u62 62),Z3866⟩,⟨⟨(R Z591 u28 28),Z6907,(R Z591 u28 28),(R Z591 u28 28)⟩,Z1943,(R u127 (R u126 Z3153 126) 127),(R (R (R Z4942 u22 22) u76 76) u86 86)⟩,⟨⟨(R u114 (R u84 Z906 84) 114),Z7149,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,Z2219,Z3359,(R (R Z5173 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5427,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z7646 u28 28) u92 92),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R (R Z2501 u104 104) u111 111),Z3703⟩,⟨⟨(R u88 Z393 88),Z6739,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7781 u40 40) u104 104),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2880 u40 40),(R Z4561 u106 106)⟩,⟨⟨Z688,Z7003,Z688,Z688⟩,(R (R Z2002 u40 40) u47 47),(R u126 Z3221 126),(R Z5002 u76 76)⟩,⟨⟨(R Z1048 u22 22),(R (R Z7195 u40 40) u104 104),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2247,Z3434,(R (R Z5328 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5568 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1479,(R (R (R (R Z7671 u28 28) u40 40) u92 92) u104 104),Z1479,Z1479⟩,(R u114 (R u113 Z2576 113) 114),Z3761⟩,⟨⟨(R u65 Z452 65),(R (R Z6825 u28 28) u92 92),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1847,(R (R Z7828 u40 40) u104 104),Z1847,Z1847⟩,(R (R Z2990 u50 50) u62 62),(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z7052,(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,Z2109,(R u127 Z3249 127),(R Z5045 u76 76)⟩,⟨⟨(R u88 (R u84 Z1214 84) 88),(R (R Z7272 u40 40) u104 104),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,Z2273,Z3491,(R (R Z5349 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19048 ok19048)
