import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s23259 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 783712105391308828) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695939) (lf 1026943868665102432) (lf 1695939) (lf 1695939)) (node (lf 136904835670185) (lf 7969786158045244817434) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 148436083138566) (lf 878294296783290396) (lf 148436083138566) (lf 148436083138566)) (node (lf 59926672416781) (lf 1116979577060458526) (lf 59926672416781) (lf 59926672416781)) (node (lf 9076798002144061472918) (lf 1112519964609069148) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2023651) (lf 130853293113386) (lf 2023651) (lf 2023651))) (node (node (lf 84628054252196339615170568) (lf 1026916381881040942) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1515699) (lf 1116994970222805036) (lf 1515699) (lf 1515699)) (node (lf 123160135155868) (lf 1062934181702746124) (lf 123160135155868) (lf 123160135155868)) (lf 141304358985951)) (node (node (lf 122606218076303) (lf 123154631458912) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575583) (lf 963872583160873018) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 5903624714399380570126) (lf 6913040483) (lf 6913040483)) (lf 3277077))) (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 900805695703154716) (lf 1384489) (lf 1384489)) (node (lf 14966972615) (lf 136347764326512) (lf 14966972615) (lf 14966972615)) (node (lf 62129722662957) (lf 8117306070738196004896) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11812470920) (lf 107212853608476) (lf 11812470920) (lf 11812470920)) (node (lf 131403519221927) (lf 7822257249148155150376) (lf 131403519221927) (lf 131403519221927)) (node (lf 53332287234073) (lf 81372987424776) (lf 53332287234073) (lf 53332287234073)) (node (lf 16712114389) (lf 999895880608383024) (lf 16712114389) (lf 16712114389))) (node (node (lf 7969822186296669536392) (lf 900822189384204346) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543129) (lf 1008923970718318636) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 90165322481676) (lf 140202833862815) (lf 140202833862815)) (lf 70927023743041)) (node (node (lf 10625612834976808796184) (lf 1144050654123114616) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11806492703664302850080) (lf 954868682440998976) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 9003074085041039229092) (lf 130851414065166) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375401))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 9150620974244193681436) (lf 101716705222821) (lf 101716705222821)) (node (lf 1744981) (lf 135804450734092) (lf 1744981) (lf 1744981)) (node (lf 13503584177088541540398) (lf 8117459193125526880288) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 83418980840616371454885892) (lf 1026907585788018718) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 62125695688745) (lf 9150539916047970631720) (lf 62125695688745) (lf 62125695688745)) (node (lf 136903762026697) (lf 8707628889501600137224) (lf 136903762026697) (lf 136903762026697)) (node (lf 113643749955258445950812216) (lf 17180917840) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 15944730714125) (lf 1116998270033264704) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638576050203) (lf 1144050653250650156) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018337) (lf 1062946276330831884) (lf 53332690018337) (lf 53332690018337)) (lf 141304291852512)) (node (node (lf 123708011454621) (lf 756690502258327580) (lf 123708011454621) (lf 123708011454621)) (node (lf 1859779) (lf 1008916276016054344) (lf 1859779) (lf 1859779)) (node (lf 9076843046387410583718) (lf 8191093040436098662420) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565))) (node (node (node (lf 10268778631) (lf 83572212203544) (lf 10268778631) (lf 10268778631)) (node (lf 1342104577880981547) (lf 1008893184392396830) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1098999269653364884) (lf 12013830180) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 70926084186193) (lf 8117540260117842952228) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5838675991) (lf 98965375057964) (lf 5838675991) (lf 5838675991)) (node (lf 1466531) (lf 92367299149864) (lf 1466531) (lf 1466531)) (node (lf 14832853147) (lf 720657306387382284) (lf 14832853147) (lf 14832853147)) (node (lf 8389615675) (lf 1153043558988234832) (lf 8389615675) (lf 8389615675))) (node (node (lf 14832345237) (lf 116557561593940) (lf 14832345237) (lf 14832345237)) (node (lf 12886425780) (lf 1116988373153480750) (lf 12886425780) (lf 12886425780)) (node (lf 141302345490653) (lf 130849266335756) (lf 141302345490653) (lf 141302345490653)) (lf 3211529)) (node (node (lf 29140078370853) (lf 954848888547016732) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535120453641) (lf 9150611997831264501844) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129454227497) (lf 8707854076080038838292) (lf 62129454227497) (lf 62129454227497)) (lf 3522881)))) (node (node (node (node (lf 286739) (lf 3211615) (lf 286739) (lf 286739)) (node (lf 6912548903) (lf 8264979100320919928860) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 1117015861212676192) (lf 1794243) (lf 1794243)) (node (lf 9150634525732254580904) (lf 120956614574106) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671480967) (lf 878304192388087836) (lf 10671480967) (lf 10671480967)) (node (lf 1433647) (lf 837761893560320040) (lf 1433647) (lf 1433647)) (node (lf 48934106603593) (lf 666607512983797768) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056371) (lf 8117540263416377835562) (lf 2056371) (lf 2056371))) (node (node (lf 119307817394327) (lf 864790093830291508) (lf 119307817394327) (lf 119307817394327)) (node (lf 1564839) (lf 1144019866924613676) (lf 1564839) (lf 1564839)) (node (lf 69825498701911) (lf 765699900402040844) (lf 69825498701911) (lf 69825498701911)) (lf 9445881521099733975230)) (node (node (lf 8191210140627843104910) (lf 1117018061242564708) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325179) (lf 9150611983537613340730) (lf 17114325179) (lf 17114325179)) (node (lf 15772475619) (lf 8117261024846317568014) (lf 15772475619) (lf 15772475619)) (lf 3473689))) (node (node (node (lf 1409359877) (lf 3342703) (lf 1409359877) (lf 1409359877)) (node (lf 57727112224777) (lf 9150539909450900865052) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966972559) (lf 666607519627640840) (lf 14966972559) (lf 14966972559)) (node (lf 15906717924) (lf 8117333092335960277024) (lf 15906717924) (lf 15906717924))) (node (node (lf 10403094675) (lf 107212853706780) (lf 10403094675) (lf 10403094675)) (node (lf 131403384938639) (lf 837761897989619752) (lf 131403384938639) (lf 131403384938639)) (node (lf 119311441764553) (lf 8117261021547782684680) (lf 119311441764553) (lf 119311441764553)) (node (lf 16443416757) (lf 8781641067768174051376) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 1026922978950807610) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639513) (lf 123152819290156) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194702) (lf 792726996127137804) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 70926889590849)) (node (node (lf 10625756967207516209176) (lf 83571205570584) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744817) (lf 1008911877969543232) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099008067021611172) (lf 84672327663636) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 85770229383196) (lf 128104447385737) (lf 128104447385737)) (node (lf 102762974726248130400632852) (lf 738671710735466516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144045712696983726) (lf 8560280130087163756576) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117108525703317) (lf 86870747742238) (lf 117108525703317) (lf 117108525703317)) (node (lf 11216124826914795126824) (lf 8412724196293774934056) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709622395033) (lf 122054918258696) (lf 123709622395033) (lf 123709622395033)) (node (lf 141303956283609) (lf 129757136912476) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 51129505521685) (lf 963880280748900424) (lf 51129505521685) (lf 51129505521685)) (node (lf 11585104751532957909018) (lf 837765196524503086) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332555800657) (lf 14496235532) (lf 53332555800657) (lf 53332555800657)) (lf 141303889002688)) (node (node (lf 15101075617) (lf 7822176177757792567324) (lf 15101075617) (lf 15101075617)) (node (lf 1468229559387750471) (lf 1035937872975020104) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129454243941) (lf 96766955749396) (lf 62129454243941) (lf 62129454243941)) (lf 3408183))) (node (node (node (lf 92919001325701) (lf 900827138058944536) (lf 92919001325701) (lf 92919001325701)) (node (lf 1053937981793255562) (lf 1144001175226777630) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 103367511432038939215151174) (lf 1112518862144634928) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129454063665) (lf 8560289139485441769508) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 116561319460908) (lf 10268893319) (lf 10268893319)) (node (lf 11363716797751741530148) (lf 1144006672785571880) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14698569883) (lf 990873288056143884) (lf 14698569883) (lf 14698569883)) (node (lf 17114816699) (lf 9445723876413158424664) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165851) (lf 116561319788628) (lf 52229017165851) (lf 52229017165851)) (node (lf 12886376604) (lf 864790092823658548) (lf 12886376604) (lf 12886376604)) (node (lf 141302345490593) (lf 1044956066809085964) (lf 141302345490593) (lf 141302345490593)) (lf 3195149)) (node (node (lf 88255274414891845003001860) (lf 85769423519772) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333810761) (lf 1035944470850093140) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642313) (lf 6051252716781923729434) (lf 66528037642313) (lf 66528037642313)) (lf 3260743)))) (node (node (node (node (lf 1204357) (lf 3342687) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 837755300919853084) (lf 11342766215) (lf 11342766215)) (node (lf 1925259) (lf 1117018059967430756) (lf 1925259) (lf 1925259)) (node (lf 15906726115) (lf 8117540254620284813338) (lf 15906726115) (lf 15906726115))) (node (node (lf 10805698697) (lf 954848892238331932) (lf 10805698697) (lf 10805698697)) (node (lf 61026049810447) (lf 1026913080728453160) (lf 61026049810447) (lf 61026049810447)) (node (lf 66526426882121) (lf 990866690986311688) (lf 66526426882121) (lf 66526426882121)) (node (lf 8389599349) (lf 8781713122063677227050) (lf 8389599349) (lf 8389599349))) (node (node (lf 119307817394325) (lf 1008905281906409524) (lf 119307817394325) (lf 119307817394325)) (node (lf 2023591) (lf 109959484866604) (lf 2023591) (lf 2023591)) (node (lf 1576329145255452758) (lf 990879885126008844) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 70927023841401)) (node (node (lf 18144022470681) (lf 126456924340326) (lf 18144022470681) (lf 18144022470681)) (node (lf 1581121) (lf 1116994970223247418) (lf 1581121) (lf 1581121)) (node (lf 13134604255219359170596) (lf 93468018163726) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3277083))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (node (lf 89464347790445215167578120) (lf 9371909845535072895004) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 1513271053890756680) (lf 135800692178956) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1957999) (lf 8191147090228696973344) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 783713205909569566) (lf 14161240211) (lf 14161240211)) (node (lf 8781442908838841073806) (lf 8486403086197690269736) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136904298930391) (lf 90169080578056) (lf 136904298930391) (lf 136904298930391)) (node (lf 974935) (lf 129755660517446) (lf 974935) (lf 974935))) (node (node (lf 8043492070650799079562) (lf 107214866972730) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 16711622837) (lf 1117018059967332396) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 999892582073188364) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 70926621089889)) (node (node (lf 106113677910169) (lf 1008889886931681304) (lf 106113677910169) (lf 106113677910169)) (node (lf 17248559281) (lf 1144019866925006912) (lf 17248559281) (lf 17248559281)) (node (lf 108203214782563847118569510) (lf 87970862596116) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3457325))) (node (node (node (lf 13356032135) (lf 3539325) (lf 13356032135) (lf 13356032135)) (node (lf 6789194545579406164104) (lf 1144000075715805212) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 119311307530389) (lf 806241100657721370) (lf 119311307530389) (lf 119311307530389)) (node (lf 62129856946257) (lf 8117333094534983532580) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 6641530511650192507012) (lf 864783496760524840) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11879702697) (lf 8486529186987256873000) (lf 11879702697) (lf 11879702697)) (node (lf 8265118743802991411352) (lf 1071931485487497224) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 136904835801273) (lf 140752387571806) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10805813403) (lf 109960491827272) (lf 10805813403) (lf 10805813403)) (node (lf 16845856939) (lf 954858786836348974) (lf 16845856939) (lf 16845856939)) (node (lf 70925010313249) (lf 15838576652) (lf 70925010313249) (lf 70925010313249)) (lf 3318163)) (node (node (lf 11208532131) (lf 756690506821730332) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093634) (lf 1144024264971518024) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 9932767252) (lf 66528037642343) (lf 66528037642343)) (lf 3391803))) (node (node (node (lf 13490266249) (lf 1026904287253135384) (lf 13490266249) (lf 13490266249)) (node (lf 26941055131685) (lf 900806794409476126) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441748167) (lf 16577790056) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007733) (lf 792726998274670634) (lf 1007733) (lf 1007733))) (node (node (lf 14429642887) (lf 9329049644) (lf 14429642887) (lf 14429642887)) (node (lf 12416622741) (lf 95665028186156) (lf 12416622741) (lf 12416622741)) (node (lf 53332555767837) (lf 738675003700232204) (lf 53332555767837) (lf 53332555767837)) (node (lf 14020102025499227619420) (lf 9445804952201567518828) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 52228882915343) (lf 1035945571368353878) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 9371954894725486215220) (lf 8523358271) (lf 8523358271)) (node (lf 141302345441441) (lf 1062971565098647564) (lf 141302345441441) (lf 141302345441441)) (lf 3162383)) (node (node (lf 125906229436579) (lf 6862972507520915324956) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107668906183) (lf 1117009264142909524) (lf 128107668906183) (lf 128107668906183)) (node (lf 108807456308923179341512744) (lf 8117288053041151606810) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3211601)))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 1204363) (lf 1204363)) (node (lf 11745419399) (lf 8412616103305648078876) (lf 11745419399) (lf 11745419399)) (node (lf 663565) (lf 1117019159479058534) (lf 663565) (lf 663565)) (node (lf 16846282987) (lf 9445723842328297963546) (lf 16846282987) (lf 16846282987))) (node (node (lf 96767761825928) (lf 1008913529384468508) (lf 96767761825928) (lf 96767761825928)) (node (lf 91277957943850287122169894) (lf 1144006672784916520) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 53332287332377) (lf 639585919246123016) (lf 53332287332377) (lf 53332287332377)) (node (lf 8389566549) (lf 120958090969136) (lf 8389566549) (lf 8389566549))) (node (node (lf 119309428072601) (lf 1116991672963498036) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639465) (lf 116555749425196) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195735) (lf 1071944679626637324) (lf 123710025195735) (lf 123710025195735)) (lf 70927023808625)) (node (node (lf 53330676293663) (lf 13087244400) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806492703664705568816) (lf 9372062984415078187066) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 134706081112293) (lf 792711605111881742) (lf 134706081112293) (lf 134706081112293)) (lf 3211553))) (node (node (node (lf 90169886703749) (lf 3424633) (lf 90169886703749) (lf 90169886703749)) (node (lf 97318121824421) (lf 1008892086760243228) (lf 97318121824421) (lf 97318121824421)) (node (lf 14295916691) (lf 974860) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 120957017227296) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46731190542357) (lf 900806796221415454) (lf 46731190542357) (lf 46731190542357)) (node (lf 26941189365801) (lf 9371846801737359360040) (lf 26941189365801) (lf 26941189365801)) (node (lf 136903762043033) (lf 93467615510536) (lf 136903762043033) (lf 136903762043033)) (node (lf 2023639) (lf 14898937936) (lf 2023639) (lf 2023639))) (node (node (lf 1286173) (lf 963875882702389312) (lf 1286173) (lf 1286173)) (node (lf 12416524441) (lf 136347495825452) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 96762392346636) (lf 53332690051153) (lf 53332690051153)) (lf 141304358969569)) (node (node (lf 10805813401) (lf 7895918118056491204636) (lf 10805813401) (lf 10805813401)) (node (lf 141300197630113) (lf 8265096218100487585864) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407277777063) (lf 8781370836397368541204) (lf 131407277777063) (lf 131407277777063)) (lf 3211569))) (node (node (node (lf 9740205152082650513412) (lf 3539327) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8560118009301034107016) (lf 9150341752166807830558) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 134705007206549) (lf 1112482577186635808) (lf 134705007206549) (lf 134705007206549)) (node (lf 70926084202577) (lf 8707655926492527198244) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 7822230220957683957892) (lf 1116985075893731368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434227) (lf 1035920280788975656) (lf 434227) (lf 434227)) (node (lf 9150593986187708924056) (lf 792711602964119564) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 9187586568371679461560) (lf 999917870841004112) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14832345243) (lf 963886877818667092) (lf 14832345243) (lf 14832345243)) (node (lf 12953542837) (lf 9150611976940543574062) (lf 12953542837) (lf 12953542837)) (node (lf 70925010214945) (lf 118753162035212) (lf 70925010214945) (lf 70925010214945)) (lf 3514795)) (node (node (lf 15235080355) (lf 783712100156801052) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 8412724220483030745172) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500754985) (lf 8117540251321749930004) (lf 66527500754985) (lf 66527500754985)) (lf 3375425))) (node (node (node (lf 1269899) (lf 83572212858904) (lf 1269899) (lf 1269899)) (node (lf 59926403964965) (lf 1008893185466564638) (lf 59926403964965) (lf 59926403964965)) (node (lf 122609976631495) (lf 135805256138832) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056437) (lf 8781442906086034505770) (lf 2056437) (lf 2056437))) (node (node (lf 48930482233365) (lf 139647305891884) (lf 48930482233365) (lf 48930482233365)) (node (lf 16443154581) (lf 98964368425004) (lf 16443154581) (lf 16443154581)) (node (lf 68725718556701) (lf 891797393312530444) (lf 68725718556701) (lf 68725718556701)) (lf 2089087)) (node (node (lf 122606352326807) (lf 1144031962425442390) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523341871) (lf 954865383100809274) (lf 8523341871) (lf 8523341871)) (node (lf 1153045214564941984) (lf 1153049056546455564) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3293455)) (node (node (lf 810740302977712260) (lf 8264925057125391384604) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127557845983430) (lf 1035945569556414550) (lf 127557845983430) (lf 127557845983430)) (node (lf 136904835915945) (lf 8117333089037425393690) (lf 136904835915945) (lf 136904835915945)) (lf 3342673))))) (node (node (node (node (node (lf 286725) (lf 3424599) (lf 286725) (lf 286725)) (node (lf 1026919682362613892) (lf 9371729701549977747484) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1794255) (lf 1117015860944175200) (lf 1794255) (lf 1794255)) (node (lf 1117020816129425608) (lf 8117360110635189665818) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 148437156880390) (lf 85771235459100) (lf 148437156880390) (lf 148437156880390)) (node (lf 59926403915789) (lf 86869741010974) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798001593970114710) (lf 1153057309057876060) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023635) (lf 990885382684540970) (lf 2023635) (lf 2023635))) (node (node (lf 84628054252200188107210760) (lf 95666840666158) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564857) (lf 102262903357484) (lf 1564857) (lf 1564857)) (node (lf 121510666338460) (lf 1071941381091704844) (lf 121510666338460) (lf 121510666338460)) (lf 140204578824415)) (node (node (lf 7010483411371519295630) (lf 1144037459983581280) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 17114341567) (lf 8412724206189379584058) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 6051198666989325418510) (lf 15504023779) (lf 15504023779)) (lf 3375385))) (node (node (node (lf 1597603) (lf 3260783) (lf 1597603) (lf 1597603)) (node (lf 57727112241161) (lf 8265096193911231774748) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040714439) (lf 1144050653250650224) (lf 16040714439) (lf 16040714439)) (node (lf 68727060930605) (lf 8560027928508030550048) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1204243) (lf 1116978478823964700) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 8412553059507934543912) (lf 131404458762415) (lf 131404458762415)) (node (lf 66526963769369) (lf 8117233999950018412552) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712114357) (lf 8117540266714912718896) (lf 16712114357) (lf 16712114357))) (node (node (lf 7969822190145161576584) (lf 954865384912748602) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8120705081) (lf 1117010363385823276) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612319) (lf 990882084149297164) (lf 140202699612319) (lf 140202699612319)) (lf 70927023611969)) (node (node (lf 10625756950164884652056) (lf 139647305891964) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12953575601) (lf 9371900858127027437632) (lf 12953575601) (lf 12953575601)) (node (lf 1062977070778040484) (lf 5903651739295679725588) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424553))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 97318121808009) (lf 1035913684524515356) (lf 97318121808009) (lf 97318121808009)) (node (lf 64327672078421) (lf 135804584968204) (lf 64327672078421) (lf 64327672078421)) (node (lf 131407411994799) (lf 999887084515360800) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83418980840616371656237060) (lf 1035914785042776094) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737416605737) (lf 954855488301465640) (lf 35737416605737) (lf 35737416605737)) (node (lf 119311307448473) (lf 108860778528776) (lf 119311307448473) (lf 119311307448473)) (node (lf 113643491687329514818043960) (lf 122060286967896) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 51129237069845) (lf 105562445414464) (lf 51129237069845) (lf 51129237069845)) (node (lf 67623924883483) (lf 139646433460268) (lf 67623924883483) (lf 67623924883483)) (node (lf 70925010329681) (lf 1071953475719790604) (lf 70925010329681) (lf 70925010329681)) (lf 141304291852480)) (node (node (lf 12953329817) (lf 6420223628153316507676) (lf 12953329817) (lf 12953329817)) (node (lf 1630279) (lf 8486529204579442917448) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 8560027921910960783380) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3473717))) (node (node (node (lf 92919001325703) (lf 810731505138958360) (lf 92919001325703) (lf 92919001325703)) (node (lf 1342104577746755618) (lf 86868935147550) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 1098999269854716052) (lf 1112510065246175268) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 62129722499121) (lf 8560280132286187012132) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5838725143) (lf 102263909990444) (lf 5838725143) (lf 5838725143)) (node (lf 1466515) (lf 1144006672785473576) (lf 1466515) (lf 1466515)) (node (lf 14967070931) (lf 792714901499052044) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 1153049056546455632) (lf 8523833403) (lf 8523833403))) (node (node (lf 990879889489084564) (lf 116561319690324) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 105565599989916) (lf 95665834033198) (lf 105565599989916) (lf 105565599989916)) (node (lf 123710025212065) (lf 140746078945292) (lf 123710025212065) (lf 123710025212065)) (lf 3227913)) (node (node (lf 55528357437477) (lf 963856087935975452) (lf 55528357437477) (lf 55528357437477)) (node (lf 57730333745223) (lf 1026937271595335764) (lf 57730333745223) (lf 57730333745223)) (node (lf 66527500738633) (lf 8560289130689348747284) (lf 66527500738633) (lf 66527500738633)) (lf 3547567)))) (node (node (node (node (lf 1161947396767268868) (lf 3277151) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 6912598055) (lf 8486340029205837201436) (lf 6912598055) (lf 6912598055)) (node (lf 1925315) (lf 1144037459111149664) (lf 1925315) (lf 1925315)) (node (lf 1117020816129196200) (lf 127553684439066) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 11745353871) (lf 864776899690758172) (lf 11745353871) (lf 11745353871)) (node (lf 26941189349391) (lf 900812289283031080) (lf 26941189349391) (lf 26941189349391)) (node (lf 66526426882133) (lf 693629111150673928) (lf 66526426882133) (lf 66526426882133)) (node (lf 1859795) (lf 8191345254109859774506) (lf 1859795) (lf 1859795))) (node (node (lf 119307280507017) (lf 900818890849321012) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564823) (lf 963880277192015916) (lf 1564823) (lf 1564823)) (node (lf 53332690001951) (lf 792721498568917004) (lf 53332690001951) (lf 53332690001951)) (lf 9445881518900173848766)) (node (node (lf 8191210140627843072142) (lf 125353654714468) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 1035930176393625658) (lf 12819226783) (lf 12819226783)) (node (lf 15504007331) (lf 6493974567954688507918) (lf 15504007331) (lf 15504007331)) (lf 3490073))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 954848891231698972) (lf 57727649128457) (lf 57727649128457)) (node (lf 16040714383) (lf 12013600776) (lf 16040714383) (lf 16040714383)) (node (lf 1941738) (lf 8560054950105794822176) (lf 1941738) (lf 1941738))) (node (node (lf 14161191059) (lf 1144000076588236828) (lf 14161191059) (lf 14161191059)) (node (lf 131404458745999) (lf 8265006128515753967656) (lf 131404458745999) (lf 131404458745999)) (node (lf 136903762043093) (lf 8559982879317617229832) (lf 136903762043093) (lf 136903762043093)) (node (lf 991351) (lf 8781695110963702595632) (lf 991351) (lf 991351))) (node (node (lf 1270031589472165906) (lf 102263910432826) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12953526453) (lf 1117015860944044076) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 11408850956) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 70926889525345)) (node (node (lf 10805829789) (lf 810731503327019032) (lf 10805829789) (lf 10805829789)) (node (lf 141300197744801) (lf 9371954901322555981888) (lf 141300197744801) (lf 141300197744801)) (node (lf 1892455) (lf 8117261028144852451348) (lf 1892455) (lf 1892455)) (lf 3260715))) (node (node (node (lf 11208351879) (lf 3441021) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222793) (lf 1144000075715706908) (lf 101716705222793) (lf 101716705222793)) (node (lf 12544308436063486623764) (lf 1112485874916261908) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1076488969238724782) (lf 8707854082677108604960) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 99516071190661) (lf 1144001176099864606) (lf 99516071190661) (lf 99516071190661)) (node (lf 11216124835161333678124) (lf 1008898683024703528) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 136904298930329) (lf 127552476479496) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238745) (lf 140752253354076) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 51129505521677) (lf 1008916277022687304) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325099) (lf 900815590502498350) (lf 12819325099) (lf 12819325099)) (node (lf 70925010313305) (lf 14764703756) (lf 70925010313305) (lf 70925010313305)) (lf 3162371)) (node (node (lf 8265006124671624773784) (lf 7895963154052764991516) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1468220762355195910) (lf 9150620998433449492552) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 66527500755045) (lf 792714903646765076) (lf 66527500755045) (lf 66527500755045)) (lf 3424567))) (node (node (node (lf 110511187370117) (lf 954846693215076376) (lf 110511187370117) (lf 110511187370117)) (node (lf 1053944579064422538) (lf 783713204097630238) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 103367511432038939215151126) (lf 16577511494) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926083956785) (lf 8781713118765142343716) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429659287) (lf 123154631229484) (lf 14429659287) (lf 14429659287)) (node (lf 11363716797751741530132) (lf 900815587817930796) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16846119067) (lf 999880487445102604) (lf 16846119067) (lf 16846119067)) (node (lf 1144052309766652090) (lf 9445732883612413182040) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 18144022421519) (lf 1144030862913814612) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 954862084565925940) (lf 1564735) (lf 1564735)) (node (lf 141302345474265) (lf 1062970465587003404) (lf 141302345474265) (lf 141302345474265)) (lf 3244301)) (node (node (lf 88255274414894044026257412) (lf 1116978477548273692) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933703852041) (lf 1117009263874408532) (lf 48933703852041) (lf 48933703852041)) (node (lf 66528037642281) (lf 6272613645666841002010) (lf 66528037642281) (lf 66528037642281)) (lf 3293511)))) (node (node (node (node (lf 1335429) (lf 3375457) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 9371783744745506291740) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173398139018) (lf 1117018060235931748) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 16846266603) (lf 8191345245313766752282) (lf 16846266603) (lf 16846266603))) (node (node (lf 11879440521) (lf 954870333855924252) (lf 11879440521) (lf 11879440521)) (node (lf 61026049777679) (lf 92366493286440) (lf 61026049777679) (lf 61026049777679)) (node (lf 48934106505241) (lf 1044909887320064008) (lf 48934106505241) (lf 48934106505241)) (node (lf 8121131109) (lf 9445795908718429044778) (lf 8121131109) (lf 8121131109))) (node (node (lf 101715094446217) (lf 1026919680415924276) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361316282518) (lf 963886874261880876) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1576312652513853470) (lf 999887084514967564) (lf 1576312652513853470) (lf 1576312652513853470)) (lf 70927023841393)) (node (node (lf 53328528793629) (lf 1117019160754192486) (lf 53328528793629) (lf 53328528793629)) (node (lf 70922862583841) (lf 102262903799866) (lf 70922862583841) (lf 70922862583841)) (node (lf 130307766132963) (lf 765690007347609614) (lf 130307766132963) (lf 130307766132963)) (lf 3326235))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 89464347826474012186542088) (lf 8412724189696705167388) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 5839167571) (lf 135801497583628) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 8560081971703559094304) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7748434236364146507923) (lf 810734803673841694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651726) (lf 900812291967615016) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 123709622509721) (lf 8117306057544056471560) (lf 123709622509721) (lf 123709622509721)) (node (lf 2040055) (lf 140750776959046) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539944263818) (lf 1144016569262653498) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526441) (lf 125352647884844) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 1044928579017981964) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70926621089857)) (node (node (lf 12953329823) (lf 1008889887736987672) (lf 12953329823) (lf 12953329823)) (node (lf 17248559265) (lf 1116998269026631744) (lf 17248559265) (lf 17248559265)) (node (lf 131407277777123) (lf 8117288049742616723476) (lf 131407277777123) (lf 131407277777123)) (lf 3359023))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 8560118009301034123428) (lf 756691601769955358) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 121510330785941) (lf 1112485875318915098) (lf 121510330785941) (lf 121510330785941)) (node (lf 62129856946225) (lf 9445498667844487168036) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7822122132367603810436) (lf 1008898684836642856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12953460911) (lf 1026913081534218280) (lf 12953460911) (lf 12953460911)) (node (lf 9150593986187843240088) (lf 8191345235418162102280) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 9445854497302812360920) (lf 140753058660456) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 121506840682651) (lf 1117002668079775816) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 963865985285799982) (lf 16845856923) (lf 16845856923)) (node (lf 70925010280529) (lf 15972810764) (lf 70925010280529) (lf 70925010280529)) (lf 3416479)) (node (node (lf 11476967587) (lf 9150341751067296202780) (lf 11476967587) (lf 11476967587)) (node (lf 7896134315035445444742) (lf 1117002667073142856) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243913) (lf 120956211920916) (lf 62129454243913) (lf 62129454243913)) (lf 3440955))) (node (node (node (lf 110512261243017) (lf 1035911486507892760) (lf 110512261243017) (lf 110512261243017)) (node (lf 26941055131661) (lf 954849989938020382) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610110881991) (lf 135802974240838) (lf 122610110881991) (lf 122610110881991)) (node (lf 811091) (lf 8117360119431282688042) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 136348770959404) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 1116988373152940076) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389402717) (lf 765696601867108364) (lf 8389402717) (lf 8389402717)) (lf 14020102025499227553884)) (node (node (lf 86441664369572614550798358) (lf 117657073221718) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228341807) (lf 98964368916532) (lf 4228341807) (lf 4228341807)) (node (lf 1153045214564942040) (lf 1071978764487606284) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3211535)) (node (node (lf 125906229469349) (lf 7379481341585722294300) (lf 125906229469349) (lf 125906229469349)) (node (lf 119310502125705) (lf 9372062998708729348180) (lf 119310502125705) (lf 119310502125705)) (node (lf 136904835916005) (lf 6493992588950267789338) (lf 136904835916005) (lf 136904835916005)) (lf 3244369)))) (node (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 15503581351) (lf 8486403079600620503068) (lf 15503581351) (lf 15503581351)) (node (lf 893021) (lf 126452159610982) (lf 893021) (lf 893021)) (node (lf 15772442795) (lf 8781650062872800903194) (lf 15772442795) (lf 15772442795))) (node (node (lf 10738581640) (lf 1026906486276390940) (lf 10738581640) (lf 10738581640)) (node (lf 91277957943850287122137102) (lf 7822203205952626606120) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 66526426865737) (lf 5682263782215928414216) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566517) (lf 130853695766576) (lf 8389566517) (lf 8389566517))) (node (node (lf 6789122479188201341064) (lf 98965375647796) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825639449) (lf 1117009263874179116) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 1153009474127265804) (lf 140202833862875) (lf 140202833862875)) (lf 70927023808609)) (node (node (lf 53328528777241) (lf 139647305891952) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806492703664705568800) (lf 1144016568390221882) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 130307766132901) (lf 8117360104038119899150) (lf 130307766132901) (lf 130307766132901)) (lf 3277089))) (node (node (node (lf 1006706695) (lf 3449251) (lf 1006706695) (lf 1006706695)) (node (lf 92919941079177) (lf 9371954881531346681884) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698602707) (lf 2023436) (lf 14698602707) (lf 14698602707)) (node (lf 1648386740367253606) (lf 127554087092256) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 46732801155093) (lf 954849991749959710) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737416622125) (lf 8265096200508301541416) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622493385) (lf 765686708812726280) (lf 123709622493385) (lf 123709622493385)) (node (lf 70926621024345) (lf 15570108496) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 18143888236565) (lf 1008911878976176192) (lf 18143888236565) (lf 18143888236565)) (node (lf 16711622825) (lf 8322416684) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 990888681219162124) (lf 70925010329693) (lf 70925010329693)) (lf 141304358969537)) (node (node (lf 123705863938201) (lf 8264852999531353325596) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933327044768) (lf 954873079682203720) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 128108608413863) (lf 90169885884436) (lf 128108608413863) (lf 128108608413863)) (lf 3309873))) (node (node (node (lf 79791760605869319544422404) (lf 3309953) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1400875) (lf 756691607138664478) (lf 1400875) (lf 1400875)) (node (lf 1098999269854716114) (lf 1112485875721568288) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 70926084202545) (lf 11006509092) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 7822230220957885309060) (lf 92368305881128) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 483379) (lf 9150620980841263448104) (lf 483379) (lf 483379)) (node (lf 14967087323) (lf 9529573388) (lf 14967087323) (lf 14967087323)) (node (lf 9445854497302006923448) (lf 1153040260453302352) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10805813397) (lf 1008922874092453972) (lf 10805813397) (lf 10805813397)) (node (lf 12953542813) (lf 1026916380874407982) (lf 12953542813) (lf 12953542813)) (node (lf 106390194929471084095537184) (lf 120952453726220) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3547567)) (node (node (lf 15235113123) (lf 837755296490553372) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 1008922872280514644) (lf 1646665) (lf 1646665)) (node (lf 57731273269289) (lf 9445705824631253565460) (lf 57731273269289) (lf 57731273269289)) (lf 3408193))) (node (node (node (lf 1400971) (lf 1143997877564981272) (lf 1400971) (lf 1400971)) (node (lf 59926403964941) (lf 1008893186271871006) (lf 59926403964941) (lf 59926403964941)) (node (lf 122609976533143) (lf 140754065293392) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007267) (lf 108863060230186) (lf 2007267) (lf 2007267))) (node (node (lf 48929945329673) (lf 954858787842981934) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002839869819446395028) (lf 954865381221548076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709890928797) (lf 84667764260876) (lf 123709890928797) (lf 123709890928797)) (lf 70927023726687)) (node (node (lf 105014166282383) (lf 1026943869671735392) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341855) (lf 9150539925943575281722) (lf 8523341855) (lf 8523341855)) (node (lf 1153045214564909216) (lf 1071986461069115404) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3326223)) (node (node (lf 1026919682362613922) (lf 8486285986010308657180) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 118760746303624) (lf 9150621006130030886998) (lf 118760746303624) (lf 118760746303624)) (node (lf 136904835899593) (lf 8560054946807259938842) (lf 136904835899593) (lf 136904835899593)) (lf 3375445))))) (node (node (node (node (node (lf 155655) (lf 3539287) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 7379535384781250838556) (lf 1368103) (lf 1368103)) (node (lf 1925327) (lf 123153624727648) (lf 1925327) (lf 1925327)) (node (lf 1117020816129425576) (lf 8191147086930162090010) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 148437157003279) (lf 783712106397941788) (lf 148437157003279) (lf 148437157003279)) (node (lf 11068532859376786292748) (lf 1144001175227334686) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1777753) (lf 1112516666208354398) (lf 1777753) (lf 1777753)) (node (lf 2056419) (lf 999892582073499690) (lf 2056419) (lf 2056419))) (node (node (lf 84628054252200188107194376) (lf 1116988374428614702) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1515687) (lf 1144016568389681196) (lf 1515687) (lf 1515687)) (node (lf 123160135106716) (lf 1153006175592333324) (lf 123160135106716) (lf 123160135106716)) (lf 9445881521099734106334)) (node (node (lf 8191075032088930599054) (lf 1035953267949748324) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819325103) (lf 1008908578629353530) (lf 12819325103) (lf 12819325103)) (node (lf 15772459235) (lf 8117234003248553295886) (lf 15772459235) (lf 15772459235)) (lf 3408153))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 8412670146501176623132) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165199) (lf 139646433460336) (lf 13893165199) (lf 13893165199)) (node (lf 68726792429613) (lf 8707601881097975398432) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1812111379) (lf 1116999920441557020) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 837761897184313384) (lf 96218744414351) (lf 96218744414351)) (node (lf 66526426767385) (lf 8191020976244990836744) (lf 66526426767385) (lf 66526426767385)) (node (lf 16443547861) (lf 8191345257408394657840) (lf 16443547861) (lf 16443547861))) (node (node (lf 7969822190145161560200) (lf 963872584167505978) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3825541145) (lf 117656066375724) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579551) (lf 1062939679260966924) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590897)) (node (node (lf 10625756967207516225564) (lf 139651063988348) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953575585) (lf 1008911877164236864) (lf 12953575585) (lf 12953575585)) (node (lf 1099005867797004452) (lf 6051225691885624573972) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289445) (lf 9371981903129110954012) (lf 128104984289445) (lf 128104984289445)) (node (lf 51133264076821) (lf 135805256138764) (lf 51133264076821) (lf 51133264076821)) (node (lf 140203773452463) (lf 8117540257918819696672) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516071190675) (lf 86870747643934) (lf 99516071190675) (lf 99516071190675)) (node (lf 62125695672361) (lf 9371900844932887904296) (lf 62125695672361) (lf 62125695672361)) (node (lf 136903762026649) (lf 9127460872) (lf 136903762026649) (lf 136903762026649)) (node (lf 113643749955258445145505848) (lf 127557845188696) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 51129237069837) (lf 1144019867797536832) (lf 51129237069837) (lf 51129237069837)) (node (lf 11584834533905444192282) (lf 8412553062806469427246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332689952801) (lf 13288128524) (lf 53332689952801) (lf 53332689952801)) (lf 1157564758855778496)) (node (node (lf 15100813465) (lf 6862945485923151052828) (lf 15100813465) (lf 15100813465)) (node (lf 56630687899719) (lf 1026930673720262728) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076870067985174806694) (lf 8117333085738890510356) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506485))) (node (node (node (lf 110511187370119) (lf 864774700667502616) (lf 110511187370119) (lf 110511187370119)) (node (lf 1342104577880973346) (lf 1116979577059901470) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1761367) (lf 1112507867028193328) (lf 1761367) (lf 1761367)) (node (lf 70926084153425) (lf 8707854084876131860516) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 10268893331) (lf 109964249595948) (lf 10268893331) (lf 10268893331)) (node (lf 1482805) (lf 1116985074887098408) (lf 1482805) (lf 1482805)) (node (lf 16846151899) (lf 9932275724) (lf 16846151899) (lf 16846151899)) (node (lf 17114816747) (lf 8191345279398627213400) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 1117009265149542484) (lf 1302559) (lf 1302559)) (node (lf 12886425756) (lf 1116988373421981742) (lf 12886425756) (lf 12886425756)) (node (lf 141302345490649) (lf 990910671452045324) (lf 141302345490649) (lf 141302345490649)) (lf 3326217)) (node (node (lf 55528894308389) (lf 1008892084880769052) (lf 55528894308389) (lf 55528894308389)) (node (lf 48933166964745) (lf 1035944470044786772) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500738601) (lf 8707908119275567382548) (lf 66527500738601) (lf 66527500738601)) (lf 3162439)))) (node (node (node (node (lf 1106053) (lf 3293535) (lf 1106053) (lf 1106053)) (node (lf 11342766243) (lf 837755300114546716) (lf 11342766243) (lf 11342766243)) (node (lf 1925339) (lf 1035953266137808996) (lf 1925339) (lf 1925339)) (node (lf 1117020815994978472) (lf 8117459189826991996954) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 13892837519) (lf 900805696709787676) (lf 13892837519) (lf 13892837519)) (node (lf 61026184060971) (lf 954855485616783400) (lf 61026184060971) (lf 61026184060971)) (node (lf 66526963769431) (lf 738665108095467528) (lf 66526963769431) (lf 66526963769431)) (node (lf 9224480056518695862450) (lf 8707854088174666743850) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88520954912905) (lf 954862086377865268) (lf 88520954912905) (lf 88520954912905)) (node (lf 2023615) (lf 1026930672914726956) (lf 2023615) (lf 2023615)) (node (lf 69825498701855) (lf 10737680396) (lf 69825498701855) (lf 69825498701855)) (lf 9408965512754617893054)) (node (node (lf 8191210140077751713934) (lf 1144039659006836836) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 9150620990736868098106) (lf 17114325167) (lf 17114325167)) (node (lf 1876069) (lf 8117288046444081840142) (lf 1876069) (lf 1876069)) (lf 3162395))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 89462576903014139050622984) (lf 8265105201110486532124) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1071978770998018190) (lf 135799618306060) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 15906717924) (lf 96767761055776) (lf 15906717924) (lf 15906717924))) (node (node (lf 10403111059) (lf 756691608145297438) (lf 10403111059) (lf 10403111059)) (node (lf 7010555477762724118670) (lf 7896107275837910876200) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 119311441764505) (lf 8117288043145546956808) (lf 119311441764505) (lf 119311441764505)) (node (lf 1040503) (lf 13288210502) (lf 1040503) (lf 1040503))) (node (node (lf 120407194820755) (lf 1116994971498381370) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416622761) (lf 123153624596524) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 93463857414156) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 70926889525313)) (node (node (lf 123705863954589) (lf 8265042148516679974936) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526433) (lf 1116998268758130752) (lf 12953526433) (lf 12953526433)) (node (lf 61029942616135) (lf 8191048004439824875540) (lf 61029942616135) (lf 61029942616135)) (lf 3309867))) (node (node (node (lf 13355835527) (lf 3473789) (lf 13355835527) (lf 13355835527)) (node (lf 128104984289417) (lf 1116978477817331740) (lf 128104984289417) (lf 128104984289417)) (node (lf 12544308438262711230484) (lf 1112510064172433428) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1144045712696787118) (lf 8781641058972081029152) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 117110136316053) (lf 92368305225768) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678120) (lf 1008898683830009896) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 136903761928345) (lf 129751499767816) (lf 136903761928345) (lf 136903761928345)) (node (lf 136905641107641) (lf 127558247841886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 51129237020685) (lf 1026930675532202056) (lf 51129237020685) (lf 51129237020685)) (node (lf 16845889723) (lf 954858786031042606) (lf 16845889723) (lf 16845889723)) (node (lf 70925010313297) (lf 14898937868) (lf 70925010313297) (lf 70925010313297)) (lf 3195139)) (node (node (lf 1335331) (lf 8264898035527627112476) (lf 1335331) (lf 1335331)) (node (lf 1468229558448218118) (lf 1117002666804641864) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 57731273498697) (lf 8117360107336654782484) (lf 57731273498697) (lf 57731273498697)) (lf 3473719))) (node (node (node (lf 11342651529) (lf 963853892469833752) (lf 11342651529) (lf 11342651529)) (node (lf 1053944578863022218) (lf 783713204902936606) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511405016791359471638) (lf 1466448) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 111225898279995991999184944) (lf 9445795905419894161444) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14429642899) (lf 123158389325868) (lf 14429642899) (lf 14429642899)) (node (lf 93091568007182266614972436) (lf 954858784151683116) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1810525) (lf 1044916484389896204) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 8781650099156684619868) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52229017165839) (lf 1008923973604081750) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592315) (lf 1008905280094470196) (lf 4362592315) (lf 4362592315)) (node (lf 123709890961569) (lf 1071977664975962124) (lf 123709890961569) (lf 123709890961569)) (lf 3260685)) (node (node (lf 99517145063587) (lf 85770228826140) (lf 99517145063587) (lf 99517145063587)) (node (lf 57729796874249) (lf 116556554960980) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129453998121) (lf 87971265249306) (lf 62129453998121) (lf 62129453998121)) (lf 3342663)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 7822320292945868685340) (lf 11745419427) (lf 11745419427)) (node (lf 761937) (lf 9372063007504822370404) (lf 761937) (lf 761937)) (node (lf 15906726059) (lf 8560280126788628873242) (lf 15906726059) (lf 15906726059))) (node (node (lf 11879587983) (lf 963856091493089308) (lf 11879587983) (lf 11879587983)) (node (lf 61027123585039) (lf 1116985074618040360) (lf 61027123585039) (lf 61027123585039)) (node (lf 53332287332425) (lf 5460875831733246869512) (lf 53332287332425) (lf 53332287332425)) (node (lf 8121131093) (lf 11811815472) (lf 8121131093) (lf 8121131093))) (node (node (lf 119307280490633) (lf 1035926879670681652) (lf 119307280490633) (lf 119307280490633)) (node (lf 1515577) (lf 1008922871206674476) (lf 1515577) (lf 1515577)) (node (lf 1576329145255452702) (lf 1044923081459761164) (lf 1576329145255452702) (lf 1576329145255452702)) (lf 70927023841377)) (node (node (lf 35736342749209) (lf 136348770959472) (lf 35736342749209) (lf 35736342749209)) (node (lf 70922862469153) (lf 1144016568390123578) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108474425509) (lf 8560054940210190172174) (lf 128108474425509) (lf 128108474425509)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 89464347826477860678582280) (lf 1008892085954936860) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 14430150867) (lf 417804) (lf 14430150867) (lf 14430150867)) (node (lf 62129856897071) (lf 10738073632) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1220629) (lf 837756401438113822) (lf 1220629) (lf 1220629)) (node (lf 8781505959233624260750) (lf 9150485872852442087464) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 136903762043081) (lf 8560027915313891016712) (lf 136903762043081) (lf 136903762043081)) (node (lf 2089207) (lf 14496235600) (lf 2089207) (lf 2089207))) (node (node (lf 8043618171440365453450) (lf 900825487919087680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526425) (lf 1117019159478976556) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 1153014971685486604) (lf 1843297) (lf 1843297)) (lf 70926084087873)) (node (node (lf 15100813471) (lf 1143997876692451352) (lf 15100813471) (lf 15100813471)) (node (lf 141300197695665) (lf 9372062987713613070400) (lf 141300197695665) (lf 141300197695665)) (node (lf 128108608643271) (lf 8191075026037589147668) (lf 128108608643271) (lf 128108608643271)) (lf 3440943))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 40134926082057) (lf 40134926082057)) (node (lf 8560081976655523119240) (lf 7379454321087469649950) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 134705007239381) (lf 1112510064575086618) (lf 134705007239381) (lf 134705007239381)) (node (lf 62129856913489) (lf 792723699739787300) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7822230220957885309074) (lf 1026913083346157608) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460905) (lf 9150611973642008690728) (lf 12953460905) (lf 12953460905)) (node (lf 9150562459341049888920) (lf 8560280116893024223240) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9445854497302812360888) (lf 990900775847329862) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10537361557) (lf 109960491925576) (lf 10537361557) (lf 10537361557)) (node (lf 138001260044443) (lf 8412724199592309817390) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332287299617) (lf 17180917772) (lf 53332287299617) (lf 53332287299617)) (lf 3449251)) (node (node (lf 15235063971) (lf 756690507627036700) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 1144024264971616328) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454243881) (lf 129752305074196) (lf 62129454243881) (lf 62129454243881)) (lf 3522875))) (node (node (node (lf 7379454317793297612932) (lf 83572212760600) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416811) (lf 9150539910550412492830) (lf 59926672416811) (lf 59926672416811)) (node (lf 122610110881943) (lf 1112507868504588358) (lf 122610110881943) (lf 122610110881943)) (node (lf 111830139851395718072385586) (lf 8560081977201117233194) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1253401) (lf 9329147948) (lf 1253401) (lf 1253401)) (node (lf 12148056213) (lf 95665833492524) (lf 12148056213) (lf 12148056213)) (node (lf 68725987057693) (lf 792718200033984524) (lf 68725987057693) (lf 68725987057693)) (lf 14020088513050675347548)) (node (node (lf 88521357615255) (lf 1117010364661170262) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 1144013269855240244) (lf 4228341791) (lf 4228341791)) (node (lf 1013431976714764448) (lf 1153043558988234764) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3244303)) (node (node (lf 125905424130181) (lf 7822203199355556839452) (lf 125905424130181) (lf 125905424130181)) (node (lf 128106595147913) (lf 1144030862041382996) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608659657) (lf 8117306067439661121562) (lf 128108608659657) (lf 128108608659657)) (lf 3260753)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 15503515783) (lf 900805694897848348) (lf 15503515783) (lf 15503515783)) (node (lf 761869) (lf 1117019159747559526) (lf 761869) (lf 761869)) (node (lf 16846250155) (lf 8707908122574102265882) (lf 16846250155) (lf 16846250155))) (node (node (lf 11812323464) (lf 1026927927893983260) (lf 11812323464) (lf 11812323464)) (node (lf 105015240155307) (lf 783718702461075496) (lf 105015240155307) (lf 105015240155307)) (node (lf 48933972287513) (lf 5903624711100845686792) (lf 48933972287513) (lf 48933972287513)) (node (lf 7852433461) (lf 140749300564016) (lf 7852433461) (lf 7852433461))) (node (node (lf 7969714099905612644488) (lf 1144013270727770164) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8120639541) (lf 116556554731564) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 792723697592205324) (lf 140202833862871) (lf 140202833862871)) (lf 70927023808577)) (node (node (lf 53330676293661) (lf 136348770992248) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806492703664705503264) (lf 8265042170506912530496) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 134706081079461) (lf 9530114062) (lf 134706081079461) (lf 134706081079461)) (lf 3326241))) (node (node (node (lf 4764803079) (lf 3473785) (lf 4764803079) (lf 4764803079)) (node (lf 97318121824393) (lf 1026906485269757980) (lf 97318121824393) (lf 97318121824393)) (node (lf 14430134419) (lf 12013142028) (lf 14430134419) (lf 14430134419)) (node (lf 1648379043718676526) (lf 129753110380576) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 46732801187861) (lf 963857191004717086) (lf 46732801187861) (lf 46732801187861)) (node (lf 62125695688749) (lf 8486457129393218813992) (lf 62125695688749) (lf 62125695688749)) (node (lf 136904298930389) (lf 8117333079141820743688) (lf 136904298930389) (lf 136904298930389)) (node (lf 113643749955258445950943320) (lf 15838576720) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143888236557) (lf 1026926277485690944) (lf 18143888236557) (lf 18143888236557)) (node (lf 16711622809) (lf 139646433361964) (lf 16711622809) (lf 16711622809)) (node (lf 53332690018385) (lf 999895880608120844) (lf 53332690018385) (lf 53332690018385)) (lf 141304358772929)) (node (node (lf 12953329821) (lf 711654510547943452) (lf 12953329821) (lf 12953329821)) (node (lf 1630403) (lf 954873080487510088) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266394310) (lf 7969732111551181389844) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375413))) (node (node (node (lf 9740205152083657170950) (lf 702645114081869848) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 32438747504683) (lf 954849988058644510) (lf 32438747504683) (lf 32438747504683)) (node (lf 990910679573217428) (lf 1112510064977739808) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856716849) (lf 120957285662756) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 1144006673658003496) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 1035920281594282024) (lf 1482931) (lf 1482931)) (node (lf 14832853203) (lf 78070694395916) (lf 14832853203) (lf 14832853203)) (node (lf 2056315) (lf 999920069864292432) (lf 2056315) (lf 2056315))) (node (node (lf 121506840682645) (lf 1026937272601968724) (lf 121506840682645) (lf 121506840682645)) (node (lf 12550840477) (lf 1035923579323858990) (lf 12550840477) (lf 12550840477)) (node (lf 106390194929469984315408416) (lf 122052099571724) (lf 106390194929469984315408416) (lf 106390194929469984315408416)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 864776894657429532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852103) (lf 9150593983432754987092) (lf 48933703852103) (lf 48933703852103)) (node (lf 66528037642341) (lf 8191345242015231868948) (lf 66528037642341) (lf 66528037642341)) (lf 3440961))) (node (node (node (lf 1206988891270258692) (lf 711654512359882780) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 26941055082509) (lf 1035914783230836766) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571222) (lf 1112510068735836248) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007251) (lf 11409162282) (lf 2007251) (lf 2007251))) (node (node (lf 48930482233353) (lf 963865987097739310) (lf 48930482233353) (lf 48930482233353)) (node (lf 466967) (lf 963872580610506796) (lf 466967) (lf 466967)) (node (lf 123160135155924) (lf 990876586591076364) (lf 123160135155924) (lf 123160135155924)) (lf 115457138711704186634747966)) (node (node (lf 122606352326799) (lf 123154631360608) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575611) (lf 954865383906115642) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214430691488) (lf 1153051255569743884) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3195157)) (node (node (lf 1026913085091496068) (lf 783712104586002460) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 127556839325832) (lf 1144031961553010774) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835899561) (lf 9445498662346929029146) (lf 136904835899561) (lf 136904835899561)) (lf 3391829))))) (node (node (node (node (node (lf 286727) (lf 3162463) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 7822257242551085383708) (lf 3154452519) (lf 3154452519)) (node (lf 1695883) (lf 1144037459111051360) (lf 1695883) (lf 1695883)) (node (lf 1049465172316979368) (lf 10335420442) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1215997190170861574) (lf 837755301926486044) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 11068532859376786243596) (lf 1144001175227432990) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53332287348821) (lf 1153057309863182440) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056403) (lf 1153014971685797930) (lf 2056403) (lf 2056403))) (node (node (lf 84122774184073) (lf 95666840764462) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515671) (lf 1008911876090232876) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 738678302235164684) (lf 1826911) (lf 1826911)) (lf 9445881521099734106302)) (node (node (lf 8191210140627843104918) (lf 125353654616164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12819325087) (lf 9150593969139103825978) (lf 12819325087) (lf 12819325087)) (node (lf 15369789603) (lf 8559955861018387841038) (lf 15369789603) (lf 15369789603)) (lf 3424537))) (node (node (node (lf 872488965) (lf 3309935) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 954848890426392604) (lf 57727649128485) (lf 57727649128485)) (node (lf 16040845519) (lf 1144050653250683000) (lf 16040845519) (lf 16040845519)) (node (lf 15906717924) (lf 93469226123296) (lf 15906717924) (lf 15906717924))) (node (node (lf 10134659219) (lf 85771236114460) (lf 10134659219) (lf 10134659219)) (node (lf 105015105904783) (lf 9150422822457658785832) (lf 105015105904783) (lf 105015105904783)) (node (lf 123709622509781) (lf 8559955857719852957704) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443547829) (lf 8707854091473201627184) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 1008908580441292858) (lf 1269787) (lf 1269787)) (node (lf 8120639529) (lf 1144031961552699436) (lf 8120639529) (lf 8120639529)) (node (lf 140202699514015) (lf 1153011673150554124) (lf 140202699514015) (lf 140202699514015)) (lf 70926889590881)) (node (node (lf 10625756967207516225560) (lf 9150287705672744402968) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 17248559295) (lf 9150593972437638709312) (lf 17248559295) (lf 17248559295)) (node (lf 1099008066820260004) (lf 6493947549655459119124) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 101716168319113) (lf 1116978477548830748) (lf 101716168319113) (lf 101716168319113)) (node (lf 12544308438262711230546) (lf 140754065293324) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1144045712696983758) (lf 8191345248612301635616) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516339658901) (lf 1116979578335592478) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 8486466136592473571368) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930377) (lf 118756383326216) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956283625) (lf 122060555403356) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143888187405) (lf 954873081494143048) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909034) (lf 837765195719196718) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 70925010329633) (lf 655372) (lf 70925010329633) (lf 70925010329633)) (lf 141304291655872)) (node (node (lf 123708011454617) (lf 7379454319987958022172) (lf 123708011454617) (lf 123708011454617)) (node (lf 47833655336967) (lf 9150611991234194735176) (lf 47833655336967) (lf 47833655336967)) (node (lf 1908841) (lf 8560054943508725055508) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 10268778629) (lf 900803497686532120) (lf 10268778629) (lf 10268778629)) (node (lf 837765199679471754) (lf 86869740453918) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232775721031) (lf 1112510066051481648) (lf 52232775721031) (lf 52232775721031)) (node (lf 70926084153393) (lf 9445723847825856102436) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10671562903) (lf 116557561364524) (lf 10671562903) (lf 10671562903)) (node (lf 11363446580124630417428) (lf 9372062974519473537064) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14967070875) (lf 81369229328396) (lf 14967070875) (lf 14967070875)) (node (lf 17114816731) (lf 8560280160873489334360) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022454287) (lf 116557561692244) (lf 18144022454287) (lf 18144022454287)) (node (lf 12483723420) (lf 1144009971320455214) (lf 12483723420) (lf 12483723420)) (node (lf 123710025179297) (lf 999920069864292364) (lf 123710025179297) (lf 123710025179297)) (lf 3178765)) (node (node (lf 88255274378863047984037892) (lf 1035913683047645212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 9150621005030519259220) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139051561) (lf 9445795896623801139220) (lf 57731139051561) (lf 57731139051561)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 11745435815) (lf 9150422815860589019164) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 9150621013826612281444) (lf 1794187) (lf 1794187)) (node (lf 16040960235) (lf 990876586591518746) (lf 16040960235) (lf 16040960235))) (node (node (lf 7600842271574514024582) (lf 900827138327379996) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 61026184060943) (lf 1008898681950535720) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332287348761) (lf 9126903816) (lf 53332287348761) (lf 53332287348761)) (node (lf 2007157) (lf 9445723851124390985770) (lf 2007157) (lf 2007157))) (node (node (lf 101715631349909) (lf 963869285632622644) (lf 101715631349909) (lf 101715631349909)) (node (lf 1368215) (lf 109958679560236) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 891800691847462924) (lf 69825364418591) (lf 69825364418591)) (lf 2105473)) (node (node (lf 1318945) (lf 126453166243942) (lf 1318945) (lf 1318945)) (node (lf 17114325151) (lf 1035930177198932026) (lf 17114325151) (lf 17114325151)) (node (lf 59930430971941) (lf 8560009904213916385294) (lf 59930430971941) (lf 59930430971941)) (lf 3195163))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582308) (lf 963856089681149980) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 62128917192777) (lf 135800423710732) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941732) (lf 8117360113933724549152) (lf 1941732) (lf 1941732))) (node (node (lf 14161207443) (lf 86870747086878) (lf 14161207443) (lf 14161207443)) (node (lf 8781505959783715651750) (lf 8412616109902717845544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622509769) (lf 6272631650169745866760) (lf 123709622509769) (lf 123709622509769)) (node (lf 974951) (lf 127556637229126) (lf 974951) (lf 974951))) (node (node (lf 6862900449933387776138) (lf 102263910531130) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416622745) (lf 1144037459110920236) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 990885382684229644) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70926889394241)) (node (node (lf 10805829785) (lf 900803495874592792) (lf 10805829785) (lf 10805829785)) (node (lf 12953460897) (lf 105561438683200) (lf 12953460897) (lf 12953460897)) (node (lf 108203214782563847118798886) (lf 8559982885914686996500) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3506557) (lf 13355901063) (lf 13355901063)) (node (lf 128105521160329) (lf 9372062967922403770396) (lf 128105521160329) (lf 128105521160329)) (node (lf 121510599237843) (lf 1044916485397217300) (lf 121510599237843) (lf 121510599237843)) (node (lf 1144045712428351662) (lf 6494019616045590200356) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136348821) (lf 783718703467708456) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783081) (lf 9371954888128416448552) (lf 106114751783081) (lf 106114751783081)) (node (lf 9150593986187843240136) (lf 8560181037701221892104) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 141303956185305) (lf 129757271130206) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223397525) (lf 1035937874786959432) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550758555) (lf 9150539919346505515054) (lf 12550758555) (lf 12550758555)) (node (lf 53332555735073) (lf 15570108428) (lf 53332555735073) (lf 53332555735073)) (lf 3219847)) (node (node (lf 2885984291) (lf 8486258964412544385052) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 109959485194312) (lf 127008023060679) (lf 127008023060679)) (node (lf 57731273498665) (lf 8191147083631627206676) (lf 57731273498665) (lf 57731273498665)) (lf 3359035))) (node (node (node (lf 13490135177) (lf 1008889888743620632) (lf 13490135177) (lf 13490135177)) (node (lf 8633913991695749628042) (lf 810734801861902366) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 122610110882003) (lf 2023504) (lf 122610110882003) (lf 122610110882003)) (node (lf 111225898279995991730552880) (lf 96768432144426) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14429708439) (lf 125353654517804) (lf 14429708439) (lf 14429708439)) (node (lf 12416622757) (lf 1008901980485435436) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057749) (lf 720660604922314764) (lf 68725987057749) (lf 68725987057749)) (node (lf 14020102025499227619436) (lf 9445732885811436437596) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 52228882915351) (lf 1026938372113596502) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592287) (lf 1008905280899776564) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474209) (lf 1153042459476590604) (lf 141302345474209) (lf 141302345474209)) (lf 3293453)) (node (node (lf 125905424130211) (lf 1144000075715149852) (lf 125905424130211) (lf 125905424130211)) (node (lf 57730333745161) (lf 1144030862041284692) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 7969714100451206758426) (lf 66527500509225) (lf 66527500509225)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 8265042150715703230492) (lf 15503515811) (lf 15503515811)) (node (lf 893009) (lf 1144039658134405220) (lf 893009) (lf 893009)) (node (lf 16040943843) (lf 8781641055673546145818) (lf 16040943843) (lf 16040943843))) (node (node (lf 11879587977) (lf 1008892087766876188) (lf 11879587977) (lf 11879587977)) (node (lf 91276186993368266130636814) (lf 92367298592808) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 66526963769429) (lf 78074452492296) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131061) (lf 118759067680816) (lf 8121131061) (lf 8121131061))) (node (node (lf 119307817394313) (lf 98965375549492) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362543157) (lf 1035944469373550636) (lf 4362543157) (lf 4362543157)) (node (lf 12913288357932668993566) (lf 1062937480237678604) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 70927023841345)) (node (node (lf 53328528793625) (lf 9329148016) (lf 53328528793625) (lf 53328528793625)) (node (lf 11806208975238511067168) (lf 1116994970491748410) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 130307497681061) (lf 96766553096206) (lf 130307497681061) (lf 130307497681061)) (lf 3178785))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 89464347826477860678565896) (lf 9150593952646429409308) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 14698586323) (lf 1466380) (lf 14698586323) (lf 14698586323)) (node (lf 69826572574767) (lf 118757993938976) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 29139004497941) (lf 864777999202385950) (lf 29139004497941) (lf 29139004497941)) (node (lf 1450033) (lf 900812292772921384) (lf 1450033) (lf 1450033)) (node (lf 119311441666201) (lf 8707601867903835865096) (lf 119311441666201) (lf 119311441666201)) (node (lf 2023655) (lf 14764703824) (lf 2023655) (lf 2023655))) (node (node (lf 8043618172539877081226) (lf 954868683447631936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711688377) (lf 126452159529004) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051161) (lf 11811553292) (lf 53332690051161) (lf 53332690051161)) (lf 116061638510494949099438144)) (node (node (lf 123708011454623) (lf 711654505984540700) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197695649) (lf 1144019866925105216) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777095) (lf 8560009907512451268628) (lf 131407277777095) (lf 131407277777095)) (lf 3178801))) (node (node (node (lf 9740205143286557491204) (lf 3408255) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8560118009301034123400) (lf 756691606333358110) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 121510599237781) (lf 1112479278651703328) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856913457) (lf 8117360116132747804708) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822230218758660702340) (lf 92368305782824) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105564995961000) (lf 1026913082339524648) (lf 105564995961000) (lf 105564995961000)) (node (lf 9150593986187843141784) (lf 8707854069482969071624) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 9445854497302812229816) (lf 990910671452045392) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 121506572230805) (lf 1144024265844047944) (lf 121506572230805) (lf 121506572230805)) (node (lf 9224227823600260169882) (lf 9150593962542034059310) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 70925010280481) (lf 990900775847247884) (lf 70925010280481) (lf 70925010280481)) (lf 3482023)) (node (node (lf 11476983971) (lf 9371702679952213475356) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 963886876006727764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500755017) (lf 990873288056635412) (lf 66527500755017) (lf 66527500755017)) (lf 3350935))) (node (node (node (lf 1171595) (lf 1116976279800709144) (lf 1171595) (lf 1171595)) (node (lf 24741897609229) (lf 954849990743326750) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441649815) (lf 1112510067527876678) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023669) (lf 8707655929791062081578) (lf 2023669) (lf 2023669))) (node (node (lf 18143619751945) (lf 13087244332) (lf 18143619751945) (lf 18143619751945)) (node (lf 16443154597) (lf 954862082686615596) (lf 16443154597) (lf 16443154597)) (node (lf 8389369941) (lf 10334978060) (lf 8389369941) (lf 8389369941)) (lf 14020102025498824900700)) (node (node (lf 105014166282395) (lf 117657073320022) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341883) (lf 900822188377571386) (lf 8523341883) (lf 8523341883)) (node (lf 9445746397716005191840) (lf 1062977062656868364) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260687)) (node (node (lf 125906229436549) (lf 7895990175650529263644) (lf 125906229436549) (lf 125906229436549)) (node (lf 128107668906121) (lf 1008923971792142422) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915977) (lf 6494019610548032061466) (lf 136904835915977) (lf 136904835915977)) (lf 3293521)))) (node (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 9150485866255372320796) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 892941) (lf 1144040757646032998) (lf 892941) (lf 892941)) (node (lf 1941613) (lf 9445795899922336022554) (lf 1941613) (lf 1941613))) (node (node (lf 11812470926) (lf 85771236016156) (lf 11812470926) (lf 11812470926)) (node (lf 97318524510351) (lf 7379535391378320605224) (lf 97318524510351) (lf 97318524510351)) (node (lf 66526426865689) (lf 6051198663690790535176) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712114405) (lf 990888681219424304) (lf 16712114405) (lf 16712114405))) (node (node (lf 7969822190145161576596) (lf 864793392365174842) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 4362543145) (lf 1144030862041055276) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 11006148620) (lf 123710025162911) (lf 123710025162911)) (lf 70927023743073)) (node (node (lf 53330676293657) (lf 136352529088632) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268019740704) (lf 954868681635692608) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1099008067021611234) (lf 127552879132686) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3195173))) (node (node (node (lf 1543626759) (lf 3506553) (lf 1543626759) (lf 1543626759)) (node (lf 128104447402121) (lf 1035913683719208988) (lf 128104447402121) (lf 128104447402121)) (node (lf 8043744303020015894674) (lf 16576544780) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1648386740367253550) (lf 130852622024736) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 83418980732527781374738436) (lf 1008893187278503966) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35737416622121) (lf 954855487496159272) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709622493337) (lf 8191120055436793167880) (lf 123709622493337) (lf 123709622493337)) (node (lf 113643749955258445950943288) (lf 15972810832) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 51129505521691) (lf 105562445316160) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 136347764326444) (lf 1531963) (lf 1531963)) (node (lf 70925010329689) (lf 1044931877552914444) (lf 70925010329689) (lf 70925010329689)) (lf 141303956119745)) (node (node (lf 15100813469) (lf 9371657643955939688476) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 1008916275210747976) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 8117306064141126238228) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391797))) (node (node (node (lf 9740205152083657170948) (lf 711652313336627224) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1342097980676988962) (lf 963857187447603230) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1098997070630109332) (lf 1112518861070893088) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 70926084186217) (lf 127554355527716) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2080579607) (lf 95666840125484) (lf 2080579607) (lf 2080579607)) (node (lf 1532083) (lf 1116985074618597416) (lf 1532083) (lf 1532083)) (node (lf 16846135515) (lf 693635708220506124) (lf 16846135515) (lf 16846135515)) (node (lf 8523849851) (lf 1153042459476590672) (lf 8523849851) (lf 8523849851))) (node (node (lf 14832378013) (lf 1035944471856726100) (lf 14832378013) (lf 14832378013)) (node (lf 12953493661) (lf 1035923580129165358) (lf 12953493661) (lf 12953493661)) (node (lf 123710025212121) (lf 127550328799244) (lf 123710025212121) (lf 123710025212121)) (lf 3178761)) (node (node (lf 1351717) (lf 900805692213264412) (lf 1351717) (lf 1351717)) (node (lf 57729796874311) (lf 1008922873085821012) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129454227529) (lf 8560280123490093989908) (lf 62129454227529) (lf 62129454227529)) (lf 3506497))) (node (node (node (lf 1171471) (lf 756690508633669660) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 1035914784036143134) (lf 59926672416805) (lf 59926672416805)) (node (lf 9076770979996205891734) (lf 1112516666074136668) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056439) (lf 129753781469226) (lf 2056439) (lf 2056439))) (node (node (lf 84628054252200188107210772) (lf 1008901983371526190) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 93696104730989123072213014) (lf 102262098051116) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 1044919782924828684) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 115457138711704186634616894)) (node (node (lf 122608365609119) (lf 1117015862219309152) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953575599) (lf 9371900854828492554298) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 5682263785514463297550) (lf 1859683) (lf 1859683)) (lf 3227925)) (node (node (lf 8412526037914533249156) (lf 9150368772665060474908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127557845983368) (lf 9150612004428334268512) (lf 127557845983368) (lf 127557845983368)) (node (lf 128108474212521) (lf 792718202181648410) (lf 128108474212521) (lf 128108474212521)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p23259 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x200478085070e121c2c3448e7b8b720c4a73bc23504620c640ef89191cb31a9c17d4e0f802a003c2c08cc100ee34760e4809a99a702e46524cc1810e34747078cc1038a159c66986d109620a8c00c80151c9f06d407982a105ad329603c8077192a32940b88c9a85431ad41c687090e161a2415083129c1f005400783f71b1b045c03a4cc19982021a159c86f12f624444a581e5056534760438d1d19813506207840700f201dc00a800f07ee01d408584b9030614aa694c0770135347603b8015001e347426584c700ea026a68ec08719a72504668c72d1339333603b809e9983330439a872b1285330649d872d130132ee00c800f01ae034c1af82d6993b368c0a58cde99173184670813f19d131860a2813d1b6506be03c8c9b035e32722fbc13b028e322a130c6b10c6a0f142d841af827a3222043c261010e10442038903035e2654325864d0da217dc2f985b918c132363ac878a98c3261c007895111ae104400d801511e20b5c31481fd03c60e0c630887500ea3232630c6b300ee070c04d810b18c20c4a0d7c1af132932e6292818c993313242d9c97f0b662502646c0551919266e16f86b50dd21a320d7c1af04c12386470807b1a8e3af413d8e7c91c301ec1f08d451d6209ec73d46cb8e5e2552235c46b03c60784489446b91de079447041af856e235c103846b035e1304262895100aa21d20d7c07700a6026c0c7840f080e2584365895100aa21d425c84cb035e06e44b9897d118a14ac44f84ff0a1613c476346cb8d961b4435985c7090a131c2fb84cd096a25f44c7887512e61abc0708c990eba200478085070a161424462899b071e1c2a64cc3250f061e8407f822f016a02ec0ef891705f70b7417d446b91ae081c15b85c7002a003c242846b1932132c25e887500ea258419282350f4a1d5c3c48cb899330adc03c897d197612e426289611932025c64b8cc902c6227c2788cc10ab2383c6eb81411ab5332620784fc998301ec03b8d8d1c520a447264c9992fa103c2038077193215342a1809b035e06e429584ff19a532ee46b8207002a003c242887500ea0c9411a87a50eae1e2464c8559020632e40708961095625ca64cc07b00ee334464c8291197532e603b809b031e040c08280df017223140d5889e88d7171c24284c70bee133426084b512fa263c43a896112e61abc192843301c208d43d087a50eba1d5c400878908d6151c0814cb190de21e43978864992f00540078c2b822a01d22dbc07b0b6e30ac73b82831a5130ae13b82791a811ea64ce89a10e2e25023a7c37304ba1b841a3c2db068d16de03d8e591a3a09ec72745b38e5e2672043c08704c116061fb8074878f01dc1e3809c84c301dc00a800f04c20a8c03a83c7822e027a151c0770139098603b83f70139021e660863111ae2654043826112a2015443a84cb1e99098615b85c70bee17ec266898f130e21d43578209064a160440d875d11e21e840f1822e810f235c15b86310b8e021c4a885f70bf613344c7898710ea1abc10483250b0208d440d88550f41021e46b82b70c62171c04385f3131e1abc10482d3127e0c7c11a87a10eba206c2d883c512e612c4658897c810f0f6c36586d105420a8c00a800f0c0e19142db85b31336021c03a84cb04c1021e4cd8289010e09864be87231e95021e00e86b30822103c03d80770032005426584bd096225cc21f8cc3191e30ac64b8cb9078e0c4c34680f302ca021c3b9874f0f52189c3758ccd067e09ec1304cc1881e101c03d8077002a003c7a783db1982086c15a837f071a0e2c46b8995127e266c4628cb112fa132c258807510ea25cc29980550a1e33227a7c07b00ee0ac44ca8951098e3d364be8cb11e970b4c49f4cc180f601dc15882b70b8e121446b8995131e082435782d3127e0c7c658897d099612f4258887512c225cc02a80e1078a10cc11a846d0f4232de42a880099631cbc4cb4caf991e01ec646828304ee3302646c07b191a32bc13d8cb68567015465842b185620c241594f498c2a01ec0e9826882430ce407581209e8f074410f4781904a1e027a2c43508bd3d0e27081309e831ae4075843508f93cce359869f1e6d16a63598f328b471adc10b858b0b7d04962d1867b0b510476092830702392eb65d68c210e2e308a79fc73d07061c221dac33904ad0ea61da83a90625207623983d28ea31d4440e46db866e1b6a14dc29b05fe1ed479ec83b0f950f561de83d49e771acc19d86da88c726844bf87231281117622e867d08c53ce619c80eb0245096610985c284ab095418282589e6f0cec36c4f3581ce0394295840f00493cce19e86d89e631a7c3694f2f87ce3c62796c8410f4d3cae0b38f2980820202793c217042a192a792c02b045201623d6c7510f593c8e30784129e43210c3d44f1f8076020a78ec041051e020a78dc0831e0f3c1c3d44f19807a016278bc28d04bd3c5619a83ba8fcb21043f24f1385fe1ef442a87c69e231e9c42087669e1f01040414f0d90821dc2785c8410f193c263c78f0790861dca782c4ef0d321bc240ac81710293c0e1b682db04ba0d1a780c43308d53bfe35b821306253bf616d825d06893bee0f781f500493be619a81c302453bde35a8645043617122e4c5c91832178456d45c98b92173c56f4ef5842616fa779c4b70b5f03ac23e45818b0216ba35ec6ab0d79) (q (ReplayFast.packedGroup 6 0x21c03b801901ae1344292886510d6170c42f836f01361a7416c8077031e06fc04e885d056e02f41cb82eb0fb6191642487be8b870c1c181807900ee060c2b3818c8a4b00742328407002a0f4c182830306320b64358848501c214944a3893700aa170c32281030f061d743e382ff06e20db41b7896b124622ec290886d8dd21c22322c307060601e403b818f032a060c45d45c38412081c4af88fb0b8619144b0872112d51496070830706060c64358807900ee121434e80bb11fe24d42928179031a22e41b788611bc6361c0b88dae90c30c6416c822904463c4c17645338eba1f1c17f452581c20c1c18186b100f201dc0808c9519361e0c3ae88011e02141c0b8818d11710ace3598475010e006400a800f05661b5419e83310a4a12f425884c701ae2564487886d129201d440d4525810e1acc15986d5066e149425a88608a4b021c35982b30daa14cc19e833708ea005400780750a4a12ac43047a390761e8a292c6b30daa0cc419e8019001e035c292891112b621bc40d894a8a4b1acc36a833d09a20cc419b83070606149240dc0bb11fd1c8e42a881a8a4b006400780d7081e01e403b8cb109fa037c43988c3017623644a188c90e46063429289a291b31cbc27788d91269230e4b3872f126d21ce48d872f12110ace23a8087081e0054007869f0d421a8c159890d121e244c48d84b5096212e403a890b122213f443180550bce13bc66a42b380361a8c007869f03fe1a8423a8087081e006400a8873096a12c425c807509fa035c15988c3124321ac4ae894703ca015447ec5e71969230e46181e510e2262c4a680bb09de236602a8ca29187230c438887910ce13bc2f38e62918702ec6df8c9f09de01544aa487388ea25dc439896d0e5625ca439c69f12de0794350895900361a8c00781ff0032005426584c701ae21b403a89490176015464f4533866e14cc25584bd10c324e44b6872f12ed14ce43083370a66256449b84b112b61cbc4b3486186620cdc484890f09622444397891a8a6700640078331067a035c19b8475010e006c00a84850d3a14cc46c80bb189e218425a8075185208a40fc8c4890c30b6418a8307060601e403b893905d61efc3a9878501fe063c0ca8183117914ce19b8305060611d4043807b00ee14cc4398939124a218410388fd056a19144614873810e11d429988d9017600640078331067a035c36683370036005425a807510e624d402a8ca70bce24f4469c58303f21692439c00f002a0cf425a80750962021c23a853311b202ec34e80190662035c18a8307060a0c0c359840700f201dc00e8485129e1a142e0881d031a32844a58921117d14ce4698019001e0cc419e80d7060e0c0c03c80770a660634439494f8962236405d869d062a12144a78ca1194b260c390897c99430b640cf80ff12e31e2c17587590f89253e181830100f601e41ab800f002a0cf425a807509620cc436686b308ea006c38387090c8a11bc346858303fe0acc39a892b1206081c43048d9867a0cdc43684b11961234e00c800f06620cf406b83370412236443088d3124b0c0c180807b00f224941ab86e9118725e438b897690e70054007887312e2230c05d84b500ea253c490c055194914ce00c800f06620cf406b80150a6621cc4b880bb096a01d44a788ff80aa3282299c019001e0cc419e80d7066e082446c88610a66234e2588cb10176234a299c30706060c04207840700f601e403b892506ae1ba429485330ace060a469c33d06060c0403d8079002a003c25a84b100ea234c4a589210e460d5c374895691b30cf419b8015001e24e443284b5017601d449a88d380aa176c65348618d3a0b6419e831506da0bfc3e3875d0f7a0bac17480bb03c2218223ac08711b211d446b48d18f0e20ec3ee44758d66005400788ff11a6132c263807502f211d446883370daa19e479f88db0e26237223ac72d11b505e603b85670135021e043817911b2330423a482b905a20aa660c4cb11a623fe39588da8b0339dc384447588ea1b4403b85810136027447f88d30e6a0ebc46848ff8032005425881c90ace393a445c14b1b4511d603b88dd0e3e1c8446988d10996160468e4179810e05e423a89a10e26267223ac0770032003c23a88ff19921c8449d84cb097a131c4328581126e24d404d80550ace06d40df88b71982222a664c0770032003c4c184cb097a131c2c0887b12d6255c04d80550ace06d40df88cb01a6334c45548ff8e6a1c7c4a2447588ea132c26684b9098a103c203852900f201dc1e381c31d620b4c64b810b199206140b188ff0e3e22ac465895712f2064c217850b1c8523fe20884070c9a103c2948079112e22fc47f898312da18dc2878eed1ae6051470d4cc181a6334a344c325046a040c3d2882d0f1105e6344858102f2330223ac58102f301dc15183af013503ce00c801508ea05e40794581802a003c2c046899c1e33041c18087066a3bdc085811707760b4c3448d411cf725fc395899c8d131ad420884070e121c2c3448e7b0c953bde6608eb180ee070c04d4e77881e101c03c8077003a006c00a800f0a563cd40d881829c1f33041c1840700ee007400a8e0f0992071c19a84cb097e12cc305860d07a60eec4ba89650b060adc77b8905040e026c35886b50b8e01e403b848500a6325c0858183118e038c73b87a10eba) (ReplayFast.packedGroup 6 0x1ffc2428e3b08961134219855112ea12cc4bf42e780f2058c45180bd191636ba085c2e703ca11d4063810b072f070c2d942e783ca11d4063810b090a0b9c45181bd0b650d0e254895285cf21dc0c78919063202dc11187bf0ea61e1407f80e101be25d446381b308c60ace1c7834284470c6416c82228217063c48c831905b206fc45181c510ee02dc08587850ea61efc111c2e703c223ca085c485020a03fc02a80e112a612bc4ba40c783ca01e426388a3018e042c0b1835f133a250439781bf12fd042e06381e5098e228c0858953056611d4043815f12ca01dc242869f06ba0d7c26484af0abe23cc4ce892d128221dc4ba82c305b61b8418f836d0e2e1ac407089a10eb6231c0ca83970fb21f743ae87550f8e1f3c400878705fe0d247808103044605c46c7475b80f201dc1c78188818f079426388a302c2031a366c7530f0a0404192c0530135031e23a81e5098e228c06388770216254c159896502b60c94242835d06be23cc4ce892d12820b0c38b836d0e5e26844bf84af0af225d428385210d6203844638f01032a20141cb875b0fc1131e0f2810b12a60acc4b28475010e103c03c8019001e04e426380d3022a044426484b712fe13fc27886cd1be238546548547033a08ac70989411c060e8c73b46cd8d9a04f47248cad04520bd471046cd9ad2324411482f51a45131e09c82b3081e140c0f2810b12a60acc4b28079098e1b340d6836f0f07051c09d8cfc86df01e41b746cd80f21b32263c1e5056625943c181e50216254c1598965010e131c3de8877099212dc40d81b11931206e4ba897f081e101c03c88c70a56142c6ee8e130282359a3dec0b91bae19944ca478389f22672366c4f112fe132443b80b90d97322c64e436f991636aa0d6c0791a2236cc0a08df082170794159896508ea021c20783db035a21dc1b78c97022e042c4bf869f114613fc27885c3098d1a7e207807909fa058a085c1e5010e11d415981ad10ee0dbc08583db022e325c197896500f601e403b83c7133a170c34f88a302c60d7c2af835d12820614479892d0e2e231c4d082a1120a09746ca8e2b02ce37ea34fc40f027213e428184c686df079423a82b3035a21dc03b836f0222026a347ce151ad204f4724436f86de228c4b2840f00f2267428184f91c12352c0a08dd2898f01e46ef8e15028235a21b7c0770372026a0d6c00f07b6005407a807501ea0f6c26c868f00aa259424288f3133a131c0d688a3017213e465141ad864a01e40b1818f035a0704463894106de037c161839711a2040a347c0770ada026a263c0f500ee00640078485016a034c04d8325031e06b40e08105118e25043c5836f05860e5c3ac87de8567079423a8087002a003c15984bf097621dc4a98075098e015403c835f1146170c6558c9302820514653845719a9170e2f68994898f07944a08cd113290d0e03c807701de32e2159c1e51cf626520f2c08703ca0acc23a83430602244448d872b122d0d0e1808465080e007400a800f0996131c03a83d310c6242c02a85c3122a16041a189128b031acc34f8783060a1b521a1c5e719950c0635986a306621b520f2c6b308ea021c00d8019002a003c17283010daa1a7c35081ff0686132c26380d700ea24840f28871103625320f2c1e50d9a1b2c433434380360b9400780870d660c0436a869f03fe1a8423a88610686259c39589608687021c23a82b30d660c0436a868f0d3e1a8400d82e5001e07fc4308343081e13f433c831908ca0064242858113161c544c683830e1239dc06b887108d61ef22c0c40f09fa1194359848503ca1b3443584cd12aa1c544ab83830b0121ae0f2831905ca006400780d70f7a21e439588748f7b0b6435880e101760bb46df87bd0a761d744394861801e0b9400c895b12f60794366894b099a035c43786cb817636ea1a1c00f06320b9416c86b1003212141a186cb12b625ec0f282e90f7e1d4c3c286cd1296133406b8cb101c202ec6e180ff02020e4c43046cb86860c64242872f1186262c0f286cb196213344aa86cd8bce397a365c2d901c202ec0cf82ed09a3217407f4343881e13f449b893b127a250c0f284ef1cb90c0623a82e505661ac435980870032003c242830106060cdc366833d09a2131c26080d710d60d0c49b893b10ca02ec07086cb123e24dc34e893b081e01ec03c84fd128613bc6ef8dab1b8a0d061a088608d9701ec03c83570dd2250c38a89448687119400e8019081e10fc00782e501ae0c1c18183010d6232c407086cb12b610cc34e80bb06861a14469892713363292469c69d06320b64358807900ee0db443082eb1b0e36bc3de875d10023c042838171031a22fa1a1c31905b201ec03c83570d1a249c2bf836d10c20bac6e38daf0f7a0d0c417c75d105e19d2365c0e10d9521ce4008f008d97230c18c86ca90d70acc26884c1098e0cf419b8475090a32c418c886b1186256a435c0e105b21a7405d89710201217632287848d971a7405d8ca08a4b006c00788d289a30cf419b82b308ca1acc23a8087080e007400a800f00ea0f4c26884bd1962149402a85c300aa101c00a801d07a60c1436547838b061702365c6cb0bda332a365c2e50036003c4c785c10b0607fc4c381e511f9170e2ed83c5199d149649a86cb129513461598465002a003c19e8075066e11d418c82e50d66))) (q (ReplayFast.packedGroup 6 0x225421980870d2a21fc19386ab099222342f786c3106e1d4c3fe844a820301540e280d700aa12cc26484bf010e040c355807900ee121406e84ed0abe061408588ad117622e445e83270d2a0402085c07905ce042c675813d1b59042e03c807702da05a46bf4103822a34a2080c5ef08661b0c224883701c321243fe40d780aa12fc04381c5081e140c22680bd816a01e40d680790d9501560438077002a003c242819d02f21b3419480bd01ae1c74388894311b6040445381c10976129c03a895512ee01542f780e1035e02dc085891b02060cac354878905f61d5c0ef87a5046e0adc0e4809e835f01e40d78c9b191215b40a28ca283830404453840f12ce140c05c83428203236c03c80770036003c0e0816306be157c27d891b030a259c47a81f9017623240f082e71b4a059c6c140d78d9a0ca43558079002a003c24288dd13461ca43488945020212ec25380d700ea255c4bc80550bde0384361883f0eb21e2c081818f021622ac27d8162821701e42fb410192d6040405d80b9123a0d7c455410191ba01e403b801b001e04040e0816306be157c48e818503f223e446581e105ce360c0b68dc0820325ac4d1840f00f201dc28188ab09f203746d58d850ace06dc6ee8171119502f604381790d9a067400c800f016a1d6c46e89a30e521a444a280bd0eaa035e19486ab090a12ec253895712f201542f780e10d86042c08040bd8032003c24280d7123a12ec4ab85ef017a23e23adc0870e321c444cb475586be034a366c8790e2221ea365c1470276052467e469f816e22ca23ac5eb0bde2542173c07900ee36046da81711b45064615b809e82f31ad40ce869f070605e4254856d0abe12dc79f86dd033a021c03b81910d960c944cb80870a4a17ac0ce8077002a003c24282e70136081c1608075019212ec34a84748d970b6c29283270d561c9443a88c501be0dd4173820705fe23c43e4825d0ea61f441a3469f810e1a2634487290e4a24fa344c9970e66250a064c3270d5603222e1c0c7046916ce41687a482f3021c0bc88f50e4a23c20bcc383033a021c0bc82e68a4b236c39288d688eb259c392896085cf07241a0807b00ee0b4c14dc3bb060a0ab20bcc3830952021c23a83290d6a0674355829b0e4a0af40c888db05ce0b6c12e8373040e17ac17f87c70f961d743aa87a10f6a08d414c80530c6205e4385429b833a021c23a81c9096e0a2429288d7118a037c14d4525839201e403b84bb013e258465d8163089a02e406e429b8572081c0ce81c9096e0e0c254808706521ad4355807b002a003c242807502f21c2c0c888c512a218c416d825d06e617bc02a8cbf053605b434444b780f201dc2908184895301ec03c82df0dd20d5a23ac08710f21c9443a44639a1234bc09f8cf2889b229c392889e872f246c39289168687072406e434192061c9448342e781c2037c4bb82b31191088e3ee81e5907620e20cec0870337066c4be8727132d066e3928731130106464978725125506260cb88b68217323441f40c9846a1b0c063c7a5105a20f205ec3270d560b6434b81e10d860ba43228836810f006c007808708ea0794063891905b20c6406484ed017a057c085818912fe267434d872f12820d6c47981f9125a078437082e90f821d5442586f50c3e18940928988831321dc48c82d900f201dc242855f09f606144ce8965118e1a6c05d80df05d61b343df410b819207940638919133a1a6c23a80bd02be0c6416c8087081e006c00788f303f2078417487c50eb21ffc085897f09fa1c543978455095a130c4d0894112a60e0c1738e771c46151c734410b89da121425f84b312ca25d42198446820b039c1c78182817b032423a81e5018e246418c840f090a228c08580bd031e15b427f818910ee02dc11187bf0ea61e1407f810501c201541a1897483130324063810b017a15b40f2839682170064007845701b102f60f288a30192031c48c8475010e01e403b810b017a06244bf819b0326067443b88c71282039c1c081828313005400784bf097621dc03a8953016e23fa05ec8a31232103c03c80770036003c4b284ff017a157c0c288c7032221dc264895311e607e44ca81e10bda370a0c2c18506160622085c1e51146042c6d842e78bb6179c4c985251311042e03c8ded02823432064c1e5018e246403c810b05ce03240b188a301ba02dc43b84bf12fe0d040d6c1ad029a0dbe0a18cee868301e42a8878281bb01e4365836e81930b9c08581e5018e11d41a0895312320064007899d0d36032406884bf095a25fc38a872f1342250435a83831cee1c243748366819302d418c82d900f201dc24280c910ee0bac02a87bf0ea61e1408080dd01c2037c4ba88c7094e060c159838108c50d0605a82e708ea0794063891906320b64043807b00f2006c00c800f090a12ec26184a912fe21dc06889750d620384226835b133a23cc0fc892d0d36078417587bf0ea61e1407f81010aa2398c72883411be9113625d85b285cf042c23a81e5018e246418c82e7133a24644b2869d05b201e400c800f090a11340b180b501ae132425b82eb12fe25d43e284ef08661d643ff844885cf07940638919021611d418c808712a6170c17344c78866112a226c9651232006400788a301b202f427c836e85cf003c48c89650d3a0b6400c82e7016a035c17587c50eb2) (q (ReplayFast.packedGroup 6 0x4ba09ac079026904de03c813684db01ec136426780f6099a1ecc3bd07b10f461de83d0811f01dc04747058d6a1c121abc2df06ad1c3635a870c8e0f1ad4383426b80f609aa134c07b04d104c603c8130887f0efc21f46d98d661b6236ac6b30da91b4e35986d28e171ad438540b385c602ca36bc6b30dad170635b85c08b8b1adc2e245bd8d6e16f23e0c6b71de916fe35b85be87af0ef41eb43d3877a0f4a0eec2e103b91efe35c8ef28b5f1ae42d744838d72120a23ec6b908f9120635c848084df01ec13740558e1e01523dec4ad1e8117f62fe8f328f77208c3dac8251015043e189810f05e603423d2c4df0f491ea640788268f4f1bec31f45378852136c2b185368f3b011402383128ecb00a407d80568d3f1f5c3b24203807a1a7a0fdc03d0f39004e101801303f51e9626e868c8f1f210c3c7426f8c3609ba363c6c70e911da642187688f3b03f41f280568e1301e4384479b95ca2b3438d8ae8854f0a9c189447f8d7211fa1c5c4350d19039e073838b03051e5600b81fc8f23005c0fc477d8a8203f40d1405f90861df202ec05f000201723bfc8330efd1e3641d88028f17187430d868c834306843c4c78d10821e5a167c4db059d1e1e3eb879c8c2f186430b868c8f0b0084209426f83b609ba3c1c3c10d191dc60e981f88ec720943cd475d8f4e21043db452f89b614ba3adc4db0ac214ba3aac07901523d0a384c0a909ce04c2365c6b90d6a14a234fc02700b115a641287908acf34342aa8d48876f074c0fe43ab87560edc189454b85c60b840124549901e1eea29bc17d0a55093e12785370a7a15247774537849e3b7c29b8ee0849f14fc2a9854b1db9044e127811300e914c630a84128a5b14c4201852c8a4b1014206852a867303b423e43078d6a0e2443642e78d6a1c220f0c6df0d5a1c4c31b86fc81e7003c00c807702720b9c07982f101a2043c089809881e7037419c807b00ee0c1c0f0870f0ad222dc4648525073a1f6442a885301e6159c46288cb0d5a1b7c37e86310c6e1b2a079c0dd060e0ce417380f30272103c03b869e8ad3078418382e701e604e406e8339081e01dc2b4869f8a021a7c0e5810d013915a619c80770ad2362c34f81710ac238c22b4c0770ad215bc3aa81451b3605c4752475580ee33640b88d3c83c30c1c07980dd1d3a07843aa81290eb6040c48f892f0e5224b23adc7a90eb6250c388894483c30c1c1738139001e006435981e10dae0be435080d883c30b9c079813901ba0ce43ae869f0222078425e81ca8ebb103c22b85028eb71c7439489a2860f03cc183875b1a76105469c475b828a1d6620c8e9e8eaf015c3b888410ebd1a7e68581451c5d0c1e09c840f00ee14041838563013d0c1e20781390a0201e403b81b503090b9e079813901ba0ce4207807705ce342c6198cd919c6050c69d85010a0615b42b1856f1a7a3a740b8869f0ead0636183830303191a7e03c80770d421b5c18383030662063419e869e8eaf06d43aac8b711921ca446342e781e6050420c8dca859f158c28040f380f21d5467a40dd85ce07240de83b31d3a037444b88a70e56227a06ec2cf05ce0ecc74e83a5075a072420781bd0a0206cc0e1833900f2101c3ab86b50eb21d6c278854b0a7613d44b38879119224bc0948c511c023814079852b062612ac10280dd13391d6e03c800f00f6006469d8e031ce605046e680d105ea395c13b88e3025222ba3acc079001e01ec00c88bf124e04a46fb8cf51c0605346d380d105ea37cc13b88ea8eaf0b3c17383b31d3a072420781bd0a0206cc3ab875913061c4c4be475980f21c5427a88cb126604a4701475785ce0724203840f036614bc03c8981119224bc4d181290a1a3812167c2e707663a741d281c9081e06f428081b3038601e4007840700f6006416f810306ae0d6429786870cf203443ab82cf1302229c43c891b0a7602dc6e742cf801e00640688e9d059e13d427c846112b51d5e03c80771b3634ec7018ea51b9a05c40a0887c8eab10646ff469f8d3e217a3a9c07b00ee066a366c8330ec5035e06b88a28d970ac44584689855a086c32342e7867238b2167c8970e2a22aa0c4c18912760b3c437418983120b9c4324189833e062200ec40f080e39dc1c18528802b007400d800f002a101c0758f34853701ec03b837f05350d2616d8129069117de16d834888db01e403b846c8acf149438781030e7222d446288c70dc20c8c34883990fc21f8c42886ef0c4622ba292c36d06e222d408188ca89f71f64268c85510a50cee359833b0da912a60b8812a88db0e041dd8307030511363f388330ee9112e148863f104e203c3bc8084872f1f843f18850868720ec3e0434190aa1f3a19cc07705d7063c04f42e78332217a167c195033e22fa11bc1451b51078600c800f0222034a0cdc37f033507066d88ce5027a36a20ddc5930d1906be071843308d906b62688100833b2384657419b841e0b3c15640dd85b60dd409486ab0652037c06e4179867201b408d4173889e1a32085c245013903760b982ff1e7a1e52043c01b001e07f417d4055810e01540cd40d7912e1c9c45340bd817a037202ac055010e132406b81bb02160d7c344410b80ee026c2428053078e0adc1cb86970a4a1a2423a82d30192081c1a04103871212a2080c2d905d5035e24280d700aa12fc08088910966) (ReplayFast.packedGroup 6 0x3b220bac0ad02ea04c2660c2f503f132fe0aa8180997708ec0e881f8997316742cb868c996b10943fb87ef0f521f2c28a851102ca119404783d9051216ac3204cb185221d5a657c669086132b61a7826a8f0b01e427583530f0925ae0fe801303aa0bdc346491592d6010448a87ec87970f9401e846710860f2a655c40d0a050f3601e83cc83530e542ab81a89953074c1334ca7894e11f2652c59b0c5d328e26d856109f9328628f89ac9187136c29840ff863603fa37ec0e30df921f6028887c904b1b3c412404f809e230a64fc5530861327626d84210a51326e1178c99818e1b0a224c4330891325e5c58ebc992b19ac2184c49809a10941e9447f81d611fa55ac3d3084215ea558c03d10d91e163c28134932717ac064480582e2201241fc993156a17445584059807620fc02c436385be0b741b14af798922c7434d8af698931a7434c8af8933b0f8475a40e9819a3122072c0e901ca00923abc03b0eae020a2f0c5e1133a3312649c15f0a090d8e0af83b306c51fd62c78d4e8ad315a43fa4c898b261e9241cc02d10713186076802498a3107c627c4191d7920e641c81410ad21db403e4c498d520bea619c4191d7530ae36f89450de230a640088569797142437e481389a2204a5e3c4191a892f165578bc3882e2e2e20c8d50955f3af44d0c41f1a8d26761f38eac8bc30f7c1f68cc28bbf177c2f0499b8bb228fa4cbc5d9171526561a08844932717ac2ea8bca8ba7174c2f485ed15b5263e75d84191a9d191e35b86b50c8d25fe02783d492ef00dc068497590f212a678484a88bbf25d44bb85ed0bbe2b524bbc97515be179c60849758bd217bc2f18ad292e71e7403a45e192e617845e285e5179917862f085eb178d25ce5598ab50bba2aba4b8c6fb0a2925ae233896580820f2a4b0c61504d9257e09a8959803e09b24abc0a912ab0d3c09a4953843616fa4a8c4e70265147628e87e10d0e16ba4a7c0250a960854189494b8dc617da4a4c69909f21bc24a2c6df05d1250e38b83710735117e33b868308bd24d634a849f0e3a24d43604941892e1b0207fc0bb01fd173e2e78ab51562172c55745cf8b9e17942ec8bc28b9f2f2c2e78bc684471ca419186c104460e6a49fc60f0c5520ee020883a92770e3c3864939887e21ca403c4050a4b1494294838f0e0d0e1e1c38806926f15b41dc881e926b088c1cc4933889e1154439492d89c204d208cc11902120c4a41fc83f0ebd24ae3598604924f15bc2808925881a189a491c77b0ff1002e052800a92431f9c3f9491f8592021478687b6923b1584280491b82da021248cc5bb06251c26273818a83030604384482787ca209a48bc5830d1924563bd88b892230a3c042490f867e098a486c049077a0fcc357490b85223c3a484c1670082029441d4907877a0fc43574905814a237247fc6e907121c1a1c3c387026923f640086ee915700f401483e7101e210445548c98c7a1ea43bc483391920212005c04102ce002c41942ab8abe13f2154c2a905560c4a47dc45310e50a9e15282a691f3055c0548134904f07ec01e8467104d238e0558479087d23860f8802491bb05a409548db8ad613f241dc83b025523660eb8312916f111445b48d38522207478380848e9702943a548d182da150445c81a311931d8c3bb48c7806630aa462c03500ea090c04f48c380a20c4a45dc0a5017d22e60b68080916f03e405f48b5815222ce0198457022a034a458c46f087d22be1488084915b116428148ab81ee015a44ac20f055d21f62dd83d690f71a8c19886d68793119c1e4487982e2021243bc1ed004921d62b78500879316b41e448738c261844346486f814a050425441db83b6169240ec277103921b623383ca903b073c40e486b8f4a1a34309841290cf007c0fe40db889a3c3a06ac0db00220352432c61504d1218e274868c90c316642c987a50a0120e60a0883890bf00bc0e7807d1e223c5a42dc6cf0ae21d2242cc3890dd21c320ddc599037521562c185be90a70a4478f4849853e3d22423c1d304d9210e28987b50fd121063f2875e907f3c34040483b8ad21ddc0404839814a04aa419c773010120c63528460905b073c12f48278ebe1f941e548258ae2135a0a7c14f100d207e3678748903b0a4412f481b83a2009240cc7d510b1205e2f985830b41043e01b810e901f16b41e6480b879a18f43d487ea900f02a40984805807602023f1c425009a023a125c01f01a108f611e824b062509862e98260810f0cac043453180f614c2089c033022506be35881ae8dff050463046af884220722d8c6af0b610d1616d834488d31ac423446fd8d623c02360c6ab0d811b1635586c48d7f1aac35f46c38d561b0a356c6ad0dfd0ba635686fc85b30b6417442ed85b20bb23ebc3731df91f563f187d48ceb20ec33a47c990761f223d7c7d70f5d1e4e3eb87928ef71f5c3bd400b9086002a3cfc8430f3d1ffe40b87fe900720b440c47b1905a1ec2400c849108d1f4642487d08f6721543d947fd901e216a3f3c8330fcd1d2e420874a8f9b210440f47cb9082201a33ac8310ce90bfe3e682fe8f931f2c17f474d8f920bfa005c74d00151d2e3a5800a830b01e403b818483c30de40f04339887a0ce22c0c5f30b011f8635a8f3e8f9f1acc79846db8d661b6a3e3c6b31e6d096635b8258826701e4099412f80f2)))) (q (q (ReplayFast.packedGroup 6 0x23ba00dc3b1001f003c4c5801b131a1c4c4c3401b802a003c02a807b00ee040c494801b03360ccc1c18901019e03741dd898b081e01e403d8077037a06cc0e4889b118225ec280812909ea36241458df8819f0054007805505aa006e007898b127a1cb44c3400f91de01ec0078d35082218a420f8e92801f104431680790036003c09080f3040207f40678d7d1c3e09cc74e82f51bce050444d82d106ba240412e8928819f262c3118986802b1044203801511de033c06889890202235416a82d1127a261c31489010e66042c12e89290206263432686371316188c778410b81a22624067810111aa0b5449e89870e66104431488ef002a01ec7498623131504064778015082201ec080810b0c52048469a82831d25048613b82791af9042e080800f003608840fe88ef002a104431480f28203261c06889890e4a262a068c0d1131503ce03d8e6d1ca609ec69340d1882218a44c380cf11de0054203862301a203cc46a82d505a217e449e8901130a192c39686351de103ce06885c711de261c311801510f6244c34d84110c52006c0078201019e0adc18c846b05b239b43e1872d0b6624f411782d3040e2402068c8ef130e188c20886290036003c00a887b04023cec36d88d5127a11ac3968e6c819f1044316801b001e01dc079893d02022624067820103fa35cc24680d10131033e080898901e624f4477801500f201ec0678d7306b20cac1af89291316226c068846d05360eec4608901070604a412e898d0e2237f2068c1c9038636a44bd40cf82022624079893d002a003c00c8913019e240414d87530392070c0de88d512f621c4068889b08d6128c05b8dbc819f03cc49e85b711de0ae446a8333122601ec0808989002a01e4085835b06fa0d5c1dd86dd0392033a085c0f3127a0d9c0de8ccc820303cc49e88ef002a0cdc43d80dd0dae19e4090807900f60a6c1bf81bd06ae0d9a079c8ef002a006c0078101131221ec10080f30b6d04060808733130d0406477801501e63a72067c89b13161a5c18e840f00f225ec280872709ea35bc70c86f102820404425401591de00544948103131a369c387807b00ee033c15b83b1127a0dc4085898b02c6235418f83990fb213444a2863105460e144c382b50c66086c4c242a3821600544948da7019e0ec447782d702c70054494898b020626346d38411080e01ec16889870c9a1d0c48086230d4634e431b8e911af6091413b8e6a821700544948103131a369c06783b1127a0dc415b870f12260c5c1cc87d909a2042c1688987120207844c5410b856e24f4081898d06e21c3c489831707321f741a188d508d60b6434d898a819f23bc00d800f00ee033c10085b702c62354161810b1279058e00d800f11de033c10085b700f601dc079893d0336048648082bd130d03ce1638986819f01ec03b835906ba24f444d80f305860aec46a8901041e0e14156401580ee005449e83b3019d042e1d9809e819f0ec404f4015867e0e441b088ef06da0e4419f870f00f201dc6b9810b0242235418f82c307321f643ed834109a220040b1897b019e230415181850a0e36044c682b3071e25bc0c1848f002a21c2151c1ab06c9033e1b682a3019e226a151c1290545033e4bd83910e1e262c3708f0512ba1aa406782fb06621d220b1c36d0e1e01e4151832d118204a444d81bf13161b844c386231b4a13b437781630886033c4ae432d836a12dc0c28d8b13190a8e30085f68243042c477836d07220cfc3878077024225ec1518071013a026c15b82d1031e06fc0da8901073a226c46087d902520d043eb42a39ae625341518871094a1274249898912ba25bc35184351e8a0d940b0845a854704844bd832d1ae601b407481c512ba3ce4244896e82430cb46b98121129a1254250895d01d221c2085c00f003607f4246810b11de0db43878987058e0e643ec834105460b444808f030c031b844c5448d865a35cc124807100da253443884a51b5e2622090c121091a18044c4410b80ee0c8c190898910e21a8c036810b0b5136be35186d89b5b1a442f586be9b53128c4384397872e1bba6d3c4110c593696311872d0de5368e1a085f69a2f09e468b40e780f201dc0734d9b89a22512080c3430201365669a8d7d04f2349a6c7c38d0e151f1e38b86df0d59123609089890d461f1a090c48d092e128c4b7895d10e2033403981208b6f16dc47743a18e5a0e826c5c5071b01361e3788d85900220da6b9cd731a91088e34882229b070c3c15a4d818dc61ab22ffc5ff07fd35fe19686a703e60bea6b9c4191d6935063518d388313063c0c281889a730cc436c4981930237bc0a28e44930304f40a58e1092b734744c084f912b534a6208862a9a3b347427884f512cd347644884ef114d22f6284850d117911fe1de83bf08fd113678e8041089a203a320c6410f761442684c77b102133d601a82ef048e07e2679c1cf1e2d2556270895499d713840ac8cea99df0c4c153834b04cd255e0aa895699d70d3c0994263839e098a66cc1dd004932d60268cb48f2b3364041416b8082203a040c40b004900fe01f816b01010036006879499b31de43d4863e99ab005c2d183d4879b0f9c2d683cd0fd61ea431d4cd38c7a20a63d7882899a301241ea45bd8b0616f202dc84100b5333e09b801f04cd332601e83e71e5e21044074cc3882a) (q (ReplayFast.packedGroup 6 0x574191495d977e1cb45ce495b98ae09dc62c49599d1a09dc732495787ea0f4a14ec29d05f9121e2cd848692ab05c44b8494d95962b3c3908aaa929705b47944943867a132c08f49418d6e1acc305481f8762207a49ec15912a924ee6d187a091ab0b7446a493592ae1034656492b87620b5a494c327193521c602483d6829f0bd4438831e821f13840ba815d006e01e4270814f0152043a48ec6a1098a16a248cc473084214aa489c93b0395241e306860b0b06169a0b9c45502e5241602683d28ea713840ac85008dff0bd437f415782ae1d4a0fcc2e503f11f1e2a087c6920304f40d1418182ae06023eec1610fb923e60b0850491df15b422b850490270f040ea80248ab71ab4409855a91c337940a08e1c91ab0cac18945c583a207542e248c78d9e1832460c55908611b4636884d6917710a40be808e916b1ae435a852c8be316b42f84745884a1d12458c6870e19226e0b2831c834305a40d081b2911717d41ec4871803e25da228c3830e150dc622880ab06e1219e0538cee84d30a9c134481b90360ffa42fc3d908ca1d3241fc4db1239206e23983d88e8b0fc41ea44b5896a1d12056c0ad004907fe16e82e103fd20562d686f08fbf00cc08380a701a50d0e33583428fbb158428247d9848e08ec18947d788b21a320aac15502691f1e233874c8f87009405382a682270fd4089891907a91ebe2aa843085e700d412382f28ba710942e94783867200923aac28d0c7d06961ca8547034908fe11f85b90c151d4e270850285e70bcc0fc46418df619023a6c1690a251ce63e8874c8dff02a40aa89768dfb1384099449d89ce1272378c28d0c791b6e280850508aa1e92357c4e111f11aa603b8043006a152a34bc6ff0d2e051c0a68df08d2f1bfc4458daa8d1307dc470464f8022219a324c13705c602c4439462985ea056c300c3af06d117e6206862a8ba71adc35c804d07b10cb6196862a8b6f39240a68db68b5f1adc1ec455d886a329a28ec627081a13f227fc54f0ab23a3a27dc615053e32b2279c2dd05be0d9a25bc2e305be04d2258ce21028a37a2252c0a902aa00dc17a80d8865b103428041778c2a0cb2087c17700a2043a251c7af0ff11286214808e893b02a409b449386c205441ab448f8d7203bc189448d8d6e24aa0edc61504da0db40ed42cf82be0b3a244c7cd0fdd121e17a801281e71c5c079446d84e6217a235c13912b5116e3928dac88870f944ce439f8ba620fa130c6951281082e10582608133121c04c439d806a32ea1cdc3771b010e662b78c92872f12cc28e438586ee252a1b8c4e311610db630a884681d30cbc07443398d720ce21aec4050c550d6e0ab88b4869713840a9850086870e5416543338c2a18aa196c34f12b204ba194c3bd0d5d0c8e2b184fe86430fcc463431f806e330218ec1570ea90aae26d82aa863313840ac8502860f054409842fd8c2a0d2c13542d18aaa0b1e07c81a285770294159c28f12e90ab60f287d285471084209429b818a0092111c6150c51084e026890684030efc3c141b3827624120cfc0f7033704ec45d41998d421b4a0c4c3e7101d061613e807c82c712cc2d7412186ee1b8c1a3881905d1042e32784050c910416054812e80a30ef4028881a820703ac256811e82031c2c183838306c903ce36f83971285034637086f08133142c37e40878d520334043401b864e1afa00ac3270bd61b12007c98b001e1c3c00a84850036026449e873b1312261c34880d11096079436086bd06520c9c2e385d10bd221c446a8985129a084c03983b10769034600d800f013224f439d89890d22261c08189290dc21c3c377862311dd026600d810312521b84007870f06da02644bd80d1120203cc4388321033e0e6c3ec83411e0623ba079c09912f6006c081892906da0054242807900ee03cc4c48223031e066408288c081e725ec00a840f098a1334080898681a302644bd8015081e03444c380f310e21314266810192ba13f44a684ef085e3ada079c09912f603cc00d800f01a2261c00a810312520db4370870f090a0c841cd87db0fbe200440a8f0512ba13044a6842f09e61572079c18f033e066443880e71181034604c83910e92003a04cc01b020624a41b6800f0e1e0054242873901e603444c487dd0d220794360401b8036003c3a380991202263400d893d06e21b7c007870f002a01ec03b85710aca03cc0c288c101a21f6426882e90f8e18c428782b112de0adc25384b30962257443889351311034600a800f0ae203cc3878077020102664c6801b127a0dc4007870f002a01dc04c857101e60344080c191073103ce00a83230642262426588708133003c00d874512f624f44c686df0e1e0054242809905fa0c8443884c5097225744b78f05179632dc4224099821625ec079801b127a26340808943056e0262085c00f00361d144bd898d127a0dc400a87d9021613444ae87c7095614244b7409980ee063c0cf809900da21c2080c00f00361d144bd898d127a0dc436f870f020225741cc810b931a1b7c007870f0fb62004782410192f6263449e8371001e1c3c00a840f080e12ac262896f0a520624284839f09f61ab2079c8d5003624f415f831f131a0dc4007870f073203463ec84d103c2261a00dc0d100362402068c37f05a6033e208840700f601dc34482b08037261c00d80dd057a) (ReplayFast.packedGroup 6 0x1c124c1c2f5073925e603b842b1e4525b630a826a924318ac43985990c5d240e2c381dc91bf19e446f45e5950629b431b8a868bbb175456a45cb8bba179456985cb15b117962f285d9181917762f585d10bba2b42478c6e305d1237e34285a691af085c2c581dc91a30c24181825090df21bc7848804919f010446848cb924210c237bc45505551bce37086ef132a17da338c6f30ce21bda45fc381036e062a2fac5f510a9101620184050dd522f645e898312da143c45f48bd917a25e428588ca849f141c1278d26919b233446f88cf057a235a46fc2c50572240a466c8f1119a0b0446f4a5f94be2c84530850f165d297e5938a5f0a1229a2593c50b0a1a2c9a38ec589175a1c745d848bb809a22ec0504b9f8056089478c45898df22eba23dc47b0b11015e0c78056956309c467940eb896603aa1c3c0a9070d02ee34e80ba91c70ddc5df44e389c6238a4b5c41919751d16026874488b70c9c22d41ff83fe25aa557c6e5082525764ae8bc087cb0f94558433582e214f419a41138092044a2e2c5930b8925fe2fc88748abb195c55743d187a225fc2ae47178e2e2e7c5d1872d17e92e7e389872117411c5e5f68b9f0e2e2fba64ec27d050239925d9c71d175a210638e8840975f2ecc5d6871d175d2ece38c87210e262eca420c72d184d1c76399871d10812ebe38c8711175d21063948c248f77325c2c78d1e858f1504163476587ca00f455888410ec91e263dd863a8c87190c10d83e682ab13ac0aa42d182d20b443c481b2922b0f7448a47958f2a11cc37c8c9c884f109c32542a389ce01e41de82a28c37185430d85a092cb009c03e44a180861282421c2170b1617023e1c07703a61f0a19ac46710862592176c4cb10f503ae0e3833501d6047a05dc31b01760bb2326c35d0c9934e65258a470e3628d2693cd271dd214e476d4d278a76150c76b4cd9849e3bac76c854d1dc912ae25584c107a5331e49184308b6f331c2db8d14998f331c6b481471bbd331e0a4814b19d92efe371834694e32efc538850d17a11df60b4877c81db10f407680b2994315ac2804c6d915631b2644c04d084a0f5225bc153096d315e1f68f24955f3c5c146875d8eba0b224b0c70d0e8124160348063004913ce0b084db0a050b4609d82d085c3058427942df85c20b7c4b048ab883230da3c1c159096d1b1e2648122896f138425b469f81a60cbc06c4607809a10941de8077120a0f5419c85bb19b117162cc886a8b6b04f47064589998e0fa4665447b87da0fac76243a9809a10941de807707510176114805c8753241466a878286a711ec23c85b50b760ea20aac0a906a605521d4c3a90ac21b1c34687010e8d121e2128ca11209110e280855d0a050f9e2c485be84b3096402b8cc884b338d402bc2590832024c02b8c8e863f1664644425980ae024c662418984b216f42d181fc80b721cc315405780ae016c18f841907c2353c32a81890fce10543f98d4b086215542a28d491156353218fc05700b62f0c20c8077187630dc2218245882a352a0c0c4171aa1015e02d8aaf00ae0602101c4030a05015e31880371a8e080c2438ebb03121fb434f841d00ae058475b420387860f6c1f38ebb048a166c0fe85c50c0d015e01382f5006e00f41018057044203d4125c24b063d121e12284869157115c155452589c21d8409a41818302396a02dcd271a8e349c0498cc500b6349c71a8dd111563aea237c4050abe11bc292405b9a4e016c6528c569a4f024c20c8cc91a4e323c6a788ab19c9349e20c805b194a2e746a84cc98832343228ec56b0a3a24cc3134ab387621d220c4c03d0311209e0b48ab30365207e21488c280b72f2c0188093199200f40c083e10832339468680f700b6015c6a786cd0fe610546a58cd31aaa209c2b5881e904f343467280f707c20f0c08e83fb1a92155441389ad0ac23532669c5590cb210c20c0cc6f030133260498cc3998a268620c8c8e90d31ed42884761867e098a221c1610c5e18ac2fc835d0b261664205850308a621aa0c0ce3513423af46a3844303023ad465d8457198506060498cc5005607ec41387611d721da420e8eb70302381c09e807d04ee1d2e1998e7c8887268475e8093198a38d46a3880f1d7600f46e884431976051c0158c6d0c5e18ac2cc861510e639f422781cf04ee0c6403e8e070e961d9a221ce351ba2051c66280f700560f0c08e83fb1d6a110c43481fb104e1d8475c841d0ed210a475b807d118609dc73e480f8056203a661c161198332ac3154cbb883a3ada653c0a902a9203e1148cc880b70f9c01e822900b6203a64dc327045d324e20c8d5298b321cc3164c57883e3af25fdc41918dd1e4e3c981b297f3105c6614bcd8832347a3c9c74d0f2620421e4c3e3079120b641687ad0ede01f25e5cd1f0832396a5e4ccd3105917c61ef85f0973b105c4d0448181d61202018cb9d19ca00c468f4b9d805e00b46dd4acf853e2192563cac717f217ac5fd4ab38f1e202428a4aab8c5618bc30885a48963052c258499d827a385a459c16111650cb60b0832c931b15ac3a3498b81de0f6223ec51f08f9262650e8a1b0ba2287a4c3c39f179a2f242ec8ab291df056c477432180920c82087c15d021d1c263848134930b136c48c4239848208e4189497b97ba1c945ed4975929e0864189496f860a0c0c15a432389b6))) (q (ReplayFast.packedGroup 6 0x246433e82f7165919f627c84f51629123633e848d09ea13bc4e4467d95862b3427889d48cef32746b5827f1a45180e653815510c5162e0eb808104d9123655d89cc85ef13c458e40cf81ba033c46641dd85f20314065835905ba1adc53688d5042e01a404086eb040217740b1c8cd01b90206208808080d3103c204802480230d7c1ac832f05ba30a40e384bf1956234466c80110cee102426e84df09b6058c3f080690196031408a82f915b607741d3824d00e62b4c302848d004a162c665424d8c1a3bfc30141dd9852071c4688069022a19dc26d857a80d30cbc61481c7023e1324008894306b20d7c25f8cab11a2336433b840905ee15ac306832f00d20924106824d120a0bec1dd867b06fe09ac0ee46779852071c25f835f0a05138e1c084e303051726507825d13fd094e68b8d0682270be406280cb06b20cbc16e8d2702261204548401191a230a40e3835f06b20cbc1298011003e031408f856b0abe0bdc28c8133016619f417d817903f914661c088bf09c7024c1dd42f789c213740594253865e0d7c61481c7097e336412986b9096611fc07580cb06b21abc468820305ee138c0d884810af601241d3894f1449138e0e385610a3e28cc1dd42f7865e0d7c61481c7097e336412986b9096611fc07582f50196343c1ac86af05f235041cb88d119560b741d883a30af6235469385190bba1bac34684e30b920fe44e38e5e84a70cbc61481c7097e0d7c46882f70d660c4418686b719b2140c20484db0cee0eec2b5811f05ea094c2e48cba8cef1acc340867706221adc0e3832f076215ec08a84c905f621c443b85c118e10bde1ac8c29038e233c1c1835f11a20cbc39e83bb01261c2417b82ed05ba08f43ce871b097e080c033806f03a20f4c2ef82fb1cbe04544e3cd4f138e3b1475d83dd1d5d271e4e38e3b027a382a467c8cf05ef0bdc1978c29038e234435182f9023e13242b5898f05ba33cc1d1823d0bbd33ce1dd830904a6177a467c35f1852071c25f8cd911a2080c6558359065e03d416e8ccb078233cc17d80cb022a1abc56d8d0f1a4e0e041bf841309b601841e08025011e162c1ec85c91a9e3b1471d8ecd1d5e382c6cf813d119d349e1e082dd11aa1e740ec80249a1f083446a83a304a533ce34283c10d1600d40ff887719b3103c2814ccb8f4a2a42468c32f1852071c2f3811b05ea048c265856b11a2183461481c7065e179c08d812309960bd42b588d10bbe263a65dcc7908323112468c2d511a20eea614c35f065e14140668b2706be14140748035185208ee11d81d09853070c1af850501d200d4066832f0206047c22784c5098630a4201840f0812138426f80b310ee00340ff881307a61adc2e0860918e130a61af850090ef00d403188768d5b30a43564a4585ea077414d4a3386fe289604f8061011d12fe19780cd097e047a44ec0ed016610e4267488f911e33946a581491a19223e447814b028e374a447cdb1029a38e2347c68f1c1604fc0a28d14911b352c2f1ce09027a38e22adce471ace04f470943b5947a28942778a3286f71b7c286837b0ab50d261ba834883db18dc31a8a44801f171c1978253076a01a4031807303e607b4446800f0bc622944518024801f22740078024911b22344478024993301bc0e180a097ff0cbc5ff4c199a3a225a60bc06d0245304626685fb1a81303e34a8699149908ce193820704652c8615c8b2084c30c9c1304c0d8bd6006a50dc49b0d791b1e50d86c68b83171c2e085ce97ff070c08f4bd997b213c427a8be297b32f6427c8c0095772aec27c8acc836306c41c08186977f0dfc10c88d4849f093c66c4a31836228c2448c8a3112235ca5d8cad50e4a1c445254baf8e4e292251cc72514712eb62ee871a974701bc77c4ba180de179a448c891092e225a598c48d19092c9e0e1811a83a307440fe4b21840e24a2586c20719360c9c34a8c989433346412c8d0e938f271c50c81e313bd2b7e23d8eba884721c41e984230b452b6e36b873f0a092b6635986b50e812b565248a4d0e32294251dcd3914721cac3898a3a947329343988a38942b285451084ef142d29a64b58d66930f332c75783e11d750e7e5348987073e175c2f78ad888eb228c23a887e8ba32b544cd89cf0ba227424cdc5eb13352b564e98a470baa290249cc62b0bf224e2518c3811461286e50d85d70bde273a50dc9c70bb2286a569c0650bcd282e50285d714152b46281857c952310fc375868c8e371ad41c188d4845b1c6c3938c16818f0c9c11680c70d8129b61bf86b704362352534c987073e30642ed8ade94631c240c146c7943e274c2ed8a408bcf071c36345cf8b9e28c42e685e70bc62b6a518ca310bae176c56a4a3195a217bc6074a2d96622a442f78b0c937f3054609871517fd1c26384812e8bbb085c4df45c98b96172460885dd181d0ef619782dd077a013c14d49bf843a0a6a4ddcd4b1373106475b450f99361a4406386bc8a1726e42858a2d0a1e28ea285c50d0a1628c24dcc9bb137214244df466380960a6a328c6631d36194474a46638cc6194c75f491993ca27b427789e08f7f1efc1ea84828537032c14d420d8422083247ec99511c51b463708377128a048442b827511f90ca6367860a82ff11942d58870823311cc194891902fe21f402781190da124460b68910841b08340124a618dca) (q (ReplayFast.packedGroup 6 0xb741ac835f001a1a9c608806b019a12e408a8111018a1acc19783811462235403b8c490096022c046809901d6064c1d882d50b02087c01181d90c0606c41b8868d09ca2abc294419387761b3c044409986be01ac06685051d6e0d641af806b018a28c4045800d01960bd40668505022a304425c8c490d660e0446a821903260b74353809903aa24e40e841d583aa10bc1f089e5196609e465e41d59442188c4ef41d199ae3a341f08a0513be09744f941939daa10646ab40998972121405a86b3018628745138a3514922834517869905b61b84358843308921fec3ff8cb7105e213c04c857f0dea26f4301861f0362205c2838a3f078a11a2035c32f0386003472c8d7f18222ffc26284cb0972046c030806b02f20d7c282835903261c3c367888f03c607540e880eb091a10742f682c51a7d07565138a351496292450681d5145d078e4f089e513da278c4ed89ef03ab1b7c78285090f7d07460e889cd13ae27144ea89cb06ee1b8431186710a121ab20e8c2c51d31064e0bc8e5907760c041c0859b0a5a223c2858ecf08363b1a0bcc3830e760eea061ca27146a13bc52440878c1e1932035c6b307620e8c169830111aa17cc7a340678d2e075467e8ce902763442008ccf71a96050c672400d865e01ac066800d098a047c1d9887a801b01ac06680e900220d7c1ac832f001a0ebc1d181030236047c25f809300ce090c261871b11aa193c35b87091462173c304852d16621a3c2854067806a08ea006c06b019a03a422080110c5e0cbc07a81c302f2040c08d84bf00ce07441db871b001a030c0438dcd1bc2313414088d5070214b452f8ddc81871c6c69d8d2f1ad6310413a88d5070214b452f8d66810f1c6c17280871c963174717828111aa0e042968a5f1c8d021e016814701861e043b6887700f900360e1806b019a05e4074832f0236019c0e883b7001a021c327881300de12fc08f81030c5e0d7c1ac8193070228c41dd88d518921704463841518f1064e38d835f06b204bc0f1841d0e3614b41af81d50a16344c6988d71188609d446a8193074e35d20f1c52d03c607f40a4850b083a34f20fec52d19c6373c0a5850a83c7107468541938dda154459640eb83262852044c5e1130d01ae0fe806b01d6032c17a80c50ce60044317835f06b20cbc16e84e903c60ed411e82ed045a02242ef8d76811313a40e1824d07460b4c2ef80891af21a3c3768a3c849b177c6bc8d3f1cbe1bb413f8b32847b0ed41d3873f0bbe09346a741e3865e03ac17a84e903fa01ac339862f06be0b7468f8d510fea078c11683a70e7e0932116c2ed0c19078e17b81e3091907f633980111a9507560ea836f19c107560a4813f19bd064e0c984f909e22f020c9cbbd09ea2ee2075c0eb0ce618bc6a840eb865e070c08f84850236018403381790ce601ac008835f06b208f417d84cd06120e041c1837f074e0e8c180858f03fa0edc0ea819301d6108c2e08d3f04ea34ca0c9c0530bbe08b41da86250325163e1808cf31cbe09fc69f44cd847a0cbc0e1811b00ce05e4339806b0d26133217dc23d065e070c08d8067023e05e4339806b002218bc17d890d0b1e0c046a785cf145a210c0fe87ba8b1f0d7c1d3856505ee1a4c26786b911aa07446a78a2d0b1e397217dc23d065e070c08d806702f219cc035801106be0bec1d386210d271acc351886311a9188611e81c302f219cc03584cd8bbe353a17dc1c30602177c2bc82f71ad108f619781c30236019c08f817900220d7c1ac86930d46250c11e84b90d9e0bec1dd864f076e0e041c1812f0a5a188417b8a5f099a384c723813b1bb9188619783bb07060e04296837f0c4218941da88d10f3609d474e8ea50a8e38ba468cb8315922d5415c88cf84ba39ca310c32f07760e0c1c0852d0c4228f460088cf17c5188619783bb07020dfc0c9c6210325233e278879b04ea3734717813b1c051e6e7478e290a8e3a2a0c9cb9314922d8c6028a8304ba064c7134693838605e4035860c888f30242788bf0845b111c349822d137e2d645f08b89182a1a6412e88fd01a108b6348879b15922a8c11688cd8d7a200e6c280d08f371a4419386c3106e20044018b55168a08b4068469397c6304c56b8b5b0d2a200a223c625088e2b945b282b91d31111e34984470f362a745548ae90d7a097441a834111c5111e34981e3064e2c84361844716a1200e10382b901911efe1bb86ac8cef03444a486df160919ce3178c5089d3070c03682d50141022603c8105194e24d4384808d0812139c2748089012600942bc812311ae1efc267459186b20a0c13d859118c639441d1821911a9164633b8e56888f20f441b880301c216443398446917f1b841a4899501a121de76482811d3108f635186b3065e0b741d883a3047a21ec46a811500ce218e0e882fa899b0bdc4f289ed13de1c54777406b80d613345d147e186ee18cc61545cb9ad609e4697406b99320ebc0358ba309921214008862f00de172c5fc8eb68b970ebc16a83a307620adc1af83b505ee12340f1832f02360bd4062862f06b219f446a82190fc234742e58e6d0aa238922e5c20503c6188431289991842177434985cb12511f8620e8d951a4a1bb43108c048cfb1074618458b95e629b459a406b865e032c035811a876b2f641da42198b16075c10c826684230944108858a85ef) (ReplayFast.packedGroup 6 0x844011819300d61cf41d383b10e1e071c00e8359065e04a45c98b97173609fe16285eb064e093441a883d0e461ecc2d9882b04fe2d245368b8f041218cc2d882350cde014c1f085e716ed09fe2f582c50c6e081c1bc82990cda09e464d41298422008c0c9806b0e7a0e9c1d8870f038e007413f834109a21ecc1568c27184a0934162883d0b660bb45b3825d040e0dcc14b834500fe049c0948183150d0bb600e873d184e30942f5806b058a26941d383b10326033c006832f14da307c1048c9b03be396406580c50222319c0ea42ad86ee1b8c1a4838507360ba40938507036217945418a6d0c6629fa13fc2110046064c035873d074e0ec438781c7003a003419787a1106a093461082c504fe396408d811f03be014c264856b17a6319c2f688d5040a08c213fc01d133e1cf41d383b10326033c0358359065e032c062811118ce23540ea8219119e2d92126c32f0d2a0c9c606801b0d8217bc2ec8485179e306c08f8123047b01940ee4211804601ac39e83a707621c3c0e384bf003a0d64197821117da2df45fa8bf1058a17ac193822d0f4220d400a8485023e048c088805318ce08d410288d4845b1b8c1a084d106920e141cd822d14ed0846011873d0e1e071c25f801d06b208445bd8b7916fe1a4422d86df1b0d0846011806b0e7a1c3c0e384bf003a1b840f68beb17e6188c3388845068213441a48385073608b453a41ed8dc21cf41d383b10326033c38781c7097e003419783270d220344425884503ca1344606801b0d822fbc4b185ef0bb212141bb82e917762f9408f86310bba17d2011c1930e7a1c3c0e384bf003a0d640118ac1158a2afc5508ac306ee1a4461586330c6e2af45368a9a832701ac1d8800d06b20cbc0f98d7f01960314088806d04220262039c0730bcd008e035801d06b2064c5d1832f038e0d6400e806b0326047c088873d074e0ec4011823d03da2a7c24d8aa6847b2b9424d8ab683db1cf438786990dc20344422834109a20d240f68ae714b208ee1c2839b045b049c28381b083db071c245849b14aa2ab428f857483271cf43878485099215940f68193024e04a40d88a5714b2295452d86950bd223320f6ca9f15522a9c55285e90c461a6435e81e39b0a19c20c9c19315ce2ae45718ae90d2a17a437089491b0a1af20c9c3850dc61f4c3ea81e510a225245728ab715c21a542f486bc80d71cf41d8870f038e12fc00e800d06be0d64197806b1afe047c24284c90ad6044c0bc8067024e064c5468a971512078c54c419380ce049c0c98b1b163e2c6457d8015055a0e120c9c067024e064c57f8b3b167a078e0ec89950709064e03381270582078c0ec884b0326079400a8b0083c72cfc57a8b110bde29b430585b683b31a6433b4193909621140f28341002a0e145a0417993d627844f689db13d2270434a88031819044e3ac8d3a80d701ac088c2f50e7a0e9c0e384bf001a1a9c1af832f0ad632ac2b081230c56044434085a682230d7c66c820319560bd406280cb001a1a9c19782dd1a4e1e9408985a080d70bd406280cb0e7a0e9c1d881c7003a0034353832f00d61214091806f00da018406781dd0c160e7c63f8d270b4903ae23f81d080d70cbc5d084e90e7a0e9c1d881c7004604540504023803a0cbc16e812318fa1e740ee860b073e3b9a00ec01d0e7e0bb200ec06b05ea031406680cb001a304435386b306be0d6419782dd0a0a007477c8d4110f617f408685f30e1e0ec41d3873b11aa033c10c8d270c06008c04c817901d639847518e89130227844f689db13de11b434c8377185503ae07581110512042c0c982c11c5e380c754813d03d9064e5468a8f092a2a2a0bccd3b1a5e35940888289051a042c6b64111822205e424a88e503aa2baa0bccaef11da0752088caed11d20752075cb191652125458740998132348c69d82711a5d026604c827d04e6394204cce5704ee39ca011c50505ee123401180c3058a39bc69b8277082a3952011c1051a1a04fc67b401d80d60bd4062800d18220d7c1ac8111022a12e400e8a3103c5007603581110972045417a800d18221acc00e88d50702078a00ec02306be01ac066800d1822007407583090325008e0068c1109723124011806b019a0074235835f05ee0b7435386b3018a0bd40e881110a0a032c1ac83a311aa08640258099053602340ec860303620dc434684e50a521c0c0828a19027e340c12c8cf8820b12c40a5814504ee37aa00ec02305ba003435386b300d6033406282f509720744088835f0a0a30441ac832f003a0e0451888d500ee3124025808d0536076430181b106e21a34272852902f21c0c08282591ada267472641059c8216d46ab401d803a008c006806b019a031417a84b902220d7c0658359020a0d7c28286a70d660d6416e8939102e169c46f81250b0a09bc36781fd045a156c2968383084e1c1a116c50701ce297a0fec1fd0b2225620fec5cb1a45039e1c182e6803b008c16e800d0d4e1acc03580cd018a0bd425c81d102220d7c28280cb065e0dfc0ea8079003a11ac073855b127222f446f873b05cd008e006806b097204540888c1100460bd40f1c09b0142312404c41d586fe2efc4a741d1878224e42d34193801a304425c8c4900d60454088832f0325026635386b307620e8c16982d50b022354025808f043e0d740ec85a68047))))) (q (q (q (ReplayFast.packedGroup 6 0xd6419780cb018a177410681d50432307c574810b16ce18d4162825d1cf1050e00d800f002a1cf41d383b10e1e071c1bb86e302de20d40c9812105d2215c3e883850692049c09f81450286068461788d503ba083c0f141dd8e7a0e9c1d880cf038e0074197831103ba0bd40f681230bce1594305839f0362397c719827114cd07b617a80c501961cf40e384bf001a1a9c19782dd022a03ac0ea81e3821634620eec11b023e36e4264823f073e36da0d0c00f002a050c276873d074e0ec40e3832f05ba1adc77f88d5043a07746454193803a18dc3198193044209345b28a6d1839064e006832f03262d7c56e81f3041e01b4128419385ba29b477f8a9c82df0d0426882ac8037003c00a873d0e1e071c25f801d06b205bc00d8835068213440c984f9184a0ab45c9419397de2de4371838507360d240938507036229ca0b7cc2109f22faa00dc00f002a1cf41d3870f038e12fc1ac832f05ba044400d816f14da064c27c8abf17ca01cc1078bbb11aa175c35c86bd09222f5a0c9c1110e1e2fb45708c1b00e62f3c24d85d70d7905be0c984f916762b845b18c2517263bfc12e816f1835064e58c8abf169a2fbc5bc8eff04ba2f940b7c6390241006e0e384bf0222003c00a873d074e0ec4387832f044201ac08f8123003617bc2ec816f09f22eec11e8be482df088439e83a707621c3c0e384bf049a2fb2088c6950d222fb2035c327090a132436086c50d2a1a442f78bbc801f1cf41d383b10e1e071c25f801d06be0d6419782dd004601ac523889f13d2292452588a10d221b840888835001e27f412e81210c7228fc35b8eff11aa27442ee8327023e1214360400f86be1c3c1d883a705ba0cbc1ac801d038e12fc39e802300d6291c4f48a4b14921b8408888350d22289c0068a6d02de27446bf8073041e031450e800f143505be4cd801a82230ddc35582db068213441a288e3070a0e6c17489fd04b6049c283863103620abc4de8205041e05bc4e883270a6501ae16e832f06b20d7c00e81c7097e1c3c1d3873d004604444f589e113da27bc34886e106ee01ac41a84d105d2078431989d914da279a035c9eb181a270477f807313be01ac50d411182220b74197835906be00740e384bf0e1e0e9c39e8023025229345158a51181e068441a819313aa3bfc039806b143628820d0c6e306ee0d04268834505d228043198a6d148504a637086230dde303c3488a2882230b74197835906be00740e384bf0e1e0e9c39e80231096211442681e5068220ac08882210226064c370845b068a27fc53685d10251064e110873d074e0ec438781c7097e00741af8a4d049a28aa094c2c508b6188c5208a4f0c6619b2089c9eb08b627b2088c84509a20b74197835906be00740e384bf0e1e0e9c39e8023022604444f789c106ee251477f863313cd044e4ea8a511dfe0ddc37182e90c66290a088c84509a20d0416e832f06b20d7c00e81c7097e1c3c1d3873d004604444eb811306ee25145368633139d044642284d105ba0cbc1ac835f003a071c25f870f074e1cf40118eff00e604445208a4f06ee18cc4a2411190960794348806b0d7a121460b406b8bd22622011c9db141a28445098a07141e188c36f8c0f0dde212c0f2845b138a3bfc0398a051416286a00ac70f003a0d7c1ac806b0326008c00a8a0d1422283c4e2862303c6116a00ac023032601ac39e83a707621c3c0e384bf003a0d7c1ac832f02521f4c3e887d503ca215c42881110d6e29b446a8217043a099c0ee811f090a15ac0d0801513ae27540f089c2802b005416288cf13fd06865238a2714921a54068411182521f4c0f2802303261c3c0e384bf003a0d7c2e88111148e289c4e88695003504a6011819300d61c3c0e384bf003a0d7c0948a47144e29244e886950dc203441a2884b13fa079453685d1003504a6011819300d61cf41d383b1038e0d7c1ac8391065e03d408886b714da235410b821d04ce077408f856b0aca044c1628dcd1c5e39cc752825d03420e14501411393ae0bb44e141118046064c39e870f038e12fc00e835f0222274c4e789c913ae275434a87e08223008c39e870f038e12fc00e835f0222303c51481ed145504460888c0d106a20dc268880101a2290c528863306ee23c2088ca41149a1f845274023832601ac1d383b10e1e0d64011821102521a6408986e101a2212c422884d03ca0d0426887b106920a5c10a82c50c460a1c06580c505ea044463388d50432026210ac73d0e1e007410a8a810476308a10aca6d0e7a0e9c1d880cf0e1e071c00e832f05ba0c9c00d86c10bb20e7c242848b14fa26442f38065023e2b1c14d8215091d0a5e035811302521b8438782110d3203444228341068a0d2442581e500461cf400e829705f60c9c00d86c10bde1764242848b16962d4c5358b5d079e147c240434584ba0dcc1a342fb96c2308c176c25d11c50a5e387812904221a6408980d1109a1ec4011806b07620d641628623050e0bd40888ea712da0262143c06b0762071c006832f1cb2047c0ef856b0eb20a1a089c2110252008c0c9806b0e7a0e9c1d8870f038e00741ac832f052e1adc53688d5043a077408f856b02260b1415c8b46852f1a641768b99172a0a5c31181e285db1a6436f8949109621340f2882b052e2e345c885d50c660b14311866c852f116c4cb801a8253) (q (ReplayFast.packedGroup 6 0x4ec2af8cff0a321bf2064c6a705ea397c05a8d770b4209e41378d32816b17e46538cc10d1d018e19781c7001e01aa00dc32f038e003c035801506be006c4e180b500c627ca05ac35f14020d644f886e1003a27fc34881c7097e27d4007832f019e20d441b8341100202d415b83bb06d60e0c1a38a0304ea1c4437740b5838e12fc1af89f5003a27fc5008691019e20dc070849b0bde003c19780e30192014c091811b096602d426389f681c70d7c500820504121c6c4fd8a030d6e1c4446a83a31d39006e00a800f038e12fc00e835f06b20cbc16e801a8047303c3488a2a8037071c00d83bb0706008a068c07f013d008e0118a4713a22ec415c8e9c80470af474e8bb115aa1c4c527401b80c60adc1d180d1004629345088a2b13aa303c103801b144220d4067401b84ba0dcc1a087b3068a238c14c86dd00362942011c623004628a45078c0f0dc21d3c3ea885109ee1bd2011c725004627143a789950251008e011845a81a3291c5138a4913a2044450e80cf00471a4441a883d106e0d0441588010e9e283439285eb0c46008c377866d0dba006e3188706802b003c0e3801d06be0d64197801513d627b44ed89c10d560c9c03589d913d2044c00d883480d70dfc16983ba8037134416d81e106e6081c4f78533072e01cc4f180e3136d005600a801b1675018e2648ba28037005400e8b39002a0d6457f801b002a2a4c37082db0d561a6427c800f038e12fc1af832700c60dd41a487d30faa079442880d10e22033c59e871b072e08143e480e300d62c2a067c327093617bc3614063801e071c25f80cf00c62cf2067c00f065e01cc531406b899215f42bd851b0a05018e37081c70e222524425884503ca1344035839b0a0e15ea00dc00f038e12fc00e8359151a2c6c57d83270dc2018c58f8711003613b40678385027e051468d40cf8fa61f440f2885700d60e6c283857680c7071c25f835915f60b6c00e8b1b0d56003c197871b072e01cc1028b1314ba0dd41a480e30e71006e0e384bf06b22bec370801d16361a44007835f065e0344425884503ca0d040358349023e048c52e80c50a32138c65f8a30802b003c0e384bf003a0d6400d801500c62a3458d8afb08b61a44392880280c70cbc1ac801d038e12fc007801b002a003434c806307061c6c1cb83bb040a0adc03980cf0e4a048422d83270bd620f441b85b301c2200411780d103be2bf472c848b016a1122090ca89117e294a067c0630e36081434c801d001a0d641978a9516022c8c16d86e10d6210cc53283490fa61f543d1867510a215fc06886f50cbe187c0678e590236077c0298230819f1a9c17a85a680e70e0c0e385210a320b9c0d881550235018e34c801d06b2018c5808b410e260ddc61586370c66162a031c72503b2212c42281e50682134422d8a9915121b7c11d834914a5006e0e384bf003a0d6454b8b3f163a2c0c19385eb0d2a006c5a1871902de20d435f401b838e12fc58e801d167e1a542f5832711ee23d4007832f0d6a0e0c38d83970776081459282b7091603243618053106a046c2f38723019603142ee8b1103aa2cdc1058af4802b13b40e384f9151a2c6c57d845b0e4a1b8441a834109a20d2452e823b163e14842bc400f838e12fc00e83590e1e0ec439e8015001e006c03184f900e6033c35b8121151a2c7c58d8afb162e116c1bb86331b3620d2090c4f906b2188c0c98c5b18d206740a485f918a6329c62540cf80e60054007806309f2006c39e83a707621c3c0e384bf003a0d6446a8205019e014c0a18623032606740908aa116f6116c19385eb0b8504860d0869117e604841c28be70fa229b442b81e1169d068637086ef0de6212c1bb81e517e6116c562419d827e05146854193858a0af45608ac515422a6c3488a6d0da218cc55e4143951a2c7c58d8afb08b60c9c2f586df0d220ddc41a883d106e13442d9880105d208d432986ee819f0e9c46a873d076201cc0678015001e018c27c801b038e12fc00e800d0d4e0cbc16e81230236179c25980cb018a0bd40e881d50bba042c305839f02862a345768b1f058218dc755414389f2050c16282bd1535050e719814b1a7d01ce00a800f00c613e41d881c7097e0034353832f05ba07cc6bf807301960314036812304a20954259831110fa074449c820d11ce06744a3412186ee18cc1c288191289018e00d873d074e0ec438781c7097e00341ac832f05ba050c4b3896916fa2fd40c98ac31dfe07cc6bf8be901960314319820d02422354128825b0d02018c5224193838e12fc387800f02860d645be873d17ea08b441a87a1003a2fc458e801b074e0cbc03582c5064e17ac0918053046a081410488d50d6e2fa20a1c01b0e7a0e9c1d8870f038e00741ac832f02862c0c5cb8b9b032609fc554419386b2050c498801d172e24bc1d383b1001a0cbc16e8eff03e635fc0398b8f019603145bb820d0936235412886b9022a21c40f18b808287006c39e83a707621c3c0e3801d001a1a9c19781431686309c34a819311aa1ae435b868117fa307c24581a105ea16940ee807304a22f54438811503c70f1463a41dd95d2250416284c918c9068600e8c27168600341978e591afe046c0ef8ae900a60b1410480c6832700746138b43001a0cbc10281931afe046c08f8ae900a61214162899283270c444d189a51686) (ReplayFast.packedGroup 6 0x17e4653888c80370d740fe8d6b1a22006c6ad40638746235416983b100320cbc0e1811b05ea3be4007800d0d4e0d7c031806506e2019c38386850dca0382033c2dd0e06185c10085dd0c9501961d188d50762006419781c302360d7c08080e70c323c9c34383bd0905018e17a80c5019a1a9c16e81d10bba018c20686e70c961c1a031c43f0a56040430b864a80c301846058719180901863888725180d015e16981c31a2234bc6ad855916562e1c12e8b5680471a9c1ac821911aa0dfc08940218032003c1af832f0a0a033459340198386003c00e800d06be0d6419780190762008c17a811f00c200841e38056804307cc17a870f0d4e00842048ca101ae04d403380cf1126229445488891102303c13084ef1005015e030832f00460bd408f800d03ee07c40f980190762003c00e835f06b2009402b80630d6e1a0c059806509861d4c034841d189a317463f81470d8d01a635b8c2d188230bc62281490d8d019635c806f099d018e006802300c207c40fb802500de00641d3832f06b20d7c006801d001e0ec401182f5023e07c40f986a705ba227405880650d0a018c04f808b055225444b04065823e227405883b1013e1a342758133011a1d04372878480af07cc0ef86a705ba171c2cd859507ee019465487411282182c38d85b900d22274058868d0e02015c73f8ebd1d9e38f42a2807280af015c32889e880d3014c35382dd111e141422780b30d1a049c36e806900ae19445788a9315fe2ce41b9893b046501a66ea8d51028e38f2032ca6d0c15015e02b8e6f04f634da02bc275050234aa023cbfb1875008e00c83b1001e007400686a706be0cbc72c80e911f20454023805700c2008a02bc07b112235cc235809911ce23ac24b88f2808f0f0420580e0804700341978e59018a032c012858700321a9c274806f0b4a003c00e8741175a182a00dc5590cc22ca200cc05701260e8c1ac801b065e01ac037801905ea047c00681f100da003c00e835f05ba008c35a80470b061b6c0f886b500ce02f438480b100420194031818b0a460322011c05701260e8c1ac801b065e01ac030806f00320bd408f800d03e201b4007801d06be008c0c18a31031604b4058806900c602d437584ad1956223a034c6b712820e7c28085b6804707c4011806500ce02cc227850480cb02c437e813309d6018c35b8941073e16da031c6a705ba245c023405780c20cbc035801900360bd4007800d0d4e0d7c1ac83bb0702008c031843900ae02ca011c1f703e204bc034850100cd0066197801b05ea047c01184c30206121400681f703e201b4007801d0d4e0d7c0358061003201a406b868910fe2214441806505720372032c35f114e21fc45181df056e0e8c04388d5040a019423a850e81af0efc2808460819f226444b868880cb035c04088990d1100661ac806b03e20bd4353835f05ba006401084390166015c1dd809300ca04cc0c58087008e160c34680b50193149c55740c7810228dc51c8a3481030204526872b148d02d62028528810f1adc35a89410d8e28ec643406588721384230405787021bf42304023865e006c17a811f090a077c036800f003a00341af835900d601bc65484cf0d72008c1c083a300ae141460c8887110a220c06b825d1d1d018e007801d065e0bd408f806f099e0034666805780c2027c51287e309421004241843d0d11008e035805306be0eec46a82b7040a008c51b8a23139a27e450b85ef1619008e1af83590046293450f8a4700ae10bc3958e8680470d7c28283590046018c04080c7091a27040328e8e81031cc45d7406386be28044e180e300c5019612e8a1100ca2712039c9e5141209744fc4065840e018e39380c680af17244f5404785ba23543ce821e80370cbc0068e59018a032c074806d003a1a9c1ac82dd00360e8c023806f0c16250446a879d042e0204094404786b20d7c197800d1cb2031416e86a7003a003c03680e90196006c0498a3100de0e8c72c86a700ae011c03585a50b06161c10f40578d4e0d7c1ac871b11aa1ae435b88b5016a142c1cf8c84803704541dd830d07020dfc075816300ae018418680eb0612009400d861b1205015e184805700ca033c01240578c16160c2d3835d1449006e186837f01d600941358902802b005462e400f89d2003a00acc8100ae31da007c1c7097e0d7c00a8cc1065e00340928e59002a166c2fc81c7023e13241af800f0236006c00e835900ce16dc099839f00e61464536890d010e16f200ac1c7024a006c447832f038e049408f84c906be003425f86a705ba00542cf89410f4a140a00ac35906be0cbc0e381250236003c08f855f0a321bf40068e59097e32ac42384c903ee006c0888015003a16542c18063073e0324345868101662384693827b05020e8c73a4125801e071c25f800d0d4e0d7c19782f5024a179c03284c9028615f466c85a70782161c14d41438bf22b4205ac6b70d0225041cf80b50b4104961af81c7001e0034353801d097e0bd40a18125096615f2092c2f5018a071c25f801d001a1a9c16e8125127225045554143995604a63158125920e0492090c1fd020a118c129813f19e209e4680411385fa09bc2d3411199b202f2070c62b0b4d033e2c3890305fa169a064c01b002a003c0e384bf003a00341af8359065e182c1cf80c90236047c68a8ced0b6e))) (q (ReplayFast.packedGroup 6 0x10ac3078647019d002e20b8245199206940cc8d511aa6347c1ee89151a9a136c0d88cd31aaa15840618d2b039e0cb43a98ce50062002c67b41b18fde3c347958f291e1e242c67b81650512083469541999aa209146a981a5199222ac6a78d49033230ec03f842d1a9a252c3bc87a90362038c69541b180fe0a443158411043a355432c87a6833330ec0cc862a834b09146648d1f044a06946a88d53036234dc12c8cda83630f7432e87af0fde1f2c6a682170f8e08ca0d2ccc9048a089468f8d5119b6354c66482591a6e06941f08d491a9e323c199865d1a560444558828d010e3cb42d587b706860b246aa822103c106961228d5304b234dc66481a51aa635246a781b10a8a35320d8c65d08621fc43f9878f1e421b3455881b1045e115c6728d4d1a5606cc119ccf7026b138409a422f991e0fdc5dd41a584b234dc6a48d4f0cba11041228cc91156353461d854508621fe43c3822f063e236c6aa8503027206940b48231863233da117ccc9045b088c10bc65d1a9a34ac2a28216843315ac10c413582b204d2112cd1f044a336c6a88209045a354c12c8d36845b0f746a9865d0f5e1fc47908ab11a5508966a48cdb115601dc2148d511a9e083e2af84db0d96078c0ccc6f70332083a10fc51d063e236a10ec56b03321b3c56c842d0e9208643a083831162081a10ccad90a39085e55884a3086108562b585f90c562b64108c93309f9083e0b188728333157c65186cf15b21d0422781990a3908361a78cce8417136c06141dd80820772066c35104d90116066804481c70334071404b819a012a03dc0cd00f50826066881e840f03342e24205819a1a22100c0cd0d5107f6066886a83e3033446141ed819a152a0f5c0cd0a6107960668efa83c703342094025819a00920f0c3f706510776148880a80cf033402181d31e920bcc03340cf819a25e4067892483b30f7429e88cb10d9041e26c81d509ad0036083800c81030a3411282710101064e49f862b05ae184c0c940c3819a030a0ebc66511810756352838a83a33a5c74c84451b9107064918910837703341c6897483630f845cf41ad87661d220d3c4191a9103360668bc483430adc050419d99263afa0ccc7010375065e0cb828f051a364a0cbcd99052239c2091c30f060a048a0c9c38d0e19058e26e81628317103440341358c2a04d20c1c15f10e905f6024842282f31c84420416f8abe26120b1c68708dd05260a488b6829b19542f8410f896e043a0a5c40d0c9105160e4850080ab037c02a4125883234da085c125028a042c1488e6e828b36441468d96828719ac75d4141804e1d5a090c1211d8104fe0248956826b0d3c4af4133806e0bd40ad824a825f119462440e18b36353a058c2e3016232e2008c01101c208dc6e9412d92d6351a094c47b198a0fbc75a41259d36042c6d041218832355208fc4191d8102b60e98cf4808b01e402280ac816f0c6c05b869b035903be077847c8237013c1ec40e583820394686813b19ed04660e18f148227147431585f90b3a21cc22788da822309f41388d2a82170a2c1478e80820b0a343d340f18c56023466040eb89be140a074cc03180a1ca45d240e790ea0c7c49340e58832050470340e38c2a14c4067862c81c305040a68e0881bb0ecc42d40d78ada136c08c40cf89ba103c20185c4819b102c31540cb83ae0a94432408784e2021a02ec3ed00b90326184830304ad019624c8064818b01241fa807481870d7429840bd8952201205dc43d07b102d602883e6816718741a88846811f02ac0474099883238d2047c03702c20bd422980d8811b103445688fa810f0a345e440818eba2ac203dc0e5023d01ce1d8874280d70fa4218406987fe3122033c0370f85019627781970e2a0dea031c3370da90186260819880b712f40cc40578d420cf426286d680ab02ec42e80fe809703c4630402394c218aa010c29f0fc500761dc898c80371bec41340198b122ecc5db40158852158c0be852e801f20747838852801b00640e180a100420ec400d800f001a1074641400d801e006c16a83a30762006419781c302360bd406280cd0196008400e800d06be0d6401180151cce3a3c13b81790bc601e40324015883a006a007c01b05a60b541d18019065e070c08d82f5018a03340658ef90042003c00e800d06be0d6402a80150046019406385e3020a0bda00ac6b70d6a042c51d804b18ba04f462a87090ba60052025c2f70cfa052c1418c5f12da256a00dc3b100320cbc0e1811b019a0084007801d06be006c35a8c2f1882311c2a8806300c2111c27c8bdc80370e8c00c8ef905aa0b741ac835f001a1a9c00e800f065e070c08d80cb019a031417a80230036015c02a806505a6018c17b88d5004204841ae809b0096023c0d8837100b5019646a8019065e070c08d80c5001a1a9c1af835905ba329c30187090812161c33140638102030c51c8a3680af0bdc16983b10386346c6ca8d351ac6153c2fc8073194e04fc682401b876200846b7800d00320cbc0e1811b0196031417a802305a60ec4010800f003a0d6402b801b0e4e1cc459d8b9316c6097471484ff1d05006e007802103860064197811b0196031417a800d1df2008c00d835906be007402b82d500aa0b4c2c6839101ea0b94030806302ca34446488d231a5e069c01581cf00e61e643cf81eb03fa) (q (ReplayFast.packedGroup 6 0x10442cb835d01921b4c12785730032027474e8049050201463e080bb03c9012e31586130c5e167443986150822165c1ae893f0c520ebc079804b04160b5c0fb82ef12a60ad402783d9087a0142064c62f0b2e0d7449f8133061216fc08d8267019104ce317859d127e1c2c08d80ff867603fa08dc09d006a04ca079c3af0c5e0c0c14e86d502360b5c6bf827901e5046e181830b075e0a84079404b83de09043e0823903ea012c08d41558f060552078c2e101e1004e3e7801284ab1cac13741d58d720752126c42504a9033630e80cc81e3058407840d787e2035a071c2df01c5091e08b85a88233046412641dd806a091c0f781dd0fb1093601a897300ea0cac3c841d18d6a1b9c346843b086e13520bcc24d18e505160de8144810f13740434143824a3a52009c3011e76004a02ac26b0286015439787151611050e136817904e63a1429d8e82826701241f98d8c817304cc22e83b3037a050c74e827f18062f6c4d88a35093e02e46ed414388ba0a0c06381d10286300c60289b1093e13e405c8dd88287199c0a1428392f62f7a140c28104ff09fc7604281974a2ca41618aca84ff19a4769426d8a9a150c74582731acd09ae135853b0a9a3a82135cea50a863a7a07fc74301e700640e5406580ca1c5c34e82d90c8a1f6c3e28c8d129a03cc13680ff058a09aa13cc3af06c20e24374820b875e082a135c3a104d503fe53c89b101be03fa079caf700aa2cbc0798b0684eb31ec20c8c4680ab2be44d48b1d00aa299a074c0e904ea30243998ba884eb1cb43958725174d09be39a871f176d09b64d9805514f509ae389872b17550196032826b16de1cd45b4426b8e261cac5b8406596e629bc5b58b75135601945b6426787e633420e5c2250395098635c85ae84bb12ec1ff41cb92d6358a0bccd5b03963572096c225025900662c480190e3a05e43928bb484af095c2a185391d95095e534854d1da109560268c89095e0f62129c04d10363222128cd5f1ab21aec6b141638066058a126c41518ed08f61f4823c843b2f1c756420d844a3ab2105c4930c0107763ce80af004907662ce868c839714ec6b1416380f202a401241119a6e044468f40c38d1a0c4c1a6836680cf0bd40ad8976807b057c1d281ca8017106420b800b007a32946a8403d9aa2030c4c780b100ce0104122803d0b5a19540ee821d041502c60678d5280cf336c20b8163001635446a68ca5019e354c01e818f04b234dc32e8545187601dc12288ab0016030c6a7843103b21fdc64787a9006a010c40a8d2b00ce074c1b6861519ca0094316820d19ee0d540584163882e058c2e3800b1aa20384317422d88b223ea0b1c4170186141c067824509da00f40c781631a9e354c6a88cdb0ace195412c84310912354c11688151a6d058e06782451156336c2af84db00ee354421486f70d96078c4398163089e328a0aac08f094a05543eb424b89ba32e2082c16105ea0d9c1b4837d06ad021e65c862c80cf30ec0338d2a807b105c6a8893f0302354c01e8ca5001500f60438cc9020a263c01e83e1001616b432a8cdb10160774144823b9e9234aa082c105012e323a082cd4f1a6e0f7c2268cda81870f7c6a740879aa609146648095010e041411d83e104960694061424b8fde1f941f28d48820b0914664824b012a021c03b88ab03323534455800b0b3608641f08d371aaa19742a18c950fee1ea469b8d550446041469541b18c2606c2125c0871992263c12281d91aa619546a683cd0df200520eccd531156002c32a81d91a9230ec1e686fb047f044c6aa40c3886214f46a4408799920244647400b8832347c0058087082e203c20c80c31aa508f63328c9e841f19941074087882a021a11bc6151959021e20c8c8f1786021c0058655045f106449f8d52810f2f0c49f800b010e2f0c20c83df1aa616b40b581dd0fd61fb43f387a90ef61fcc31d8f29086214346a5820b9a56082c6a6414d8832336a043c419045e2f0c49f84190016021c32a86691a85021e5e18419001608dc6648d5319b634dc2d68087029a08b66a58d2b041235320a6c00b044e10641ef85070a8a10c43fb8751029a16341164237883208ce0488cda845f024c66d41d987be14f446583c8806315ac282400b931e106412283c30832002c167822508323534018823704660f0c20c800b178607641f08d490eca14f419a83cb19ca226c67b41d998da354c61d822e806308dc11983c30832002c0188d4d00fe0f0c318842d007a08f46a483e503b2119c29e87e90fda1ed43bd85110c6e3c3a11ec6310ada24dc6aa85430df619644be8c070e0a298426f81e2846f106466d83c30832002c04a80308467106464780310786106404b800a8063049420c80310786002c68f82451a9e354c20b8d510466323c0488d53187630dc1e18cdb1e3a1dcc7908ab11a560b3c21680e28467197404083331a5500c620c8d4f0466091466d8c3700620602119c4191a9e106411982250786002c6a48d37046e08ee1678d4c846f0f7402081d9066a19ac67b8d55046b13840a988748467106411283c3001630dc61d84171aa208be307856d02be218431342258832091210ec8b90a8a331a10bc5350ea5083e2a18430841b15140d98569195d078656c80e6836313940f141a58cba34da0ccc429041d002e00580cf882e030e49f8d508063) (ReplayFast.packedGroup 6 0x351401d82291e4a01643af86cd02ca3c343f9816f0106214c2188d4d051234ac2a1896d1aaa216400e40b5987624dc06b80b4809f002c6a283eb009e353c063813902a6057467b8ce5014a00a407d80bd1962353404f8d2a818f00ec0638c571a3e02dc041897f1e1a35543f7823c818f1b343f9823d12fe3552027c3eb009e339407d8333005232c4695404f987605740738d550046154c32c84db0ac61084191897d009d022635c8088818b21641b240bb8a06080c13087a481730da46a08742816f0a24148823a816b008c6aa4017927e2f12008c017178a029c0084017802e029e167812c813f10840f8409189da04b200bc0171a6e027c00b8bc5127e029c455812d1aaa30ec6a98d4d01ce04e40ae815319ca33dc05280910566336a053c09f002e2f1449f8c3d1ac635746b08c3f025a039c09c815d02a6339c67d82bb0122337204fc0171a6e005c04f8bc5127e029c6aa8d531a9a353c0488d4907d214f466d8caf051e1fbc786887919ee08d409640a79a8e005e20c8091178a3b0474a8017025a15bc56c8c6d02be039a00bc93f025a3afc6ce8eb90ade0d2c56c898f014e31b400b8182814f195c1478e5b1c0e09f41138171123d027e09080dd178a02d408b893f013e091405340b5978a1064053ce951a8e15c449f8ebf1d76195c1d987490e8e1b2442c80a71cfa0244158819704e62bc2053c1db0c5d027e2b881830766057c26f8913131902361cc80610956100c0c140898d6e0f5a043c2f5008601dc01a81d3015a00941ce886680eb174c63540678152204c0aa406584920312031c00b1a8901862b781ac80af10940268c49191212ac25387bd0b06015c083405b87e2042423b882480af129c3a086e503a2078a011c0231d72008c03040558c5617e4108404b88ca16ac1eb4023825a012c2a3802300221c3c49f8ebf0df631bc636862b01e2184c3088dd1104e381c18c875302e615ea025c023002238d2011c01100460adc335893f1992027c005870f19261bec025857b08320152028c7890a21013e04681e28097150c387804a8047106469b893f002210646a9804f0e1e014401182590af6015637d85431a8a006412684310b560f6c31d8c49104611944344051927e004420c8d53009e1bec66d8d0d02da0ccc2258d2a809f106449f86591aa5008e2a1870f0046354c37d804b980e018c385885908a21c141c98303071e2e1433c86dd01d21b5c0258a7880471c3c0118e3e809712140b481950bee002c4d887d30972015c3c68bf7035e2f6a011c6fb0046301a008c0111d720184008c70f009e1bec00880510cb604b449f815f0666015461f8c3d1a5a0a340258d210c5e32943158cc10202165c2ce861302e61b4c1288c2280ab24fc73e827300a901460088050803319642a186fb19690046008870f127e00643858d8f02f61f8c029c00b178d0066096805b009e004404889a10cb2150c37d8c070ada063c0e481b5038a06fc54289b51496037c37d865900a6150c3878c25003221ec5ba80b707d632545e88cb507f501560118b3c809f08bc032401180aa004475c404b80962ac2008c06700ea196c37d80550e1e31b46a38d9d0022396c027874a80eb0154028c0511d29019e02a8065927e3afa02ac05500c310646a64055825a24fc649805500b610640308cda80c7301c2288ba480c30a3c2a1865908321bec3d3882110463c843da8ab112aa14546958cf702ca33aa02dc0510249015638788ab00222f32028c12d127e1c3c315815f075e17e4300850114c200642b6887a809f0a4440e804b905218fa022c8051a122552008cca50021005e20684df010d00461ae85f90096004433f86b30d6a0114315815f195607ac280856d08be005c08281c70dfd01160bc800b18dd0046025862f0b3a165c2fc893f002218ac0af8cab0046104443986130a0205cc02d83f9002e0e941d7809d03ba046200bc62f07f224fc2de8369003207cc1cf80e108323b8a008c04b009e027400b83a5038601543ec804500220142022c0a700cd004600b83a50096013c04e80550fb200d431781ef008a167403181bd0392004202ac017075a012c027809d074a1e7449f862f0b3a018c01a85bd0bf201840e481bd00aa0ac47a3831302ea0144008c011018d01561b683590ee1005e025862f0b3a24fc00b833b03e60d8447f8054802f012c027809d127e18bc2ce801706160c0c36a806100a2006438281010d0e120c41881b9037e134c12780e880c3056c086814e802f012c49f870b002e015600c80519d66002c7604017809e027401a862f0b3a077c0c7861f0da6091c36a8331090a0c5467a80ad06d2005c0a88075031a06fc030820d00163b0402a8064809f18bc49f85bd0b3a18a41d7809701120ff4079870b01fe1c2c1d7804f00320e7c769404f875e1c2c36a833106d206ac0df81cb12ba095412b8a711d71012e025835d04c2012404e86b50d660ebc00c8274809718bc2ce85f906ba012c315815f195607ac20888730c26140421c8051016a0eb41d281b7060e013c1ab820506cd02d61b4820500920272028c5f902be14043158411195618bc1ae893f012e180412e81f7016a0f42025c62f0b3a165c1ae893f0c561044439804b0176018c1d683a5009e014404e811903860fcc0e4824f017102ee025893f0c562984317859d10e6)))) (q (q (ReplayFast.packedGroup 6 0x2c32e80151a8a24341f98d4d189232242a2846508ee16ac01f8d2b0de2208c3da874d19ee138402c403f801635142128075178624fc02b4037802a00740498d36803b000466d4007800208cc00a40058832089400e8005056e001c0058015002219740008cdb1876159c6a48d4f00d6351402187f70fde10943d487cb006e34ac37885ab19120f64232803f1a9a0ce4040874d19ee138418c8753026210d4077403f9786109403b8015006a22ac0d88479197201c40ff4037978622ac0e9822303d60334125401d800a0adc003800b002a004432e8001178624fc68f8cdb1876159c6a7806b1a8a007402187ef084a34ac3e5820903d635342708cf700ae217a003c01500223432002c125002a024c0a6800188322f0c49f8d53007e10645e18037194a00545e1807f018e018c0248c3b006e02dc121818f1156030c000890d07e60c846a688c50a8a05b407a80850ef21ddc3d4876303461e9c11f888e800300545e18d4f0186031c0318049006e02dc0c78d4900d61fc43f7805f1e423c340418085000e0004002816502ce05b467b8d4d009e352c0a48ce502c612740e9833f04ca34aa027c4e7002a2f0c61d8243013e0a8c6958265067e052c09b859d0c9d012e00880d0806f1064058812d083200da01fc04b018d00de01f81a5006d00fe5e180370cb2195406388ab187635540278d4f007e355201bc419006e02c2025c07f05d500de20c804b006e031c00a8063121a0fcc029404b844a106401b80c7002a347c031804b07ea02ec0294019831e155400c40539a6e014c6a640bb802a01241fa8bc3006e01fc49f809f0842042c1ea85ab011b044405e404b9a9e012c0c78d3700d607046a6404b831e035c0358d4e806f00dc1178bc2806f106400a8bc300c600dc48680231aaa032409640379786031c00a8d1f006e018c61d88ab044a00fc6aa8023084204fc23c8920807f00545e18d4900c60fd40248c3b115602346a6862b0c5e0d743088599027e02040788f45017500de01b80dd048900de00a8bc3019e35542ac8d4f00c6012461a8c39056e187c48683f31a9a05b437d804b03ae00dc404880d10221e7c3d487fd0ef61e9c31d803f11720a4c14a85db0b9a175c003800103d2079c39b831705fe1ec4457828480971fdc3f787a90f96012a06ecbc3019e35546a7818f00d6008c06bc7ef1e1a1fc479080631786027c6958291039e22bc132816502ce0cfc67b815912a1033e6a78245031e033c064806b8ace01ac6a440cf97860ccc69582910fee1fbc3d48f0d0c7e22bc37c816502da0d743ad8d4c81932f0c4558214818f106405a40c3978624fc6a986551a9d02d605a8d0c817b2f0c49f8d1f1a562f246a940b5802a027604b8010811f0bd404781610185023621083d506a60f4a033c07900cd012e31d804b0a2d02060ac816119ee0b44672407b8616360a02dc1671201015602a840708421ef40be8cf500f5015602483d319aa33d408140538a8a0054488816d051e1de43bb87a90f6a18f40bf8512803b089c00e4015882e0054029401d839e09c42ae4015802a268200ccec30a8a38da00ac01d056e0274040805b11562e2c49f8c9300aa02d400e82b7002a02f40468019014102361f6898e80330074146804d084a10646a78d4d045602343fb80190a921ea46aa82cd0de21d541c885ab0df232241ec83ff095e12d2046c4191a9a10c4064812d0a7a02346a44055927e324c2cd80b5003a0adc00a80bd01420a34063874507e216ac02a8c4908ca10646a68d550a861902064c419086235342a18d54818f031c1f581a6818f10646a48d4d0a7a10c43fb80190f5235543aa86f9082a352c313856f081a05143a340558ae2015205ac93f016a007200ac01d0ba60adc05080150259020602d8b8b003a24fc6498bcd0cba020405ec4191a55016e1998b8a80ab016c02a40b58cba324a02ec12f0f2501660ac844280af088c07180cb10a901562e985bb0d9e0eac3a44015802a14dc26d842900ee078c30881b1041224fc45d8479071a21cc3838895055e328c10d86a103aa18141294021812a008201dc6b503750076092801d1341008604f8020806f15144b8401d8832033c20a8c6d003a106401b4021884a01340108acf09f60a742d1898b030d00e6212804d00ee081c23c888b189100de6a58c3b1aa602546868259173a35146a880391a9e0fb432a803b1a9a151421880191aaa00dc027c56b00a900de6a783ed1a1a354c32a8d4d0a8a10c43f986cd1a920ffc07e83a9135e017408e80371a3d00ee2128c3b00ee136c12981b103c6184432183e70fc600ec2af847302e6328c0c5403b9a9e0fb46868d490ace0ffc09180fd090d00e66a98095173a354412c8d45187601dc01d80231aaa00e41f8821f0432115402b40399aa602545ce8d510076008c6aa8ca504b235141998c3b0c5e0ec407885930072181c2ff85fb03261d0a01dcd0d173a354412c8d45084a30ec03b84db0426078c6a4856707d603f401d86591aaa1584651822d023a26b431785fb156500ee12c8d4504262e746a88425009a30ec03b862f01e2081c08e8479111626ba00ec41518da10646a5809b0016351466d803b1aa630ec0c0804f1a9215b405a8d4f07da19544778ce50052007468f80b70226020c6aa8f0d0fde083c3ca8d4c803b354c32a83ed0016) (q (ReplayFast.packedGroup 6 0x1dac3bf8029014602444dd81590a49000e00280030036028400f80590001007e283841f192e007c20e800b13760e64011401f8036007c0a1401b808e003c0188033002a00e40058259173a087464b842500362f2c0178001008a001c04889bb01c60082022c169173a325c023827710720064078812c805f2e7464b8045005e001a022c00f012208244dd402f8072002c0198015027a00c40078b9d192e006c5e58259043a000c6618027005e09dc144807d0fc61d9c7858045014a0064279812c808b059401c800b0066005409e812a807302540074033863225aa017c0031986009c0178bcb04ee20b2018c017033900be628801b801e007c0a1818f127e067412c821d009a109401b804718da000c652896b0632010400a8051003200bc090801b0002094c26d82ab12a613f41ff87e30a3e2ad2017c00f031e24fc0ce8259043a011c63680030226328c6b983ff0002150402e401f831e000c0d0401180aa067464b800d0592195c652898e801b01540ce8c9705120a340324003802e000c022800d000a04b409c800f18da011c00380110ece107c0178c9700622f2a008c1610032056400a800f012600440058f0b0366007a018c0cb0c2a010c03b803503a602b4059802519de010431680af03b10036002800f0006001c006801518a208dc0458176801b003c0018007001a007e000841f025a082464b400d801a006400780930022002c0ce812701ca06cc0b48f0b003604b43cb8121058e00c46b9400d808a000c00780930022010c03b80330fbe07b4025800d003e028c055800b008e00140038015027a018c5e5802f0ece3c2c46e8001009e035417c878b0071013e0028045001e024c008800b008e000c0038063179600bc3b6876301ea04540968d7303521f74090403985e209a2006c03301a60364006869f001e010c03b8025009607b43ef80450006024c008800b008e00140038015054e074c09e8bcb04fa00e2025c00f008601dc01981ed0fbe000c0b180a90d3e04b42708387008e23640034045801e024c0a14003801e024c0a1819d008a001408f828d000a09cc096865b009e0e5416587b90f6e1da479087cd1e2e1e9c001800100fa136c09c8502809307e40604045825a0c64002812d001e024c0088ca3008a026400a813d00390116002800f0126004404c800504e604b412d8015000205a441c8051003100765e5846d0339003e007801c806f21240a14029805200da020c68b0cf6165c62c403781ee02fa007c005001e25ac0228041006e01241f9808901e2314201bc04500820d6c02580970132087400a8167027a20ec05188b2805f00bc0c2400f92d60114007803711de0062028c16101d60412020c00f0031006e2a3801a801f003c03f8191002e0674020800f01310106628814300d62f2c028821d008201c40298015000e107409a89ba80a301ac5e5805b19860114486800102da234c028406b80b6330c0a38045001e01fc035806d043a01241f9890d118a000407a816d12361dcc3bb878f0ec610740d981a31376085c00a406d80b6330c121803500d6051c00b83c300e23c3c00a8775194a1f9c4c78189083a01b42d6816b137617b40ac89ce80db3c3c2d688c880b7003c03f832480a70a4478d881c801f10744dd800f1ae60b3c029856d0ea60054437800080af107c02ac93f192d01160078d72807f0004233821c801f005c007403b89c201e40f1822d02ad00e64ee89d900da0afc4e0400f801e0672009c22d03c5003e009800f01a100de03f809a802701fc009800f0135004e02b8091000a004c6528c50802700146198045000a26e401a8039043a012403f8005173a313c01f800f0c621214023806b006e048435d8013027a051c00a80670031004e0908557090a004c02380f1006a121400c80f90076005418c8159134e01bc02a403b82ce20cc02d4037809231b412180351a520d74317892b006e03c42ce859712de01ec4a981590db20f6403980ed007500e60028b9d189e01ac01c4071828e242202bc12d008a001401f8bcb000e00bc469881d04ee05940b387ad002a1dbc18e807d028e0062022c333178900e606d8038807f002c007c091013a00144dd818f1986029c0008bc5001e01ac78f87750fce0f9410e8047090a329401f8057003205744bf81210a7e0114087801480d70a2414880659e92001a010c93f0041018e100808680bf15bc0f04059883a0b3c4dd405781f60502011c0230241014e02980111985014e04b8cc2801f013c0028bcb18a2330c00780518666001a027c04f0022002a027c005012e026201fc12915bd00e61f1816a806f0ec441f80c5017100060008eb8803b00046ce40198002374200ac0011c0d002e0008e34800f000473e40059a8e000620c80b1083204b400a8037056e004432e8005000e0fdc0008bc3115624fc66d8d0d187601dc0cc800b1a9a35142a28425027e322423284710b56081c10c8d550df60142003c245016a001c00c8015003a024c0028d4d1a6e19740058d4507ea109409f8c8908ca16ac01c8d2b051a1bc40468823006a01943da87bd0e9a08c201cc0051876038c5e140079786005400e809300ee00144558429041206c461d8d371a561974146800b1a8a0fd409f8039191211e42d5808d006a09240ff4005883202c420c8225000a00dc003801d1a1a) (ReplayFast.packedGroup 4 0x45e58003001e01dc0238c6d04b22e7410e8c97084a25ac2298459008207f2006c01700022f2c001800b001a0064008830b06120c0c0238c6d083a26ec22c841f192e01040474011801e024c0a18bcb006a010c0ce804700c6001c139828d083a26ec0b08067002a04f44c182af13b1003600580011796000c628861f006a003c021844100ee011c636800d000e074c0598025087232e4111400d801e024c0a1800d005a051c01a827300fa1dbc3b585490f5a1dfc008825f044200240e6804880030014628833303be002c00380130286000400c8005028e006a000c0070026050c0ef8003001600140008015027a006e02b801c800309c40238c6d001e32fc000841d13761abc22b831d067e35cc0b282630a821eac3da841f192e144c01d8425007d004e0038003008e31b40098019000a107c64b812d045a18aa009c013002a006c3d6876f001e024c661800b000a09dc0a389648027003c0498cc30056000c220800b0026006407b813b03361e043b6800504ee2592009c00f0126330c01580030016001413b896b000a003c0498cc3027a25943b687630ed61b3403b804718da115c6b981fb0efa0874000842509b62e740098c968037006c00c800504ee10744dd87610d5d006e0078093198600ac00184410016001413b814700fa))) (q (ReplayFast.packedGroup 2 0x50c64b8259043a1094652896b008200440fe859d0c5d0046227843500d1002e006800100322f2a004c12d001a330c013800b0022051c4b2876b000611043bf8029033e005400480a30ede1eb400940198342003c01b8bc4802724f40ac8007121e24b2008c019002600440a14013801a0682008c017033a) (q (ReplayFast.packedGroup 1 0xd8c2b7805f123a137c3a380030e1900161d98000800700f40bd800e8003001400b819d00022f2c001800f00ee011c636800d0012002c003827304f6) (ReplayFast.packedGroup 0 0x9113762f1400080a7004624fc0028001014e01840af83990306))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23259 : (runProg 6 (evenMask 217) (s23259,get4 s23259 0) p23259).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h86 h94 h98 h104 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u38 Z1905 38)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23259 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z934 u86 86),(R Z5113 u126 126),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u101 Z1894 101),(R Z5841 u126 126),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2693,Z7336,Z2693,Z2693⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z4128,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1111,(R Z5307 u120 120),Z1111,Z1111⟩,⟨Z2221,Z6668,Z2221,Z2221⟩,⟨(R u121 Z2936 121),(R (R Z7595 u34 34) u98 98),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z589,Z4398,Z589,Z589⟩,⟨(R u91 Z1378 91),(R Z5451 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2379 u102 102) u126 126),(R Z6929 u70 70),(R (R Z2379 u102 102) u126 126),(R (R Z2379 u102 102) u126 126)⟩,Z3240⟩,⟨⟨Z765,(R Z4666 u126 126),Z765,Z765⟩,⟨(R u91 Z1585 91),(R Z5685 u126 126),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2490 57),Z7038,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z989,(R Z5155 u126 126),Z989,Z989⟩,⟨(R u101 Z1995 101),(R (R Z5869 u120 120) u126 126),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2766,Z7405,Z2766,Z2766⟩⟩,⟨⟨(R (R u72 (R Z405 u70 70) 72) u104 104),(R Z4176 u120 120),(R (R u72 (R Z405 u70 70) 72) u104 104),(R (R u72 (R Z405 u70 70) 72) u104 104)⟩,⟨Z1181,Z5354,Z1181,Z1181⟩,⟨Z2241,(R (R Z6754 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u121 Z2975 121),(R Z7662 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z615,Z4474,Z615,Z615⟩,⟨(R u27 Z1400 27),(R Z5481 u86 86),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,(R (R Z6951 u70 70) u104 104),Z2418,Z2418⟩,Z3273⟩,⟨⟨(R Z798 u8 8),Z4726,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1632 u30 30),(R Z5723 u126 126),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2589,(R (R Z7135 u34 34) u98 98),Z2589,Z2589⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,Z5184,Z1026,Z1026⟩,⟨Z2117,(R Z6080 u70 70),Z2117,Z2117⟩,⟨(R Z2831 u39 39),Z7455,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z484,Z4230,Z484,Z484⟩,⟨Z1208,Z5387,Z1208,Z1208⟩,⟨Z2263,Z6815,Z2263,Z2263⟩,⟨Z3075,(R (R (R Z7747 u34 34) u98 98) u104 104),Z3075,Z3075⟩⟩,⟨⟨Z676,Z4542,Z676,Z676⟩,⟨Z1461,(R Z5507 u86 86),Z1461,Z1461⟩,⟨Z2442,(R Z6979 u70 70),Z2442,Z2442⟩,(R (R Z3311 u120 120) u126 126)⟩,⟨⟨Z819,(R Z5073 u86 86),Z819,Z819⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5772 u126 126),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2644,Z7210,Z2644,Z2644⟩,Z3566⟩⟩,⟨⟨⟨(R u72 Z172 72),(R Z4062 u86 86),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1066 u5 5) u53 53),(R Z5215 u86 86),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R Z2168 u98 98),(R (R Z6362 u34 34) u98 98),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨Z2873,Z7546,Z2873,Z2873⟩⟩,⟨⟨(R u27 Z522 27),(R Z4318 u86 86),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z5413 u120 120) u126 126),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2311 101),(R Z6902 u70 70),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3112 57),(R Z7811 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4606 u120 120),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u126 126),(R Z5581 u120 120),(R (R u94 (R Z1548 u86 86) 94) u126 126),(R (R u94 (R Z1548 u86 86) 94) u126 126)⟩,⟨Z2464,(R (R Z7014 u70 70) u104 104),Z2464,Z2464⟩,Z3352⟩,⟨⟨Z894,(R Z5093 u86 86),Z894,Z894⟩,⟨Z1825,Z5804,Z1825,Z1825⟩,⟨Z2660,Z7280,Z2660,Z2660⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z945 27),Z5131,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),(R Z5850 u126 126),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2697,(R (R Z7356 u34 34) u98 98),Z2697,Z2697⟩⟩,⟨⟨(R u72 Z331 72),Z4144,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1148,(R Z5315 u86 86),Z1148,Z1148⟩,⟨Z2225,(R Z6714 u70 70),Z2225,Z2225⟩,⟨(R u121 Z2941 121),Z7612,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z598,Z4426,Z598,Z598⟩,⟨(R u91 Z1387 91),(R Z5463 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2388,(R Z6933 u70 70),Z2388,Z2388⟩,Z3260⟩,⟨⟨Z774,Z4682,Z774,Z774⟩,⟨(R u91 Z1592 91),Z5695,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2525 121),Z7062,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1005,Z5162,Z1005,Z1005⟩,⟨(R u101 Z1999 101),Z5963,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z7417,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4184 u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1193,(R Z5361 u126 126),Z1193,Z1193⟩,⟨Z2251,Z6773,Z2251,Z2251⟩,⟨(R u121 Z2982 121),Z7676,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,Z4490,Z621,Z621⟩,⟨(R u27 Z1404 27),(R (R Z5490 u86 86) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2429,(R Z6959 u70 70),Z2429,Z2429⟩,Z3277⟩,⟨⟨(R Z803 u8 8),(R (R Z4964 u86 86) u126 126),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1641,(R Z5736 u126 126),Z1641,Z1641⟩,⟨(R Z2593 u98 98),(R (R Z7178 u34 34) u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R (R Z5188 u120 120) u126 126),Z1031,Z1031⟩,⟨Z2140,Z6179,Z2140,Z2140⟩,⟨(R Z2854 u120 120),Z7475,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z498,(R Z4246 u126 126),Z498,Z498⟩,⟨(R Z1224 u8 8),Z5397,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2267,(R (R Z6843 u34 34) u98 98),Z2267,Z2267⟩,⟨Z3090,(R (R Z7756 u34 34) u98 98),Z3090,Z3090⟩⟩,⟨⟨Z684,Z4558,Z684,Z684⟩,⟨(R Z1470 u30 30),(R Z5530 u126 126),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2446,(R (R (R Z6994 u34 34) u70 70) u98 98),Z2446,Z2446⟩,(R (R Z3316 u120 120) u126 126)⟩,⟨⟨(R u72 Z823 72),Z5079,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z5779 u120 120),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2648,(R (R Z7228 u34 34) u98 98),Z2648,Z2648⟩,Z3574⟩⟩,⟨⟨⟨Z181,Z4084,Z181,Z181⟩,⟨(R Z1091 u86 86),(R Z5221 u86 86),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z2191,Z6484,Z2191,Z2191⟩,⟨Z2878,Z7557,Z2878,Z2878⟩⟩,⟨⟨(R u91 Z546 91),(R Z4336 u86 86),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1329 u30 30),(R Z5417 u126 126),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u101 Z2320 101),(R Z6911 u70 70),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3144 121),Z7822,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z728,(R Z4616 u126 126),Z728,Z728⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u126 126),(R Z5606 u126 126),(R (R u94 (R Z1552 u86 86) 94) u126 126),(R (R u94 (R Z1552 u86 86) 94) u126 126)⟩,⟨Z2471,(R Z7023 u70 70),Z2471,Z2471⟩,Z3373⟩,⟨⟨Z907,(R (R Z5098 u86 86) u120 120),Z907,Z907⟩,⟨Z1835,(R Z5809 u126 126),Z1835,Z1835⟩,⟨Z2664,Z7293,Z2664,Z2664⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3757,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),(R Z5136 u126 126),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1903 101),(R Z5857 u120 120),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u101 Z2732 101),Z7377,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u72 Z384 72),Z4154,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1164,(R Z5321 u86 86),Z1164,Z1164⟩,⟨Z2231,(R Z6725 u70 70),Z2231,Z2231⟩,⟨(R u57 Z2947 57),Z7630,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z604,Z4442,Z604,Z604⟩,⟨(R u91 Z1391 91),(R (R Z5471 u86 86) u126 126),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2403 u39 39) u45 45),(R Z6940 u70 70),(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,Z3265⟩,⟨⟨Z778,(R Z4696 u120 120),Z778,Z778⟩,⟨Z1606,(R Z5702 u120 120),Z1606,Z1606⟩,⟨(R Z2565 u34 34),(R (R Z7097 u34 34) u98 98),(R Z2565 u34 34),(R Z2565 u34 34)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1012,Z5171,Z1012,Z1012⟩,⟨(R (R Z2036 u8 8) u39 39),(R Z6048 u70 70),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2806,Z7429,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z450 65),Z4198,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1197,Z5377,Z1197,Z1197⟩,⟨Z2255,(R (R Z6796 u34 34) u98 98),Z2255,Z2255⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7738 u34 34) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z666,(R Z4508 u126 126),Z666,Z666⟩,⟨(R u91 Z1424 91),(R Z5496 u86 86),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,(R Z6966 u70 70),Z2433,Z2433⟩,Z3281⟩,⟨⟨Z809,(R Z5038 u120 120),Z809,Z809⟩,⟨(R u94 Z1647 94),(R Z5749 u120 120),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2619,(R (R Z7192 u34 34) u98 98),Z2619,Z2619⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3879,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1036,(R Z5192 u126 126),Z1036,Z1036⟩,⟨Z2147,Z6246,Z2147,Z2147⟩,⟨Z2862,Z7495,Z2862,Z2862⟩⟩,⟨⟨Z506,Z4270,Z506,Z506⟩,⟨(R u72 Z1233 72),Z5403,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z2271,(R Z6861 u104 104),Z2271,Z2271⟩,⟨Z3098,(R (R Z7762 u34 34) u98 98),Z3098,Z3098⟩⟩,⟨⟨(R u94 Z700 94),(R Z4574 u120 120),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1482 94),(R Z5557 u126 126),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2451,(R (R (R Z6998 u34 34) u70 70) u98 98),Z2451,Z2451⟩,Z3326⟩,⟨⟨(R u65 Z859 65),(R Z5084 u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1812,(R Z5785 u120 120),Z1812,Z1812⟩,⟨Z2652,(R (R (R Z7249 u34 34) u98 98) u104 104),Z2652,Z2652⟩,Z3591⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4098,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1096,(R Z5273 u120 120),Z1096,Z1096⟩,⟨Z2198,(R (R Z6556 u34 34) u98 98),Z2198,Z2198⟩,⟨(R u57 Z2915 57),(R Z7570 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4354 u86 86) u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u94 Z1345 94),(R (R Z5427 u86 86) u120 120),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2342,(R Z6918 u70 70),Z2342,Z2342⟩,⟨(R Z3181 u30 30),Z7852,(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z739,Z4630,Z739,Z739⟩,⟨(R u27 Z1560 27),Z5637,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2480,(R Z7028 u70 70),Z2480,Z2480⟩,Z3382⟩,⟨⟨Z918,Z5103,Z918,Z918⟩,⟨Z1852,(R Z5814 u126 126),Z1852,Z1852⟩,⟨Z2670,Z7301,Z2670,Z2670⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z979 91),Z5151,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u38 (R u37 Z1909 37) 38),(R Z5863 u120 120),(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u101 Z2740 101),Z7387,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u72 (R Z400 u70 70) 72),Z4164,(R u72 (R Z400 u70 70) 72),(R u72 (R Z400 u70 70) 72)⟩,⟨Z1170,(R Z5326 u86 86),Z1170,Z1170⟩,⟨Z2236,(R Z6740 u104 104),Z2236,Z2236⟩,⟨(R u57 Z2952 57),(R (R Z7646 u34 34) u98 98),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z610,Z4458,Z610,Z610⟩,⟨(R u27 Z1396 27),(R (R Z5477 u86 86) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2409,(R Z6944 u70 70),Z2409,Z2409⟩,Z3269⟩,⟨⟨Z787,(R (R Z4716 u120 120) u126 126),Z787,Z787⟩,⟨(R Z1628 u30 30),Z5706,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2578,(R Z7110 u104 104),Z2578,Z2578⟩,Z3470⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z3860,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1016,(R Z5176 u126 126),Z1016,Z1016⟩,⟨(R u121 Z2100 121),(R (R (R Z6063 u34 34) u70 70) u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,(R (R Z7447 u34 34) u98 98),Z2824,Z2824⟩⟩,⟨⟨Z472,Z4214,Z472,Z472⟩,⟨Z1202,Z5381,Z1202,Z1202⟩,⟨Z2259,(R (R Z6808 u34 34) u98 98),Z2259,Z2259⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7743 u34 34) u98 98) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z671,Z4522,Z671,Z671⟩,⟨(R u91 Z1428 91),(R (R Z5503 u86 86) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,(R (R Z6974 u70 70) u104 104),Z2437,Z2437⟩,Z3296⟩,⟨⟨(R u72 Z814 72),Z5065,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1652,Z5754,Z1652,Z1652⟩,⟨Z2627,Z7200,Z2627,Z2627⟩,Z3546⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3886,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1041,Z5205,Z1041,Z1041⟩,⟨Z2162,Z6300,Z2162,Z2162⟩,⟨Z2867,Z7509,Z2867,Z2867⟩⟩,⟨⟨Z510,Z4302,Z510,Z510⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5408 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2275,(R Z6889 u70 70),Z2275,Z2275⟩,⟨Z3102,(R Z7798 u104 104),Z3102,Z3102⟩⟩,⟨⟨(R u94 Z707 94),Z4590,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1527 94),Z5574,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2455,(R (R Z7009 u70 70) u104 104),Z2455,Z2455⟩,Z3337⟩,⟨⟨(R u65 Z872 65),(R Z5088 u86 86),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1817,Z5796,Z1817,Z1817⟩,⟨Z2656,Z7272,Z2656,Z2656⟩,Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z4114 u126 126),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1102,(R Z5294 u120 120),Z1102,Z1102⟩,⟨Z2207,(R Z6616 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2931 121),Z7576,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z578,(R Z4366 u86 86),Z578,Z578⟩,⟨(R u94 Z1352 94),(R (R Z5441 u86 86) u126 126),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2348,(R Z6923 u70 70),Z2348,Z2348⟩,Z3211⟩,⟨⟨Z757,Z4646,Z757,Z757⟩,⟨(R u27 Z1571 27),(R Z5676 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2485 u104 104),(R Z7033 u70 70),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3388⟩,⟨⟨(R Z930 u86 86),Z5108,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R (R Z1865 u98 98) u104 104),(R Z5828 u120 120),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2682,Z7326,Z2682,Z2682⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3719,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z935 u86 86),Z5114,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨(R u101 Z1895 101),(R Z5847 u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2694 u120 120),Z7337,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R Z4130 u86 86),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨Z1114,(R (R Z5308 u120 120) u126 126),Z1114,Z1114⟩,⟨Z2222,Z6672,Z2222,Z2222⟩,⟨(R u121 Z2937 121),(R Z7606 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z590,(R Z4406 u120 120),Z590,Z590⟩,⟨(R u91 Z1379 91),(R (R Z5452 u86 86) u126 126),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2380 u102 102) u126 126),(R Z6930 u70 70),(R (R Z2380 u102 102) u126 126),(R (R Z2380 u102 102) u126 126)⟩,Z3251⟩,⟨⟨Z771,Z4670,Z771,Z771⟩,⟨(R u91 Z1586 91),Z5687,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),Z7039,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3822,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z999,Z5158,Z999,Z999⟩,⟨(R u101 Z1996 101),(R Z5870 u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2768,Z7407,Z2768,Z2768⟩⟩,⟨⟨Z406,Z4178,Z406,Z406⟩,⟨Z1183,Z5357,Z1183,Z1183⟩,⟨Z2242,Z6758,Z2242,Z2242⟩,⟨(R u121 Z2976 121),Z7667,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z616,Z4478,Z616,Z616⟩,⟨(R u27 Z1401 27),(R Z5485 u86 86),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2424,(R Z6953 u70 70),Z2424,Z2424⟩,Z3274⟩,⟨⟨(R Z799 u8 8),(R Z4730 u126 126),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1634 94),Z5724,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R Z2590 u98 98),Z7173,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1027,(R Z5185 u126 126),Z1027,Z1027⟩,⟨Z2129,(R Z6084 u70 70),Z2129,Z2129⟩,⟨Z2845,(R Z7463 u104 104),Z2845,Z2845⟩⟩,⟨⟨Z485,Z4234,Z485,Z485⟩,⟨Z1212,(R Z5388 u126 126),Z1212,Z1212⟩,⟨Z2264,(R (R Z6839 u34 34) u98 98),Z2264,Z2264⟩,⟨Z3076,(R (R Z7749 u34 34) u98 98),Z3076,Z3076⟩⟩,⟨⟨Z678,(R Z4546 u126 126),Z678,Z678⟩,⟨Z1467,(R (R Z5508 u86 86) u126 126),Z1467,Z1467⟩,⟨Z2443,(R Z6980 u70 70),Z2443,Z2443⟩,(R (R Z3312 u120 120) u126 126)⟩,⟨⟨(R u72 Z820 72),Z5074,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1765,Z5774,Z1765,Z1765⟩,⟨Z2645,Z7211,Z2645,Z2645⟩,Z3568⟩⟩,⟨⟨⟨Z175,Z4070,Z175,Z175⟩,⟨(R (R Z1067 u5 5) u53 53),(R (R Z5218 u86 86) u120 120),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨(R Z2169 u98 98),Z6380,(R Z2169 u98 98),(R Z2169 u98 98)⟩,⟨Z2875,Z7553,Z2875,Z2875⟩⟩,⟨⟨(R u27 Z531 27),(R Z4322 u86 86),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5414 u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2313 101),(R Z6905 u70 70),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R Z7814 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4608 u120 120),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R u94 Z1549 94) u126 126),(R (R Z5582 u120 120) u126 126),(R (R u94 Z1549 94) u126 126),(R (R u94 Z1549 94) u126 126)⟩,⟨Z2465,(R (R Z7015 u70 70) u104 104),Z2465,Z2465⟩,Z3353⟩,⟨⟨Z896,(R Z5094 u86 86),Z896,Z896⟩,⟨Z1826,(R Z5805 u126 126),Z1826,Z1826⟩,⟨Z2661,Z7283,Z2661,Z2661⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3754,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨(R u27 Z954 27),Z5133,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1899 101),(R Z5852 u126 126),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2698 u120 120),(R (R Z7358 u34 34) u98 98),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R u72 Z334 72),Z4146,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1151,(R Z5317 u86 86),Z1151,Z1151⟩,⟨Z2226,(R Z6715 u70 70),Z2226,Z2226⟩,⟨(R u121 Z2942 121),Z7618,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z600,Z4430,Z600,Z600⟩,⟨(R u91 Z1388 91),(R Z5465 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2389,(R Z6934 u70 70),Z2389,Z2389⟩,Z3262⟩,⟨⟨Z775,(R Z4686 u126 126),Z775,Z775⟩,⟨(R u91 Z1596 91),(R Z5698 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u121 Z2529 121),Z7070,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1008,(R Z5163 u126 126),Z1008,Z1008⟩,⟨(R u101 Z2000 101),(R (R Z5990 u34 34) u98 98),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),Z7419,(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4186,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1194,Z5366,Z1194,Z1194⟩,⟨Z2252,Z6775,Z2252,Z2252⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7683,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R Z4498 u120 120),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R u91 Z1421 91),(R Z5491 u86 86),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,(R (R (R Z6961 u34 34) u70 70) u98 98),Z2430,Z2430⟩,Z3278⟩,⟨⟨(R u72 Z805 72),(R Z4987 u120 120),(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1642,Z5737,Z1642,Z1642⟩,⟨Z2594,Z7182,Z2594,Z2594⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3876,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1032,(R Z5189 u120 120),Z1032,Z1032⟩,⟨(R Z2141 u34 34),Z6188,(R Z2141 u34 34),(R Z2141 u34 34)⟩,⟨(R Z2855 u120 120),Z7476,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z499,Z4250,Z499,Z499⟩,⟨(R Z1225 u8 8),(R Z5399 u120 120),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2268,(R (R Z6844 u34 34) u98 98),Z2268,Z2268⟩,⟨Z3092,(R (R Z7758 u34 34) u98 98),Z3092,Z3092⟩⟩,⟨⟨Z686,Z4562,Z686,Z686⟩,⟨(R u94 Z1475 94),(R Z5547 u120 120),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2447,(R (R (R Z6995 u34 34) u70 70) u98 98),Z2447,Z2447⟩,Z3317⟩,⟨⟨Z826,Z5080,Z826,Z826⟩,⟨(R (R Z1787 u33 33) u39 39),Z5780,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2649,(R Z7230 u104 104),Z2649,Z2649⟩,Z3575⟩⟩,⟨⟨⟨Z182,Z4086,Z182,Z182⟩,⟨(R Z1092 u86 86),(R Z5231 u120 120),(R Z1092 u86 86),(R Z1092 u86 86)⟩,⟨Z2193,(R (R Z6536 u34 34) u98 98),Z2193,Z2193⟩,⟨Z2879,Z7564,Z2879,Z2879⟩⟩,⟨⟨(R u91 Z548 91),(R Z4342 u86 86),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1330 u30 30),(R Z5421 u86 86),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2322 101),(R Z6912 u70 70),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3155 u126 126),Z7826,(R Z3155 u126 126),(R Z3155 u126 126)⟩⟩,⟨⟨Z729,Z4618,Z729,Z729⟩,⟨Z1553,(R Z5621 u120 120),Z1553,Z1553⟩,⟨Z2473,(R Z7024 u70 70),Z2473,Z2473⟩,Z3375⟩,⟨⟨Z908,(R Z5099 u86 86),Z908,Z908⟩,⟨Z1836,(R Z5811 u120 120),Z1836,Z1836⟩,⟨Z2665,Z7294,Z2665,Z2665⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3758,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),Z5137,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5860 u126 126),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R u101 Z2734 101),Z7383,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u72 Z385 72),Z4156,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1167,(R (R Z5323 u86 86) u120 120),Z1167,Z1167⟩,⟨Z2232,(R Z6727 u70 70),Z2232,Z2232⟩,⟨(R u57 Z2948 57),Z7631,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z605,Z4446,Z605,Z605⟩,⟨(R u91 Z1393 91),(R Z5473 u86 86),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2404 u39 39) u45 45),(R Z6941 u70 70),(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,Z3266⟩,⟨⟨Z781,Z4698,Z781,Z781⟩,⟨Z1616,(R (R Z5703 u120 120) u126 126),Z1616,Z1616⟩,⟨Z2568,(R Z7099 u104 104),Z2568,Z2568⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1013,Z5172,Z1013,Z1013⟩,⟨(R u57 Z2067 57),(R Z6056 u70 70),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2811,Z7430,Z2811,Z2811⟩⟩,⟨⟨Z455,Z4202,Z455,Z455⟩,⟨Z1198,(R Z5378 u120 120),Z1198,Z1198⟩,⟨Z2256,Z6800,Z2256,Z2256⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7740 u34 34) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z668,Z4510,Z668,Z668⟩,⟨(R u91 Z1425 91),(R (R Z5497 u86 86) u126 126),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,(R Z6967 u70 70),Z2434,Z2434⟩,Z3282⟩,⟨⟨(R u72 Z811 72),(R Z5040 u126 126),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u94 Z1648 94),(R Z5750 u126 126),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2621,Z7196,Z2621,Z2621⟩,Z3536⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z1037,(R Z5193 u86 86),Z1037,Z1037⟩,⟨Z2150,Z6248,Z2150,Z2150⟩,⟨Z2863,Z7500,Z2863,Z2863⟩⟩,⟨⟨Z507,Z4286,Z507,Z507⟩,⟨(R u72 Z1235 72),(R Z5404 u120 120),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨Z2272,Z6869,Z2272,Z2272⟩,⟨Z3099,(R (R Z7765 u34 34) u98 98),Z3099,Z3099⟩⟩,⟨⟨Z701,Z4578,Z701,Z701⟩,⟨(R u94 Z1483 94),(R Z5562 u120 120),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2452,(R (R (R Z6999 u34 34) u70 70) u98 98),Z2452,Z2452⟩,Z3331⟩,⟨⟨(R u65 Z862 65),Z5085,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨Z1813,(R Z5786 u126 126),Z1813,Z1813⟩,⟨Z2653,(R (R Z7251 u34 34) u98 98),Z2653,Z2653⟩,Z3593⟩⟩,⟨⟨⟨Z187,Z4102,Z187,Z187⟩,⟨Z1098,(R Z5281 u120 120),Z1098,Z1098⟩,⟨Z2201,(R Z6572 u104 104),Z2201,Z2201⟩,⟨(R u57 Z2926 57),Z7572,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z560,(R Z4358 u86 86),Z560,Z560⟩,⟨Z1347,(R Z5428 u86 86),Z1347,Z1347⟩,⟨(R u38 Z2343 38),(R Z6919 u70 70),(R u38 Z2343 38),(R u38 Z2343 38)⟩,(R Z3182 u30 30)⟩,⟨⟨Z747,(R Z4634 u120 120),Z747,Z747⟩,⟨(R u27 Z1564 27),(R (R Z5648 u120 120) u126 126),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2482 u104 104),(R Z7029 u70 70),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3384⟩,⟨⟨Z924,Z5105,Z924,Z924⟩,⟨Z1853,Z5815,Z1853,Z1853⟩,⟨Z2675,Z7308,Z2675,Z2675⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z980 91),Z5152,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u38 (R u37 Z1913 37) 38),(R (R Z5864 u120 120) u126 126),(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u101 Z2745 101),Z7390,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R (R u72 (R Z401 u70 70) 72) u104 104),Z4166,(R (R u72 (R Z401 u70 70) 72) u104 104),(R (R u72 (R Z401 u70 70) 72) u104 104)⟩,⟨Z1173,Z5331,Z1173,Z1173⟩,⟨Z2237,Z6748,Z2237,Z2237⟩,⟨(R u57 Z2953 57),(R (R Z7650 u34 34) u98 98),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z612,(R Z4462 u126 126),Z612,Z612⟩,⟨(R u27 Z1397 27),(R Z5478 u86 86),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2411,(R Z6945 u70 70),Z2411,Z2411⟩,Z3270⟩,⟨⟨Z790,(R Z4718 u120 120),Z790,Z790⟩,⟨(R Z1629 u30 30),(R Z5707 u126 126),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2580,Z7112,Z2580,Z2580⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3861,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1018,Z5177,Z1018,Z1018⟩,⟨(R u121 Z2102 121),(R (R (R Z6064 u34 34) u70 70) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2827 u39 39) u53 53),(R (R Z7449 u34 34) u98 98),(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z475,Z4218,Z475,Z475⟩,⟨Z1203,Z5383,Z1203,Z1203⟩,⟨Z2260,(R Z6810 u104 104),Z2260,Z2260⟩,⟨Z3069,(R (R (R Z7744 u34 34) u98 98) u104 104),Z3069,Z3069⟩⟩,⟨⟨Z672,Z4526,Z672,Z672⟩,⟨(R u91 Z1429 91),(R (R (R Z5504 u86 86) u120 120) u126 126),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,(R Z6976 u70 70),Z2438,Z2438⟩,Z3297⟩,⟨⟨Z816,Z5066,Z816,Z816⟩,⟨Z1657,(R Z5757 u120 120),Z1657,Z1657⟩,⟨Z2630,(R (R Z7205 u34 34) u98 98),Z2630,Z2630⟩,Z3550⟩⟩,⟨⟨⟨Z165,Z3891,Z165,Z165⟩,⟨Z1042,(R Z5206 u126 126),Z1042,Z1042⟩,⟨(R Z2164 u98 98),Z6304,(R Z2164 u98 98),(R Z2164 u98 98)⟩,⟨Z2868,(R (R (R Z7523 u34 34) u98 98) u104 104),Z2868,Z2868⟩⟩,⟨⟨Z511,(R Z4306 u126 126),Z511,Z511⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5409,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2304 101),(R (R (R Z6891 u34 34) u70 70) u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3103,(R Z7802 u104 104),Z3103,Z3103⟩⟩,⟨⟨(R u94 Z709 94),Z4594,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1529 94),(R Z5575 u126 126),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2458,(R (R Z7010 u70 70) u104 104),Z2458,Z2458⟩,Z3339⟩,⟨⟨(R u65 Z875 65),(R Z5090 u86 86),(R u65 Z875 65),(R u65 Z875 65)⟩,⟨Z1818,(R Z5798 u120 120),Z1818,Z1818⟩,⟨Z2657,Z7277,Z2657,Z2657⟩,Z3615⟩⟩,⟨⟨⟨(R u101 (R u65 Z239 65) 101),Z4118,(R u101 (R u65 Z239 65) 101),(R u101 (R u65 Z239 65) 101)⟩,⟨Z1105,(R Z5296 u126 126),Z1105,Z1105⟩,⟨Z2214,(R Z6628 u104 104),Z2214,Z2214⟩,⟨(R u121 Z2932 121),(R (R Z7588 u34 34) u98 98),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z580,Z4386,Z580,Z580⟩,⟨Z1357,(R Z5445 u86 86),Z1357,Z1357⟩,⟨Z2368,(R (R Z6924 u70 70) u104 104),Z2368,Z2368⟩,Z3219⟩,⟨⟨Z758,Z4650,Z758,Z758⟩,⟨(R u27 Z1572 27),Z5677,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2486 u104 104),(R Z7034 u70 70),(R Z2486 u104 104),(R Z2486 u104 104)⟩,Z3390⟩,⟨⟨(R Z931 u86 86),Z5110,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R (R Z1866 u98 98) u104 104),Z5829,(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨Z2687,Z7328,Z2687,Z2687⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3724,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,Z5128,Z936,Z936⟩,⟨(R u101 Z1896 101),(R (R Z5848 u120 120) u126 126),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2695 u120 120),Z7338,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z4134,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R Z1119 u30 30),(R Z5309 u120 120),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2223,Z6676,Z2223,Z2223⟩,⟨(R u121 Z2939 121),(R Z7607 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z591,Z4410,Z591,Z591⟩,⟨(R u91 Z1380 91),(R Z5453 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6931 u70 70),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3258⟩,⟨⟨Z772,Z4674,Z772,Z772⟩,⟨(R u91 Z1590 91),(R Z5689 u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2519 121),Z7047,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,Z5159,Z1001,Z1001⟩,⟨(R u101 Z1997 101),(R (R Z5871 u120 120) u126 126),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2771,Z7408,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z411 1),Z4180,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1186,(R Z5359 u120 120),Z1186,Z1186⟩,⟨Z2243,Z6759,Z2243,Z2243⟩,⟨(R u121 Z2980 121),Z7673,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z617,Z4482,Z617,Z617⟩,⟨(R u27 Z1402 27),(R (R Z5486 u86 86) u126 126),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2427,(R Z6956 u70 70),Z2427,Z2427⟩,Z3275⟩,⟨⟨(R Z801 u8 8),(R Z4732 u126 126),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u94 Z1635 94),(R Z5734 u120 120),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2591 u98 98),Z7174,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1028,Z5186,Z1028,Z1028⟩,⟨Z2130,(R Z6088 u70 70),Z2130,Z2130⟩,⟨Z2850,Z7468,Z2850,Z2850⟩⟩,⟨⟨Z488,(R Z4238 u120 120),Z488,Z488⟩,⟨Z1214,Z5389,Z1214,Z1214⟩,⟨Z2265,(R (R (R Z6840 u34 34) u98 98) u104 104),Z2265,Z2265⟩,⟨Z3077,(R (R Z7750 u34 34) u98 98),Z3077,Z3077⟩⟩,⟨⟨Z680,Z4550,Z680,Z680⟩,⟨(R Z1468 u30 30),Z5526,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2444,(R (R (R Z6992 u34 34) u70 70) u98 98),Z2444,Z2444⟩,(R Z3313 u126 126)⟩,⟨⟨(R u72 Z821 72),Z5076,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1773,(R Z5775 u120 120),Z1773,Z1773⟩,⟨Z2646,Z7221,Z2646,Z2646⟩,Z3569⟩⟩,⟨⟨⟨Z176,Z4078,Z176,Z176⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z5219 u86 86),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨Z2170,Z6468,Z2170,Z2170⟩,⟨Z2876,Z7554,Z2876,Z2876⟩⟩,⟨⟨(R u91 Z541 91),(R Z4332 u86 86),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1307,(R Z5415 u126 126),Z1307,Z1307⟩,⟨(R u101 Z2316 101),(R (R (R Z6907 u34 34) u70 70) u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3142 121),Z7818,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z724,Z4610,Z724,Z724⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u126 126),(R Z5584 u126 126),(R (R u94 (R Z1550 u86 86) 94) u126 126),(R (R u94 (R Z1550 u86 86) 94) u126 126)⟩,⟨Z2467,(R Z7016 u70 70),Z2467,Z2467⟩,Z3359⟩,⟨⟨Z898,(R Z5095 u86 86),Z898,Z898⟩,⟨Z1827,(R Z5807 u120 120),Z1827,Z1827⟩,⟨Z2662,Z7287,Z2662,Z2662⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3755,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z964 91),(R Z5134 u120 120),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1901 101),(R Z5853 u120 120),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2699 u120 120),Z7364,(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨(R u72 Z335 72),Z4150,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1152,(R Z5318 u86 86),Z1152,Z1152⟩,⟨Z2229,(R Z6717 u70 70),Z2229,Z2229⟩,⟨(R u121 Z2945 121),Z7620,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z602,Z4434,Z602,Z602⟩,⟨(R u91 Z1389 91),(R Z5467 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2392,(R (R (R Z6936 u34 34) u70 70) u98 98),Z2392,Z2392⟩,Z3263⟩,⟨⟨Z776,Z4690,Z776,Z776⟩,⟨(R u91 Z1597 91),Z5699,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2541,Z7076,Z2541,Z2541⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1010,Z5165,Z1010,Z1010⟩,⟨(R Z2009 u104 104),(R Z6036 u70 70),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R Z7424 u34 34) u98 98),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R u65 Z443 65),Z4190,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1195,Z5374,Z1195,Z1195⟩,⟨Z2253,Z6787,Z2253,Z2253⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7733 u34 34) u98 98) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z657,Z4502,Z657,Z657⟩,⟨(R u91 Z1422 91),(R (R Z5492 u86 86) u126 126),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,(R (R Z6963 u70 70) u104 104),Z2431,Z2431⟩,Z3279⟩,⟨⟨Z807,Z5014,Z807,Z807⟩,⟨(R u94 Z1644 94),(R Z5747 u120 120),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2600,Z7183,Z2600,Z2600⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3877,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1034,(R Z5190 u126 126),Z1034,Z1034⟩,⟨(R Z2143 u34 34),Z6212,(R Z2143 u34 34),(R Z2143 u34 34)⟩,⟨(R Z2856 u120 120),Z7477,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z501,(R Z4254 u86 86),Z501,Z501⟩,⟨(R Z1226 u8 8),(R Z5401 u126 126),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2269,(R (R Z6845 u34 34) u98 98),Z2269,Z2269⟩,⟨Z3094,(R (R Z7759 u34 34) u98 98),Z3094,Z3094⟩⟩,⟨⟨Z689,Z4566,Z689,Z689⟩,⟨(R u94 Z1477 94),(R Z5555 u120 120),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2449,(R (R (R Z6996 u34 34) u70 70) u98 98),Z2449,Z2449⟩,Z3319⟩,⟨⟨Z830,Z5081,Z830,Z830⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z5783 u120 120),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨Z2650,Z7232,Z2650,Z2650⟩,Z3577⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4090,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1093 u86 86),(R Z5233 u126 126),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2194,(R (R (R Z6538 u34 34) u98 98) u104 104),Z2194,Z2194⟩,⟨Z2881,Z7565,Z2881,Z2881⟩⟩,⟨⟨(R u91 Z554 91),(R Z4344 u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1331,(R Z5422 u86 86),Z1331,Z1331⟩,⟨Z2329,(R Z6913 u70 70),Z2329,Z2329⟩,⟨Z3172,Z7835,Z3172,Z3172⟩⟩,⟨⟨Z733,Z4622,Z733,Z733⟩,⟨(R u27 Z1554 27),(R Z5634 u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2474,(R Z7025 u70 70),Z2474,Z2474⟩,Z3376⟩,⟨⟨Z911,(R (R Z5100 u86 86) u126 126),Z911,Z911⟩,⟨Z1837,(R (R Z5812 u120 120) u126 126),Z1837,Z1837⟩,⟨Z2666,(R (R Z7297 u34 34) u98 98),Z2666,Z2666⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),Z5148,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z5861,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u101 Z2736 101),Z7384,(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u72 Z387 72),Z4158,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1168,(R Z5324 u86 86),Z1168,Z1168⟩,⟨Z2234,Z6731,Z2234,Z2234⟩,⟨(R u57 Z2949 57),(R (R (R Z7644 u34 34) u98 98) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z606,Z4450,Z606,Z606⟩,⟨Z1394,(R Z5474 u86 86),Z1394,Z1394⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6942 u70 70),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,Z3267⟩,⟨⟨Z783,(R Z4710 u120 120),Z783,Z783⟩,⟨Z1626,(R Z5704 u120 120),Z1626,Z1626⟩,⟨Z2571,Z7103,Z2571,Z2571⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1014,(R Z5174 u120 120),Z1014,Z1014⟩,⟨(R u121 Z2093 121),(R (R (R Z6061 u34 34) u70 70) u98 98),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2813,(R (R (R Z7445 u34 34) u98 98) u104 104),Z2813,Z2813⟩⟩,⟨⟨Z459,Z4206,Z459,Z459⟩,⟨Z1200,Z5379,Z1200,Z1200⟩,⟨Z2257,Z6802,Z2257,Z2257⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7741 u34 34) u98 98) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z669,Z4514,Z669,Z669⟩,⟨(R u91 Z1426 91),(R Z5500 u86 86),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R Z6970 u70 70),Z2435,Z2435⟩,Z3284⟩,⟨⟨(R u72 Z812 72),(R Z5053 u120 120),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1650,Z5751,Z1650,Z1650⟩,⟨Z2623,Z7197,Z2623,Z2623⟩,Z3539⟩⟩,⟨⟨⟨Z161,Z3881,Z161,Z161⟩,⟨Z1038,Z5198,Z1038,Z1038⟩,⟨Z2155,Z6272,Z2155,Z2155⟩,⟨Z2865,(R Z7504 u104 104),Z2865,Z2865⟩⟩,⟨⟨Z508,Z4290,Z508,Z508⟩,⟨(R u72 Z1244 72),Z5405,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2273,Z6870,Z2273,Z2273⟩,⟨Z3100,(R Z7770 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R u94 Z703 94),(R Z4582 u126 126),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨Z1493,Z5566,Z1493,Z1493⟩,⟨Z2453,(R (R (R Z7000 u34 34) u70 70) u98 98),Z2453,Z2453⟩,Z3333⟩,⟨⟨(R u65 Z866 65),(R Z5086 u126 126),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1814,(R Z5788 u126 126),Z1814,Z1814⟩,⟨Z2654,(R (R Z7254 u34 34) u98 98),Z2654,Z2654⟩,Z3596⟩⟩,⟨⟨⟨Z191,(R Z4106 u120 120),Z191,Z191⟩,⟨Z1099,Z5282,Z1099,Z1099⟩,⟨Z2203,Z6576,Z2203,Z2203⟩,⟨(R u57 Z2929 57),Z7574,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z565,(R (R Z4362 u86 86) u126 126),Z565,Z565⟩,⟨(R u94 Z1350 94),(R (R Z5429 u86 86) u126 126),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2345,(R Z6920 u70 70),Z2345,Z2345⟩,(R Z3183 u30 30)⟩,⟨⟨Z751,Z4638,Z751,Z751⟩,⟨(R u27 Z1565 27),(R Z5649 u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2483 u104 104),(R Z7030 u70 70),(R Z2483 u104 104),(R Z2483 u104 104)⟩,Z3385⟩,⟨⟨Z925,Z5106,Z925,Z925⟩,⟨Z1854,(R Z5816 u126 126),Z1854,Z1854⟩,⟨Z2676,Z7314,Z2676,Z2676⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z982 91),(R Z5153 u120 120),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u38 (R u37 Z1914 37) 38),(R Z5866 u126 126),(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u101 Z2746 101),Z7392,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R (R u72 (R Z402 u70 70) 72) u104 104),Z4168,(R (R u72 (R Z402 u70 70) 72) u104 104),(R (R u72 (R Z402 u70 70) 72) u104 104)⟩,⟨Z1176,(R Z5338 u126 126),Z1176,Z1176⟩,⟨Z2238,Z6749,Z2238,Z2238⟩,⟨(R u57 Z2956 57),(R (R Z7651 u34 34) u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z613,Z4466,Z613,Z613⟩,⟨(R u27 Z1398 27),(R (R Z5479 u86 86) u126 126),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z6947 u70 70),Z2414,Z2414⟩,Z3271⟩,⟨⟨Z793,(R Z4722 u126 126),Z793,Z793⟩,⟨(R Z1630 u30 30),Z5710,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2585,(R (R (R Z7129 u34 34) u98 98) u104 104),Z2585,Z2585⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3862,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1021,(R Z5181 u126 126),Z1021,Z1021⟩,⟨(R u121 Z2106 121),(R (R Z6070 u70 70) u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R (R Z2829 u39 39) u53 53),(R (R Z7450 u34 34) u98 98),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z478,Z4222,Z478,Z478⟩,⟨Z1205,Z5385,Z1205,Z1205⟩,⟨Z2261,Z6812,Z2261,Z2261⟩,⟨Z3073,(R (R (R Z7745 u34 34) u98 98) u104 104),Z3073,Z3073⟩⟩,⟨⟨Z673,Z4530,Z673,Z673⟩,⟨(R u91 Z1430 91),(R (R Z5505 u86 86) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2440,(R Z6977 u70 70),Z2440,Z2440⟩,Z3300⟩,⟨⟨(R u72 Z817 72),(R Z5069 u120 120),(R u72 Z817 72),(R u72 Z817 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5759 u126 126),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2641,Z7208,Z2641,Z2641⟩,Z3563⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4050,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1044,(R Z5213 u86 86),Z1044,Z1044⟩,⟨(R Z2165 u98 98),Z6328,(R Z2165 u98 98),(R Z2165 u98 98)⟩,⟨Z2869,(R (R Z7525 u34 34) u98 98),Z2869,Z2869⟩⟩,⟨⟨Z512,Z4310,Z512,Z512⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5410 u126 126),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6893 u70 70) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3105,(R Z7803 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z710,Z4598,Z710,Z710⟩,⟨(R u94 Z1532 94),(R Z5577 u120 120),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2461,(R (R Z7011 u70 70) u104 104),Z2461,Z2461⟩,Z3341⟩,⟨⟨Z878,(R Z5091 u86 86),Z878,Z878⟩,⟨Z1823,Z5799,Z1823,Z1823⟩,⟨Z2658,Z7278,Z2658,Z2658⟩,Z3616⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),Z4122,(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1107,(R Z5303 u120 120),Z1107,Z1107⟩,⟨Z2219,Z6632,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R (R (R Z7589 u34 34) u98 98) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z583,Z4390,Z583,Z583⟩,⟨(R u27 Z1365 27),(R Z5446 u86 86),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2376 u102 102) u126 126),(R Z6926 u70 70),(R (R Z2376 u102 102) u126 126),(R (R Z2376 u102 102) u126 126)⟩,Z3233⟩,⟨⟨Z759,(R Z4658 u120 120),Z759,Z759⟩,⟨(R u91 Z1580 91),(R Z5678 u126 126),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2487 u104 104),(R Z7035 u70 70),(R Z2487 u104 104),(R Z2487 u104 104)⟩,Z3413⟩,⟨⟨(R Z932 u86 86),(R Z5111 u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z5837 u126 126),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2688,Z7331,Z2688,Z2688⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3750,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),Z5129,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1897 101),(R Z5849 u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2696 u120 120),(R (R (R Z7354 u34 34) u98 98) u104 104),(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z4142,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R Z1121 u30 30),(R Z5312 u126 126),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2224,Z6700,Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z7611 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z593,(R Z4414 u126 126),Z593,Z593⟩,⟨(R u91 Z1381 91),(R Z5457 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R Z6932 u70 70),Z2382,Z2382⟩,Z3259⟩,⟨⟨Z773,(R Z4678 u120 120),Z773,Z773⟩,⟨(R u91 Z1591 91),Z5690,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2523 121),Z7049,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R Z5161 u120 120),Z1002,Z1002⟩,⟨(R u101 Z1998 101),(R Z5872 u126 126),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R Z7413 u34 34) u98 98),(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4182 u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1188,Z5360,Z1188,Z1188⟩,⟨Z2250,Z6760,Z2250,Z2250⟩,⟨(R u121 Z2981 121),Z7675,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨(R u27 Z1403 27),(R Z5487 u86 86),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2428,(R Z6958 u70 70),Z2428,Z2428⟩,Z3276⟩,⟨⟨(R Z802 u8 8),Z4918,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1636 94),Z5735,(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R Z2592 u98 98),Z7176,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1029,(R Z5187 u120 120),Z1029,Z1029⟩,⟨(R Z2138 u34 34),(R Z6100 u70 70),(R Z2138 u34 34),(R Z2138 u34 34)⟩,⟨(R Z2853 u120 120),Z7474,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z497,Z4242,Z497,Z497⟩,⟨Z1216,Z5392,Z1216,Z1216⟩,⟨Z2266,(R (R Z6841 u34 34) u98 98),Z2266,Z2266⟩,⟨Z3089,(R (R Z7754 u34 34) u98 98),Z3089,Z3089⟩⟩,⟨⟨Z682,Z4554,Z682,Z682⟩,⟨(R Z1469 u30 30),(R Z5528 u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2445,(R (R (R (R Z6993 u34 34) u70 70) u98 98) u104 104),Z2445,Z2445⟩,(R (R Z3314 u120 120) u126 126)⟩,⟨⟨Z822,Z5078,Z822,Z822⟩,⟨Z1774,Z5776,Z1774,Z1774⟩,⟨Z2647,Z7223,Z2647,Z2647⟩,Z3572⟩⟩,⟨⟨⟨(R u72 Z178 72),Z4082,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1089 u86 86),(R (R Z5220 u86 86) u126 126),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z2175,Z6472,Z2175,Z2175⟩,⟨Z2877,Z7556,Z2877,Z2877⟩⟩,⟨⟨(R u91 Z544 91),(R Z4334 u86 86),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1328 u30 30),Z5416,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u101 Z2317 101),(R (R Z6909 u70 70) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3143 121),Z7819,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z726,(R Z4614 u126 126),Z726,Z726⟩,⟨(R (R u94 (R Z1551 u86 86) 94) u126 126),(R Z5586 u126 126),(R (R u94 (R Z1551 u86 86) 94) u126 126),(R (R u94 (R Z1551 u86 86) 94) u126 126)⟩,⟨Z2468,(R Z7022 u70 70),Z2468,Z2468⟩,Z3372⟩,⟨⟨Z906,(R Z5097 u86 86),Z906,Z906⟩,⟨Z1828,Z5808,Z1828,Z1828⟩,⟨Z2663,Z7291,Z2663,Z2663⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z967 91),Z5135,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),Z5854,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u101 Z2729 101),(R Z7371 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z352,Z4152,Z352,Z352⟩,⟨Z1158,(R Z5320 u86 86),Z1158,Z1158⟩,⟨Z2230,(R (R (R Z6721 u34 34) u70 70) u98 98),Z2230,Z2230⟩,⟨Z2946,Z7622,Z2946,Z2946⟩⟩,⟨⟨Z603,Z4438,Z603,Z603⟩,⟨(R u91 Z1390 91),(R (R Z5469 u86 86) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z6937 u70 70),Z2401,Z2401⟩,Z3264⟩,⟨⟨Z777,(R Z4694 u120 120),Z777,Z777⟩,⟨(R u91 Z1598 91),(R Z5700 u126 126),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2554,Z7078,Z2554,Z2554⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1011,(R Z5168 u120 120),Z1011,Z1011⟩,⟨Z2028,(R Z6044 u70 70),Z2028,Z2028⟩,⟨(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),Z7428,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4194 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1196,Z5376,Z1196,Z1196⟩,⟨Z2254,Z6793,Z2254,Z2254⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7737 u34 34) u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z665,(R Z4506 u126 126),Z665,Z665⟩,⟨(R u91 Z1423 91),(R Z5493 u86 86),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,(R Z6965 u70 70),Z2432,Z2432⟩,Z3280⟩,⟨⟨(R u72 Z808 72),(R Z5017 u120 120),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u94 Z1646 94),(R (R Z5748 u120 120) u126 126),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2616,Z7184,Z2616,Z2616⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3878,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1035,Z5191,Z1035,Z1035⟩,⟨Z2144,Z6219,Z2144,Z2144⟩,⟨(R Z2857 u120 120),Z7489,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z504,Z4258,Z504,Z504⟩,⟨Z1232,Z5402,Z1232,Z1232⟩,⟨Z2270,Z6852,Z2270,Z2270⟩,⟨Z3095,(R (R Z7760 u34 34) u98 98),Z3095,Z3095⟩⟩,⟨⟨Z698,Z4570,Z698,Z698⟩,⟨(R u94 Z1481 94),Z5556,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2450,(R (R (R Z6997 u34 34) u70 70) u98 98),Z2450,Z2450⟩,Z3320⟩,⟨⟨(R u1 Z836 1),Z5083,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1799,(R (R Z5784 u120 120) u126 126),Z1799,Z1799⟩,⟨Z2651,Z7233,Z2651,Z2651⟩,Z3589⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4094,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1094,(R Z5243 u120 120),Z1094,Z1094⟩,⟨Z2197,(R (R (R Z6540 u34 34) u98 98) u104 104),Z2197,Z2197⟩,⟨Z2884,(R (R Z7568 u34 34) u98 98),Z2884,Z2884⟩⟩,⟨⟨(R u91 Z557 91),(R Z4346 u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u94 Z1344 94),(R Z5424 u86 86),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2341,(R Z6917 u70 70),Z2341,Z2341⟩,⟨(R Z3180 u30 30),Z7836,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z737,Z4626,Z737,Z737⟩,⟨(R u27 Z1559 27),(R Z5636 u126 126),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2477,(R Z7026 u70 70),Z2477,Z2477⟩,Z3378⟩,⟨⟨Z913,(R Z5101 u86 86),Z913,Z913⟩,⟨Z1838,(R Z5813 u120 120),Z1838,Z1838⟩,⟨Z2667,Z7300,Z2667,Z2667⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z5150,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u38 (R u37 Z1908 37) 38),(R Z5862 u126 126),(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨(R u101 Z2738 101),Z7386,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z396 72),Z4162,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1169,(R (R Z5325 u86 86) u126 126),Z1169,Z1169⟩,⟨Z2235,(R (R Z6738 u34 34) u98 98),Z2235,Z2235⟩,⟨(R u57 Z2950 57),(R (R Z7645 u34 34) u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z609,(R Z4454 u120 120),Z609,Z609⟩,⟨(R u27 Z1395 27),(R Z5476 u86 86),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2407 u39 39),(R Z6943 u70 70),(R Z2407 u39 39),(R Z2407 u39 39)⟩,Z3268⟩,⟨⟨Z784,(R (R Z4714 u120 120) u126 126),Z784,Z784⟩,⟨(R Z1627 u30 30),(R Z5705 u126 126),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2574,(R (R Z7108 u34 34) u98 98),Z2574,Z2574⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1015,Z5175,Z1015,Z1015⟩,⟨(R u121 Z2096 121),(R (R (R Z6062 u34 34) u70 70) u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2815,(R (R Z7446 u34 34) u98 98),Z2815,Z2815⟩⟩,⟨⟨Z471,Z4210,Z471,Z471⟩,⟨Z1201,(R Z5380 u126 126),Z1201,Z1201⟩,⟨Z2258,Z6803,Z2258,Z2258⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7742 u34 34) u98 98) u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z670,Z4518,Z670,Z670⟩,⟨(R u91 Z1427 91),(R (R Z5501 u86 86) u126 126),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2436,(R (R (R Z6972 u34 34) u70 70) u98 98),Z2436,Z2436⟩,Z3289⟩,⟨⟨Z813,(R Z5058 u86 86),Z813,Z813⟩,⟨Z1651,(R Z5752 u126 126),Z1651,Z1651⟩,⟨Z2626,Z7198,Z2626,Z2626⟩,Z3545⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3882,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1040,(R Z5204 u120 120),Z1040,Z1040⟩,⟨Z2156,Z6296,Z2156,Z2156⟩,⟨Z2866,Z7506,Z2866,Z2866⟩⟩,⟨⟨Z509,(R Z4298 u120 120),Z509,Z509⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5406 u126 126),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨Z2274,Z6871,Z2274,Z2274⟩,⟨Z3101,(R Z7797 u104 104),Z3101,Z3101⟩⟩,⟨⟨Z704,Z4586,Z704,Z704⟩,⟨Z1499,Z5569,Z1499,Z1499⟩,⟨Z2454,(R Z7003 u70 70),Z2454,Z2454⟩,Z3335⟩,⟨⟨(R u65 Z868 65),Z5087,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨Z1815,(R Z5792 u120 120),Z1815,Z1815⟩,⟨Z2655,(R Z7266 u104 104),Z2655,Z2655⟩,Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4110,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1101,(R Z5283 u126 126),Z1101,Z1101⟩,⟨Z2205,Z6580,Z2205,Z2205⟩,⟨(R u121 Z2930 121),Z7575,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z576,(R (R Z4364 u86 86) u126 126),Z576,Z576⟩,⟨(R u94 Z1351 94),(R Z5434 u86 86),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u38 Z2346 38),(R (R (R Z6922 u34 34) u70 70) u98 98),(R u38 Z2346 38),(R u38 Z2346 38)⟩,(R Z3184 u30 30)⟩,⟨⟨Z753,(R Z4642 u126 126),Z753,Z753⟩,⟨(R u27 Z1566 27),(R Z5670 u126 126),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2484,(R Z7031 u70 70),Z2484,Z2484⟩,Z3386⟩,⟨⟨Z929,Z5107,Z929,Z929⟩,⟨Z1864,(R Z5819 u120 120),Z1864,Z1864⟩,⟨Z2681,Z7320,Z2681,Z2681⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z5154,Z985,Z985⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z5868 u126 126),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨Z2753,Z7396,Z2753,Z2753⟩⟩,⟨⟨(R (R u72 (R Z403 u70 70) 72) u104 104),(R Z4174 u120 120),(R (R u72 (R Z403 u70 70) 72) u104 104),(R (R u72 (R Z403 u70 70) 72) u104 104)⟩,⟨Z1177,Z5353,Z1177,Z1177⟩,⟨Z2239,Z6750,Z2239,Z2239⟩,⟨(R u121 Z2974 121),(R Z7661 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z614,Z4470,Z614,Z614⟩,⟨(R u27 Z1399 27),(R Z5480 u86 86),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R (R (R Z6949 u34 34) u70 70) u98 98),Z2415,Z2415⟩,Z3272⟩,⟨⟨Z796,(R Z4724 u126 126),Z796,Z796⟩,⟨Z1631,(R Z5721 u120 120),Z1631,Z1631⟩,⟨(R Z2588 u98 98),(R (R Z7133 u34 34) u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3863,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1025,(R Z5183 u120 120),Z1025,Z1025⟩,⟨Z2112,(R (R Z6072 u70 70) u104 104),Z2112,Z2112⟩,⟨(R (R Z2830 u39 39) u53 53),(R (R Z7451 u34 34) u98 98),(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z481,Z4226,Z481,Z481⟩,⟨Z1206,(R Z5386 u120 120),Z1206,Z1206⟩,⟨Z2262,Z6813,Z2262,Z2262⟩,⟨Z3074,(R (R (R Z7746 u34 34) u98 98) u104 104),Z3074,Z3074⟩⟩,⟨⟨Z675,(R Z4538 u120 120),Z675,Z675⟩,⟨Z1447,(R (R Z5506 u86 86) u126 126),Z1447,Z1447⟩,⟨Z2441,(R Z6978 u70 70),Z2441,Z2441⟩,Z3309⟩,⟨⟨(R u72 Z818 72),Z5072,(R u72 Z818 72),(R u72 Z818 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5770 u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2642,Z7209,Z2642,Z2642⟩,Z3564⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4054,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z5214 u86 86),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z2167 u98 98),Z6340,(R Z2167 u98 98),(R Z2167 u98 98)⟩,⟨Z2870,(R (R Z7527 u34 34) u98 98),Z2870,Z2870⟩⟩,⟨⟨(R u27 Z518 27),(R Z4314 u86 86),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5412 u120 120),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6901 u70 70),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z3106 57),(R Z7807 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u94 Z713 94),Z4602,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1538 94),(R Z5579 u126 126),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2462,(R (R Z7012 u70 70) u104 104),Z2462,Z2462⟩,Z3351⟩,⟨⟨Z883,(R Z5092 u86 86),Z883,Z883⟩,⟨Z1824,(R Z5800 u126 126),Z1824,Z1824⟩,⟨Z2659,Z7279,Z2659,Z2659⟩,Z3618⟩⟩,⟨⟨⟨Z300,Z4126,Z300,Z300⟩,⟨Z1108,(R Z5305 u126 126),Z1108,Z1108⟩,⟨Z2220,Z6660,Z2220,Z2220⟩,⟨(R u121 Z2935 121),(R (R Z7594 u34 34) u98 98),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z588,Z4394,Z588,Z588⟩,⟨(R u27 Z1377 27),(R (R Z5450 u86 86) u120 120),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),(R Z6928 u70 70),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3234⟩,⟨⟨Z760,Z4662,Z760,Z760⟩,⟨(R u91 Z1584 91),Z5679,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2488,Z7037,Z2488,Z2488⟩,Z3415⟩,⟨⟨Z933,Z5112,Z933,Z933⟩,⟨(R (R Z1870 u98 98) u104 104),Z5840,(R (R Z1870 u98 98) u104 104),(R (R Z1870 u98 98) u104 104)⟩,⟨Z2689,(R Z7335 u104 104),Z2689,Z2689⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23259 ok23259)
