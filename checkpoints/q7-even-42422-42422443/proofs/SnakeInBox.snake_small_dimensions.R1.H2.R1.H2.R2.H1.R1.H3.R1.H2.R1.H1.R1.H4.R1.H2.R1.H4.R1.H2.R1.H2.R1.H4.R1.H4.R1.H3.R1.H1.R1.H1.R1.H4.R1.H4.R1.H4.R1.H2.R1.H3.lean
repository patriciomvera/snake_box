import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s19991 : Store4 := (node (node (node (node (node (node (lf 1204359) (lf 1135017070347386952) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 8117414143935113560072) (lf 101716168319113) (lf 101716168319113)) (lf 1794253) (lf 16980598971)) (node (node (lf 114909770817679) (lf 6420223628153316507676) (lf 114909770817679) (lf 114909770817679)) (node (lf 97318390276241) (lf 7305631307199385174030) (lf 97318390276241) (lf 97318390276241)) (lf 52232641372183) (lf 3457321)) (node (node (lf 102815008792731) (lf 882803942382665736) (lf 102815008792731) (lf 102815008792731)) (node (lf 12819325083) (lf 8191237162221244547104) (lf 12819325083) (lf 12819325083)) (lf 140202699612319) (lf 3473785)) (node (node (lf 8191210140627843072142) (lf 1112510066856788028) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 11806208975238779568176) (lf 16913301708) (lf 878307491057238046))) (node (node (node (lf 13355786375) (lf 1135030264486920288) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 8117206980551277395980) (lf 26941055082509) (lf 26941055082509)) (lf 6376005711) (lf 16980549821)) (node (node (lf 7674638256168252850312) (lf 837755300651417628) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363716799950966136882) (lf 7674728318260832927758) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 15101239449) (lf 3375425)) (node (node (lf 51129505521677) (lf 882803942651101196) (lf 51129505521677) (lf 51129505521677)) (node (lf 35738221977629) (lf 8117459195324550135844) (lf 35738221977629) (lf 35738221977629)) (lf 123710025212065) (lf 107212988088350)) (node (node (lf 106113677910169) (lf 6051162634893771505672) (lf 106113677910169) (lf 106113677910169)) (lf 1614019) (lf 202317723467824) (lf 878300894926897196))) (node (node (node (lf 900803498022609030) (lf 837755302262030364) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12684992653) (lf 7231862344203410636812) (lf 12684992653) (lf 12684992653)) (lf 1712209) (lf 16980385985)) (node (node (lf 1237015) (lf 8264898036627138740254) (lf 1237015) (lf 1237015)) (node (lf 1466535) (lf 6936768489915630878746) (lf 1466535) (lf 1466535)) (lf 16846151899) (lf 3293521)) (node (node (lf 103914654638221) (lf 936826793187762190) (lf 103914654638221) (lf 103914654638221)) (node (lf 139100906021021) (lf 7305793462074738245692) (lf 139100906021021) (lf 139100906021021)) (lf 1603345245797105732) (lf 139651064135806)) (node (node (lf 1368227) (lf 5903651732698609958920) (lf 1368227) (lf 1368227)) (lf 7896134315035445444742) (lf 2007157) (lf 1135014320159031342))) (node (node (node (lf 96216999387271) (lf 1008908580776837178) (lf 96216999387271) (lf 96216999387271)) (node (lf 62126769446959) (lf 7305793435686459179020) (lf 62126769446959) (lf 62126769446959)) (lf 1744981) (lf 3211535)) (node (node (lf 1253527) (lf 8265006131814288850990) (lf 1253527) (lf 1253527)) (node (lf 8120639529) (lf 8191345245313766752282) (lf 8120639529) (lf 8120639529)) (lf 8265136760400524181660) (lf 3490145)) (node (node (lf 88521357615247) (lf 846775147242684452) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523358271) (lf 8191345275000580702288) (lf 8523358271) (lf 8523358271)) (lf 15504007335) (lf 878294296783290396)) (node (node (lf 11745435815) (lf 6493992579054663139336) (lf 11745435815) (lf 11745435815)) (lf 13490512009) (lf 991351) (lf 107214866939962)))) (node (node (node (node (lf 1597587) (lf 116561319690324) (lf 1597587) (lf 1597587)) (node (lf 11879653513) (lf 8117450172732132589576) (lf 11879653513) (lf 11879653513)) (lf 119860593524930) (lf 2072701)) (node (node (lf 114908697043081) (lf 9371702679952213475356) (lf 114908697043081) (lf 114908697043081)) (node (lf 797232803100295312) (lf 6936714440123032567822) (lf 797232803100295312) (lf 797232803100295312)) (lf 14967038151) (lf 3391797)) (node (node (lf 981871590655615122) (lf 936847137911209992) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1548349) (lf 8191291205416773091360) (lf 1548349) (lf 1548349)) (lf 9371954918371161194654) (lf 3219847)) (node (node (lf 35736342749209) (lf 1112503470323793988) (lf 35736342749209) (lf 35736342749209)) (lf 11806208974138999439392) (lf 138553767592108) (lf 107212987826206))) (node (node (node (lf 13355901063) (lf 1135033563021803622) (lf 13355901063) (lf 13355901063)) (node (lf 11879686285) (lf 7231817308207136849932) (lf 11879686285) (lf 11879686285)) (lf 647239) (lf 16980549853)) (node (node (lf 1728659) (lf 8412670146501176623132) (lf 1728659) (lf 1728659)) (node (lf 12685058213) (lf 8117459183229922230286) (lf 12685058213) (lf 12685058213)) (lf 117661972889752) (lf 3547567)) (node (node (lf 10805813403) (lf 891789700019830796) (lf 10805813403) (lf 10805813403)) (node (lf 68723570810925) (lf 7231970450385677025328) (lf 68723570810925) (lf 68723570810925)) (lf 15101321377) (lf 107214464483380)) (node (node (lf 106113677893777) (lf 7305541231908302716936) (lf 106113677893777) (lf 106113677893777)) (lf 1613893) (lf 811091) (lf 107213927415852))) (node (node (node (lf 1155085) (lf 1144000076923781148) (lf 1155085) (lf 1155085)) (node (lf 3288719375) (lf 8191093036038052151308) (lf 3288719375) (lf 3288719375)) (lf 1513271053890756686) (lf 139654889996480)) (node (node (lf 10671562903) (lf 8264916051025648255006) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 8191147086930162090010) (lf 2023615) (lf 2023615)) (lf 9224371956933029675162) (lf 3359063)) (node (node (lf 14832345229) (lf 1112479278249050138) (lf 14832345229) (lf 14832345229)) (node (lf 106115557073053) (lf 7674737350748855124028) (lf 106115557073053) (lf 106115557073053)) (lf 15369789605) (lf 878300893584719896)) (node (node (lf 99517145063587) (lf 7231817306008113594376) (lf 99517145063587) (lf 99517145063587)) (lf 1646665) (lf 8121131061) (lf 900827139937992756))) (node (node (node (lf 783713206245908614) (lf 1135012668878323776) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11215908654132681343016) (lf 7674737324360576057356) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1531287650685304900) (lf 3326223)) (node (node (lf 1319065) (lf 8265006138411358617658) (lf 1319065) (lf 1319065)) (node (lf 12416622745) (lf 6936768493214165762080) (lf 12416622745) (lf 12416622745)) (lf 9298167940976408625308) (lf 3285391)) (node (node (lf 105014166282383) (lf 846775148047990832) (lf 105014166282383) (lf 105014166282383)) (lf 12953575611) (lf 15504023721) (lf 878304192388087836)) (node (node (lf 11745419399) (lf 7674584199774221926408) (lf 11745419399) (lf 11745419399)) (lf 1646789) (lf 2089207) (lf 1008913531800387648)))) (node (node (node (node (lf 303113) (lf 1035945575126450262) (lf 303113) (lf 303113)) (node (lf 12550791331) (lf 8117504215927661133832) (lf 12550791331) (lf 12550791331)) (lf 14027432077) (lf 1711436586065559612)) (node (node (lf 97317584773257) (lf 8412499009715336232988) (lf 97317584773257) (lf 97317584773257)) (node (lf 434227) (lf 6936768483318561112078) (lf 434227) (lf 434227)) (lf 122609976533143) (lf 3359031)) (node (node (lf 1286173) (lf 806229005090111500) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 8117360116132747804708) (lf 68723839311931) (lf 68723839311931)) (lf 1843297) (lf 3441021)) (node (node (lf 53328528777241) (lf 1112503470458011718) (lf 53328528777241) (lf 53328528777241)) (lf 106115557105825) (lf 7584145455) (lf 878300894658461736))) (node (node (node (lf 40134926082057) (lf 139651063988336) (lf 40134926082057) (lf 40134926082057)) (node (lf 1417381) (lf 8191048000041778364428) (lf 1417381) (lf 1417381)) (lf 647183) (lf 14093884496544902398014)) (node (node (lf 14295474329) (lf 1008892086491807772) (lf 14295474329) (lf 14295474329)) (node (lf 516135) (lf 6936696432321592819738) (lf 516135) (lf 516135)) (lf 6376104027) (lf 3490121)) (node (node (lf 12684861595) (lf 990890333708189708) (lf 12684861595) (lf 12684861595)) (node (lf 106115557187765) (lf 7305793455477668479024) (lf 106115557187765) (lf 106115557187765)) (lf 15101305041) (lf 116561319952468)) (node (node (lf 123708011454617) (lf 5682236760618164142088) (lf 123708011454617) (lf 123708011454617)) (lf 1026937276696404162) (lf 2056439) (lf 878307492130979886))) (node (node (node (lf 94568470151309) (lf 1008893187614048286) (lf 94568470151309) (lf 94568470151309)) (node (lf 97318524477583) (lf 7674638245168773726220) (lf 97318524477583) (lf 97318524477583)) (lf 1008921229322158224) (lf 3547567)) (node (node (lf 14429642887) (lf 963857189192777758) (lf 14429642887) (lf 14429642887)) (node (lf 9076653869361316282518) (lf 8191201130125690634266) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 68725987057693) (lf 3195229)) (node (node (lf 1302559) (lf 882803943993278496) (lf 1302559) (lf 1302559)) (node (lf 139100905971885) (lf 7674737355146901635140) (lf 139100905971885) (lf 139100905971885)) (lf 16443547845) (lf 963877532842246168)) (node (node (lf 125906229502117) (lf 8191047997842755108872) (lf 125906229502117) (lf 125906229502117)) (lf 44535120437257) (lf 7852564565) (lf 107214464221236))) (node (node (node (lf 927837191354310790) (lf 1135030261064368224) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11216124835161333661736) (lf 8191291194421656813580) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1745107) (lf 3162395)) (node (node (lf 10805780617) (lf 1144037459111051360) (lf 10805780617) (lf 10805780617)) (node (lf 1531963) (lf 8191147090228696973344) (lf 1531963) (lf 1531963)) (lf 69825498701855) (lf 3359091)) (node (node (lf 105014032031887) (lf 891811144321777712) (lf 105014032031887) (lf 105014032031887)) (lf 12819325103) (lf 15436906664) (lf 1008913529384468508)) (node (node (lf 26940786647049) (lf 7231916385199915925512) (lf 26940786647049) (lf 26940786647049)) (lf 14027399305) (lf 1693419988264583224) (lf 1135014321366990912)))) (node (node (node (node (lf 565285) (lf 1144031966183538774) (lf 565285) (lf 565285)) (node (lf 12483657890) (lf 6493893502061884063756) (lf 12483657890) (lf 12483657890)) (lf 1810637) (lf 16980598973)) (node (node (lf 6493974569610265067656) (lf 8264952078723155656732) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466531) (lf 7305757407988951777294) (lf 1466531) (lf 1466531)) (lf 15101255881) (lf 3178813)) (node (node (lf 33537051025421) (lf 1112479277309526028) (lf 33537051025421) (lf 33537051025421)) (node (lf 33539064438813) (lf 7305793448880598712356) (lf 33539064438813) (lf 33539064438813)) (lf 53332555735073) (lf 3441023)) (node (node (lf 10625756967207516225564) (lf 1112511168515915868) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953526449) (lf 8523702319) (lf 954870334661230632))) (node (node (node (lf 92919001391241) (lf 711654512695427100) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879686309) (lf 7231844329804901122060) (lf 11879686309) (lf 11879686309)) (lf 14966972615) (lf 1148555360443547838)) (node (node (lf 116558702772370) (lf 1134992876326748188) (lf 116558702772370) (lf 116558702772370)) (node (lf 1515687) (lf 7231862351899992031258) (lf 1515687) (lf 1515687)) (lf 14832853203) (lf 3178833)) (node (node (lf 121508719730843) (lf 738668407637180430) (lf 121508719730843) (lf 121508719730843)) (node (lf 103916399665325) (lf 8117459201921619902512) (lf 103916399665325) (lf 103916399665325)) (lf 15101206689) (lf 126456924602470)) (node (node (lf 8265006124671624741008) (lf 7231763262812585050120) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 1468220762757857351) (lf 2056403) (lf 1008913530592428078))) (node (node (node (lf 1171471) (lf 864790094165835828) (lf 1171471) (lf 1171471)) (node (lf 855780697969049742) (lf 7305757406889440149516) (lf 855780697969049742) (lf 855780697969049742)) (lf 14295916691) (lf 3260685)) (node (node (lf 1261038683667218440) (lf 8264952087519248678956) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 4362543145) (lf 8191237158922709663770) (lf 4362543145) (lf 4362543145)) (lf 12839492372788973043740) (lf 3211615)) (node (node (lf 52229017165839) (lf 1112503467907874848) (lf 52229017165839) (lf 52229017165839)) (node (lf 1564735) (lf 8191291225207982391364) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 107212585238552)) (node (node (lf 1026919682631073957) (lf 7231844327605877866504) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 13490512069) (lf 16980549813) (lf 900827140340645946))) (node (node (node (lf 88520417992841) (lf 7822131141761518780444) (lf 88520417992841) (lf 88520417992841)) (node (lf 106114751783081) (lf 7674539167076483022862) (lf 106114751783081) (lf 106114751783081)) (lf 16443416773) (lf 3178785)) (node (node (lf 32437673631771) (lf 806234502379896840) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819341499) (lf 8191201133424225517600) (lf 12819341499) (lf 12819341499)) (lf 105785658228184424664121374) (lf 3375481)) (node (node (lf 7010483411371519295630) (lf 999897535378866224) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 17114325167) (lf 1007723) (lf 1135014318951071772)) (node (node (lf 11342766245) (lf 8191147077034557440008) (lf 11342766245) (lf 11342766245)) (lf 876635) (lf 8389615675) (lf 1026930679290298440))))) (node (node (node (node (node (lf 1335431) (lf 1144024269602144328) (lf 1335431) (lf 1335431)) (node (lf 12416524453) (lf 8191201120230085984264) (lf 12416524453) (lf 12416524453)) (lf 1695939) (lf 17114816699)) (node (node (lf 114910844559503) (lf 6862945485923151052828) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766673) (lf 7674566188674247294990) (lf 106114751766673) (lf 106114751766673)) (lf 12618104422856248672278) (lf 3178801)) (node (node (lf 120407194837147) (lf 1112496869227397128) (lf 120407194837147) (lf 120407194837147)) (node (lf 16845889723) (lf 8117459193125526880288) (lf 16845889723) (lf 16845889723)) (lf 140202699579551) (lf 3506553)) (node (node (lf 8191210140077751713934) (lf 891820490371940420) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 11806208975238779568160) (lf 16913301676) (lf 900827138461597726))) (node (node (node (lf 10134610055) (lf 1144037463741677664) (lf 10134610055) (lf 10134610055)) (node (lf 33538393350157) (lf 5903651734897633214476) (lf 33538393350157) (lf 33538393350157)) (lf 663631) (lf 2072797)) (node (node (lf 7674638256168252833928) (lf 9371783744745506291740) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103916265447589) (lf 8117450176030667472910) (lf 103916265447589) (lf 103916265447589)) (lf 14295834777) (lf 3408193)) (node (node (lf 51131384602653) (lf 1112496869495832588) (lf 51131384602653) (lf 51131384602653)) (node (lf 68723839311925) (lf 8117504231320823922724) (lf 68723839311925) (lf 68723839311925)) (lf 15101321425) (lf 107213659177000)) (node (node (lf 123705863954585) (lf 6493884492663606050824) (lf 123705863954585) (lf 123705863954585)) (lf 1630403) (lf 1007733) (lf 878304193461829676))) (node (node (node (lf 900812294115631238) (lf 864776900026302492) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1433647) (lf 7305649320498383061004) (lf 1433647) (lf 1433647)) (lf 62128917192777) (lf 17047716064)) (node (node (lf 2080579607) (lf 6420241643651337650206) (lf 2080579607) (lf 2080579607)) (node (lf 1466519) (lf 7231916395095520575514) (lf 1466519) (lf 1466519)) (lf 14967070875) (lf 3342673)) (node (node (lf 121506840682637) (lf 936847138313863182) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557138605) (lf 7674728343549600366652) (lf 106115557138605) (lf 106115557138605)) (lf 1876195) (lf 878287699444989976)) (node (node (lf 1859747) (lf 6051225685288554807304) (lf 1859747) (lf 1859747)) (lf 8486430125394151096454) (lf 8389599349) (lf 1144021519413788718))) (node (node (node (lf 96217938927759) (lf 1008911879311720512) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695672361) (lf 7674728317161321299980) (lf 62125695672361) (lf 62125695672361)) (lf 51132995625029) (lf 3244303)) (node (node (lf 10805780631) (lf 1008901981559586862) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 6493992592248802672672) (lf 8120639513) (lf 8120639513)) (lf 9298167940976811344028) (lf 3514795)) (node (node (lf 122606352326811) (lf 882803944261713956) (lf 122606352326811) (lf 122606352326811)) (lf 4228341791) (lf 15503777959) (lf 878296495806578716)) (node (node (lf 15503532199) (lf 6936714436824497684488) (lf 15503532199) (lf 15503532199)) (lf 13490512009) (lf 1040503) (lf 1135014320964337722)))) (node (node (node (node (lf 1597603) (lf 116561319755860) (lf 1597603) (lf 1597603)) (node (lf 12416524425) (lf 8191237149027105013768) (lf 12416524425) (lf 12416524425)) (lf 14027432133) (lf 1711436586065756252)) (node (node (lf 97317584773261) (lf 7084333436405832597532) (lf 97317584773261) (lf 97317584773261)) (node (lf 864788446912544912) (lf 7231862345302922264590) (lf 864788446912544912) (lf 864788446912544912)) (lf 14967038103) (lf 3424565)) (node (node (lf 981886983952629915) (lf 1112503466297262088) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738222026805) (lf 7231916400593078714404) (lf 35738222026805) (lf 35738222026805)) (lf 9371954918371161129118) (lf 3375485)) (node (node (lf 53328528793625) (lf 990899676335603763) (lf 53328528793625) (lf 53328528793625)) (lf 12953575613) (lf 8523751531) (lf 107212987891742))) (node (node (node (lf 13356032135) (lf 1144040762276560998) (lf 13356032135) (lf 13356032135)) (node (lf 1450157) (lf 7305604284502109274124) (lf 1450157) (lf 1450157)) (lf 5302181903) (lf 16980549821)) (node (node (lf 12147957907) (lf 954848890963263516) (lf 12147957907) (lf 12147957907)) (node (lf 16443220149) (lf 8117504219226196017166) (lf 16443220149) (lf 16443220149)) (lf 123159665246360) (lf 3162439)) (node (node (lf 88521223397517) (lf 1112497969007476748) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570810909) (lf 7305757426680649449520) (lf 68723570810909) (lf 68723570810909)) (lf 15101305041) (lf 107214867136570)) (node (node (lf 123705863938193) (lf 7674476113383164837896) (lf 123705863938193) (lf 123705863938193)) (lf 8412670172896167502018) (lf 111830139851395718072385586) (lf 1135014320024813612))) (node (node (node (lf 147337511141389) (lf 774706006990356510) (lf 147337511141389) (lf 147337511141389)) (node (lf 11879702695) (lf 6936768482219049484300) (lf 11879702695) (lf 11879702695)) (lf 123709085524113) (lf 17047486656)) (node (node (lf 14429659287) (lf 8264925058224903012382) (lf 14429659287) (lf 14429659287)) (node (lf 1368215) (lf 7231970438291049119770) (lf 1368215) (lf 1368215)) (lf 1810525) (lf 3408215)) (node (node (lf 14832607389) (lf 806241100657721370) (lf 14832607389) (lf 14832607389)) (node (lf 139101174472877) (lf 8117504244514963456060) (lf 139101174472877) (lf 139101174472877)) (lf 2007269) (lf 878307490654584856)) (node (node (lf 99517413531813) (lf 7305604282303086018568) (lf 99517413531813) (lf 99517413531813)) (lf 44535120453701) (lf 8389566565) (lf 954870335466537012))) (node (node (node (lf 927828394321764486) (lf 109960827371592) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11216124826914795126824) (lf 8117459182130410602508) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1531287651155091524) (lf 3408153)) (node (node (lf 12416393353) (lf 900825486107148352) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 7231916398394055458848) (lf 12953526441) (lf 12953526441)) (lf 1826911) (lf 3309935)) (node (node (lf 122606352326799) (lf 846773494955343920) (lf 122606352326799) (lf 122606352326799)) (lf 12953575599) (lf 15503794345) (lf 878307490923020316)) (node (node (lf 15503581351) (lf 8117306057544056471560) (lf 15503581351) (lf 15503581351)) (lf 13490495625) (lf 2023655) (lf 1035935129564659776)))) (node (node (node (node (lf 565257) (lf 117660831318102) (lf 565257) (lf 565257)) (node (lf 102266259734690) (lf 8191291192222633558024) (lf 102266259734690) (lf 102266259734690)) (lf 14832738501) (lf 1711436585662906428)) (node (node (lf 114909770817673) (lf 783712105122873372) (lf 114909770817673) (lf 114909770817673)) (node (lf 483379) (lf 7231916388498450808846) (lf 483379) (lf 483379)) (lf 9076798001593970114710) (lf 3522871)) (node (node (lf 18143888236557) (lf 1112473779751305228) (lf 18143888236557) (lf 18143888236557)) (node (lf 33539064504365) (lf 8191147092427720228900) (lf 33539064504365) (lf 33539064504365)) (lf 53332690051153) (lf 3539325)) (node (node (lf 53330676293661) (lf 1112510067527876678) (lf 53330676293661) (lf 53330676293661)) (lf 12953559217) (lf 8523751471) (lf 878304193193394216))) (node (node (node (lf 84122371432583) (lf 138551552344184) (lf 84122371432583) (lf 84122371432583)) (node (lf 12684992653) (lf 6051252709085342334988) (lf 12684992653) (lf 12684992653)) (lf 14027448519) (lf 17114816735)) (node (node (lf 14295670937) (lf 1026906484464451612) (lf 14295670937) (lf 14295670937)) (node (lf 93696104730989123072213014) (lf 7231844337501482516506) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 6241869851) (lf 3162443)) (node (node (lf 14832345243) (lf 1112510063635562508) (lf 14832345243) (lf 14832345243)) (node (lf 106115557187757) (lf 7674728336952530599984) (lf 106115557187757) (lf 106115557187757)) (lf 1843409) (lf 117660831580246)) (node (node (lf 123708011454609) (lf 5903597689503081414664) (lf 123708011454609) (lf 123708011454609)) (lf 1026937276964839618) (lf 2023651) (lf 900827139535339566))) (node (node (node (lf 112160656195725) (lf 1008900884195442732) (lf 112160656195725) (lf 112160656195725)) (node (lf 105015240155279) (lf 8117360102938608271372) (lf 105015240155279) (lf 105015240155279)) (lf 1008921229187940496) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 1008893185466564638) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543157) (lf 7305793443383040573466) (lf 4362543157) (lf 4362543157)) (lf 68725718556701) (lf 3277149)) (node (node (lf 18144022454287) (lf 1112496870838009888) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100905971869) (lf 8117459212916736180292) (lf 139100905971869) (lf 139100905971869)) (lf 15369543845) (lf 1008913529116033048)) (node (node (lf 810742502202319010) (lf 6051252706886319079432) (lf 810742502202319010) (lf 810742502202319010)) (lf 1477220814650114056) (lf 7852433461) (lf 107214464286772))) (node (node (node (lf 79724190736521) (lf 6420178592157042720796) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524526761) (lf 8191345237617185357836) (lf 97318524526761) (lf 97318524526761)) (lf 14832804037) (lf 3195163)) (node (node (lf 12416458905) (lf 1112466082901360648) (lf 12416458905) (lf 12416458905)) (node (lf 11585104751533025091634) (lf 7231970441589584003104) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 69825364451415) (lf 3391859)) (node (node (lf 122606218076303) (lf 936847140595564592) (lf 122606218076303) (lf 122606218076303)) (lf 12819325087) (lf 15436677288) (lf 1035935127148740636)) (node (node (lf 10920724719606218145828) (lf 7305703361494888349704) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 14027399305) (lf 206716307161144) (lf 954873085252239432)))) (node (node (node (node (lf 9597689991) (lf 1035951072684589152) (lf 9597689991) (lf 9597689991)) (node (lf 12483674274) (lf 7231763265011608305676) (lf 12483674274) (lf 12483674274)) (lf 14832738445) (lf 16980599005)) (node (node (lf 7674566190327676371080) (lf 8264979100320919928860) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1466515) (lf 7674692289463813898254) (lf 1466515) (lf 1466515)) (lf 15101255833) (lf 3195197)) (node (node (lf 51129237069837) (lf 806241099718197260) (lf 51129237069837) (lf 51129237069837)) (node (lf 68723570860077) (lf 7674728330355460833316) (lf 68723570860077) (lf 68723570860077)) (lf 1585320401323032608) (lf 3506559)) (node (node (lf 10625756967207516209176) (lf 5239505895649074839560) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 12953526433) (lf 8523669551) (lf 107213658914856))) (node (node (node (lf 110511187435657) (lf 774704907478728732) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686285) (lf 7674566187574735667212) (lf 11879686285) (lf 11879686285)) (lf 13893165199) (lf 17114833121)) (node (node (lf 116560313385106) (lf 1144000075715706908) (lf 116560313385106) (lf 116560313385106)) (node (lf 1515671) (lf 7305649328194964455450) (lf 1515671) (lf 1515671)) (lf 16846135515) (lf 3211601)) (node (node (lf 10805813389) (lf 806234502782550030) (lf 10805813389) (lf 10805813389)) (node (lf 103916399665309) (lf 8191246178216592326704) (lf 103916399665309) (lf 103916399665309)) (lf 15504023779) (lf 13087408240)) (node (node (lf 8265006124671490523280) (lf 7674485120582419595272) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 1468229558850879559) (lf 2056371) (lf 1035935128356700206))) (node (node (node (lf 148439304486927) (lf 900818891184865332) (lf 148439304486927) (lf 148439304486927)) (node (lf 1450033) (lf 7674692288364302270476) (lf 1450033) (lf 1450033)) (lf 14698602707) (lf 3293453)) (node (node (lf 10330428900450345598984) (lf 8264979109117012951084) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4362543129) (lf 8191246166121964421146) (lf 4362543129) (lf 4362543129)) (lf 12839492374438441811996) (lf 3277151)) (node (node (lf 52231030448159) (lf 1112510064977739808) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362592315) (lf 8191345268403510935620) (lf 4362592315) (lf 4362592315)) (lf 6913024071) (lf 1135014318682636312)) (node (node (lf 3154452519) (lf 7674566185375712411656) (lf 3154452519) (lf 3154452519)) (lf 14027399367) (lf 16443547861) (lf 1008913531397734458))) (node (node (node (lf 97316511015049) (lf 8486213928416270598172) (lf 97316511015049) (lf 97316511015049)) (node (lf 97318524493969) (lf 6051252710184853962766) (lf 97318524493969) (lf 97318524493969)) (lf 1745093) (lf 3211553)) (node (node (lf 1270064574955225115) (lf 738665113665699848) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12685107355) (lf 7305793446681575456800) (lf 12685107355) (lf 12685107355)) (lf 105785658228184424395685918) (lf 3408249)) (node (node (lf 8191075032088930599054) (lf 1112511165563125808) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 17114325151) (lf 16980418765) (lf 1144021518205829148)) (node (node (lf 11879653543) (lf 7231970428395444469768) (lf 11879653543) (lf 11879653543)) (lf 181426532859982) (lf 8523833403) (lf 1035937878545055816))))) (node (node (node (node (node (lf 1597575) (lf 1008922877850550356) (lf 1597575) (lf 1597575)) (node (lf 11342749833) (lf 7305793433487435923464) (lf 11342749833) (lf 11342749833)) (lf 1794255) (lf 16846119099)) (node (node (lf 88520417976457) (lf 7822176177757792567324) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751733905) (lf 8117288046444081840142) (lf 106114751733905) (lf 106114751733905)) (lf 14967038163) (lf 3211569)) (node (node (lf 120409073901723) (lf 891811141637423112) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845856923) (lf 8191246169420499304480) (lf 16845856923) (lf 16845856923)) (lf 9371954918371161194702) (lf 3539321)) (node (node (lf 1318945) (lf 1112497972765573188) (lf 1318945) (lf 1318945)) (lf 11806208975238779502624) (lf 15302492332) (lf 963877533244899358))) (node (node (node (lf 11208351879) (lf 126456924340326) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 6051225687487578062860) (lf 33538124849165) (lf 33538124849165)) (lf 5436465167) (lf 2072765)) (node (node (lf 1237139) (lf 8265006121918684200988) (lf 1237139) (lf 1237139)) (node (lf 12685090997) (lf 8191237152325639897102) (lf 12685090997) (lf 12685090997)) (lf 15101141145) (lf 3440961)) (node (node (lf 51131384569869) (lf 891789696731340812) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723839311917) (lf 8191291207615796346916) (lf 68723839311917) (lf 68723839311917)) (lf 1843423) (lf 107213927612460)) (node (node (lf 106113677910161) (lf 6936606350433440595976) (lf 106113677910161) (lf 106113677910161)) (lf 1728707) (lf 1007715) (lf 878307491996762156))) (node (node (node (lf 900812294652502150) (lf 1008892088102420508) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189316623) (lf 7674584201973245181964) (lf 26941189316623) (lf 26941189316623)) (lf 1513262256791076936) (lf 17047716032)) (node (node (lf 5838675991) (lf 7084324430306089467934) (lf 5838675991) (lf 5838675991)) (node (lf 1564839) (lf 7305703371390492999706) (lf 1564839) (lf 1564839)) (lf 14698569883) (lf 3391829)) (node (node (lf 121508719763613) (lf 936826795805245454) (lf 121508719763613) (lf 121508719763613)) (node (lf 106115557138589) (lf 8117450201319434911804) (lf 106115557138589) (lf 106115557138589)) (lf 15369789637) (lf 878288798956634136)) (node (node (lf 1351717) (lf 6493947543058389352456) (lf 1351717) (lf 1351717)) (lf 8486466154191170060422) (lf 8121131109) (lf 878304193998700596))) (node (node (node (lf 113811198713999) (lf 105562780860480) (lf 113811198713999) (lf 113811198713999)) (node (lf 62126769446957) (lf 8117450174931155845132) (lf 62126769446957) (lf 62126769446957)) (lf 64327672045637) (lf 3260687)) (node (node (lf 10805780617) (lf 8264979113515059462196) (lf 10805780617) (lf 10805780617)) (node (lf 12953526453) (lf 7231862355198526914592) (lf 12953526453) (lf 12953526453)) (lf 9298167940976811278492) (lf 3457381)) (node (node (lf 88521357582479) (lf 1112496871106445348) (lf 88521357582479) (lf 88521357582479)) (lf 8523341883) (lf 1108012517094375590) (lf 878297595318222876)) (node (node (lf 11745419427) (lf 7231862342004387381256) (lf 11745419427) (lf 11745419427)) (lf 14027399365) (lf 974951) (lf 900827140743299136)))) (node (node (node (node (lf 106663500726406) (lf 1135023667417153620) (lf 106663500726406) (lf 106663500726406)) (node (lf 6789194545579406164104) (lf 8117459179931387346952) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14832771277) (lf 1711436586065756220)) (node (node (lf 114909770817677) (lf 7822203199355556839452) (lf 114909770817677) (lf 114909770817677)) (node (lf 864788446912512144) (lf 7674584203072756809742) (lf 864788446912512144) (lf 864788446912512144)) (lf 14430036119) (lf 3506485)) (node (node (lf 981886983818403986) (lf 1112510063367127048) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026797) (lf 7305703376888051138596) (lf 35738222026797) (lf 35738222026797)) (lf 9371954918370892693662) (lf 3391869)) (node (node (lf 53330676293663) (lf 1112510067393658948) (lf 53330676293663) (lf 53330676293663)) (lf 12953575601) (lf 7584178223) (lf 1135014319085289502))) (node (node (node (lf 7305658333200028598407) (lf 13087211632) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 7674539165976971395084) (lf 12684992677) (lf 12684992677)) (lf 778319) (lf 16980353213)) (node (node (lf 12147990675) (lf 9371900838335818137628) (lf 12147990675) (lf 12147990675)) (node (lf 9002857885867424759972) (lf 8191291195521168441358) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123159531028632) (lf 3227975)) (node (node (lf 103914654638235) (lf 936847138179645452) (lf 103914654638235) (lf 103914654638235)) (node (lf 95507501207548606221221916) (lf 8117414165925346115632) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1843421) (lf 107215269789760)) (node (node (lf 123708011454621) (lf 8117197971152999383048) (lf 123708011454621) (lf 123708011454621)) (lf 954875284611965122) (lf 2023669) (lf 878300895061114926))) (node (node (node (lf 95118293082253) (lf 783713206245113886) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 7231916387398939181068) (lf 12819243183) (lf 12819243183)) (lf 1008921229322191048) (lf 16913268928)) (node (node (lf 14429642899) (lf 7379508364282998194206) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 7674692296060883664922) (lf 2023591) (lf 2023591)) (lf 68725987057749) (lf 3490135)) (node (node (lf 121508719730829) (lf 806241101060374560) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472861) (lf 8191291220809935880252) (lf 139101174472861) (lf 139101174472861)) (lf 1876165) (lf 900827138058944536)) (node (node (lf 125905692598437) (lf 7674539163777948139528) (lf 125905692598437) (lf 125905692598437)) (lf 40136939708425) (lf 8389566549) (lf 1008913530995081268))) (node (node (node (lf 927837190414786694) (lf 123154966904928) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11216124835161333678124) (lf 8191246158425383026700) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14832804051) (lf 3424537)) (node (node (lf 1253513) (lf 1008923971792142422) (lf 1253513) (lf 1253513)) (node (lf 12953526425) (lf 7674638256163890004000) (lf 12953526425) (lf 12953526425)) (lf 69825498701911) (lf 3457393)) (node (node (lf 122608365609119) (lf 882803945067020336) (lf 122608365609119) (lf 122608365609119)) (lf 12953575583) (lf 15369576617) (lf 900827138327379996)) (node (node (lf 15503515783) (lf 8191093033839028895752) (lf 15503515783) (lf 15503515783)) (lf 13490495625) (lf 2023639) (lf 107215269527616)))) (node (node (node (node (lf 303117) (lf 117660831383638) (lf 303117) (lf 303117)) (node (lf 11678351522) (lf 8191345235418162102280) (lf 11678351522) (lf 11678351522)) (lf 1679557) (lf 2072827)) (node (node (lf 114910844559497) (lf 9297942725255005323292) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482931) (lf 7305703364793423233038) (lf 1482931) (lf 1482931)) (lf 15101255893) (lf 3359035)) (node (node (lf 33537319477275) (lf 806232303625043980) (lf 33537319477275) (lf 33537319477275)) (node (lf 33539064504349) (lf 7231970443788607258660) (lf 33539064504349) (lf 33539064504349)) (lf 53332690051105) (lf 3359103)) (node (node (lf 53330676293657) (lf 990906279244038224) (lf 53330676293657) (lf 53330676293657)) (lf 12953559201) (lf 8523702375) (lf 878307491728326696))) (node (node (node (lf 92918464454791) (lf 139651063988344) (lf 92918464454791) (lf 92918464454791)) (node (lf 1548461) (lf 6493974566855176880140) (lf 1548461) (lf 1548461)) (lf 14966989007) (lf 17114816703)) (node (node (lf 14295670941) (lf 9371972895929856196636) (lf 14295670941) (lf 14295670941)) (node (lf 1515699) (lf 8117288053041151606810) (lf 1515699) (lf 1515699)) (lf 6376087579) (lf 3195211)) (node (node (lf 103914386186381) (lf 1112511163147206668) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115557187741) (lf 8117450194722365145136) (lf 106115557187741) (lf 106115557187741)) (lf 15101206689) (lf 123158389719136)) (node (node (lf 8264866511433774596240) (lf 6051171642093026263048) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 1630279) (lf 2023603) (lf 954870335063883822))) (node (node (node (lf 112161729937549) (lf 864786795630952494) (lf 112161729937549) (lf 112161729937549)) (node (lf 11745419407) (lf 8191147079233580695564) (lf 11745419407) (lf 11745419407)) (lf 5839167571) (lf 3178765)) (node (node (lf 1253401) (lf 7084333445201925619756) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 7674728324857902694426) (lf 3825639449) (lf 3825639449)) (lf 12839366271999406669852) (lf 3342685)) (node (node (lf 52229017165851) (lf 1112497970349654048) (lf 52229017165851) (lf 52229017165851)) (node (lf 139100905906333) (lf 8191246189211708604484) (lf 139100905906333) (lf 139100905906333)) (lf 16443547813) (lf 1035935126880305176)) (node (node (lf 1026915284316102818) (lf 6493974564656153624584) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 1477224663142137864) (lf 16980549861) (lf 1135014320561684532))) (node (node (node (lf 88520417992845) (lf 6641539521041959993372) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751783085) (lf 6051225688587089690638) (lf 106114751783085) (lf 106114751783085)) (lf 16443482325) (lf 3277083)) (node (node (lf 12416393353) (lf 1112477078017802248) (lf 12416393353) (lf 12416393353)) (node (lf 94905178124558541550665754) (lf 7674692299359418548256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 69825364418591) (lf 3424627)) (node (node (lf 122606218043535) (lf 990890336124108848) (lf 122606218043535) (lf 122606218043535)) (lf 17114325179) (lf 15302459560) (lf 107212853608476)) (node (node (lf 10920724719606218145800) (lf 7674638242969750470664) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1646729) (lf 2056315) (lf 963880284506996808)))) (node (node (node (node (lf 10134560903) (lf 123158389456992) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 7305550241306580729868) (lf 1417261) (lf 1417261)) (lf 1679501) (lf 16980598973)) (node (node (lf 7674638247921714299016) (lf 8412553052910864777244) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1482805) (lf 8191201123528620867598) (lf 1482805) (lf 1482805)) (lf 14430052505) (lf 3309885)) (node (node (lf 51131384569883) (lf 846775145632071692) (lf 51131384569883) (lf 51131384569883)) (node (lf 68723570860061) (lf 8117450188125295378468) (lf 68723570860061) (lf 68723570860061)) (lf 15101321437) (lf 107212585435160)) (node (node (lf 88521357631633) (lf 5682227753418909384712) (lf 88521357631633) (lf 88521357631633)) (lf 12953460897) (lf 13503584177088205996110) (lf 107213658980392))) (node (node (node (lf 110512261177481) (lf 783712106733486108) (lf 110512261177481) (lf 110512261177481)) (node (lf 12684992677) (lf 8117288045344570212364) (lf 12684992677) (lf 12684992677)) (lf 14966972559) (lf 17114833089)) (node (node (lf 116560313417874) (lf 1144000075715772444) (lf 116560313417874) (lf 116560313417874)) (node (lf 2023609) (lf 7674584209669826576410) (lf 2023609) (lf 2023609)) (lf 14832853147) (lf 3244369)) (node (node (lf 12684894365) (lf 806241099852414990) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021045) (lf 8117504237917893689392) (lf 139100906021045) (lf 139100906021045)) (lf 15369789603) (lf 13087408248)) (node (node (lf 11208532131) (lf 8117206978352254140424) (lf 11208532131) (lf 11208532131)) (lf 1468229559387799623) (lf 1859763) (lf 107214061568046))) (node (node (node (lf 148439304617999) (lf 1008905282241953844) (lf 148439304617999) (lf 148439304617999)) (node (lf 35737416622121) (lf 8117414146134136815628) (lf 35737416622121) (lf 35737416622121)) (lf 14698569875) (lf 3326221)) (node (node (lf 10805780631) (lf 8265006130714777223212) (lf 10805780631) (lf 10805780631)) (node (lf 8120705081) (lf 8117504225823265783834) (lf 8120705081) (lf 8120705081)) (lf 139103053766813) (lf 3318163)) (node (node (lf 52228882915351) (lf 1112511164489383968) (lf 52228882915351) (lf 52228882915351)) (node (lf 4362592303) (lf 8117504250012521594950) (lf 4362592303) (lf 4362592303)) (lf 13208400238163494748198) (lf 1144021517937393688)) (node (node (lf 6912548903) (lf 8117288043145546956808) (lf 6912548903) (lf 6912548903)) (lf 114912455614601) (lf 16443547829) (lf 1035935129162006586))) (node (node (node (lf 114908697059465) (lf 711654510547943452) (lf 114908697059465) (lf 114908697059465)) (node (lf 106114751783057) (lf 6936696425724523053070) (lf 106114751783057) (lf 106114751783057)) (lf 2007253) (lf 3277089)) (node (node (lf 10404369013426501156891) (lf 806241099449761800) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 16845873339) (lf 7674728328156437577760) (lf 16845873339) (lf 16845873339)) (lf 123710025195679) (lf 3424633)) (node (node (lf 8191210140627843104918) (lf 882808893070671932) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1581121) (lf 16980418733) (lf 878296495940796446)) (node (node (lf 11342766217) (lf 7305757404690416893960) (lf 11342766217) (lf 11342766217)) (lf 1695949) (lf 17114833147) (lf 109964249923656))))) (node (node (node (node (node (lf 1335443) (lf 1035944475614822484) (lf 1335443) (lf 1335443)) (node (lf 12416589993) (lf 7674728314962298044424) (lf 12416589993) (lf 12416589993)) (lf 1794243) (lf 1144052860663316666)) (node (node (lf 97316510998665) (lf 756690506821730332) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446912544936) (lf 6493992582353198022670) (lf 864788446912544936) (lf 864788446912544936)) (lf 14430134471) (lf 3309873)) (node (node (lf 837756402579759250) (lf 1112497968739041288) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9224227824150620029082) (lf 8117504229121800667168) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8265145767599913156766) (lf 3187075)) (node (node (lf 35736342749213) (lf 936856486645727300) (lf 35736342749213) (lf 35736342749213)) (lf 11806208975238511067168) (lf 16913105068) (lf 1008913529518686238))) (node (node (node (lf 13355835527) (lf 126456924405862) (lf 13355835527) (lf 13355835527)) (node (lf 11879686309) (lf 6936669403027247153164) (lf 11879686309) (lf 11879686309)) (lf 6375989319) (lf 16980353213)) (node (node (lf 1269907) (lf 8265096193911231774748) (lf 1269907) (lf 1269907)) (node (lf 12416622757) (lf 7674737325460087685134) (lf 12416622757) (lf 12416622757)) (lf 123159665344712) (lf 3522881)) (node (node (lf 10478164998020239958042) (lf 891811141905858572) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33538661785629) (lf 8191345250811324891172) (lf 33538661785629) (lf 33538661785629)) (lf 15101321377) (lf 107214061830190)) (node (node (lf 106113677893785) (lf 7231754255613330292744) (lf 106113677893785) (lf 106113677893785)) (lf 1859779) (lf 1007699) (lf 900827139401121836))) (node (node (node (lf 900812294652559497) (lf 85771571560476) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 34637904994319) (lf 8117306059743079727116) (lf 34637904994319) (lf 34637904994319)) (lf 1513271052884099144) (lf 139654889996480)) (node (node (lf 5838725143) (lf 7822194193255813709854) (lf 5838725143) (lf 5838725143)) (node (lf 1564823) (lf 8117360110635189665818) (lf 1564823) (lf 1564823)) (lf 16846119067) (lf 3490133)) (node (node (lf 12684861581) (lf 1112503466699915278) (lf 12684861581) (lf 12684861581)) (node (lf 139101174472885) (lf 8191237177614407335996) (lf 139101174472885) (lf 139101174472885)) (lf 15369789605) (lf 878296495538143256)) (node (node (lf 55528894308389) (lf 6936669400828223897608) (lf 55528894308389) (lf 55528894308389)) (lf 8486466157489704943750) (lf 8121131093) (lf 878307492533633076))) (node (node (node (lf 96217938911367) (lf 105562780926016) (lf 96217938911367) (lf 96217938911367)) (node (lf 62126769446953) (lf 8191237151226128269324) (lf 62126769446953) (lf 62126769446953)) (lf 1531287651155091538) (lf 3293455)) (node (node (lf 12416458905) (lf 8265006135112823734324) (lf 12416458905) (lf 12416458905)) (node (lf 12416622761) (lf 7674584212968361459744) (lf 12416622761) (lf 12416622761)) (lf 9298154428528259072156) (lf 3359079)) (node (node (lf 122606352326807) (lf 846773490995847216) (lf 122606352326807) (lf 122606352326807)) (lf 8523341855) (lf 15504023753) (lf 878300893853155356)) (node (node (lf 15503515811) (lf 7305649318299359805448) (lf 15503515811) (lf 15503515811)) (lf 14027399365) (lf 974935) (lf 954870336271843392)))) (node (node (node (node (lf 106505) (lf 1008923977362178134) (lf 106505) (lf 106505)) (node (lf 12550791341) (lf 8191246156226359771144) (lf 12550791341) (lf 12550791341)) (lf 1712333) (lf 14020088513050675216444)) (node (node (lf 114910844559501) (lf 7895990175650529263644) (lf 114910844559501) (lf 114910844559501)) (node (lf 864788446778294416) (lf 8117306060842591354894) (lf 864788446778294416) (lf 864788446778294416)) (lf 122609976631495) (lf 3522869)) (node (node (lf 981886983952621714) (lf 806222408020246540) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026781) (lf 7674638258362913259556) (lf 35738222026781) (lf 35738222026781)) (lf 9371950412022486253726) (lf 3416479)) (node (node (lf 35736342732825) (lf 1112511166905303108) (lf 35736342732825) (lf 35736342732825)) (lf 12953575585) (lf 8523751527) (lf 1144021518340046878))) (node (node (node (lf 1122313) (lf 138551552344176) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 8117261023746805940236) (lf 11611185293) (lf 11611185293)) (lf 6375989263) (lf 2089087)) (node (node (lf 12147990681) (lf 9371909845535072895004) (lf 12147990681) (lf 12147990681)) (node (lf 516153) (lf 6051252716781923729434) (lf 516153) (lf 516153)) (lf 1794139) (lf 3457353)) (node (node (lf 10537361549) (lf 1112503466565697548) (lf 10537361549) (lf 10537361549)) (node (lf 95509714830349899516968988) (lf 8191201142220318539824) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15101304993) (lf 109964250185800)) (node (node (lf 106113677861009) (lf 8190984947447971807240) (lf 106113677861009) (lf 106113677861009)) (lf 1026932878649893058) (lf 2007251) (lf 878304193596047406))) (node (node (node (lf 112710479126669) (lf 810734804009386014) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702671) (lf 7305703363693911605260) (lf 11879702671) (lf 11879702671)) (lf 1008921229322190992) (lf 3514795)) (node (node (lf 14429708439) (lf 8265006123018195828766) (lf 14429708439) (lf 14429708439)) (node (lf 2023575) (lf 8117414153830718210074) (lf 2023575) (lf 2023575)) (lf 53332555767837) (lf 3178845)) (node (node (lf 8117414157133615939724) (lf 1112492472791433248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 103915996946589) (lf 8191345264005464424508) (lf 103915996946589) (lf 103915996946589)) (lf 1876133) (lf 954870333587488792)) (node (node (lf 125906229469349) (lf 8117261021547782684680) (lf 125906229469349) (lf 125906229469349)) (lf 44535120453641) (lf 8389566517) (lf 1035935128759353396))) (node (node (node (lf 927837191354318991) (lf 123154966970464) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 11216124835161333678120) (lf 8117504218126684389388) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 14295916741) (lf 3490073)) (node (node (lf 1515673) (lf 1035945570093285462) (lf 1515673) (lf 1515673)) (node (lf 12416524441) (lf 8117360113933724549152) (lf 12416524441) (lf 12416524441)) (lf 53332690001951) (lf 3482023)) (node (node (lf 87421577519247) (lf 1112496871911751728) (lf 87421577519247) (lf 87421577519247)) (lf 17114341567) (lf 15436906696) (lf 954870333855924252)) (node (node (lf 1384489) (lf 6936768480020026228744) (lf 1384489) (lf 1384489)) (lf 1712329) (lf 206716307161204) (lf 107215269593152)))) (node (node (node (node (lf 565261) (lf 1135024766928781398) (lf 565261) (lf 565261)) (node (lf 12483674284) (lf 6051171644292049518604) (lf 12483674284) (lf 12483674284)) (lf 13758931085) (lf 16980599005)) (node (node (lf 114910844690577) (lf 9371729701549977747484) (lf 114910844690577) (lf 114910844690577)) (node (lf 1532083) (lf 7674638246268285353998) (lf 1532083) (lf 1532083)) (lf 14430150809) (lf 3440955)) (node (node (lf 51129505521691) (lf 1112477078286237708) (lf 51129505521691) (lf 51129505521691)) (node (lf 68723570860085) (lf 8117414159328276348964) (lf 68723570860085) (lf 68723570860085)) (lf 53332689952801) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 1112510068198965328) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 106115288670369) (lf 7181492271) (lf 900827139132686376))) (node (node (node (lf 110510650499207) (lf 774702708455473176) (lf 110510650499207) (lf 110510650499207)) (node (lf 1417357) (lf 6936696424625011425292) (lf 1417357) (lf 1417357)) (lf 14027448463) (lf 17114587327)) (node (node (lf 98966516727954) (lf 85769960947740) (lf 98966516727954) (lf 98966516727954)) (node (lf 1564857) (lf 6493992588950267789338) (lf 1564857) (lf 1564857)) (lf 14967087323) (lf 3342667)) (node (node (lf 121506572230797) (lf 1112477078420455438) (lf 121506572230797) (lf 121506572230797)) (node (lf 139101174472891) (lf 8191237171017337569328) (lf 139101174472891) (lf 139101174472891)) (lf 1843361) (lf 125357412974692)) (node (node (lf 8265006124671624773784) (lf 6493893499862860808200) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 56630687899719) (lf 2056419) (lf 963877534318641198))) (node (node (node (lf 112161730035853) (lf 837768496401563700) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819226767) (lf 7231970430594467725324) (lf 12819226767) (lf 12819226767)) (lf 14430150867) (lf 3195149)) (node (node (lf 1261038684137005078) (lf 8264925065921484406828) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8120639541) (lf 8117450182627737239578) (lf 8120639541) (lf 8120639541)) (lf 12839492374438441861148) (lf 3162463)) (node (node (lf 52229017165847) (lf 936847139521822752) (lf 52229017165847) (lf 52229017165847)) (node (lf 9298023808194401697948) (lf 8117504248913009967172) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 15369543845) (lf 107212585173016)) (node (node (lf 1026919682631049378) (lf 6936696422425988169736) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 13490512069) (lf 16980549845) (lf 878307492936286266))) (node (node (node (lf 97316511015053) (lf 6862900449926877265948) (lf 97316511015053) (lf 97316511015053)) (node (lf 97318524526737) (lf 7305604285601620901902) (lf 97318524526737) (lf 97318524526737)) (lf 1810645) (lf 3490077)) (node (node (lf 1269787) (lf 738665109102297096) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 8117414157129253093408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 105784551419033653416149022) (lf 3252619)) (node (node (lf 122608365592719) (lf 1112510066051481648) (lf 122608365592719) (lf 122608365592719)) (lf 12819226783) (lf 876643) (lf 107212853674012)) (node (node (lf 92919941079177) (lf 8117360100739585015816) (lf 92919941079177) (lf 92919941079177)) (lf 876623) (lf 8523849851) (lf 1008916280780783688)))) (node (node (node (node (lf 11208302727) (lf 123158389522528) (lf 11208302727) (lf 11208302727)) (node (lf 33538393350181) (lf 7674485122781442850828) (lf 33538393350181) (lf 33538393350181)) (lf 5436465223) (lf 2072821)) (node (node (lf 7674638256168252850316) (lf 837755300114546716) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93091568025198314593337380) (lf 7305793436785970806798) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 15101239497) (lf 3350935)) (node (node (lf 33537319477261) (lf 1112492471449255948) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738221977645) (lf 8191237164420267802660) (lf 35738221977645) (lf 35738221977645)) (lf 15101321437) (lf 107212853870620)) (node (node (lf 88521357598865) (lf 5903588682303826657288) (lf 88521357598865) (lf 88521357598865)) (lf 7121298999747529801888) (lf 7583965233) (lf 1135014319756378152))) (node (node (node (lf 756688309946753158) (lf 810733704497758236) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11611185293) (lf 6493992581253686394892) (lf 11611185293) (lf 11611185293)) (lf 999913480378695822) (lf 17114603713)) (node (node (lf 116560313417880) (lf 9372080982320913285148) (lf 116560313417880) (lf 116560313417880)) (node (lf 1564851) (lf 8191093043734633545754) (lf 1564851) (lf 1564851)) (lf 14967070931) (lf 3260753)) (node (node (lf 14832378013) (lf 1112496869630050318) (lf 14832378013) (lf 14832378013)) (node (lf 103916399599773) (lf 8191345257408394657840) (lf 103916399599773) (lf 103916399599773)) (lf 1035953273856082082) (lf 138551552508028)) (node (node (lf 1351843) (lf 8190993954647226564616) (lf 1351843) (lf 1351843)) (lf 8486466157489772093634) (lf 9224480056518695862450) (lf 107214061633582))) (node (node (node (lf 1216014783430770703) (lf 864793392700719162) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 62125695688745) (lf 8191201122429109239820) (lf 62125695688745) (lf 62125695688745)) (lf 8043744303020015894674) (lf 3162383)) (node (node (lf 10268893321) (lf 9371846803936382615596) (lf 10268893321) (lf 10268893321)) (node (lf 3825541145) (lf 8191291202118238208026) (lf 3825541145) (lf 3825541145)) (lf 9298167940976811344076) (lf 3342687)) (node (node (lf 52228882915343) (lf 806241101328810020) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362592287) (lf 8191345269503022563398) (lf 4362592287) (lf 4362592287)) (lf 15504007367) (lf 878288799225069596)) (node (node (lf 11342766243) (lf 8191075019440519381000) (lf 11342766243) (lf 11342766243)) (lf 1646791) (lf 16443416757) (lf 107214866874426))) (node (node (node (lf 97317584773263) (lf 9371657643955939688476) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751766697) (lf 7231844330904412749838) (lf 106114751766697) (lf 106114751766697)) (lf 1761367) (lf 3326241)) (node (node (lf 1270064576834273307) (lf 1112485874110955528) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 138001394393243) (lf 8117450185926272122912) (lf 138001394393243) (lf 138001394393243)) (lf 140202833862815) (lf 3449251)) (node (node (lf 8191210140627843104910) (lf 1112496872717058108) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 35738221944865) (lf 16980222125) (lf 878297595452440606)) (node (node (lf 11879653541) (lf 7674692286165279014920) (lf 11879653541) (lf 11879653541)) (lf 1679555) (lf 16980599003) (lf 109964249989192))))))
set_option maxRecDepth 524288 in
private def p19991 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x316662c8b43002e296a62dc415184d316620a8c2707d63142619c22b1865315e30f85be98ab1064311858098a7198432b804a98a304ec627c9ff001e296a626c5370c990ece2ab83b2989714dc624c64d0c96311e2fe863886eb0dd43018638976b152c5da4c4587fa1612621cacf08113106035802305a11bce21886f2987f11bc23c85be987b005c5a14c3b8962135261cc54f03a930de2a78584986b0dc46034c2588f63092619c4150a9a161201fc205007d30c60748c2f8a6e12b2616c605060d30ae32f805a8ceb19d4332805a836b03a429b81b4985300040204c2788f60eb2612c3eb07593056010800c97671b3c26a4b81982e00fa5b9c22900a12d9e20b805296c711fc07fc5370955039e25980fe81bb037407382d08d4f1a9c307470f8876009c038470d8492017a384c0a701711c1e10280448dff09245df46f78876009c03546f58bda2d9a377c41f18290a7e2e4829e8dcb14cc5d946e388722e022aec5e50ab90bde14982f68bcf179c5b945f38bc217ca2f8c5e10be118c62f186308d3f0d6c5b145ab8dfe16aa334c69f0cd10fee38483fa8d9b1b8c36646c78dc61b1a358c6e30d6119de37186768dbb1bbc37246af8dde1aba36bc70f0e191a7636e869c8d5b1bdc35646b38e0e1aca35ac7070dad16ae37a85aa87f71ad41fd46b38d660fea5dfc42b00b92e2e1d08bbe878f0e8c1e343bf87460efa31cc5e90c71117e1d2845e875b0e841d64b698bd62da22b2c5eb0ac90f161d183c487830e8c1e0453f874e14fa1d5c3a107550ec61d083b0892717b424944138742104a477c23117151ba62f088ee8db71ba436d4c23844e0752610c1ff03a92b3e25d8ace8dd710e45d745518dba1baa2a2c5450aa216fa60fc227049e2e2a60ec3a107d2104a60dc09118270fd46094c198c02086260bc01d003e0b421f6c3ed13dd30561e78446982703c4104804698230fbc2554c0f84060b42606c2e505da02da5ccc2e7016d05be0b782d095ef04bc05b4acf897216fa41dc3f500811aa60a7883a8d27082c16842b385661aa434946738e1219ca558c007017528de175839e8da32e64368453b8aea15cc29d8564944f2ac451b8a27022e2972558cab1022604845674ab195ee046c55846578e12195a298c5310899302e1d284089813148c22643af87420eba5b7c29716dd2b860d2864a94632b84539811d14612b8608c812515c10206040853917f1301612b82d0956b0db46028180860f0a5c1b98306945f2ad408f8115024628ba55acab5024a04745114ab5947a046455a4c07852e0c1a602c2bb073d300e1bf826c97e304ec5f84c01837e08625ffc4570b7d2ff609780a701791a66338869897f70e841f6841297f30fbc2284bf7858e0e7a1d9c3a107652fd600d8073008519fe34f867e97e70dfc0cc4bf181d206d25f7c2e5073d1b161d083eb075d19ae33586c4811b10440468b848217130c0854bed8386086a5f5c3f308a11d7e3af81a50ed52fa61d385be97cf013405b469b8e121a6a5f2c2ed073d2f8e5e381b88cbb1a7c32e4be1800601b25efc4b70836147e0a4851f17b12f7611780568cfb1ba433e4bdb8e121b425ecc47709c12f5e1d084170aa60eba5eac01b00f201aa0a1c41b00ea050c0294bd38d0e1b025e8c40107fa2f3e2f685e90a090d1605c8345017519d63748674979b11dc0a584e2979706fc10d46198c3218842df4bc988f602e25e3c38f07360b425e2c3ff17870a6c14c800c86070c0c30346878dba1a1a5e0c41d00ad2eee10580eb0089104e2098bba8a1b1064204416582ca05a416845098a1a10142844bbf87d60ec20c1c2bb056e060a35bc6b707f52e9632e869f0d851c565d2871485eb2e5c15040f9852603e417a417985760adc0bc47178e2e1c525dec4b502be03ea5ddc47307592ee636b87070d711a9e35386a90e252ede07680408d171bfc34546958e2e1a525dac5430b7d2e6e5cd82a097670fbc2264bb181e201025d7c4890a0d2eb623685be853f178416b829e975703a405b4ba981da02ea364c5e10b8e2dcc2f88ba50d911a3e0ed8b9c8ca3194434742a185220a825d3c70f0d892e7e5cf80d8974b1c5c37c4b9d85c217845ce41f58d0207d25d1c6a50dfb1bfc37e4ba181b62e7e3278702973b07d42f886818d021bbc380429f8be20a7c5cdc6890df505fe1bd817882f705ec163817e97331c2433d46f18ca21a9a336c6ff0cd919ae387866a8ca7194c37885aa972f1a8c344c70f0d111a46329869105651b9e38b86e68ddb1bbc3764b958b760b42482c3f501e20112337c3cb1209193e327866e97270a5c2f486030b7d0ab614a82ac972303b40224b8f8bf20bce14982f2971b1c5c3644b8b837e08525bac2b316ea1a825c4c163170f029c0844b858276014a5c1c399071a0b425c0c48907812dfe11f841d00a92df620d814900a50f0e1d183c28d0b195c384868496f71964369c6e90da52de60e185be96ef08dc2c246f384920172365c08f0452114a241c4830b561b2c38786f28d571c1c3554b758e2e1a4232fc7070cbd19c6383867088a7104402a445188a20ff422946e18dc61b825b9c45509052dc62f581e305a12dbe1ba8603060d2db61af818d070d2dae2f48b6983d615925b3c493019612b25b2c20703f60b42477c5e50bce23ba5b1c2d306160e022f7c5e10bdd) (ReplayFast.packedGroup 6 0x10946674d978a6a11426cac0a7020d36462fc860e945f172c6c84a27945e289a6c9c2e10be136462fc831b0c19360e1718d26971f0b842f946a586ca360a350c695171d1a2e35086950d4a1a2c15085a305e5363e2e185f09b1b173c1504d8b85ca36262ec82ac9b0f17dc3184c7999a631e2675c5c319d536162fd86309b0717ec27886309b0318942c34d7f8c5a161a6bec7350019114e04484528d0b09c4342804a9af707ac12c4d579aae13da6bcc6690dbd03960728d728d07017c341826c97a72f4c1364d778242012a151c2a30402074a0a6c2330299300e10f8c029aeb088c092804a9ae711dc2564d7185a2301417c82129adf0bec0834cff826233fa6b6c12f00a535ae10f8d4c9ad31bcc1248d678d0609aa6b2c5190891358e177820c9ac310ec01386f70782054423f84f69abf0b2c1064d5d8042010a6adc311033101de11480769a1f0e8c6874d5981da011a6abc6df0cd2016a0b4c16916c90506119814100a135560918bf283ef0aa40e941bd83ee06f40e94b7b89ae2dec02545558aaa15242df4d538a26354621084489a9f0bec10b4c01846230025a1c40b075d01de03b805507fa2d0a6a6c37f04e1352e259811701f514c620685309a9310343724d478a6611426a2c5330959350e2078c089a830e8c1eb86e29a7f18942c14d0d9a1a012a69ec4b7199b106466640d785aa035a2f3c0c70bcd11ae26685cd08d5313e0158c4e99c3105c1d64137826e338269dc433086a124a69cc4b70872141269bc3f101da12b269ac1f30d031a042f84d33837e075a698c45508cd34be013843b078134b61e884449a57108c2cf844685670d6c1594d29829602fa693c5c70be1053620d814d00ad3496212805c9a4719c45de4d2199da33d40dc4acf8a862b3a066c0cd0019347e23b84e29a3b109402f4cbd8b9232f2385c6950e15346e1fa84aa9a33107c2234d178ade345610681cd043133266648c789a27305c0224d11874632fc37180270131343e01386e29a1b2dec26a4d0b8966135a274c4b108420fea271c4e3080213a2684c2370431341e1e58cce9a0b1ae42224d0381d60a9405b4d0188020bec0868007043133fe05382fb021932d620e8cb499fb17142f74b9d80622e7267dc00d1786079416840db8186062c06d45ff8bfe102262dc3d718b533e60cf8063030133de1e5844499eb0da46034cf3804e10ec0364cf18b9a0b6c19182a099df17643008c07056e0dc447782ac87070d7c1c14ced82020c1a675c2dd0be22e8c1c14ce9884a111c669805c99cf103c22646ef8d7a1bba672c37b0c7133362968ccc99c718242c34cdf8a5e337a670c4bd09c1337e1ce86230c9933760a4805699b704bc5c34cd98916034a5c4c1291711335e1ce81ba99ab0e741474c2b8a32054c2128c2b0889334e33486c299a3022c5c24c2b98561ae2667c5190889333631184de8d7b1ab435e4cc589660fea341c65f0d05320e217815900bd31be2b182d098bf197c54d40018002011252dc4c30301147e52d841d0a3e04446418a5a98a3177466240ef81de02e25f0cc6f09ed20ee076883a969b18242c449ff8c02301a28fc51f13fe296c5a5c0731693107462f4b4380ee08a45f049ff93fe296c57ac41719850ace1598704959b13042044a9b8856016a28fc51f083a296a28fca9b1686147c5668a5b025e320a28fc51f169a33246288af50a3e323c5a6451f997e2d24215851f1696314433a8af499970fd40234cc98cc219cc5de4cb3825e32ca5a1ccc313ff2d0c00989fe8a3f296c25b851e998f0b2c0c04cc583a20ab2661c3e9184d330623d8cae997f00841d183e10dc532f616b85f09977009c65cc3a307be1b8a659c0531966015a65bc6d70c1932d6043823b00a932560ac851519291b5661d8c8f0cd21b52659c229014132c60a9805a995f0f5c1d64cad8452015a648c41708e60fa41d64c5d81aa0112349c1fd0d2503d607a8c9080f701ec62e4bb38966328c28a8671176531761278c5c99570c0410d4ca9896e1432653c1010435301612a8c04994b05d40bb82d09877145461d448f8266029c086445f891e117a329c6530e161832651c155194312d407d41718a5a137a012c023004a0b420b7c17102dd327e20a8c249937010464d8044993b054c218805a8ceb12cc0a9867501f5326e104809e993303ac60b4c9781de03841684c95991e065c649c67d0cc91c2607687089923037c1684c8f885e056402d4c8d814e11dc645c0ed01713226242845e984706fc6114c87842a08640f08c8586e2096263fc41d18fd01d603a8b8498a3314452d841d1907015c11b8a5a990310745ee4c7f846e015a627c563078930f62df853f8abe070c29f4bd98a5e2f6252dcc4f14b6316c61e4c7d88c212a2627c3f5189d31ee125821498f310bc0af805e98ef02dc2ef80b898eb18041834bd582d610f45ea4c73816e02e42ef82ac98e3188c2c34c6f87f61b62636c3a1082a1022635c4c7060a0432634c22b0b09155e20a855698cf16fc2af856e98c310bc63045578aae0eba25dc4bb097a301a632c22b0429302e07981ba8c5313142df461b8c52186c5678c0b0b7d2f861278be10429318e20c854b0a862b3c27284e10c362eb2630c15f00b53166118858498a3314462c841d010a317e11b805498bb08ac1048288987308c40df82051871)) (q (ReplayFast.packedGroup 6 0xc3c5a4489b852e0a54420883f0616210a187c30f113622960a382411781226e220809f1236028c00d88999c9e005c4b6430f929a0c3c3edc51912ea145c4bc84b71c910c3e4b482bf056a0e7c2208297052a0c3c47388e90fd20c5418988a51cde2372187c299052e0a5414d830f11ca1f6c190831f1136236c026809f0146006c006430f852a0c2c187830d11b222643e68e6f809a027c12980a29887152c6214e6d8cf2065a6f5c0a705fe37aa735c5dd0b7d39a600780131471396e03b8e5a9cc715341d84e5b9866396c03d8c1f1cc6399e4d38e65802a2792731c0171cb601ec730cc1f1cbf00644d04e5d98aa3924567c54b159d396e03b8c331cb50ec623d83e90761396e009800f183e39660088a409caf044c56b44e7880a139a72ac3cf13b1143e28584950a1d394e2a78574988305cc6204c71883208ac6384e51814e37aa0f9c2e103e52d9e0978b669c9f0e845e14dd7880a043a489c22b1bad2446489891105a139361278c6487f30fe427c4e4b948a0f2c5214e4988ee3332723c0f503de011a5cac5b11729347e09e862d1a3d391652d810c9c870d3c05d4da780420f746d34beb8a5602545f54e4196d215ca67bc41f19ed38fe0e1856499f733ec0f482d09833306461a4e3d9c52007c29d4e3b8456161a290c4b7027e1482677c3ef19dd120e2bc84829c73103c6344e378ab215ca5d7c52308662eba6a5c1531a9538d61f183c09c6707fc2a78c229c6318542df4c99872618943264043808632640234d5987ea3562717c399050d38b61048db29c5710f40b9806a9c5317ac2b94e27812a0fcc1048d5887b710cc1ed40838106388a712cb650ae9388e1f78d469c430fbc70fc52308a137fe14a8dfe9c3b0fbc2ba43db87b614c270dc24f0e1d38660ff8c229c2f0a5c14c821a95bb049408c8adc9a6b0b8469a4e15800601026fac02107893576074813f08ee37d468f4163844e0862096c5e90c95042e0b1812d05f6042a29cc3e31ab9025e29c809717f12eb620183ff089d11d623a8bac9b370aa46cd4e138c6e192a6cfc5151b3d38460a584e29c1f14dc3244d8b8a6e192a68fc52f1a3d06de074852f027e138c0db8d8b017d38360b7870e9c17124c2544e098a4a122c68d4e078226328a702c457092534a60768d289c0703b46b94e0183de379a672cbc70c9a192c2fe863919ca0de43874dff85ca0b425e6c4b7179937f615280be9bf704ec05b4df988fe054427b4be38a6e2f8a284c5ed0bd214226fbc0791b5937d66c480be807f01e400d80f1007d120e2328463090535861ef8d60991311c46444d2988ee34a26b8c155096a13e2644c0a9191102960528d709be7144c4ef43c789120f1a383c3f50e0d37c614d8295017537be28c8b3e81bf037c05280b89bdb03b42544deb826204326d5c3f51b5537a600d8de883ef06fc0fb4de9840a379e1fa8b909bcb00340528c0481a7037c05280d283ef08b40fb4c6f82aa379262ec1ef18b9191e1f18bbb18de0f0a247c5030c8d0806100848e83a7001c0e94d33845a34ca694c2a91a51379608a8bf29323379448583cd132137961e883cb120d076621d81d89bc312cc6f046d18da2136a6f1c0a50152124a6f0c11709a9303e0fc8c0e9a0303542544135846604d468080569bbf029c09780b89b37029c09880b697c312c428a8be09883130c6cd41378a5a04da247c2a703a50e5e1b6839e851f047c0cc4289897a123a129c01b178509466cd814e847310042c341d98bd617b401383c680df08e42a781ff1b5e076414a806e82d312cc25889d080df01fc622806f04a2094c6208397040e0a3a037c07f00da01bc144802302d1160e31685829bbb008c0ba848b014a03840694c438832310a6edc121187537661fe858681fb12d40aa80fc9baf093c10b4dd585360a5c08644478796111a68cc3cb1a31374e28c8dcb8b3e372a6e8c5330899373e20785849b9b131c3144c35843230d410a4d518a2e35426e5c4230891372620085889a670aa469944c59a0213126e3c43d00e137162ee82ac988305946204daf8bd615c25dcccaf0d711316053813109890fde1fb8bb88d170c4c3454675822e19d2683c41f1a0d2ece08b8bb299f317142f8429f86ee33e2148c291053d361611a8dae9a870d946c24cef886a350a19ec33d19dd322625f8c8899bb106c66e4d8b868e362a6e1cc0106e209640fc81d49b8310646384dbf837e153c6104dbd87ea15d2646c133191936ce0108db2995310e41d18ca89b770dac12c4d7f883235fa27bc4b109ed36e61d18433081e10226dbc59909f136d62c984f8977312c4289858d0b32354c5dc84f88dc70e8c3714d6f814e35ba290c52109c1131667f82fb0b0e161463584c5043217545bc4db387c22e421d9c47b076536c620f83cf077536be17c821680fb01f46d6c01b107536ae07a8044974b35945d28d769b53006c03c8bb09b4f10cc1e04453846e114a6d2c439081102ae055800c9b472d941474da18842144c2224d9d884236726cfc4b109ad35062078c37847230da5f4c3a517d12d365a684d697af0fa45eb4b43804e35022a9c3e70aa62d0a657c4b1084e1aca5c4c4c31711309e20a83e7184d30b620a8cae876710541d94137883604da082c1051859367628b844488e711cc6704d5782b210bc28a84b11aad366e053810e9b33) (q (ReplayFast.packedGroup 6 0x296e6ce8cd3191d280e6478cd31aa123f629b88fc92f310645ec438385b60e0a4bac3ef1a8906de23b81b686cb0d9442f4163837e058a069c01d01a525c61708d8e853f032414f4957806e255a4b6c4350dc9233620f88cd0dfd25a62618151021125861f08bb692631ae432f86fe8117022c09d8b72924f10bc3594911808e30a463981cb016d23f61cd8c0a8c8f008432348f9873a383a475c8f9122223ac47c88fd16962a7247ec23711f210745e08055010a2be449388f9196a2cbc47e851f0b3e108c6b286bb0ce6352c498489991321aea4a8c3f50ae525362a18c429297153c62a455787ae155a493ccdd169d23e6501892711f124f6304893b873a3132498c12f15a1249e20e800f14bd23e65018cc311f1245611f858491fb23f452f8c27168e004c2298a0291fb245447e491d8866246e20786e4922b005c488cc9f168d243e2998ce691fb003c50148f980262d1a475c01714bd1c36218870c88e70fbc67343f387ca11ca049c09307e6365a474c3350431239e5618b3702be2a4a472c37704b11ac6358870280bb359c02e44e1825e31fa099c4bd0266138236ac1210da9131e2638dea91bb130c1d18da491b304ec63f48cd8b3e197c44dc6b91ac922663398d4a90eb006c6e34677837e3792093c2a1024e19dc346438383120e0a437c86f0446088458a486f9652089458548658552075a431c06d06ee01aa42fc5fb05e5216609d80a08ddf00dc4c344218dde36c21e1c02708760f0a18ac421062a216442b892090b3108418a82971802216242dc29505362eaa42cc01512c5108633784208def0a5414d8dfa8843108414b8c010032004c47c4075883a01d22bfc0f1185d137624980fe8843215c01b8421058637dc49d8015121d108602c8870875f03c41fa8c2e862b00dc074842085870a5c600428987d230ba136c6b90cbe349201bc869006d040e31c864280772dac2b9403790ae0a5c6008037123a00544b0403790c6215c16082bf056a0b0c14b8037023e04540918911051224c201bc103083e00ec431837f05320a5c10d824304b60afc15a839f10de215c220803710b6027c0308e4f04da24842cf8bd3088d09b6437826d007500de081803b10c60dfc14c82970436090c433825b057e0ad41cf886f0afa15fc13688570076096c220859f10ca1fb40518037075e23ac1e589208207040c01d886306fe0a6414b821b048621bc42b8927023e09b6025865b0d0e167c13641038076218c1bf886704b60afc15a839f10ae110443881030d16028a081c43b07460a5c14a885b10b2217c37b857f062a102444d84dd0206053a438c299052e086c15f82c104b121be10e886690d308d4433c299052e0862431c8631cc62542431c857002e2452430c24919d12136439804d1099217616082bf05320a5c12c821290b70a5c14a885910be0c5c434485785320a5c684484f88f6338220bc417198120fe3388d4a8fb70afc16182970536041c52d8dd48e23317c32a403b807619be14c829704560862210c47b1be10c3e1878901079e260a187c3d10cdd00ee01d83a31786253401d868b11fa1c444bc8421061e1444013893d191e197c35c8d2d12da330c007841712351a2e1d182990536305201dc97100760f3c1e588fd12da11ec42d403b8e2225e44a68295053600ec47e868b12ea368442d80ed0d76118405b8bdb022230ea345c47710b500ee187884f0e2225e401d894d052a368400786bb12362f6c33988a512d2048c6cf8c3b062e118407e8bfd1295013e169830b05ea1a7a01dc30f08821a2c388803b014623f441f849f0a5a25d402784a1052a0a6c57b404f92f2253415f82c3052a252c0be87db022e05541e783d110ea25c44b6804f198120fe01d868b0882028c388830f107e12946f8483f91fa0a54670896d07a22ff43ed403b8e221a2c220883f0076215c42e896d178625e44a682bf05860a5400d8021127a06044b881590796233242ece4f19c2006c04f485b81da37c242bc29507460e843e48971079625b201dc03b1be120fe388868b061e118441f884f8a5a25d241fc94d109e044408b883f1295213e4bc894d109e1b5449e484f80e6006c44c891a907f0afc16182970536041c0c080631c2d1f6e4bc894d057e0b0c14a894b02fa055446647118a4a0c3a01bc03717851a2e187852d0a4a25d414a829710ae0c3c288894d057e0ad44bc868b09621c445fe891b024220fc098839f12d22164186831116f51c4614a849f08f6216c4b683cb07a225c447e86a780422eda345c979129a0afc1618295129605f40aa884e861f253415f82b5061e2364345839f0d4e146428b886712e91a9e15f82b5073e0c2448d894d052e0a54430885d0d4e21c42fc85cf0c1a1c4437e829510ba32f443746a78c4e0d344ba812110891a2e4a688d912360c3c14b82950fb625a443186a712ea1464090886110ba21141ad82d311ba21c41aa88530d161a7a46ec29510ba0b4c14b88610d3e236e2e782f48d4f253418787db10c625a414b82950996236c430885d11ba17e42e786a70d3d2376313887091b725a428b886792f2189c5e6486392d20a5c14a885f10b2218c28c89750c4e21a42fc85cf0c1e1c4437e8cbd10cd1f6e4a6830f052e0a543ed885f10b2218c18b851910d2188c4ba47db929a0c3c3ed8297052a2184185885c91b3) (ReplayFast.packedGroup 6 0xd0c19881ea859b171c2f741b183622992113c41100ad084e72884c70c5107ae0e08218839315d45b8856e8067027c01980708363395c57f41638e761c9c12f872281f30d8c07c402d82c60ba401682c5044d057618e8d90818f1db4006402d815e06c42d6836d06b207ac166802d05d2031c6c4864102ba178c05981c90b46084c2e285c710f222b445486a5039e1c6444286fd171d072645385c7116105760b180c70c82072405781b10b5a0db416482cd005a0a542e58bc702ba03b4051809908e710dc23944e7803601a20aec4e702ba21022e5c1b1015e0b340f585e28b8b17142e888aa818f0b34063864283971b5c305415d89c62122063c2e90c62314405781b10b5a0db41ac81eb059a058c01680b3109e031c4468873112e224c44885d102ba22046c986f90e2e361c27a849b111d05760e58b4f007220f2063c2e918a2031c45a85931165031e1ac884f0b96031c45b889f10fa22ec0ae888703962d3c01c884682bb17e4149815c818f213c06385931145031e2e583590526164c45e887f0bc221dc44481db05c2364c37c8691018e126c457487783962d3c01c8848909f22fc44a8593117118c601681eb042d072617481c9015e213a2f1c8bd1126164c45b421390ee228c45084f10c621c6437e8cfd171e22740e78882839303b40e4415d83b6178c1708d930df21a5438b869105ee05746c341c985d207ac0b1802d11ca08340e481cb0425239605782cd122e2394321491f8a3e27ec1e78b40922f0ba46408dc48e2b14542898aec89cf211441c84f11091138e2f787151a8506c62d6836d005a04446ca82e9005a07ac27181b10c82139c10b891198a210742c048e5894a15d2353c0ed0419139e5138c5518a210642c343fd87fa139a271c1110b5a0db40f5802d01660ba40748d9511ca289c35384e2900b24444028aff022a2b5a488cb451596045c57948e591ca0b3432148e582220ba4427cc811b112016091811d156504664e789ad02322802385ca3111d51a9e5e58d888b5b058c174822683d7058c174836b044d06860d0836d02f9058e0b182e9055a16b414a8b83071a37140168b650ae207ac0f3821a82c700b40b146818a9e37120f9c1db03e60b842e386808ca713d42f345fb8bd2190a166c5e906de37fa0f5c36b0bd607ac6ff41079c8a041a016c36905d200b4113c0e9073d02ae26984d1100900b61b4802d05d20ab42d68dff0382092c632402d85d20da4074839f037e089c0168c7b172900b6174836901d20e7c2fd802d183e0602016c0ab0a4a00b2055c2e906d203a41cf86531bfd00b61b480e905d20e7c2fd81050bd20b340df86a719ea393432181810af62f3c46e8403015603b401646a7873e089c61045fb8bf60ba41b480e9073e194e0df822718f517ee174836901d20e7c5ca8cf5015e2e1c2008c368827104c48b89330246247a209c4131302047c4ad4413824204944a743f38c0233d21b2c5fb0c1a1c2c1b243b183c2018c472404787e6327c0238ce081cb03c4665404787622ba407280f1027601441fa804718522e64488404387ea010a1d8c4131652330c1d88b2d01ca2df2209c3e90762104c59643ed82a6348c73643b18762147c0728e22876303941d889ef001e2d2452543b187622a440728dac876303943298b2907620f246158ac116ce292c00783ec8763194c59483b113de003c4278a4a8763194c59480e501da011c614820b040a11ec1d88dc50175010e34980428ca710943538b2b0ca6341a353c4250a3203943298d2d1b3227bc1e486a68ca7039435d86b90ce6197c00b8d4b14962b046b6840119b6054402d40e587e6039459583e101ca194c59540e587e6317c52580890a3e01cc548808515d203945968bdf16520f2c6838c2b0d72296c560865f11d604bc05389691535194e1f98c5f149601cc548808515d2022428f80e5165a00846488045040a082c65f88eb12ce3054329496782b212c421285190cc21aec36c805f1b6a3592329c3f318be292c0428ae901ca2cb425880890a3e14645ef8b2912d6259c5ed84e909aa135c2bc857708ca118c3294c1587e6317c525808515d203945968111022e30546394c9181da0fca62fcbdf1a1130560538ac097bf327c1f9c9ef196e3054674884e81cb03945948d251922292a072cd2514962f7c6928a4b18be01cc54883f301ca147a1f9cd25149602244f783f300262ca269cc4370dc9349660e8d0881cb03944754d09802e2ca2674c3e9182b317c59440e5982a0fd459583cb14b603945744c1580b2110460a89ef004233a441d8b47013d305668488eb182a330a684c3d114b62ba429783df01d235ca674c3df01cb14bc0724ce19652330e00b8a4a998310cc4874cb7801e292a62fc01313dd311e0398054988705643864c3b8396184a60ac41d08720e8c25b8408981732245cd4bd9881e161a375c1e104b11b8e31184e282ff147425b84890dc61bac69c802902fd2f4e2e48cbd179b32dc37d4b9b8b0a161c2a585431c612dee3028c3496e7032427f817c969f0b1415b820c968f08dc66e4b2f891203a429383df0955148623b8520826f11dc09b45b78b6e16e424982cb0ac9184e1738d888c2318442d1861287130a5417382d0870b0de462342af87120abc1c24af983660e7a57bc43708992b46182821a953b172452fcb9b1979)))) (q (q (ReplayFast.packedGroup 6 0xb9c628404192660ffc2c3820f0e7e15ac02080dc8b070ffc2c14291874e0e9414a8e6a84e72abc3d240dd84e61cb2020c933038e0a44175871506d61cfc1ff80050b02161c2b6873d008203743948ae906120ccc5e985f90e552ba61b5800517620e7a148c73f038a292c0e681cf0e7a1c94394832905212b062f4864494970ffc2c04a2f922e1cea499c7270e762ba4350c3a7074624ca067c3a50746033c24945df85c617c22b5c5cf0b861f4a24ec3711801123e0f08dba832b002c00280090e5a35f40ca871c85e717e41ad831105e509ce39e872b05ba17c41ad83110d4107ee1d283a3019e124c292848e838f071c0fd849d0ad615a439c873b0b221c9c13983628ad70e9c1d185650add12760e3873f0e7a170c2f786fb0dae1cec2b6856b0e6e1ce42c88727122e09cc13c87250c9a28bc292846786ea1caa13ac3a70746076c0ee872716d21ce20e3c73f074e0e8c39d81c704ea1d042c98727051b2da448b42758e461cec39e89710e0a1bc437d8689074e0e941d1863f0e5a0a344558b6b0e5615cc2b88b93094a127c2ee871d0e6233c439441c78e7e1c8c39e89710b86096c0058005001235f4326864307260e6424e871d14961cbc5608d35038a09d42b38737038e1ca415685df0e62133423342758c9a09d4393873b15d3164439c427587fe09d42c34ac1874e0e8c0ed81dd0e4e2dac39c4a4b8e7a1c8c12d83c9173a292c0ed8726893b1cfc0058009000a35f4391873b0e7a25c437d8ba70b861274397844312e21c04376825b0b411276251849d0e621ccc2668d3089df13bc40c4ab38b2220aa3ddc58f0f752abe19183110f89013e3f0804f0fa522ae16c835b062222aa366c35b06220e02318c79106461e522d6c36f0b590c762e982a0833b0674318422f845e1b3207cc31d01f10ec613d83b091b70c5c46d453b9c5214ea54ec00b15230a0c10a4a4b874e0e8c01d4a3782be194a518c3d1141906b651881ad03661c7a518c00b000a00243b881a91af916b620382c906d216b20d1c37b03462dca511c23316dd27fe1db882493df0ffc029828300ad270600480b7094202f24c0c00b046a0862198c3310431181e20383a505920dbc1b4860717692416002890492e715f42a583a700160e944b5cb93043125a618a898692bf17a42fe8be892b713343b8486f90de295c526821f1481253e1d08a09126f0e841d18b57079e2d4a3f4c00519351e063f48787032a1e02499c1e30ac9245e39c858f0e8124561fa80a29223184c17389108f4b1f1c18b87d686370c6c18683110f550c6e3d2831b0fe10c4e48a87a506261f1a48ac30d06161e823f4c18b03121fa2472c8bf0f421f5418d87c4917f22fc3d183290fc522fe18983170f55225e28c8896913322646b248bd87fe153c48a48bb8e5a1cfc1918728888f167c22348b98fb20c2c3e448b7804238d245acc9317e5119e37d86d7174e119c30548b397462282458c36b04fa22b2457c2e3153922b60d78be4854706fc11682a28cd70bd4157462988aa18a433584688e2b09e438a48ab84ce0e02350c6a10df122a608083730681229e1a88c3a91470b8c5d041a7834e2f9213fc2eb04fe0e7a450c35d0701227e1728343073d0e5e16e8387174633e2012c02500e10b5616a8d8c82f305e41cb43ad882a0eb2274c4b1084a14644b384e90b1a162c02f889d9af213e244bc425113211220d0c0c90341225630a85808d0b0dfc08f8684912717b4255489198f2354a0bfcd0f02fd223e2a78d328b0708d42c3423d847a160a446c39518990a26074847b051122264bc8acf18a9221e2f684a6910b08d46bf43bf8bda17ac1df4881846a14344408582856f0e543128c4c83030aec15b8180824f133c093457b8af61022441ce4301712206202894c90f30da41b5821a8c3b0ffc120861d0b0d21de11b8b9a86770cec10c487183d61fba315c6150c3e2fa230ec61d0c562fa2432c1c104aa0852431cb4f146d213e11b841d0b1232044778c0104ae04bc1a04849883a32ca205c41f079e333a1d5c40b075521065ed883d99c6135a38dc23b17811c6660c85868e2f107420440f98bf203e238ac2eb03c20832389c93703b22552328c40f0a9619442c346fd85f608640e182128d9b3004477841d1902153c1b883410b111b1e0df854f10c91a9e0f282588d4b218c0be468d846e0852329c68d155e1a9c559865317ae288a329c6a50ca51a9e352801313811a963468c39155d01762cf805c8d1b00444e08c9f00322aca329c00f138108e667f82350471194630e85be8b4f063c67540338066028a2d1c45508d1119e2d185a708cd0d9e27a83670ca6361c366871a81bb0a54016834305960b3c06e8be48c630404068c06302f5033606880cc81af030c0c580d68c53031406c4341868227fa307c5cd05421a3432886c70e26119c2d3860e8bc710cc1ee844c858719bc16145d187e2387a2dac43518110d1e24f864c85870d1c161895e868f0d1c18a897300fa21c21a3c3470582071415a820d07de330416085b50a75172e28a84f686b30a5c14a839506ad0d1e18a897280bb10ac124805c83d70b5c54e402d805a0d1c1ac85fb06860cc40f58dff06d636122e2caf10e2a2bba2d6c60717d10d8e1ff858683eb25c417081f486b300b41c5839305d20d646ff82a90d4e12947144359805a) (ReplayFast.packedGroup 6 0x15720f9c30902c5076e17987c4832b1f4c3e883a707461e442b9826716d606543d641c98bd20a443018980832b170c16e88b30be1064e2f487d50522180c0c98981032a0d8c62882e70ae506562f482910fe2180c3f1882f074e0e8c5b585650d421f0415c826118a20a1c18d8046832717a414886030fc617744178833074e0e8c172819306120ab462881c5039e1eac3cf85730632098c5b587790f8202d40f9880c832720bc05983ff080618fc410844d08860da428f416385ba170c5e685f0824f17544af40b38166014c32581270166014c3264127824e02cc029812d0c55049e05987e50ffa0e9c1d182c304c209943d987a716d615f42b740b3816618f4064c8030ffa03241d383a30b1e2da43fd40c990061ff42c987b2818f031c02040b3808202cc063c27d02c502ce05980c90f66049c063418f83c215ca093c3ff1302083c2c340c790021ffc1d183a716d6170c1b78041115a1d342ef86f90d2a031c1cf82eb0ae5032640080b30ffe170c1b78041019222b43a685df0df21a54063839f05d603e60938572818f0104203800b000a00240d281a90f06031c08480f916de1f62093c3a707460ae42b240c981661ffc1ff836f072a03243a681270b0d032640080b30ffe1ff4201805307fe11341b780c90f2e097c0ed801303e90636051861d17c9058e54e8040824f0c2444f88af0f910326020828507fe00e40d78be5014609042c340b38c86014e02987ff0166200c09382dd05c60b5c3f2874d0f921904250802d10021fcc06580c90fea0d9c3c141278ffe1ff44018041024e1f9414281b30c820bac40085c30bee17c437d86d70b261ecc1b5839f06121832093c7ff0ffa200c1be86450be61be438286950de2049c18481630fb20a5c300818f031a1f220c7c1630fb2200c18f87a7041e1ecc350859b0ff506361d383a50bb20b9c6c485bf039e0b3c16481c882c70c2c18687c9114e1e9a093c3610702098413287b30f4e083c42f87d88167014c3ff863b0c7e20043f285c305ba17c437d87050d121bc409380b305ce0bbc3e4874d06460b52093c04104b60a0413d87a70f660c9445040b380a6010405980390ffe1ff431f87e505ba18ec40085c3074e0e942f887050de203742a7854b041a2e4c0f087d90f66098436640b380a618fc31d80b30fe603743ff863b1002170c31f87e505ba17c437d86d7074e0e942ed8b930fb217e4188860c81671d343f288010ffe11846c186fb0d1233c43e480b301bb1a842b740b38012073c6e2888306c5014e3ff85750ffa1e5c02987e50c8218fc40088030b8625c42fb86fb0dae164c3d9853306d6010413e88010c1a200402081b307fe002c0028009061222b457c804505ca028c3e4832b0b0e013406340538f2e1ff413382c300a62004714862a815f002c002800909421d340c78189018e1e0c05a88a91171014e1be82e10ffa0e9c1d2860912e22b0432286fb0e0a1a2437888ab0fb2180c5c982910bb61f243f9832306390106057855900a6010431d8a2e815f1cec39c8053008218ec1d383a30e82164c5b4872680a7014c311804080a702bc0058009000a35f40b18041175a04b406e81630e5a02cc02083ff00aa014c1aa81950616049a06ec729052a17640c640b382c61cb439e82dd008232f438286f116da1a7c390872b11521c7c0c98321055d02be0b1872d02c604b45d680b3008203741aa80af024f147c18a862a815f02cc06e80af030a049c0ca80410e5622a42be87210e6e0d7c1cb873c832b1cac39d820f04c21c9a093c163025a0104185862b052a1ca206ec163025a010406e82c30c5502be057873c81bb1c94132873a815f03740b18041015e049c0c6c95f0c9502be0598163032a02c405787350e5a010416e818d0e621ca469387210b8e1bec45486890e560c2c15040dd8c3e0102059c009016631dc0b180b3032a06ec0938041080e100c4af87350e3e1d042eb80dd179e25722ebc3a7074a186431885be824f2eb44ab40b38166058c005800500121cb438f8d7d0326049c5d6885b12ad049e0058009000a35f409381630e5a1c7c0c98041080e0e9c1d284030c32257c5e7874101ba03a44ae41278c420102059c1630082101c005800500121cbc07b8dd518d61cb438f8d7d032602cc39482d306421ccc2e085d7024e1cc2399c00b001200146be8041080e0e9c1d2840312be16fc3a08bcf01ba23aa059c00b001200146be8041080e0e9c1d2840301661764398895f0b7e133c3a08bcf01ba2662397c0e9144e1c7a391c00918191c760048baa8e2b0af4164839e8c63101c00486010c2e0434513428d8bae257a0b1c0410c7a1cec3a085930e4e1cec1d383a3051903760b180dc88cf119c559883088cf164c2cd882484eb0afc1cf416389d613b40678732808301040b187230e7e1cec39682d90c8a193439e85250be61c1437888ab08cd058e1ff816304ea0da61a1858684eb058c17281c787fe1604628858682c71cf439481eb038e0104391873b04c61c940b187290e7e0c5c107872a838f071c525873f0e761cf4394856b04ea1c7438a83090c6222ec18b81a706d21caa38ac73d03d61ca213ac0410e4609d43948b9d0e5e159c0f587290e7e0e9c1d283170e56152c5c989168c631cfc394832b0e3d160e318879e81bb13c4390404187fe16042c385830082)) (q (ReplayFast.packedGroup 6 0x31446d7862a84c309840278009094a099e24f80b884c3097c1a9829507fe18ac2c282bd0d01097e02781fb894a002424f80ba824f128c05b403d87fe00f412d82c3024e31a201ec5e9009e01041ff81fb007a15b42c2862b056a0b0418a8909041a08fc007892c83f70e8c2f483a712e615c45b58e170c5506b6020875f035a13c43bd41f3880e100c319850483d7002c4b5419d905e1fc4133879e8327153c44a41919c92053a02bc33300ad013e1ff8193009e161a06dc7610ed6099c3ba404f809e38a40c9819c81670b2415f862a809f097c10580410072036c0c880d7009e0e941d180b30c8607ac0fd85250bb60b1c70540b383e6064406b825f04163714020803901b602cc320889304ba09d4315425d84ba0102059c0d703e6188c30483ff08061b940c8825f041637140208039009e036c0c980b30746192c28888670c5617b425484611382044413984db04c21b4c18986bf008e372c28f4273932e0f2c4c9426182220e8c26d86cf0ce2005c00c8e4b01ce04bc4a4425f83e6036c0c8804f016601041d18b4f03f6097c3258533132218ac15a82c10419097e309804110c609760d4871c83f7191432182eb15f107ce2a780d683d70104322864315f2072615f85ac833b219c31540db84b60b0c1ff81930b0e18ac005804101b638a20c9c0d70afa064a0cac7990fce09743da41938322013c020800b0c8a190c0d9819310f209fa0c9c0410322013c32286430506064c1d1853a83270ae41628af88323013c31286450c860d8c1a4804103660e4c1c5889f1381057638180c50c9e0362080c0dd104613bc3c740dd81ba1e1c276878481bb13c427a880e80af0cd402b40d781ba15d2027c04f01ba013c2ba40d18d2615d2027c04f01ae034431e87ec81a3013c093829701ae1f7c2f485fd05221f441ff840306160c54068863b0899035e0278127058617a42fe829107fe100c06b82650c76113418a81010afa1e82080c29701a20c2c2be87a281af040406b804f024e0a5c2f485fd05221f1c3eb85c905ae32f437d8689054215f418941018c7a013a06bc04f0166049c14b87e10bd217f414887d3105a0ffc201863b0c7a113440f87ef08860c2c068c6250a3d013e0208407074e0e940ae829d01ae18fc0c88309009e040441687ef1066202c16985db17261f841ab81ab09421d6429288db0706064c728878b01a21efa080c19106120402027c1910612057406b863f10e205740c885d306120b4c0278a5f1059013e0ae80d70322065418481c903d60b4c2e98309009e1d6417a804103260e043df835f0f1613fc14f404f85a6174c14e804119e21a24307866b009e1a8c269818903261ddc3c587bf09fe06720e4c15d01ae18fc0c881950082096c130826704ca07243d487bf0f3a07840e681f50eb207cc5cb8cf083eb00e46b141f388c20c243ac83830f1607ec25441c9861207aa0cac30903d620ca0c9c26111410646059815d01ae18fc1d383a506c6064441788330fe20b5c0f58cbd06160c8437c87050fc61de45c686f10c062e4c1078ced0bb61f043c6880d04c20d741c381890eb6064c2f3849b102d064e2758374832318fc14e81910fde0c8c29983a30082002428f83cb07a227f40c9880b002e12845f38a58832700242308ba88323173c14e8041000a100c0f58323065609cc3b58603041e33b40d5804d00e21ec4299809f0136096c140802f0d1e160a080c1eb02b9036e13d821481af057405983ff0806113432680db105e20cc41084430b920b5c65e86fb0e061a24327819510420dbc020800b0a3e06443d588bf064e180c67a8779020208543c688b101ae1d6a0c8c29d0082002414188ad016e03e60208283115a001412f40db8c9a0dbc20183ff089a0574020800501b6207c16b8cbd0df61a2407c8363050622b46c6832b0ee206b40fa40f9997a1bec34482d70b9e065206dc15d0b9e064441682d70be61bec3448195032220b40ae82d70be61c0c327864d07fe064c2c380b307a20dbc0208283115a1d5c06d8789034a0e7c13f80f8832319341b7840307fe11340ae80b30082001422181c90322147c195831706521ddc3f087a903520134301820f050609fc0518ced006601120c8c4430c9a101c1ff83a3072a0d8c1a484e50eee13445ae8b07079a064450880ed0eb107260ae85cf016632f437d868905ae110c381864f0326065618482a0832719341b7840307fe11340ae8041000a147c19583170652064c14188ad032a097c3b44195874e0e945c985db0959064e020800b117e1d8c3018ced042a1df445880d70e8d057605983ff0806064c0ca836f0c7e11340e487d10ad61f343e984430bde1bec38186d70dc205742c38041000a0a0c456874903e61d9c12fc1a903eb013413f8045014507ce26881910a3505761b1834906661d9c3e284d102b907261ff819506d20b946288362832b07240ca81f30f8d076e1d181da832b07240f987d3039206540f9c3a306c6076e62882b905ce14ea0cac193039217a41d28363032a09cc14b8603176906563e882dd0b8617c437c869500820654140804704c21eb410781da8393064c0e487c70fa202cc3e9856b05ba17c438286f10df61b5c38086ed0df21b9c18483a7074a06542b487cf03e616942fc87c51726176c3e5861109a61d9c19f87a104ca0e042d082b10796) (q (ReplayFast.packedGroup 6 0x11f405880d703ba09fc5f480af09421ffc3a680c905c60e9c1d285fd0c7e2e4c40087e50fb2170c1ad83110be2169c37d876d0d1202d46c687c8819302c406440af84fe035c0ee862b01621fdc13f80d703ba2fa4057803d00820e8440084d10eda057409e85190a262c040d48c4c827b09fc05880d703ba2fa40ae83a1015e1fdc40084d10eda02d401e804116b2145457e81a9025204f43f2864916de2abc28f415d8c66190a06bc3ff08063742057c0b104fe00f41d085bb0bea035c29b852d09421ffc57f874d015e20042e185df03961bea057c03d074e0e841d286410c321f940578b4481af16ec05887fd04fe00f41ff83a10806113423b8b570c5602de01e83a10b3e2cd40d9864c816309fc0ae80b108fa0e8401e83a30a6e2bec2968b5313062fa41d280b70a4a2d5425884a10a22118402083ff00122e6c0c9821d1a1a298402688a504762704639891116621c8c06d40b7807a0e841d181231682045c2638ad28163035c1d1803d074205741ff84030dca2d444c1827f08c2101c1d383a517d202dc57d80b109560634319850f0c86192c0a886090c32185c1be8b4116a6048c28c86d1033106361d0803d07462bec0208407074a00142018009019e124c5aa82bb058e145c3a987870f0205640aa8a9f15a601c408782ff04fa0e7a058c3a102ba00f41d180b715f6260c13f8be907fe100c3728b510082125c05881f30d422d5428b881d1036167c2c88b3104f61ee205bc0e9007a0e8c1d0815d130609fc5f483ff08061b940208407074e0e9400484ab016e097430c828d0c02185c48f864b16a60df40d481a5021a142c5698b55023a06b205bc03d07460e840ae8983016d05761ff840302ba1284226803d0742063405886ef120a0a0a058c5750bb615cc1ff8403094211341d1849704fe0e9c5f481f30a762da41628c4901da01040d7849717d207cc0058005080602c40ed807115a206820edc041014227bc04d418d87fe100c0ae84a1089a09fc02083a500720a0c5cd862b050219342c08607035e06320aec15d01af176c06b415d87fe100c0ae844d03b60a0c255827f0c56097613f83ff080611341418be907460e9c1d2864d0c862e4c31980d70b6e09742b94283807a0e841d1830f130d0976020828505d6002c1d283a309260b2c68a41db87fe100c0ae844d007a0e844b480b784fe11f45f48005008a0ffc1d28bbb041218545cd864d0b5a02dc12e8395038d02de004839f113e0d2405b415d874200f4292853302ba2d6424a800503b600bc5c886a1050620543a882e30be61ac41ea4283876e1204413829f0ea9076e01e8533074205742928b59084e14b45ab84b10a6e2bf424a8511140e0a0c0ed8e5b1542056464786650cd21b6c27c858b0d6d076e06b803d074214cc29b86ef04fe01041ff83a501462e6c30e804d03b62702141c757050600c4350879a82bb00f41d085370a5a149424a83cf02ba282450589d9052626e472d89f10b3e204c416875709020a7e1718b9f0be50a4e501828782b213a20aec03d074214cc29b86ef04fe11f45f48495000a2e4435083cf0506057440a875105c617cc381864f01b20304061878500820ec43db8593103218d4349415d879e0edc413875505c605742f9427f807a0e8400283a30bda17ac4c281eb04fe224c2998989079e240c5c8820912de167c141c9ff102509fe1d081eb074600f44c283ff08061284076844d04c3240c1e7898883d71ff42f585e90ff6163c40141dd807a0e844b440c7905216443e0403d807a0982027c41f19ee1af41dd403d83ba00f40638347009d077601e80c715820e9c1d2804f0ada159c3268645094a1264374827f0bba0a445c985f50c6607ac14182870fde1e744168759102a1f8441382d9018a0a4c455835b03ba2dd2143c04f0ada031c14387950f260c440b142878b86074402784a50082101c0048d930df61b5c305860d09960c246e280b9009a06ac12881811cb60422141c6e9007a031c3f8880d0eb61e7c419881710521f8c16e85c70bbe03140ee8293056507ae1d3803d018e19141d2827f0bba07aa13fc03d009e031c32684a504eb002405d40c7809e010406381a9007a0d8c141804d021301041ff84030dca2452063c0c70212013c251803d0c860e9c00583a5001209842ed8b93016e1c8c1398c51043109ce1a1836284c300f45254109818e127c02741018c662ed2063c0c702120dbc13080b380820024059810084c3031c084836f0082002c00481af115a09841398331017909ce02081af018e04241b788ad04c2002c47442618012227c1a480bc815702ac4068779099e2082055c0ab12b61dba0d9c04107fe0a0c2c34101801202ec0808bee8213013c1fa8109008200f4027844b07fe161c14181b3046e028a12fc2bb17ed015e1ff8056821300f4321410180120d12059c1a9017100f601e83ef009d00f612f803d0c9604041a680410352098412d871501660424315426182020d3402081a90586031c38a862a8203040412f803d0082192c311862501660424315871513de09f420987650ef6164c3ba4109856a0b0c12d839e820331fc311825f007a010420384030212189432581a50a16216c31585ed0bd60404385877b0eea163c3b941098082101c0048ae10211097e12f829504c20af4315426184be09841a888a7052a) (ReplayFast.packedGroup 6 0x20ac312864100ae018e05a862a80af00f402084070742100c2f68bcf0e2a263c0d280dc80a70ffc029858100ae002400283a7074a152c2b38b93104e20a43e787dd0bf20c5c5e94053800a014c252864280a7014c02bc2e500ad014e0028275093e190a019c34b073d002601983ff0b0e00cc02983ff074e0e942c085dd015e0a442fa80ab038e0b943228b93001220bc3f687df062202da004c041006600f402980ab038e0b941ff858103a202bc14885f5074202e40048b150166013400a8a56801302e402983ff0066160405782910156071c17286450c660e9c2ee83a5172601043268407001203040d580c9021e060403185590b22031c3d783110f610326020803300a602ac0e382e50c9a0e9c1ff85810bba0e943228b93017203040d5804d080e0642060c76b0ed20c443bc40b980a600cc05581c705ca001432682e90012044413340ab80a600cc002800906860d3c32684a5015602e205bc033105a20bc0b187ec816700cc3bb876b02c61de2057c2bd1582015e13981c68067014c14a85590c4a18ac15e8d890a9e00cc453857080a7015c05980530ab2010430f8625016a18ac4af812d015e02c205ac03d07fe0e8420186e512d102ce0fd8004815f06a413e871480af014c1b183ff0b020014004854b00ae02ec252864d03660d240e481a680af015c055c49f0009015e020804d000a19340d981a90211014e0028009024e02f201dc005007a01041d08989089604b2019c3ff0b0900c601e8625074225f44bf862a805b14b4701400b833e03fa002c03d00820e841d2800508060e8c05780530066035c29285370a5a00b423f849b0926033c0608031001601c402b80b3015627643f48087007502ae02980d7007a00cc29285370a5a00b423f80af093600c405587010d5e100c0678005001601c402b80b307a601041d080b516b62a9450587e9010e233459b40b580a6035c01e80330a4a14dc296802d08fe100c0678005001601c4057849b006202ac02b80b30df217841d283a30926030402083a1016a262c5048aa30fd2056404387450efe2cd41718245048e1a4205ac05301ae00f401985250a6e14b4016847f0936100c0678005001601c402b80b30bda02d41ff83a1074a355c4dc88770fd102ce01e83a1074624dc1e78b5515f6355c54f4057807a0e845ab8afd16b2355c550400b806600b41d283a30a4a124c16582bb01ae14dc020805704f6002c01780a3117a0832055c2cd0be60b8c3a7400b815e014c06b803d006614dc016849b074a0e8c2928493018200c402b804104f600ec067852d074202cc3ab874f0e8a171c16686fb0dae02dc3a581870e86002c064804d025e1d1c13280ab00e6239a064c04104f6101c05182510192083c3a340c9807a0e84002870710dd002e00480bb0016220c19d40b78c8218fc12f875b0eba0c242fb860c816700cc01683a50746149424980c1053e00c201dc03d07420e8c57d8afd00760f3c40487571146360a02bc3a5074600cc292802d09260116165853a80630e941d180330a4a00b424982cb019e126c06b8537015e1e2c018853b0eb220b4163804104f600ec0c480b30fdd00ee01e83a115fa167c5754031806600b424d87590a4a033c3c5882d0f7e00c40c487ef0c7e164c41a403180a6035c01e80330a6e149401680cf0f16126c3ac8403000a01c4018803b015e0e845808a7f0fd2057c6ef8652807700f402083a10746028414287ef03122bec72a8afc806300cc029802d09361d6401e8525019e1e2c29b83a1000a01143ce803113b2282c0ac89b8805b00cc01e802d0c7e18ec05784a901ae14b429b852500a6010400580050806015c4a780b7007603242ba80cb01b6013404d8071194e068a06dc5370082101c1d383a5000a100c0048229013601c40d1810d172617744e040cb8082028c055804d033a065426980da8193010420380050806002414080a30142013403881a306ea043201dc0b7005a02bc2548041074e0e8c5b5803b04ee15cc2b781cd03e902de019802d0c760d8a055c03d07420e8c4f88b33079e2cc2016c0af095203b401680d7016a014c315803d07420e8c1308984805b02bc25480d7006614dc29280410c8a015c05b828501460284020800508060024070802d017a2ff405581a1116201c205bc3a301ae015c05784a90c8a00cc29b83a7001600242b9853b16d20b2c162802d017a02ac07c8214815701041c981470145015e0578dec806700f4057840707fe221c201844d016a18ac0b8805300820e841d280050746129c256864d0c861bd406582ed035e00b431b85030c660b44019894f015600ec038809b025e051c0268cf511ca247a01dc3a707462dac0c74033815e0ffc201844d110e02d43158643074a0e8c25386f50c6e12b4326850300820e9c01c803b080601040d782ed001602dc1c9803300ae086a05bc04100162a441cf40b580a602bc01e83a1050615fc37740b188ce1ef423387bb0f85014e05783ff074a100c1d187f303d602c43ff85c700a611340ee8be9094e02d437a895f0c0213ac40184e30fb102d63fb87fd01ae02bc3f9803d080e0ffc1d0880102e2133405b8b5681631ffc2e085ef0df62e9c38086dd0b8202bc3f9803d001211a42d484550fea02d4400846b0fee126c05d85dd016102d62e0803d0baa02c62a087f8815f))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec58541a7871a384a0d2c27b0a75030e09a89fa8173030c06d80c3034a02e40d681a70022068a0d6c1a5018602e400c819c8173107411d805d006e2bd403b81ad035e240c5cd89b9083a110445288491912272440280b9141506be1e7801108822a2c6158849157106b61e58013003211044da8c2b1092270a0d2c0c3034a32d45238c9f003229920d2c0c3034a291c0d5c0111359069602e8037034a396c20e823b15ea26345048aa3079e2e6c6448a5b16b5069600c81a1802627aa075c01b014e00340e0823501f204c406f82d101d637f207ac5251089030e061805d0342327c07a8a41193e29342cf8a65083e146422486bb0d721ad436086870ce62f6c4668a1b0036248c01b8de703de35ac52b823501f21a4c6ee8a670962189411c8a29022e05546f080fd1b3e13e42e6836481eb327c02e803701ea06946e98b4b152625bc20e88a5008e048c11b84e117362b0c64480b9166d069664f8b35163a167c5a58aa30dfe09243338687180622945a240f5993e00dc35d86b90ce6197c0d281ab12de2d2c5498d4b191e2efc54d8ac3166e090c0a882370d1a085c003800303820c046d5869301ea33620d5c51917b610741fa8c9f006e2d2c466893f046e31fc0888b9b0b0e18246cf84db154a11842928485094d069635c865f166a1bfc5a58aa28343030c0d08441014606947318a4c834b06941e781a79cc6269a0d2c1a30022269c1f4859f10d5068e7318a408343017457a81a10a32068c2058dcb13e1068e57a81a1034627c40088b0a8347017401b81a70022069435d8bdb0a32107400882370346161c50586091b3e044463f41a78d762f6c28c841d114a2c54091823709c2161c55c86091a15069646689b88347240c21e810f021212bc26184bf13922ed408b8b4c83432c740088a08833b004c4d041958246045c4e3418f81422d22061c3cb083e017401b819d00320fd40c785191a0e013c35d86b917b61aac1dc847f0186246451f80cf01da285c00d8de7177607f463e8de1144a029c0b780d30d2630141808dd700e1030e1e58b4b01862a1c61584e1156d030e4528d070d8619fc35d867317b6179428c841f0ab6033c49c8a8902460dfc6aa819b0186138453a84b3198a328c0ca419f8c12367a0c7c41f148e2c440c7841d019e111c54786c1188e2fd4343821d048207bc6a68b16833b0f2c20f805d002600644f089a111ee23ec4f58447114a146435d86b90d86278c0278bdb0d5619fc091837f1aaa156c1dc819b018613844e184b318de33140cac48309a9064e2598840832310745bb418f8b3e2c420c6c2fd0431049e09384c8831313f4280864a830f07bc6ac4005800a22020c0c0050af5033600280cc82e3001438b4163800a19da0afc005129905760028252827b00145e14127800a17fa087c00515990436002850c82130014204400d800a003202ece6300b903e617c8257042d03861028de9013e356206bc3f510d502ae00c8a3880bb02ac06b805d1872276202ec01701ae02ac02e8c39133d0376002801b037e08c447782010ced036e10483f51c7a2e4206bc05d01b6006406b40db9466005c57240d7802a28e205aca270d51021e2cf886080bb2d2402e8c3300ba021c05589d9016202d202ecb4700b9033e2cf80ce80bb229402e40cf92623462065c12f014e03b45dd8c7280bb138402e40c99a461ae2063c4bf176902e6259851301673184420866080bb02cc22080a100ba1074612405d816600dc11b8c7f01720174060cae300322baa02ec037016608dc20e865300ba25545818a810492167c4488c0b1609017601b80b3046e31fc05c842300ba030205cc00511de30040df820106e2301c12c85b1059606f40568cfa80bb00140598423046e02e4063871700ba090c06483710432000c06540c984b2079460c8dd880bb02cc21180b90ca612cc11b868d042e000c5b7805d14fe03241e584470d760fec1fa859911bd032e02e80c994fe167c22386c10d0e380413540c7818e000c05c80c900bb380402e40c994fe006453d40c796f6086205cc0c70192087c05c8ae4819302e457940c794fa087c53d40c584320ddc35340c195fe2a1405cc6ff19a6111a05bc4b10a26135a059cb49015601cc05980b515ea276205ac01913a502ce03988f5006e019600288ef180206fc427806500c21c5c006860508ba1552057c149195902ae00880ab186602bc059800f147100966528024816702cc71980aa816702bc00b8a32815f02ac05780b1883a30da055ce631cd22bd4008802f088202ac0508b7f015f004c57240ab80262b94031c54f109d010625680410955015e163849280a701e427340418bb62ffa01ec42b0ce900ee6698c42806300140f381ed0019002610d83390429001600283ff006200242b38580801300c4029864d0012209c02987eb05ba00f401888290b86001424c88110be21bec5d385a3093e201a018c053001200c403187eb00760a5414b87cf06161f7201dc00900c600ec40d803d0c3e101c1d084030c56257c2f68bcf10562044276898e80770024031882700a61fac16e803d0c4600141e4804107420e8c28884a50896127c31d88250eaa25a4403882b0c5617b44c2803b131a2044214858b018a1b246578d0480a7014c02b80638bd6018a02bc0530c7a010402b827d0161015e029863d0012) (ReplayFast.packedGroup 6 0x215c0324279897e117a13bc3b500b909d613c848e84e70cdc1f9426b88ee3842133c5430ca1098620c861a800b21a4002425d96ba28c45a94253871e0e6c0788d12819b03342494247859216c46038c0083a7171428b8dee815b02b40e9423988fa02fa108c0e518ae19120ebc1bf0462075a0cec51f15ba0674537420b8a2e2772103c23b025d015620e8bc110b20152097c12f1781080e28c8df280d71a940354201993e2cc20ffc67b0ce603ea0fcc02112c107ae2708ada83bb0dfc14741db884a2ce444c8ac483ab0ae41cf41cf87d611bc1d640d382ce034a0c6c235031906c608e8bbc8347081c717419d823a28b20b5c159146d04de6bb801715f9049600d8de71bba1a4a067c6931b5501be67f86fd098e130c23e85af0556132405381310179013e053800c806f1074623402582d606740e780cf004a04dc5044025804a033c09b803700de27c201bc04f006e033c09b81a3076a049408d812113f627240d8805c834704dc0678037009e23bc1188243177e198432b804b04461b1c4fd4025839e04dc01280cf1372307c0274025819e00dc09b8025001e2822012c137006e068c01280cf024a003c4fd41cf801e00da012c037001e04dc0d180cf006e26e44f88a0913f6088c025865b0cae1a1c35d80cf006e27c402783b51a560f2472981ef040607e42cf8223120624043428d5304d609c402e8a0b04860df46c5843d0c6e00920d8c0e91b35068e447804e826f005c01b40a9815202ea01fc11101da00fc09b8b45191a2b2a09bc0ed1a52366c0d8403f87d611ec5e4803f1716073c000403f88f603b405f4037833a00fc0c283b5006d033e61c804e810f153c0df82311b8623ba01fc03f00df38cc027403f807e01bc1e7813702d6033c04381ea819f04dc0098a1a80df05ac027854f00de07fc611804e80df013c0378c39026e269c06789a280df013c09b81dc807f06741da805d007e068c037416b8766013a037c013009e0ecc03783cf062a04dc20f8a671246293421e816b0a4e34ac35c86ab077211fc2838401097e08c45cd41a3809e0ed402e806f007e004c02783b309d60f3c09b8a65149a167c2108c0106ea144c29b88f10b2a076a01fc3b5007e01720cec94b009d00fe027803f009e153c09b804f062a07520c1c2351a9d059620a86c482c30874420414b9882084443a4133883211dc099818281af14dc66b40b98a5a1b8a029c6330c2a23e2027c04f002604dc029814b0345014e008804f82c20ed40a580b900a6035c09b804f04b623cc16182b71276187c30a822b171232245bc8c18809f0f2c09b89af00d2266c66f89ad1b42144c0ed86b9009e197c2cb8bbe80d308ac03440d7876a052c06b80b882c3014c0a583b5017204dc60d8c33134d052e00b8053002a30cc00783b501b6279206bcc1b00a501e62928c9880db0e74625406980fe244c726824f00060a2c0368069072237640b08c7480a7014c03c814b026e006451f407980a6052c0b28137033a0ed405c81370b3e033c50b80790796035a0e3c13f1111059600c80528297005c029ce63026e014c52680eb802a2c2a072c6150c89014e0e38015038e398c4b28963026e0ed400789e507ea03ac58e8053191a11dc55c80e500ba044c025814b10dd039664684191a3e36a40c140538b3e258c09b841f076a196c32a86570d0e197c35d86ff08922a2c029810100ba145c58f405387ea25944b1852f01e201e4072820b03fa0594444805303720514437820081d7003c4f2859f12ca258c09b841f076a08e402e8ba51aca233410e886f0d762a2c5ed86730036379c07c86931bba2c7c6ed8e0708c203ac55c4239801e279407683f50b3e04dc6d48a8b0dfe198432f865717b61ae46a98b1f171230bc55c8461023612cc02584d910de182444641fb8446012a0e3c3b5017208e40fd8247026e00444d383f51b5204dc4908441076a071a123cc1d03f5091625c84de83f708e41da80b903f604dc5328011134e0fd46d481370b3e00444d383f501e2248c490841f14361bfc331865f0d5a1ae46a98a6701fe3824242847f077a15644a8856f0d262ed431b861509820c0a11cc137034508be1e4820f81d211dc617420186fa090c1b58e4704d107ee1da82890171007e006801f04b107ce095822e83a330bc5f180ff02da38120dbc51900b903260648da0828706fc38c413783a204dc0e8841b029206dc0e8814908362f740e8814303e506de5ee81b683e7106c0a68182836f0ed402480b8830714840db81831ab907b622081e598fe04ec0c741db977236820e8c049076a236401bc0b9076602e401b81d100ba153c0ed81e51872153c4668e19134607ae0098a4c83cb286c00981dd9872266a0edca2114ca033c70c8a5283a3110461c8b7f039702c40504037839602e403180370a9e074461c81d591e6008a0e8c0b900c600dc2a780131246008e0df8c0111de08c40eb837103aa0b9c607802302c5030e06189c883970ecc05c402d87ea00b205cc1d10172072c23b8c1d124600dc0e6414b8c5a00140a583fc83a302e40e5801903a1043625e810c83a300dc48c8e5c835b06b44f241cd98aa2b3c66641cb968e02e20e4c441038f188c29681010bf610fc0af8c548367167c0f88d6a820314743118d3d0bf6190c236810118a906be23f8d5681a7122c06941ad9516)) (q (ReplayFast.packedGroup 6 0x71e00b899c823b0094597811b802e26a208cc119023604744d241b5836a2d1c0e341b5815e27dc0da89f9039211040f281c6839302bc0e483c9038e107401289f311fe0b0c697848710ed07262588513015e071c6d086bb0d862f6c339867f18fe138445281110276271402384d713aa05546ad80fc836b02bc220802513e6071c0e483c91a1e06d40c741c9815e27dc0e38441039226dc0da89d5185621244e241c9815e009465d89f2838f02bc0d389a2836b02bc0128b2f13e5058e47781d7054e058a0d3c01700b5068e0a881b4818f10740878191018e05c20c0c24f045621940d1827a815f004c02d4029997200a424483df189e10e41df8525030208e202dc0af00b6069a032c06516fd016e0e480af00b6071c5a38b34839302bc0f081c7983a02bc02d802518b62ce2057cc33015e016c6388a0881e3240c0e340af84f201dc13c805b058602bc57a81c901e102be13c805b083a02bc20e841708822a8c668884919a22bfc2128ad702a632c43308673051a2d6c452880519410a3611d8cb9000601e438c42799866016c0078c7114c906f62f681bc84a7153461683d7082a22542b785eb0abe30fa02dc05b04a6069e4f88415004a27cc47f82c30a9a069c616425384a6016c731828c84a709e462d805b04a60f7c697848712de1074161887684f3016c2208253031e2364129cc5b00b607860078a4c836b04a40da406b87b234bc1e1855f0876076420b8c2d014611e46368dcd00d50746091811d0ca5069e23c846f112a30f2061c4b1127a135a058c65f02b202c40c440b782d60b62058c3f71a39016e619805b0162022c03b89d90a3226e411480b70966045c20e85870c12135c41f86ce816f08a428c89c90186048c05b8a0b0962259c5ed84d70c1210742c340b7804a2814261843902e102c602d808b00b601dc058406b8876009c246848900d502c6161805b034e132c0588a7f00ba254c32984b3114a201411d841d18d21c642c3853d000e000c30485d50c2a16fc0e880b709b22c04230827883a301743678d2319722c02058c05b034e2294008842303a219d40588ab883a32a2c0ddc41d0285069e03b844110910626258892680b70b0c0dd81d11436062435c802514c2108c32f805b02a208e45338c8f03c228e20c4c02514c2248c1ef8253087232e411c8525005600a40c0c1a7170638940c481810c99094e50d8a671aa607841438a3883a300945308cbb004a29842118a670a26074435c86b5049e0b2a0e8ca670a2600945308423124611141e483c31a5e158c2af81d08473149428481a707be32e4244802b192e12aa0f0c39d1276362c1c2837503bf08ac10b41d1890e12344898b8306ea08420ddce33001e39920d4c2351b0105be17d80a702623654681816e833b10b40aa851508c2119423184a908fe2f842e585770af21b6436f85ab17b619cc33f86971b3e03f4179819882e72354445804d10a905861fa8dbd0a7615f415c82c5073e1932018c52507ea32fc20e8857169208dc0c882d71736150c2dc84850082129c01c845912a200c429d414b803605cc0a5804e815b048c28a8160803f08fc64088ef037e09fc24e80ad003d05860ac88b5188505060128b388217009453540f1804a2d4a069c1610cc1034611a8c86810b00945214057804a2a52028c0f100ae14a4028831501a632241fa8893035218545da80d10c6e0e3c6c54051821602140a0805082cb1a2c349853880a3042c02b80f10a5202145f886f7170a2e24069813b02da2f440dd88fd00a22f1c5c081e103be086c5118c750c85042e0858a5118720054587410b80ae042c0888165056e0672085c05702160744496810083a3015c0858a6f0a522f5450f8431125e24b40788cbf14d22e240698c89145a12cc1fa83af08c211f40d486090c2a13645da85bf0d9e15bc06882d30ac21aac15681d083530fd462682bd0d26094a085c057047204440858165896e25e2085c23900ae067408885290c4a0e542fd83590c9218cc0b2819d021606a408d801716ad08e615b851f0446327c02b8cbf17aa005c6298238833b2e240ce423985522d420d4c01715a9038e155823880af015c1f0802101e214dc44980ff01c630bc15b8707090e36cc5dd847d053e0a6c15f81a8853f07f43498bc7053e2ed463341a998922ec40d48c7282070af408142a996661bfc5504057857614dc07882a903520fd407f8c2f1892115c02b42a98a6e0fd416882b7058d0a8e388804a845b009452741bd8bd60f12052c2a9003606fc11682a3001a06f405242e183b2261216ec51700750b664d9815513610b5e1648893115a04b216ac02514390b4e1fa82050a8e15d2168c0f10e0e0fd400180cc859b1bcc6698dca807700ec6e542cb87be0ac2066c4ad019a12aa163c0e9186203fc2388de301e631ca15ec64d06de190a15dc53701e20fd41d78d1b1c2a033622b80cc8567027c0fc420b8a26082a158cd2f1bf21c3a157c4b10242145468640f3857603cc26e42ad8ade15d42ac81e3077a07d45b142a19af213da14fc6350c95038e1ef80e3091a03fa14ac0a116f9073e60188ea82cb073c2a281648527095c323429188fe15641e2428f813e21b2146c02516610a0e34c832c826714bc099428191e2234c27a88ec84ff1274375427b83b238320a1c231028503760ae80dc80cb) (q (ReplayFast.packedGroup 6 0x19632f8d1d048631fc11b821702220c146918ac680c7327c002405b800a00841048de7000900ae323817704ae1c3a013c52510a50016012802b004e00145028af50056009c0028a0500b60ecc4f3405b8056009c00a89a8805700ac5a38065005632045bf8441000a016c12d806301410196002805b0056009c18a806515ea167c0128b5316322d542898d53059a1b0454f8687004a229403a8b4103660172032caf50b3e00945a98b1903e2019421e8a9f059a35a40db821f056e2d02032c025130a031a015ce63000a0094013800f14c100a62618108804f0c5401380290056307465480051372282c002805b05ba03c44ec402b8056105c014802700560194002805b1372282450582490b3e0b7444889d9139204ac63f402b8052009c034802b0aae001402d89b91412282c124859f04da354a015c439000a016c12d8231180223bc0158371019101a618a802704a601da014c3150052009c18a807907ae0f0c5a18441000a016c12d806900d501e604d8077800a399a034c537018500ee6e484de804f009c01d8005016e016a032c00500b6096c07a403b804e0c54014c43b02e2076420e823707be34bc22d8b9a804f001402d8027062a094c014800f14ce167c379865f0d72354c53289231cb900a6654800f14ca0b3428c8b2f1471009e18a8c5b000a003c4918a1b004e02bc72c8005800a00940098029002e2d1c4d440298052229401d40298052138401d40298052096c220806503ca00ea032c025000a004c4fe8a0d139600a42cf890708460c5401d841d00ea01740db8d650d8619fc63782371816283a01dc025000a004c08d40058076221401d800500ee1104014825b052a10ec0ec803b0166001201dc005114a004c07280d7142a2434034859f04b600142208a0100ee27741058d5100761b044de868700f2090c601806513d5035e034800501fa01dc06b40fd80d2039400980fd0406372c35d8bdb000a10ec20e823702e231fc2578111107903f603a800481cb01a403b8cbb01c903d60688cb881cb001406bc44104b6063a068c237005501de46c800480d30014452802880a70c54080400580d201dc00980d1002e23cc4cf805301ca269406b89af0a2e00ec002899a80a7004c03b8017133e0344034859f1a5635441e48053135d039603486c30cfe32a44d78517007631bc4cd899d08760432029c05302fd035e65480d180d2167c21180770026005c4d6899f1aca1ae432f80d10de632ec4cd40d1802601dc00b899f00d2096c220859f084626b46b286b90d6a146405189af096200ec6b0899a819335ec1e340c387be035c69740058876001203bc077045e030a037c23500dd00ae001802b0432321410a407780d2167c12d80130882030c00b89ad00ee02744cd8249165e26bc6a988910d7203244ce407780260f241da831500ee34bc1e1848d0a6e034206bc48d01a307642b18ce48193197c0d1870c8187004c0348d2b0d72197c06180170de6266a061c02703b2004c18a80af002e397a05bc25b03d902ce18a815f0876076420c82370b1214fc13040a183e6028204dc54f013502be2a781628137009c0ec816280f310ec679870f014608dc0b88105042d01b60df80d103ed01a601481b500da01a431383930a5a0af4624406980da01a40da80af00b6005c4cf89ad135e108c730809a80db00a403c81b480d30adc014405388322372014c069036a01b410380af00b600a400b89ac805301b402981b5015e016c1618029002e2692014c0b30052108c0728017135e026e4cd82870162226a014c0b301ca146411584410136009401489a90a4a214c1128dbf13cd02ce0128181023501de1e48d0f135101b60578053036a016c161806d004a02dc114807701860ea4220841d01920f24059890d13ba273c4de825d142a2e6c10583ed08e2121c68040b3883a080c0b480b301ae27444d8884112cd035e20e8203016605a421185871082182435d86d909ae359436786710d66352c2c58d71137d02ce0b489b30ca602cc4ef40c9819227744e78a1503921ae46ce40c9840605a406b86bb17b6135c3048e3a816f030c220814f0192026c0bd8839016e277c4e88153137d0326061891305e2009406483c90236386c6978373091a05f2072c017133d032606486bb01ae27746ce8a1481af080c2118444819319cc00b899d135e03f44cf40c380fe28044ee8115139d01fe0e8819513ad01b60da806d015e0b0c012841d04521c640018cb91912241c5cd406d80a606d4057805b088201b4513814f00fe026c423844301e901fe115843d049e244c726886516de000c038817702ea0c1c5ca839901c901b603681c7002e26b44cd8c2b133d01b67268003004a005c65c89a880a7014c034cc710369014e0da808b036a01fc029822b00d1014e057805b058606d403f8053079203a4293889304560e7414581b9049a059c6d1405380a604a407480d680d303a41ce853703720a2c1bb806c80a7014c03480c880a7005c64480e90a4e23cc1ce805301ae06e4690816d02ce08ac0ef8c3519aa092c0e183890b7e11f4558407f818606d403f839d127601b46c583850602077a061cb8900ff02bc02d81c7015e06d403f811d0232069c4d6899b135e144c69186cf0185072650a8d23137903260e38119002e26b44cd80c9135d0476057811d00b5) (ReplayFast.packedGroup 6 0xbec3ed8213059e0b240834117822e04840b1417d82a605f2014c4350051064e0988192832b153c62c4193846a13120aec22b0e3102960ae80a4831f070463d4041912601020c0c2671b9d038602880e082ff05ac08e417386fe087c13441159b760dac0ea4053861206140a9811500a605e40b9417d82b203aa09bc3e70a9a0eaa002c005026d05de002890882eb00144854171800a265a0b7c0050a3d05b6002892c82d300144a24167800a26aa0b2c0051475058e0028a2c82bf00144ac414d800a251a0a0c005166504e60028b3c826b0014537412b800a2652094c00516c104960028a70823b0014584411b800a284a08cc005140d04360028b56821700145ac4105800a2bf2080c005154103f6002898881f3001458340f5800a29e2078c005157903ae0028ade81cb00144e640d7800a2d72065c0051421032600289da818f00144fa40c3800a2c6a05bc005164902ce0028b0e816300144f440af800a2b9a050c0051645026e0028a44812300145314085800a294203cc005125d01de0028a8280df0014556406b800a2a32032c0051555018e002894280b700144a04057800a2a9a026c005137500ae0028a1e804b2a5c002c057002e015c02680650b3e00ac6a886b90d6a108c28b8015004a00141fa809b00b60c5403182e100d610ec6978c39091a2c7414982b08057015c00b805700b601ac00a802a80d7015c0128441000a016c03d80510092018c00a80e11631019602b801700c901765dd81fd194a301443a404d800a0fd4220805b00f60144026831504ee0174389807880cb001402d8057009a018c01780151bd206b2015c00507c6006c0de8063187200ac58f405b80ae005c02b80051872013403180151515015e02d80c3000a016c0328057169611040028cb500a20174012859f083a108c0268aa9036e359435d88a51532048c11b84e1032629da02bc00500b632d40268057169101965a3805b800a0fd418a806504b6016c01081bd00d610ec1e18d2f0abe121c2468bbb0c8e0c5460280770e1d01ae220800500a201ba02dc441000a019412d80510b3e018c04d83f5009a0c54085805d036e372c01286bb0d82298450e805b124a24a45ed8687003603846f380ed148607bc0fe8d6b14b205bc11a8a2b01f2045c6f08125033a29b2032c00507ea0c540328021037a01ac03cc43b078634bc2af8487091a191c03b870f06f20dac1084077862a0dec1b6821080d700140268e2d14310196002806b00c901be04f883a8057001421d88b7062a00aa035c07b0459019602682d480b70764495404d800a30e40264053909a230a026c04d012200940c28059088200142cf805b00ca01ac024809f00a60a1c0fc8b3a80a7016402d8091030a11040358049013e014c026859f000a07e40a0406b80ca01342cf805b012200940378287167629544bd806a80df01342cf805b00a605044bb8a5300d7107400283e100420c5411b81911736121c05b83c480cb013402d8025000a019465f801700d50196026859f00b600940028cbf149e107400281a90061014e0298017009a167c638805300c603aa029cb47009a167c63886230a5a17ec18a8c5500a602440c280590882295404f851702b22144631817b0c9a04e455a404d80b602440c28059000a11040268049013e07e4026802500c6005400b8b18809b0134048808500ca092416e806f00ee030c0028091009a0214032824905ba01bc03b805b030a02ca03bc025084a2d7c53688971aca2b6c36081350d0e073a037c005197e01bc4528005197e01bc02d803080df0214026805b012200942128315021624ac6b280790d8201bc343807680cb0244026805b030a109418a8005088202bc0e984490d761b0435c85510cbe1ad4063802107c206f4064841d0196056405880a100be01941218599046e31fc10b83fb03522e6c67684f3090e2342065c0050122016c02680af084a061422081d308921ae406480c707c2008459f8897159204d406540c994a602c452a40c7804a05040588b3a815f00940028cbf149e076c09a8030810b013402d8091084a001404280af04920b740638021197e0f845938519112e359455f86c10d8604d4343867f11d60dfc091826f18ba066a063c04d01220094590889709c22aea057c04d00b602440128425000a2c445868d65197e1ae40588b12809b013400b804d00b60054048802500c6001458c8b0b197e0322026c091004a061421280d704920b7406380af029a014c475837f043e1a0c0a9804d03d502be04880d705ba016c012818500b21104002809f015e07e453640af804a001465f80ae818f016c5a38085800a021465f80c681af016c0488b47030a01640028441045a32fc52a85170a5a0a3a064c2dd163d031e0488a3f05ba292202dc05b01b60012057c315020229b2050c3f9015d01360028cb5083a00841f181bd062a05343118c55039a14b4236864d18c60af45cd825f009a0592048c09101420174061c005046e107401083e1037a0c545cd8191090e37d405bc5691b650286048805d000a0284059c05908820aca015c4910055015e002807300ad02be2ce829109f5028605080051c5a0172050cc1b0009026e0168004812300142208051012200142208c1300a101e644b8025145501de5278a590492300a035c0050b3e0802034cc1b00a1)))) (q (q (ReplayFast.packedGroup 6 0x291c0108beb134230740098a4080430004010801f148e00e602c803e8043007c0008a4700b200840994029984e388c00f8b47163a02240d0401f803e00a4365801f00521044229804719de309c01c81950022004c58f40478052007c2998047047e02aa023c039003e33bc6138a0b003227b201cc43100720564043805f0cca1b6c258851509f218bc33e866117b601b400f808f024606a4023408f8a6614540cc837d033e1922043c0390a2a12c40c28029003e01640c08d570c5e164c23f84e10a6613ac0bd828080db007c01480ef003e14cc01c81590492145427581850052016403688cb156a238411b88e304ca235a036c01f0a6612c401c85150862056438686650db613e431781a708fe13ac0c2802900b2014c11b82811192099413188cf04ea2302029c377198e0962020c1f102e500e60148039011a007a01cc039003e00a461380531c46023c0604039807213840144039803e388c12d801f19de014c1f780290822132c02c823710ae06442c38543007203bc29986150e3201040e081f50a7500e6208843301a20f042438108805300a400f8059012e0fbc0988029000200e40368a55003e02b453686ff0cc61ab404b843100b2327c53380b30ab2021c1de40b392a2081400c8a48815b247400f40978052000401c806d034626bc04b801314cd025e036809681570fbc673854f188900e601c81850052007c00080ab02fa268c0298011147d02ae01c8029003e103c055819507de00040d1891d09d610c437986630d5a004c4d480e9034603fc4ba847f08ae0ef40838e36808b041c02240ab807200a4275801f081e025c0ca8001034639644d340978052007c2a983e5123a068c2a68e1d026e15bc23781e301e6083201cc0290072007c02c81af0305021e23f81828073000401c801f037a28cc2a680aa8073007c275802900b214cc48e83ef1c46387404c856f007207f471f80cc80a706f400f4029803e103c2658e390cde08ac71d85d5031e014c31286150052050c38c814f144e001c0e1891d0aca021c67784cb029e000449a85bf08e202f2043c05909d605ac0bd887d10f616442c78873070a21fa014c01f123a103c014822b031e07341f781a51c4501b6677801e80a7025c00f403d8026024200fc00d003e022c00f871b022208ec09788a5196a10740ae81bf00a601b407884b3193a00f433080b70a2a2102036c01f083a32d4452823b025e1c6c088815d000e06fc029801101ca031401e84b302a607fc238811b0a2a065c06a8e3b01760cf40ef82431991014e0648011015d007e270803d114a05bc056808704920164075823718fe015409d801f024e05ec08e806d06fe087c462811500a502b604386f3010e22940b780ad0cc219cc0d888d90ca5021e02c823700aa007c64f80b300320502036c0af015a02dc01ec00d007a1384017800d00da08dc20e805918fe322402a815d0386021c10b858710ae0d0430082c90b7e17540c84087801a08dc02c802f00aa2d24644827d001a08dc42b841d0a4a04b45cd403d810e00340368c89007a031602c823710ae10740ba805502ba070c6348e3b0baa38c2043c4e1001901b6452800c809707bc0b04049996a007a01eccb500610036000800d0136398c00c8090801b01647198086800300040698cef0002003c0dc4001800238b406d8001802e0034613800d0a6600341f88e03001a103c04983f1000216d467385e316b62c0459b8b55080a048401e86ff15b2198467f865703f623aa000c001001b327c024801501c2030a000c02f012600040e78159001a048436a8515031219e43678d57192a06b40cc400d984e012402c803f166900060068093184e03b41f88059002a2b9400081c6801b024c006403f88ee05fa006cc43001a1982010c52b0391003632b8c2700b2005401f8223002a309c07683f100b2008458a88ef0003003413f80008043309c02c802100da038c58c8ab9096a03ea01fc049009635dc0888113023e00fc58a80c51571073e6138aea839b08ac10b818f06020fbc7118533123a3124142853a801b23bc0df849d001a07a412c41a9881e06a2085c0170215034e00780d30373005405883b3002e0462069c01701a6309c48e8a0481a7005c613840f0372073463880d2839b06e40248059013206e4613840f07de114429580d28373309c0e686610cae025c4f883ef030a0adc10781b91aea28220e6cc270dfe005c50589f1191e025c4ec41c98c5a09aa0e3c8ef15c906f6207819483131ad432f8431031105fe666840502fd041600b8104831314542588159031236dc64141b982de2bcc04989fa836f00540584037848200da0dac011018506ce134858d04e1060621781590302323a07dc15315361984339811301f506b66cf82db0b9a18a2069ca0913b2282c28a812102b212c464780d30545068e0498050830714cc711809901da3042098c0991a8d041e24980f31abd038e076813101c6041a0bfc52b081a05fc04c844e8303145444e417f87e214c20bec0931469049e0be817e8213049c0844107814e04c468187db05f6041c6ca85b303862fb41bb81ac828f053c513884281df051c0d140bd817a03bc6c44021846a21a41ee80211b4e06f46dc845b0301031611a82fb030603146b741ad982e013a0d3c43102b20a8462141a38466089a083c0a70262) (q (ReplayFast.packedGroup 6 0x5600680071c46026400b801e801300340038009007e005c0104009801a00bc04c8bf88007000c00a80090023003c003400d80121b2c270800d03520022006c009046e00340e080111b7609641bc85330c95004611b821716de00245ec853304e6192a006c4110e31002611b800900060152004c08b000621244528009037600b2004c00300220052003c007037a001c0048c270075002600c802a800b006c0b78041000600dc020804902da01e4002801b032605ba002c01b02de0014442800c800b010400480290012058c020800508c22eca004c009008211ec0024041803605bc44280268037011c00d80410161006e0018047003601245a5809a8093001423d800880370c24001801b037e013c12380dc808f011c23b800502ea05dc72e4047808e009a014c0290249011e002847b00320002014c00300360fd45c88079027a377402e4009802e00060238009000211dc0144047808e02440028001046e33740144047800a003c08c400180020402021c001136900fe00089b28077000450d4031800226e2016c00100d500ae0008a16804b0004547401d80022a8a00ac0010099001e000802a800b0074001807b00a2327c082800300360094003801500f60144016814f029605bc018801d0446029c07680bb053a00bc0068c9f02220dfc002865b0cb21a1c34e867d065a0cbc2fc810b05e20dfc111814f01ee044428a81dd033605440ad815704a20bdc202869700e219b412180d905be09a200ec0250006327c048807901ba00ea00ac01d193e000c01f80fd014a0054061403f802e0076012800300f202940128c9f00760242003c007193e002600180fd001203740614009993e009400a8090800f322c00387090006006c09e80df0062009403d8051005e02e400680ed017e0a7400b816500f2058c08b80dd013600240b7821f06fe007414180e680130a946028008803b0bc400e821a8063000c03d8c9f0282009400b8084804b2d2c001401d8036095c12a80ce80070004018802b000601945fd803e8007012c0008049008e0144018805302de0094015822300ee35dc32d868701120dfc0a6806304d2090c1fa8bb70006007465580428097011c0188089030d0126000804700a200c4029816f004a00ac11180771aee196c343865d0996047c044837f01ea02d40a78147096605e441c815500de32fc292805708521adc02581b280630004023802500a201dc029816f046e31fc0888c9f0202138407a814900ca0124035821f07ea03b420e814d02d2016c0318031173601bc0bd847102aa067446340538002327c08088a5002e00aa023cc9f000232d4015803f802e040201dc0170032026a014c0131cc6009c0da8029076603f2009c013004d00a611888670045009e7318119004e000402680750075009e0138237046206dc0b3402780020134014811b1cb6031c064817502ee219402080b1007e000c10a825700c2019c64b8b4902ce088441b884b0316009a020c00102ea01340bb80238a9e008a01fc0011cc60464014811b009a322421e817502ee00fc5da810f083a00ea01fc001009a00a408d8e5b191205d40bb803f0002031c014811b009a059c05182211c5634fc05a403f883a2e6a014c0011cc6046402680cb1cb6031c014803b802e059a014c0010962013420e8075114a138411b80c902de039403f851506fe05540cc88410cf500860008c9f14fd007e0008c9f15490036000800d193e0084551800100ca114c00f4021801a327c010810d1b5a01cc00b8134804301f4006401f802e2882006c0010196103c69c89bc800300ec000800d08a600840208001001a007c04689dc804306140208001001a008400f805900a600a44fb8249007e28540ac8c430cce1a1c48e823703520644500821f06fe05cc02381ef156a0fbc2a18e411185014e0008453001901060088020805300343658001801a388c01d800d0052007c0008095135a309c0098a64807f33bc006403b801a0fbc23b800d0a5600e66738405199900a6006840f005214d401c803b028a18b427284051a9100ee00680290126008400f8001035500e600680290126008400f8001035600a401081c500b204ca014c00d19de003400f800100b200a401f8a3c805300a40008059001a007c01f8a52805300a4006801f0002016401c803f14b900e6000803b003e29cc01c800c807700841248029001a007c0008c430cce1a1c0b9804103de00ec4d68533123a36f40b0895107de150c29d8b6903ce085201dc2490042310c333868702e607bc014800d00b214ac1ed8bf900760262023c8c500a6235201dc1611b8100a60d4800d801a008400f8b47005232d40658af500260432014c01f168e00a407c81390076032c0238c430dfe017a023cb47003e04e401d80cb005203e420e86610d3608dc63f8111010e05c4095821f06fe161c5cd8609065e0a740768471015100ee00f8b47049200a407c81f10de6199c34388a502e605ba014c08b046e01640d180548043011c010806d0002007c09a8029180223bc1b884bb1c9100a60df8231083201e40b6862d031a00a4296803a8113027c0d1809c810f22940b7406d990204ec5bf80590092072a02fc129197e035a023c1bd004100ee23a824508ea155401d40298a9208f2010c021003e02840008b470135008600f80010052) (ReplayFast.packedGroup 3 0x6c0028d41003e008400d80050052010a010c0410102007c0de8042803f007c002801b02ee05d40138889003e001400d813f004d007e00f8019004100a60418016803f30cc00bccef07de243c2998017003d008608c8031086e246a00fc40f15ee11440068098803703242078d39007d002e00d896d0cde0fbc00f82c1056a0a6414b800b1a2e15ca005c01b1c420fbc20884010b7a0b042b28d110912002c5d7401f8036148c21a82c10ba232fc1f8844d0a7600d45e2401b858614cc239801b04b60afc29985bb0c720ad432581030066217200dc25b07de243c00bc1bd07de024c21980e9186211c407f80451a75))) (q (ReplayFast.packedGroup 2 0x57c4ab8019015e008c0014007886e000e008800d000e000c00e80931c4e14cc69b8461001633bc00a82af0011002e00185331a6e11c407683ef1126002c10e840f1735007600e80030a5611dc1f78038803b000c613801d081e00640ca80248037003c00b4011802e003400840178042006c00280170042) (q (ReplayFast.packedGroup 1 0x2400080030016001403c816d1cb90016002802f0025002e0048003001e0012004c00900d2006a004c28911b201a401e80168007000c73180008007) (ReplayFast.packedGroup 0 0x1000e246a000ce630012000c0008005168e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19991 : (runProg 6 (evenMask 217) (s19991,get4 s19991 0) p19991).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  intro h2 h8 h38 h54 h55 h74 h85 h108 h116 h118 h128
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u3 := (R u2 (R u1 Z3 1) 2)
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u9 := (R u2 (R u1 Z5 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u119 := (R u55 Z2806 55)
  have u120 := (R u128 (R u118 (R u116 Z2896 116) 118) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s19991 := ⟨⟨⟨⟨⟨⟨(R u65 Z25 65),Z4584,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,Z6833,Z1029,Z1029⟩,(R u101 Z1891 101),(R u121 Z3138 121)⟩,⟨⟨Z388,Z5074,Z388,Z388⟩,⟨Z1239,Z7073,Z1239,Z1239⟩,Z2188,Z3512⟩,⟨⟨Z647,Z5990,Z647,Z647⟩,⟨(R u85 Z1487 85),Z7448,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2424,Z3862⟩,⟨⟨Z775,Z6512,Z775,Z775⟩,(R Z1628 u64 64),(R (R u118 (R Z2800 u117 117) 118) u120 120),Z4212⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4668,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,Z6895,Z1107,Z1107⟩,(R u37 Z1960 37),(R u128 Z3197 128)⟩,⟨⟨Z404,(R Z5135 u124 124),Z404,Z404⟩,⟨(R Z1330 u10 10),Z7129,(R Z1330 u10 10),(R Z1330 u10 10)⟩,(R u108 Z2262 108),Z3614⟩,⟨⟨Z686,Z6062,Z686,Z686⟩,⟨Z1512,Z7533,Z1512,Z1512⟩,Z2465,(R Z3984 u8 8)⟩,⟨⟨Z809,Z6717,Z809,Z809⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R Z2885 u52 52) u54 54) u64 64),Z4320⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4756 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u118 Z1141 118),Z6949,(R u118 Z1141 118),(R u118 Z1141 118)⟩,Z2011,(R u128 Z3306 128)⟩,⟨⟨Z512,Z5201,Z512,Z512⟩,⟨(R u91 Z1384 91),Z7332,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u101 Z2316 101),Z3694⟩,⟨⟨Z711,Z6137,Z711,Z711⟩,⟨Z1536,Z7688,Z1536,Z1536⟩,(R (R Z2562 u52 52) u54 54),(R Z4048 u8 8)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z6764,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1813,Z2946,Z4416⟩⟩,⟨⟨⟨Z332,(R Z4842 u8 8),Z332,Z332⟩,⟨Z1210,Z6992,Z1210,Z1210⟩,Z2117,Z3384⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z5535,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u27 Z1403 27),Z7383,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2377,Z3762⟩,⟨⟨Z752,Z6358,Z752,Z752⟩,⟨(R u27 Z1560 27),Z7803,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u116 Z2624 116),Z4128⟩,⟨⟨(R u91 Z967 91),Z6794,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u108 Z1853 108),(R u57 (R u27 Z3003 27) 57),(R Z4504 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4608 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1034 116),Z6842,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3158⟩,⟨⟨Z392,Z5087,Z392,Z392⟩,⟨(R Z1250 u120 120),Z7084,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 Z2201 108),Z3564⟩,⟨⟨(R Z666 u69 69),Z5998,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1500,Z7463,Z1500,Z1500⟩,Z2431,Z3868⟩,⟨⟨Z783,Z6540,Z783,Z783⟩,(R Z1632 u64 64),(R u118 (R Z2804 u117 117) 118),(R Z4240 u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4704,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1124 85),Z6922,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R u55 (R u37 Z1970 37) 55),(R u118 Z3201 118)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5159,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u74 Z1350 74),Z7139,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R (R u108 Z2273 108) u124 124),Z3620⟩,⟨⟨(R u74 Z698 74),Z6067,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1518,Z7633,Z1518,Z1518⟩,(R u128 Z2471 128),(R Z4000 u8 8)⟩,⟨⟨Z817,Z6722,Z817,Z817⟩,Z1712,(R u57 Z2926 57),(R Z4360 u124 124)⟩⟩,⟨⟨⟨Z247,(R Z4767 u8 8),Z247,Z247⟩,⟨(R u55 Z1158 55),Z6954,(R u55 Z1158 55),(R u55 Z1158 55)⟩,(R (R Z2035 u8 8) u38 38),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨(R u91 Z544 91),Z5215,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),Z7338,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2325,Z3716⟩,⟨⟨(R u74 Z715 74),Z6240,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1540,Z7697,Z1540,Z1540⟩,(R u118 Z2574 118),Z4072⟩,⟨⟨Z911,Z6769,Z911,Z911⟩,Z1818,(R u57 Z2950 57),Z4432⟩⟩,⟨⟨⟨(R Z347 u69 69),(R Z4857 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R Z1222 u8 8),Z7001,(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R (R Z2141 u10 10) u44 44),Z3390⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z5656,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1423 91),Z7423,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2381,Z3823⟩,⟨⟨Z758,Z6450,Z758,Z758⟩,(R u91 Z1580 91),(R u116 Z2677 116),Z4144⟩,⟨⟨(R u91 Z979 91),Z6798,(R u91 Z979 91),(R u91 Z979 91)⟩,(R u116 (R u108 Z1858 108) 116),(R u121 (R u91 Z3038 91) 121),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z4632,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨(R u85 Z1079 85),Z6857,(R u85 Z1079 85),(R u85 Z1079 85)⟩,(R u101 Z1935 101),(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z396,Z5109,Z396,Z396⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7107,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2214,Z3572⟩,⟨⟨Z671,Z6038,Z671,Z671⟩,⟨Z1504,Z7506,Z1504,Z1504⟩,Z2435,Z3876⟩,⟨⟨Z790,Z6572,Z790,Z790⟩,Z1646,(R u55 Z2813 55),Z4264⟩⟩,⟨⟨⟨Z161,(R Z4720 u120 120),Z161,Z161⟩,⟨(R u118 (R u85 Z1128 85) 118),Z6927,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,(R u55 (R u37 Z1974 37) 55),(R Z3234 u64 64)⟩,⟨⟨(R u74 Z498 74),(R Z5175 u124 124),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u27 Z1371 27),Z7296,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u37 Z2278 37),Z3658⟩,⟨⟨(R u74 Z703 74),Z6078,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1527,Z7643,Z1527,Z1527⟩,(R u128 Z2475 128),(R Z4016 u8 8)⟩,⟨⟨Z822,Z6732,Z822,Z822⟩,(R Z1762 u66 66),(R u121 Z2935 121),Z4380⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R Z4777 u8 8),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨Z1180,Z6974,Z1180,Z1180⟩,(R Z2062 u120 120),Z3339⟩,⟨⟨(R u91 Z558 91),(R Z5288 u120 120),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1393 91),Z7348,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2345,Z3743⟩,⟨⟨Z724,Z6310,Z724,Z724⟩,⟨Z1544,Z7733,Z1544,Z1544⟩,(R u116 Z2581 116),Z4092⟩,⟨⟨Z927,Z6774,Z927,Z927⟩,Z1831,(R u57 Z2954 57),(R Z4456 u120 120)⟩⟩,⟨⟨⟨(R Z352 u69 69),(R Z4887 u8 8),(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R Z1227 u8 8),Z7011,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u108 (R u74 Z2147 74) 108),Z3441⟩,⟨⟨(R u108 Z609 108),(R Z5849 u120 120),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1447,Z7429,Z1447,Z1447⟩,Z2392,Z3833⟩,⟨⟨Z764,Z6458,Z764,Z764⟩,(R u91 Z1590 91),(R (R (R u116 Z2695 116) u120 120) u124 124),Z4164⟩,⟨⟨Z1001,Z6819,Z1001,Z1001⟩,(R u108 Z1862 108),(R (R Z3076 u44 44) u52 52),Z4548⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z4648,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z6889,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u118 (R u101 Z1939 101) 118),(R u128 Z3188 128)⟩,⟨⟨Z400,Z5120,Z400,Z400⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7119,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,(R u108 Z2254 108),Z3598⟩,⟨⟨Z679,Z6048,Z679,Z679⟩,⟨Z1508,Z7522,Z1508,Z1508⟩,Z2450,Z3883⟩,⟨⟨(R Z801 u8 8),Z6656,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u128 Z1650 128),(R u55 Z2821 55),Z4280⟩⟩,⟨⟨⟨Z184,(R Z4751 u8 8),Z184,Z184⟩,⟨(R u118 Z1134 118),Z6936,(R u118 Z1134 118),(R u118 Z1134 118)⟩,(R u101 Z1995 101),(R Z3263 u119 119)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z5188 u120 120),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u91 Z1380 91),Z7310,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2307 101),Z3689⟩,⟨⟨Z707,Z6113,Z707,Z707⟩,⟨Z1531,Z7654,Z1531,Z1531⟩,(R u128 Z2481 128),(R Z4032 u8 8)⟩,⟨⟨Z828,Z6738,Z828,Z828⟩,(R (R Z1787 u3 3) u33 33),(R u121 Z2940 121),Z4396⟩⟩,⟨⟨⟨Z300,(R Z4827 u8 8),Z300,Z300⟩,⟨(R Z1199 u119 119),Z6983,(R Z1199 u119 119),(R Z1199 u119 119)⟩,(R u121 Z2100 121),Z3376⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z5436,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1399 27),Z7357,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2354 u38 38),Z3752⟩,⟨⟨Z733,Z6320,Z733,Z733⟩,⟨Z1553,Z7743,Z1553,Z1553⟩,Z2594,(R Z4112 u124 124)⟩,⟨⟨(R Z935 u66 66),Z6783,(R Z935 u66 66),(R Z935 u66 66)⟩,(R u116 Z1847 116),(R u121 Z2979 121),Z4476⟩⟩,⟨⟨⟨Z384,Z5064,Z384,Z384⟩,⟨Z1232,Z7060,Z1232,Z1232⟩,(R u108 Z2157 108),Z3469⟩,⟨⟨Z621,Z5974,Z621,Z621⟩,⟨(R u85 Z1475 85),Z7439,(R u85 Z1475 85),(R u85 Z1475 85)⟩,Z2406,Z3858⟩,⟨⟨Z771,Z6474,Z771,Z771⟩,(R u91 Z1597 91),(R u55 (R u37 Z2714 37) 55),Z4184⟩,⟨⟨(R u116 Z1019 116),Z6824,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u37 Z1885 37),(R u57 Z3112 57),Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4588,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 Z1030 116),Z6834,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1894 101),(R u121 Z3144 121)⟩,⟨⟨Z389,Z5076,Z389,Z389⟩,⟨Z1241,Z7074,Z1241,Z1241⟩,(R Z2193 u44 44),Z3545⟩,⟨⟨Z648,Z5992,Z648,Z648⟩,⟨(R u85 Z1488 85),Z7455,(R u85 Z1488 85),(R u85 Z1488 85)⟩,Z2427,Z3863⟩,⟨⟨Z776,Z6534,Z776,Z776⟩,(R Z1629 u64 64),(R (R u118 (R Z2801 u117 117) 118) u120 120),Z4216⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4672,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1109,Z6917,Z1109,Z1109⟩,(R u55 (R u37 Z1961 37) 55),(R u128 (R u118 Z3198 118) 128)⟩,⟨⟨Z405,Z5137,Z405,Z405⟩,⟨Z1344,Z7131,Z1344,Z1344⟩,(R u108 Z2264 108),Z3615⟩,⟨⟨Z687,Z6064,Z687,Z687⟩,⟨Z1513,Z7540,Z1513,Z1513⟩,(R u108 Z2466 108),(R Z3988 u8 8)⟩,⟨⟨Z810,Z6719,Z810,Z810⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z2915 57),Z4324⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4757 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1148,Z6950,Z1148,Z1148⟩,Z2028,(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩,⟨⟨(R u27 Z518 27),Z5208,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1385 91),Z7333,(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u101 Z2317 101),Z3696⟩,⟨⟨Z712,Z6138,Z712,Z712⟩,⟨Z1537,Z7689,Z1537,Z1537⟩,(R u118 (R u116 Z2568 116) 118),Z4052⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z6765,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1814,(R u57 Z2947 57),Z4420⟩⟩,⟨⟨⟨Z334,(R Z4852 u8 8),Z334,Z334⟩,⟨Z1214,Z6993,Z1214,Z1214⟩,Z2122,Z3385⟩,⟨⟨(R u108 Z598 108),(R Z5568 u120 120),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1404 27),Z7399,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2378,Z3763⟩,⟨⟨Z754,Z6362,Z754,Z754⟩,(R u27 Z1565 27),(R u116 Z2630 116),Z4132⟩,⟨⟨(R u91 Z971 91),Z6795,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u116 Z1854 116),(R u57 (R u27 Z3012 27) 57),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4612 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u116 Z1035 116),Z6843,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u101 Z1932 101),(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z393,Z5104,Z393,Z393⟩,⟨(R Z1251 u120 120),Z7085,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u108 Z2203 108),Z3566⟩,⟨⟨(R Z668 u69 69),Z6000,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1501,Z7502,Z1501,Z1501⟩,Z2432,Z3873⟩,⟨⟨Z784,Z6545,Z784,Z784⟩,(R u128 Z1636 128),(R u55 Z2808 55),(R Z4244 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4708,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z6923,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R u37 Z1971 37),(R u118 Z3202 118)⟩,⟨⟨(R u74 Z488 74),(R Z5162 u124 124),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u74 Z1352 74),Z7146,(R u74 Z1352 74),(R u74 Z1352 74)⟩,(R (R u108 Z2274 108) u124 124),Z3642⟩,⟨⟨Z699,Z6068,Z699,Z699⟩,⟨Z1519,Z7634,Z1519,Z1519⟩,(R u108 Z2472 108),(R Z4004 u8 8)⟩,⟨⟨Z818,Z6723,Z818,Z818⟩,Z1759,(R u57 Z2929 57),Z4364⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z4769 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u85 Z1175 85),Z6971,(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2055,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨(R u91 Z548 91),Z5228,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1390 91),Z7343,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2329,Z3718⟩,⟨⟨(R u74 Z716 74),Z6246,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1541,Z7706,Z1541,Z1541⟩,(R u118 (R u116 Z2578 116) 118),Z4080⟩,⟨⟨Z920,Z6770,Z920,Z920⟩,Z1819,(R u57 Z2951 57),Z4436⟩⟩,⟨⟨⟨(R Z348 u69 69),(R (R Z4864 u8 8) u120 120),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R Z1224 u8 8),Z7003,(R Z1224 u8 8),(R Z1224 u8 8)⟩,(R (R Z2143 u10 10) u44 44),Z3433⟩,⟨⟨(R u74 Z605 74),(R Z5713 u120 120),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1425 91),Z7424,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2382,Z3824⟩,⟨⟨Z759,Z6451,Z759,Z759⟩,(R u91 Z1584 91),(R u116 Z2683 116),Z4148⟩,⟨⟨(R u91 Z980 91),Z6800,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u108 Z1859 108),(R u121 (R u91 Z3040 91) 121),Z4536⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),(R Z4636 u120 120),(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6858,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z1936 101),(R (R Z3184 u54 54) u64 64)⟩,⟨⟨Z397,(R Z5112 u124 124),Z397,Z397⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7108,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2222,Z3579⟩,⟨⟨Z673,Z6040,Z673,Z673⟩,⟨Z1505,Z7507,Z1505,Z1505⟩,Z2437,Z3879⟩,⟨⟨Z793,Z6580,Z793,Z793⟩,(R u128 Z1647 128),(R u55 Z2815 55),Z4268⟩⟩,⟨⟨⟨Z172,(R Z4724 u124 124),Z172,Z172⟩,⟨(R u85 Z1129 85),Z6932,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u101 Z1985 101),(R u128 Z3240 128)⟩,⟨⟨(R u74 Z501 74),(R Z5179 u120 120),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u27 Z1377 27),Z7297,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u37 Z2285 37),Z3661⟩,⟨⟨(R u74 Z704 74),Z6080,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1528,Z7644,Z1528,Z1528⟩,(R u128 (R u108 Z2478 108) 128),(R Z4020 u8 8)⟩,⟨⟨Z823,Z6733,Z823,Z823⟩,(R Z1763 u66 66),(R u121 Z2936 121),Z4384⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4806 u8 8),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨Z1182,Z6976,Z1182,Z1182⟩,(R Z2063 u120 120),Z3341⟩,⟨⟨Z560,(R Z5294 u120 120),Z560,Z560⟩,⟨(R u27 Z1395 27),Z7353,(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2348,Z3746⟩,⟨⟨Z726,Z6312,Z726,Z726⟩,⟨Z1545,Z7735,Z1545,Z1545⟩,(R u116 Z2583 116),Z4096⟩,⟨⟨(R Z930 u66 66),Z6779,(R Z930 u66 66),(R Z930 u66 66)⟩,(R (R Z1842 u44 44) u52 52),(R u57 Z2956 57),(R Z4460 u124 124)⟩⟩,⟨⟨⟨Z380,Z5059,Z380,Z380⟩,⟨Z1228,Z7022,Z1228,Z1228⟩,(R u108 Z2154 108),Z3443⟩,⟨⟨(R u108 Z610 108),Z5956,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1469 u21 21),Z7434,(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2394,Z3835⟩,⟨⟨Z765,Z6462,Z765,Z765⟩,(R u91 Z1591 91),(R (R (R u116 Z2698 116) u120 120) u124 124),Z4172⟩,⟨⟨(R Z1011 u52 52),Z6820,(R Z1011 u52 52),(R Z1011 u52 52)⟩,(R u116 Z1863 116),(R (R (R Z3077 u44 44) u52 52) u64 64),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4656,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z6891,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u101 Z1940 101),(R u118 Z3192 118)⟩,⟨⟨Z401,Z5131,Z401,Z401⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7120,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u108 Z2256 108),Z3599⟩,⟨⟨Z680,Z6054,Z680,Z680⟩,⟨Z1509,Z7523,Z1509,Z1509⟩,(R (R Z2461 u44 44) u64 64),Z3885⟩,⟨⟨(R Z803 u8 8),Z6713,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u128 Z1651 128),(R u55 Z2824 55),(R Z4300 u120 120)⟩⟩,⟨⟨⟨Z185,(R Z4753 u8 8),Z185,Z185⟩,⟨(R u118 Z1137 118),Z6938,(R u118 Z1137 118),(R u118 Z1137 118)⟩,(R u101 Z1997 101),(R u128 Z3293 128)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z5189 u120 120),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u91 Z1381 91),Z7311,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2310 101),Z3690⟩,⟨⟨(R u74 Z708 74),Z6114,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1532,Z7655,Z1532,Z1532⟩,(R u121 Z2516 121),(R (R Z4036 u8 8) u120 120)⟩,⟨⟨Z829,Z6740,Z829,Z829⟩,(R (R Z1788 u3 3) u33 33),(R u121 Z2941 121),Z4404⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R Z4828 u8 8),(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z1201,Z6984,Z1201,Z1201⟩,(R u121 Z2102 121),Z3378⟩,⟨⟨(R Z590 u44 44),Z5447,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1400 27),Z7365,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2355 u38 38),Z3754⟩,⟨⟨Z734,Z6328,Z734,Z734⟩,⟨(R u27 Z1554 27),Z7754,(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u55 Z2606 55),Z4116⟩,⟨⟨(R u27 Z941 27),Z6785,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u116 Z1850 116),(R u121 Z2980 121),Z4488⟩⟩,⟨⟨⟨Z385,Z5068,Z385,Z385⟩,⟨Z1233,Z7068,Z1233,Z1233⟩,(R u108 (R u74 Z2158 74) 108),Z3470⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5975,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u85 Z1481 85),Z7444,(R u85 Z1481 85),(R u85 Z1481 85)⟩,Z2407,Z3859⟩,⟨⟨Z772,Z6476,Z772,Z772⟩,(R u91 Z1598 91),(R u118 Z2796 118),Z4188⟩,⟨⟨(R u116 Z1022 116),Z6829,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u57 Z3118 57),Z4572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z4596,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 Z1031 116),Z6839,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u101 Z1895 101),(R u121 Z3150 121)⟩,⟨⟨Z390,Z5079,Z390,Z390⟩,⟨Z1244,Z7076,Z1244,Z1244⟩,(R u108 Z2197 108),Z3546⟩,⟨⟨Z660,Z5994,Z660,Z660⟩,⟨(R u85 Z1493 85),Z7456,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2429,Z3864⟩,⟨⟨Z777,Z6536,Z777,Z777⟩,(R Z1630 u64 64),(R (R u118 (R Z2802 u117 117) 118) u120 120),Z4224⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4696 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,Z6918,Z1112,Z1112⟩,(R u37 Z1962 37),(R u128 (R u118 Z3199 118) 128)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5141,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u74 Z1345 74),Z7132,(R u74 Z1345 74),(R u74 Z1345 74)⟩,(R u108 Z2267 108),Z3616⟩,⟨⟨Z691,Z6065,Z691,Z691⟩,⟨Z1515,Z7541,Z1515,Z1515⟩,(R u128 (R u108 Z2467 108) 128),(R Z3992 u8 8)⟩,⟨⟨Z811,Z6720,Z811,Z811⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z2923 57),Z4328⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4761 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1154,Z6951,Z1154,Z1154⟩,(R (R Z2033 u8 8) u38 38),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩,⟨⟨(R u27 Z522 27),Z5211,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1387 91),Z7334,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2320 101),Z3708⟩,⟨⟨Z713,Z6139,Z713,Z713⟩,⟨Z1538,Z7691,Z1538,Z1538⟩,(R u116 Z2570 116),Z4056⟩,⟨⟨Z883,Z6767,Z883,Z883⟩,Z1815,(R u57 Z2948 57),Z4424⟩⟩,⟨⟨⟨Z336,(R (R Z4855 u8 8) u120 120),Z336,Z336⟩,⟨Z1216,Z6995,Z1216,Z1216⟩,Z2134,Z3386⟩,⟨⟨(R u74 Z602 74),Z5591,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1421 91),Z7401,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2379,Z3780⟩,⟨⟨Z755,Z6364,Z755,Z755⟩,(R u27 Z1566 27),(R Z2646 u119 119),Z4136⟩,⟨⟨(R u91 Z973 91),Z6796,(R u91 Z973 91),(R u91 Z973 91)⟩,(R u108 Z1855 108),(R u57 (R u27 Z3014 27) 57),Z4516⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z4616,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1036,Z6850,Z1036,Z1036⟩,(R u101 Z1933 101),(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z394,Z5106,Z394,Z394⟩,⟨(R Z1252 u120 120),Z7087,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u108 Z2205 108),Z3569⟩,⟨⟨(R Z669 u69 69),Z6008,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1502,Z7503,Z1502,Z1502⟩,Z2433,Z3874⟩,⟨⟨Z787,Z6548,Z787,Z787⟩,(R u128 Z1641 128),(R u55 Z2810 55),Z4248⟩⟩,⟨⟨⟨Z139,(R (R Z4712 u120 120) u124 124),Z139,Z139⟩,⟨(R u85 Z1126 85),Z6924,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R u55 (R u37 Z1972 37) 55),(R u118 Z3204 118)⟩,⟨⟨(R u74 Z491 74),Z5164,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1355,Z7147,Z1355,Z1355⟩,(R (R u108 Z2275 108) u124 124),Z3645⟩,⟨⟨Z700,Z6070,Z700,Z700⟩,⟨Z1521,Z7637,Z1521,Z1521⟩,(R u128 (R u108 Z2473 108) 128),(R Z4008 u8 8)⟩,⟨⟨Z819,Z6725,Z819,Z819⟩,(R Z1760 u66 66),(R u121 Z2930 121),Z4372⟩⟩,⟨⟨⟨Z287,(R Z4770 u8 8),Z287,Z287⟩,⟨(R u85 Z1176 85),Z6972,(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R Z2058 u120 120),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩,⟨⟨(R u91 Z554 91),Z5237,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),Z7345,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2341,Z3722⟩,⟨⟨Z717,Z6302,Z717,Z717⟩,⟨Z1542,Z7707,Z1542,Z1542⟩,(R u118 (R u116 Z2579 116) 118),Z4084⟩,⟨⟨Z922,Z6771,Z922,Z922⟩,Z1822,(R u57 Z2952 57),Z4444⟩⟩,⟨⟨⟨(R Z349 u69 69),(R (R Z4885 u8 8) u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R Z1225 u8 8),Z7004,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u108 Z2144 108),Z3434⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z5819 u120 120),(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1426 91),Z7426,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2388,Z3829⟩,⟨⟨Z760,Z6454,Z760,Z760⟩,(R u91 Z1585 91),(R u116 Z2689 116),Z4152⟩,⟨⟨(R u91 Z982 91),Z6801,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u116 Z1860 116),(R u121 (R u91 Z3041 91) 121),(R Z4540 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),(R Z4640 u124 124),(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z6869,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u118 (R u101 Z1937 101) 118),(R u128 (R u118 Z3186 118) 128)⟩,⟨⟨Z398,Z5113,Z398,Z398⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7109,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 Z2250 108),Z3589⟩,⟨⟨Z674,Z6042,Z674,Z674⟩,⟨Z1506,Z7512,Z1506,Z1506⟩,Z2439,Z3880⟩,⟨⟨Z796,Z6606,Z796,Z796⟩,(R u128 Z1648 128),(R u55 Z2817 55),Z4272⟩⟩,⟨⟨⟨Z173,(R Z4728 u124 124),Z173,Z173⟩,⟨(R u118 (R u85 Z1130 85) 118),Z6934,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,(R u101 Z1986 101),(R u128 Z3241 128)⟩,⟨⟨(R u74 Z504 74),Z5182,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1378 91),Z7301,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2291 37),Z3663⟩,⟨⟨Z705,Z6084,Z705,Z705⟩,⟨Z1529,Z7646,Z1529,Z1529⟩,(R u108 Z2479 108),(R Z4024 u8 8)⟩,⟨⟨Z825,Z6734,Z825,Z825⟩,Z1765,(R u121 Z2938 121),Z4388⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),(R Z4815 u8 8),(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1186 85),Z6977,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u57 Z2067 57),Z3372⟩,⟨⟨Z565,Z5420,Z565,Z565⟩,⟨(R u27 Z1397 27),Z7354,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2351 u38 38),Z3749⟩,⟨⟨Z728,Z6316,Z728,Z728⟩,⟨Z1546,Z7736,Z1546,Z1546⟩,(R u118 Z2585 118),Z4104⟩,⟨⟨(R Z932 u66 66),Z6781,(R Z932 u66 66),(R Z932 u66 66)⟩,(R (R Z1844 u44 44) u52 52),(R u121 Z2977 121),Z4464⟩⟩,⟨⟨⟨Z381,Z5060,Z381,Z381⟩,⟨Z1229,Z7054,Z1229,Z1229⟩,(R u108 Z2155 108),Z3446⟩,⟨⟨(R u108 Z611 108),Z5972,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1470,Z7436,Z1470,Z1470⟩,Z2401,Z3837⟩,⟨⟨Z768,Z6470,Z768,Z768⟩,(R u91 Z1592 91),(R (R (R u116 Z2699 116) u120 120) u124 124),(R Z4176 u120 120)⟩,⟨⟨(R Z1014 u52 52),Z6821,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R u116 (R u108 Z1864 108) 116),Z3105,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R Z4660 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z6892,Z1095,Z1095⟩,(R u118 (R u101 Z1941 101) 118),(R u118 Z3193 118)⟩,⟨⟨Z402,Z5132,Z402,Z402⟩,⟨Z1307,Z7123,Z1307,Z1307⟩,(R u108 Z2258 108),Z3603⟩,⟨⟨Z681,Z6058,Z681,Z681⟩,⟨Z1510,Z7525,Z1510,Z1510⟩,(R u108 Z2462 108),(R Z3976 u8 8)⟩,⟨⟨Z805,Z6715,Z805,Z805⟩,(R u128 Z1652 128),(R u55 Z2827 55),(R Z4304 u124 124)⟩⟩,⟨⟨⟨Z186,(R Z4754 u8 8),Z186,Z186⟩,⟨(R u118 Z1139 118),Z6940,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R u101 Z1999 101),(R u128 Z3294 128)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),(R Z5191 u124 124),(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u91 Z1382 91),Z7312,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u101 Z2311 101),Z3691⟩,⟨⟨(R u74 Z709 74),Z6122,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1533,Z7661,Z1533,Z1533⟩,(R u121 Z2523 121),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨(R u65 Z859 65),Z6742,(R u65 Z859 65),(R u65 Z859 65)⟩,(R (R Z1791 u3 3) u33 33),(R u121 Z2943 121),(R Z4408 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R Z4831 u8 8),(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z1206,Z6986,Z1206,Z1206⟩,(R u121 Z2109 121),Z3380⟩,⟨⟨(R u74 Z592 74),Z5457,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u27 Z1401 27),Z7371,(R u27 Z1401 27),(R u27 Z1401 27)⟩,Z2365,Z3756⟩,⟨⟨Z737,Z6332,Z737,Z737⟩,⟨(R u27 Z1558 27),Z7770,(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R Z2618 u52 52),Z4120⟩,⟨⟨(R u27 Z945 27),Z6787,(R u27 Z945 27),(R u27 Z945 27)⟩,Z1851,(R u121 Z2981 121),Z4496⟩⟩,⟨⟨⟨Z386,(R Z5069 u120 120),Z386,Z386⟩,⟨Z1235,Z7071,Z1235,Z1235⟩,(R u108 (R u74 Z2159 74) 108),Z3472⟩,⟨⟨(R Z642 u5 5),Z5982,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u85 Z1482 85),Z7445,(R u85 Z1482 85),(R u85 Z1482 85)⟩,Z2412,Z3860⟩,⟨⟨Z773,Z6494,Z773,Z773⟩,Z1606,(R u118 Z2797 118),Z4196⟩,⟨⟨(R u116 Z1025 116),Z6830,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u101 Z1889 101),(R u121 Z3132 121),(R Z4576 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4604,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 Z1033 116),Z6840,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1898 101),(R Z3155 u117 117)⟩,⟨⟨Z391,(R Z5084 u120 120),Z391,Z391⟩,⟨(R Z1249 u120 120),Z7083,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u108 Z2198 108),Z3550⟩,⟨⟨(R Z665 u69 69),Z5996,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1496,Z7462,Z1496,Z1496⟩,Z2430,Z3866⟩,⟨⟨Z780,Z6538,Z780,Z780⟩,(R Z1631 u64 64),(R (R u118 (R Z2803 u117 117) 118) u120 120),Z4228⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4700 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1122 85),Z6921,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R u37 Z1969 37),(R u128 Z3200 128)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z5158,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u74 Z1347 74),Z7137,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R (R u108 Z2270 108) u124 124),Z3619⟩,⟨⟨(R Z694 u10 10),Z6066,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1517,Z7552,Z1517,Z1517⟩,(R u108 Z2468 108),(R Z3996 u8 8)⟩,⟨⟨Z815,Z6721,Z815,Z815⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z2924 57),Z4332⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4764 u8 8) u120 120),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨Z1156,Z6953,Z1156,Z1156⟩,(R (R Z2034 u8 8) u38 38),(R u128 (R Z3313 u124 124) 128)⟩,⟨⟨(R u27 Z531 27),Z5213,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1388 91),Z7337,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2322 101),Z3713⟩,⟨⟨(R u74 Z714 74),Z6140,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1539,Z7692,Z1539,Z1539⟩,(R u116 Z2571 116),Z4064⟩,⟨⟨Z898,Z6768,Z898,Z898⟩,Z1817,(R u57 Z2949 57),Z4428⟩⟩,⟨⟨⟨Z343,(R (R Z4856 u8 8) u124 124),Z343,Z343⟩,⟨Z1219,Z6996,Z1219,Z1219⟩,(R (R Z2140 u10 10) u44 44),Z3388⟩,⟨⟨(R u74 Z603 74),Z5601,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1422 91),Z7403,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2380,Z3784⟩,⟨⟨Z757,Z6449,Z757,Z757⟩,(R u27 Z1572 27),(R u116 Z2676 116),Z4140⟩,⟨⟨(R u91 Z977 91),Z6797,(R u91 Z977 91),(R u91 Z977 91)⟩,(R u116 Z1856 116),(R u57 (R u27 Z3015 27) 57),Z4520⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z4624,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨(R u85 Z1070 85),Z6851,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u118 (R u101 Z1934 101) 118),(R Z3181 u64 64)⟩,⟨⟨Z395,Z5107,Z395,Z395⟩,⟨(R Z1253 u120 120),Z7089,(R Z1253 u120 120),(R Z1253 u120 120)⟩,Z2207,Z3570⟩,⟨⟨(R Z670 u69 69),Z6030,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1503,Z7504,Z1503,Z1503⟩,Z2434,Z3875⟩,⟨⟨Z789,Z6552,Z789,Z789⟩,(R u128 Z1642 128),(R u55 Z2811 55),Z4252⟩⟩,⟨⟨⟨Z141,(R Z4716 u120 120),Z141,Z141⟩,⟨(R u85 Z1127 85),Z6926,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R u37 Z1973 37),Z3211⟩,⟨⟨(R u74 Z497 74),Z5171,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u27 Z1363 27),Z7293,(R u27 Z1363 27),(R u27 Z1363 27)⟩,Z2276,Z3656⟩,⟨⟨(R u74 Z702 74),Z6072,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1526,Z7638,Z1526,Z1526⟩,(R u108 Z2474 108),(R Z4012 u8 8)⟩,⟨⟨Z820,Z6726,Z820,Z820⟩,(R Z1761 u66 66),(R u121 Z2933 121),Z4376⟩⟩,⟨⟨⟨Z288,(R Z4771 u8 8),Z288,Z288⟩,⟨(R u85 Z1177 85),Z6973,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2061 u120 120),Z3337⟩,⟨⟨(R u91 Z557 91),Z5261,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1392 91),Z7347,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2342,Z3742⟩,⟨⟨Z721,Z6308,Z721,Z721⟩,⟨Z1543,Z7718,Z1543,Z1543⟩,(R u118 (R u116 Z2580 116) 118),Z4088⟩,⟨⟨Z924,Z6773,Z924,Z924⟩,Z1825,(R u57 Z2953 57),Z4452⟩⟩,⟨⟨⟨(R Z350 u69 69),(R (R Z4886 u8 8) u124 124),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R Z1226 u8 8),Z7010,(R Z1226 u8 8),(R Z1226 u8 8)⟩,(R u108 Z2145 108),Z3437⟩,⟨⟨(R u108 (R u74 Z607 74) 108),(R Z5829 u124 124),(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1428 91),Z7428,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2389,Z3830⟩,⟨⟨Z761,Z6456,Z761,Z761⟩,(R u91 Z1586 91),(R (R (R u116 Z2694 116) u120 120) u124 124),Z4156⟩,⟨⟨Z989,Z6818,Z989,Z989⟩,(R u116 (R u108 Z1861 108) 116),(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z4544 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z4644,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z6887,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u101 Z1938 101),(R u128 Z3187 128)⟩,⟨⟨Z399,Z5114,Z399,Z399⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7110,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 Z2253 108),Z3593⟩,⟨⟨Z675,Z6044,Z675,Z675⟩,⟨Z1507,Z7516,Z1507,Z1507⟩,Z2444,Z3881⟩,⟨⟨(R Z799 u8 8),Z6608,(R Z799 u8 8),(R Z799 u8 8)⟩,Z1649,(R u55 Z2819 55),Z4276⟩⟩,⟨⟨⟨Z174,(R Z4736 u8 8),Z174,Z174⟩,⟨(R u118 (R u85 Z1131 85) 118),Z6935,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,(R u101 Z1988 101),(R u128 Z3247 128)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R (R Z5187 u120 120) u124 124),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u91 Z1379 91),Z7308,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2304 101),Z3670⟩,⟨⟨Z706,Z6112,Z706,Z706⟩,⟨Z1530,Z7647,Z1530,Z1530⟩,(R u128 (R u108 Z2480 108) 128),(R Z4028 u8 8)⟩,⟨⟨Z826,Z6736,Z826,Z826⟩,Z1773,(R u121 Z2939 121),Z4392⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R Z4826 u8 8),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1188 85),Z6982,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u121 Z2093 121),Z3373⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z5424,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1398 27),Z7356,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2353 u38 38),Z3750⟩,⟨⟨Z731,Z6318,Z731,Z731⟩,⟨Z1549,Z7742,Z1549,Z1549⟩,(R u118 Z2586 118),(R Z4108 u120 120)⟩,⟨⟨(R Z934 u66 66),Z6782,(R Z934 u66 66),(R Z934 u66 66)⟩,(R u108 Z1846 108),(R u121 Z2978 121),Z4472⟩⟩,⟨⟨⟨Z382,Z5061,Z382,Z382⟩,⟨Z1230,Z7059,Z1230,Z1230⟩,(R u108 (R u74 Z2156 74) 108),Z3456⟩,⟨⟨Z618,Z5973,Z618,Z618⟩,⟨(R Z1473 u21 21),Z7438,(R Z1473 u21 21),(R Z1473 u21 21)⟩,Z2404,Z3854⟩,⟨⟨Z770,Z6472,Z770,Z770⟩,(R u91 Z1596 91),(R u55 (R u37 Z2712 37) 55),(R Z4180 u124 124)⟩,⟨⟨Z1018,Z6823,Z1018,Z1018⟩,(R u37 Z1880 37),(R u57 Z3106 57),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R Z4664 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1106,Z6893,Z1106,Z1106⟩,(R u37 Z1959 37),(R u128 (R u118 Z3195 118) 128)⟩,⟨⟨Z403,(R Z5134 u120 120),Z403,Z403⟩,⟨Z1329,Z7128,Z1329,Z1329⟩,(R u108 Z2260 108),Z3613⟩,⟨⟨Z685,Z6060,Z685,Z685⟩,⟨Z1511,Z7526,Z1511,Z1511⟩,(R u128 Z2464 128),(R Z3980 u8 8)⟩,⟨⟨Z808,Z6716,Z808,Z808⟩,Z1653,(R u55 Z2869 55),Z4308⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4755 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u118 Z1140 118),Z6947,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z2009 u119 119),(R u128 Z3300 128)⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5192,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u91 Z1383 91),Z7315,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u101 Z2313 101),Z3692⟩,⟨⟨(R u74 Z710 74),Z6132,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1534,Z7673,Z1534,Z1534⟩,(R Z2537 u117 117),(R Z4044 u8 8)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z6743,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1812,(R u121 Z2945 121),(R Z4412 u124 124)⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),(R Z4838 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1208,Z6987,Z1208,Z1208⟩,Z2112,Z3382⟩,⟨⟨(R u74 Z593 74),Z5472,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u27 Z1402 27),Z7372,(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2376,Z3757⟩,⟨⟨Z739,Z6354,Z739,Z739⟩,⟨(R u27 Z1559 27),Z7782,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u116 Z2623 116),Z4124⟩,⟨⟨(R u91 Z964 91),Z6788,(R u91 Z964 91),(R u91 Z964 91)⟩,(R u116 (R u108 Z1852 108) 116),(R u121 Z2982 121),(R Z4500 u120 120)⟩⟩,⟨⟨⟨Z387,Z5072,Z387,Z387⟩,⟨Z1238,Z7072,Z1238,Z1238⟩,Z2170,Z3475⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5984,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨Z1483,Z7447,Z1483,Z1483⟩,Z2418,Z3861⟩,⟨⟨Z774,Z6496,Z774,Z774⟩,Z1620,(R u118 Z2799 118),Z4200⟩,⟨⟨(R u116 Z1028 116),Z6831,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1890 101),(R u121 Z3137 121),(R Z4580 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19991 ok19991)
