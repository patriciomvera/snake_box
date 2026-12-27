import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s19969 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150611973642008690728) (lf 57349) (lf 57349)) (node (lf 33538124898341) (lf 118760544075846) (lf 33538124898341) (lf 33538124898341)) (lf 14832795804) (lf 3195173)) (node (node (lf 14161191059) (lf 954862083492184116) (lf 14161191059) (lf 14161191059)) (lf 134702591025317) (lf 1958125) (lf 3441023)) (node (node (lf 102265185853586) (lf 16577511494) (lf 102265185853586) (lf 102265185853586)) (lf 68723839311925) (lf 1040503) (lf 9371810764144247308312)) (node (node (lf 11476967587) (lf 14765162516) (lf 11476967587) (lf 11476967587)) (lf 1908935) (lf 9445881521099733975230) (lf 9150539909450900865052))) (node (node (node (lf 73733) (lf 7822230229749414133804) (lf 73733) (lf 73733)) (node (lf 61026184060971) (lf 15973711982) (lf 61026184060971) (lf 61026184060971)) (lf 70925010280481) (lf 3506485)) (node (node (lf 117108257235091) (lf 105560633245760) (lf 117108257235091) (lf 117108257235091)) (lf 2023615) (lf 69826572574767) (lf 6641539518842936737816)) (node (node (lf 990879889489084564) (lf 84671522357256) (lf 990879889489084564) (lf 990879889489084564)) (lf 103915996946589) (lf 141303956185305) (lf 9150620972045170425880)) (node (node (lf 6641602578041397330052) (lf 140747824168986) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 119311307530389) (lf 70926889590849) (lf 6641602572536254922782))) (node (node (node (lf 13355901063) (lf 9298023798844391161900) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622121) (lf 7969786154746709934100) (lf 35737416622121) (lf 35737416622121)) (lf 1099008067021611234) (lf 3342663)) (node (node (lf 2080579607) (lf 117655261151318) (lf 2080579607) (lf 2080579607)) (lf 12953526441) (lf 1007699) (lf 9150341748868272947224)) (node (node (lf 122608365592731) (lf 9445453616455050592264) (lf 122608365592731) (lf 122608365592731)) (lf 17114341567) (lf 2056379) (lf 6862945485923151052828)) (node (node (lf 1384489) (lf 118758262374436) (lf 1384489) (lf 1384489)) (lf 122609976631495) (lf 141304157634752) (lf 6420241649148895789096))) (node (node (node (lf 1215997190170861574) (lf 810743597954924590) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 12953460905) (lf 1062958374717014052) (lf 12953460905) (lf 12953460905)) (lf 57731273498665) (lf 3342703)) (node (node (lf 119309428007061) (lf 16577003528) (lf 119309428007061) (lf 119309428007061)) (lf 9224227824150620029098) (lf 8121131093) (lf 9150368770466037219352)) (node (node (lf 53328528777241) (lf 108861181181966) (lf 53328528777241) (lf 53328528777241)) (lf 141300197728433) (lf 9445872513900345131196) (lf 783712104586002460)) (node (node (lf 8560118009301034107016) (lf 103365904662576) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 66526426865689) (lf 3293455) (lf 7822284270745919422504)))) (node (node (node (node (lf 286727) (lf 1134999473396514856) (lf 286727) (lf 286727)) (node (lf 130303739125925) (lf 15839313990) (lf 130303739125925) (lf 130303739125925)) (lf 1826911) (lf 3195179)) (node (node (lf 7748434236364146507923) (lf 1116991671688364084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9002857884217955877012) (lf 1958115) (lf 6198808653873847435288)) (node (node (lf 33537051025429) (lf 14899634270) (lf 33537051025429) (lf 33537051025429)) (lf 68723570810925) (lf 2089207) (lf 9150539907251877609496)) (node (node (lf 8338730055520019054755) (lf 130851816718356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1777801) (lf 70927023841401) (lf 85769423945756))) (node (node (node (lf 10000343173) (lf 9297969755648862617644) (lf 10000343173) (lf 10000343173)) (node (lf 96218744414351) (lf 130856782774366) (lf 96218744414351) (lf 96218744414351)) (lf 15504007331) (lf 3440955)) (node (node (lf 99516339658901) (lf 1026926275673751616) (lf 99516339658901) (lf 99516339658901)) (lf 9076653869361316282518) (lf 1648386740367253550) (lf 711652310450946072)) (node (node (lf 18144022454287) (lf 96766150443016) (lf 18144022454287) (lf 18144022454287)) (lf 7084401006900703232156) (lf 9445854497302812360888) (lf 9372080980121890029592)) (node (node (lf 8412526040113556504708) (lf 103364830920736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 134705007206549) (lf 70926621089889) (lf 7895981169550786134046))) (node (node (node (lf 1188972292462395396) (lf 9150539918246993887276) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 62126769446957) (lf 1062971568185655322) (lf 62126769446957) (lf 62126769446957)) (lf 1099008067021611172) (lf 3178841)) (node (node (lf 10671546515) (lf 139646433362016) (lf 10671546515) (lf 10671546515)) (lf 16711622825) (lf 2007267) (lf 7084324427007554584600)) (node (node (lf 8191075032088930599054) (lf 7969786148149640167432) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 12819226783) (lf 139105067180253) (lf 6420241642551826022428)) (node (node (lf 57727649128457) (lf 15839035428) (lf 57727649128457) (lf 57727649128457)) (lf 9076798002144061571222) (lf 3547567) (lf 7822194198753371848744))) (node (node (node (lf 95668115988614) (lf 1035923578652721198) (lf 95668115988614) (lf 95668115988614)) (node (lf 1482931) (lf 999920078051590232) (lf 1482931) (lf 1482931)) (lf 66528037642341) (lf 3375481)) (node (node (lf 7969822190145161560200) (lf 12013699092) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1548349) (lf 7852564533) (lf 810731503327019032)) (node (node (lf 10625756950164884652056) (lf 127552879132686) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 9445602264933595480224) (lf 2089087) (lf 7084360458003596869660)) (node (node (lf 1342104577746755618) (lf 122057602613296) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 12691900407449987481624) (lf 3227925) (lf 864783494948585512)))) (node (node (node (node (lf 1204357) (lf 9372080988917983051816) (lf 1204357) (lf 1204357)) (node (lf 130304812916909) (lf 122060286967896) (lf 130304812916909) (lf 130304812916909)) (lf 17047478486) (lf 3178801)) (node (node (lf 46732801155093) (lf 102262098362426) (lf 46732801155093) (lf 46732801155093)) (lf 1515687) (lf 2056363) (lf 7084252369413516525592)) (node (node (lf 103914386186389) (lf 2023660) (lf 103914386186389) (lf 103914386186389)) (lf 139101174472891) (lf 70926621024345) (lf 83570400690200)) (node (node (lf 55528894308389) (lf 93468823470106) (lf 55528894308389) (lf 55528894308389)) (lf 14430150867) (lf 70927023808625) (lf 1116978477548830748))) (node (node (node (lf 1105927) (lf 837764095133827116) (lf 1105927) (lf 1105927)) (node (lf 7010555477762724118670) (lf 140753058660456) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 13134604255219359170596) (lf 3195205)) (node (node (lf 117108525670533) (lf 1135012667536048192) (lf 117108525670533) (lf 117108525670533)) (lf 3825639449) (lf 140203773452463) (lf 6420223625954293252120)) (node (node (lf 88521357615255) (lf 14765064200) (lf 88521357615255) (lf 88521357615255)) (lf 9298023808193998979228) (lf 8523849851) (lf 6862900449926877265948)) (node (node (lf 11342766243) (lf 122056528871456) (lf 11342766243) (lf 11342766243)) (lf 1098997070630109332) (lf 116061638501487749844697152) (lf 7084333437505344225310))) (node (node (node (lf 1122439) (lf 1116987273641721900) (lf 1122439) (lf 1122439)) (node (lf 11216124835161333678124) (lf 1062946279820492832) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 131407143526567) (lf 3318163)) (node (node (lf 18143619768329) (lf 1035953266137808996) (lf 18143619768329) (lf 18143619768329)) (lf 33539064422427) (lf 2023635) (lf 774702706307989528)) (node (node (lf 1318945) (lf 9445804897225986129928) (lf 1318945) (lf 1318945)) (lf 35738356162593) (lf 141304224653533) (lf 774704904257503260)) (node (node (lf 128104447402149) (lf 108863060230186) (lf 128104447402149) (lf 128104447402149)) (lf 53332287348821) (lf 3227913) (lf 9150359772062875484200))) (node (node (node (lf 1319049) (lf 1144009971320225838) (lf 1319049) (lf 1319049)) (node (lf 1482805) (lf 1071986469256413288) (lf 1482805) (lf 1482805)) (lf 16712016103) (lf 3473785)) (node (node (lf 1270046982769180699) (lf 16577200160) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 68723839311931) (lf 16712114389) (lf 837753100017549336)) (node (node (lf 10805829789) (lf 84672327663636) (lf 10805829789) (lf 10805829789)) (lf 178127595274244) (lf 141304358985951) (lf 837755299040804892)) (node (node (lf 12550774955) (lf 140749300564016) (lf 12550774955) (lf 12550774955)) (lf 16711885015) (lf 3195163) (lf 954855486422417448)))) (node (node (node (node (lf 1335443) (lf 783720900679024684) (lf 1335443) (lf 1335443)) (node (lf 1062952877965025450) (lf 140751984918616) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 139652943757470) (lf 3375413)) (node (node (lf 83418980840614172431630340) (lf 963875879816708160) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1466535) (lf 16980484269) (lf 702645112269930520)) (node (node (lf 121506840682645) (lf 17181892736) (lf 121506840682645) (lf 121506840682645)) (lf 139101174472885) (lf 113643491687329514818043960) (lf 8486529178191163850776)) (node (node (lf 99517413499043) (lf 14765211674) (lf 99517413499043) (lf 99517413499043)) (lf 1744981) (lf 70927023743041) (lf 6420223629252828135454))) (node (node (node (lf 9597689991) (lf 7896071249239915102252) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 6051252713483388846100) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 134706081112293) (lf 3162439)) (node (node (lf 7822230220957885309074) (lf 9372081002112122585152) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12953526453) (lf 70926084202545) (lf 756688306724732952)) (node (node (lf 87421577519247) (lf 130851011411976) (lf 87421577519247) (lf 87421577519247)) (lf 8523341883) (lf 2072827) (lf 711654510547943452)) (node (node (lf 11745419427) (lf 140748226822176) (lf 11745419427) (lf 11745419427)) (lf 103367511432038939215151126) (lf 141304224751809) (lf 864777996316704798))) (node (node (node (lf 1171471) (lf 1135001672419770412) (lf 1171471) (lf 1171471)) (node (lf 12953460911) (lf 8781623044573571514400) (lf 12953460911) (lf 12953460911)) (lf 9076870067985174806694) (lf 3211631)) (node (node (lf 48930482233353) (lf 1135043453861691504) (lf 48930482233353) (lf 48930482233353)) (lf 103916399583387) (lf 1859795) (lf 6641611576436974796824)) (node (node (lf 35736342749209) (lf 90169483231246) (lf 35736342749209) (lf 35736342749209)) (lf 35737953509409) (lf 139104664527037) (lf 9371720694350722990108)) (node (node (lf 128104447385737) (lf 127554758180906) (lf 128104447385737) (lf 128104447385737)) (lf 53332287348761) (lf 3162383) (lf 783718700582027304))) (node (node (node (lf 1204243) (lf 7084387492795500675124) (lf 1204243) (lf 1204243)) (lf 93091568025198314593337364) (lf 136904835899561) (lf 3416479)) (node (node (lf 837756402579759250) (lf 12013928496) (lf 837756402579759250) (lf 837756402579759250)) (lf 33539064438813) (lf 16980549813) (lf 864774697781821464)) (node (node (lf 12953329817) (lf 96766955749396) (lf 12953329817) (lf 12953329817)) (lf 15503909063) (lf 140204578824415) (lf 864776897878818844)) (node (node (lf 837765199746654370) (lf 127555966140476) (lf 837765199746654370) (lf 837765199746654370)) (lf 16711884953) (lf 3211553) (lf 1134999473396383784))))) (node (node (node (node (node (lf 155653) (lf 1035920280788975656) (lf 155653) (lf 155653)) (node (lf 33538393350181) (lf 14765572166) (lf 33538393350181) (lf 33538393350181)) (lf 16913244316) (lf 3227941)) (node (node (lf 10403111059) (lf 8412670159695316156468) (lf 10403111059) (lf 10403111059)) (lf 103915996881045) (lf 1941731) (lf 3539327)) (node (node (lf 1286173) (lf 14496981080) (lf 1286173) (lf 1286173)) (lf 35738221912093) (lf 974951) (lf 7896161310237346398232)) (node (node (lf 15235063971) (lf 122055723565076) (lf 15235063971) (lf 15235063971)) (lf 1630345) (lf 9445881518900173848766) (lf 963856088607408156))) (node (node (node (lf 2483200005) (lf 810742497369554988) (lf 2483200005) (lf 2483200005)) (node (lf 61026184060943) (lf 17181671552) (lf 61026184060943) (lf 61026184060943)) (lf 6913040483) (lf 3522869)) (node (node (lf 99516339626131) (lf 1116998268757999680) (lf 99516339626131) (lf 99516339626131)) (lf 1368215) (lf 69826438291503) (lf 6862900447727854010392)) (node (node (lf 990895282853224602) (lf 87970057289736) (lf 990895282853224602) (lf 990895282853224602)) (lf 139100905971885) (lf 141303956185273) (lf 1116976278525575192)) (node (node (lf 8412526040113757855906) (lf 90170691190816) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 121510330785941) (lf 70926889525345) (lf 6862963501421172195358))) (node (node (node (lf 13356032135) (lf 9371810775139363586092) (lf 13356032135) (lf 13356032135)) (node (lf 62125695688745) (lf 8781623037976501747732) (lf 62125695688745) (lf 62125695688745)) (lf 1062977070778040484) (lf 3391829)) (node (node (lf 5838675991) (lf 1117010363385905238) (lf 5838675991) (lf 5838675991)) (lf 12953526425) (lf 111830139851395718072385586) (lf 6420241640352802766872)) (node (node (lf 122606218043535) (lf 8781388844198808289288) (lf 122606218043535) (lf 122606218043535)) (lf 12819325103) (lf 2072701) (lf 7084306414808068325404)) (node (node (lf 26940786647049) (lf 14765293604) (lf 26940786647049) (lf 26940786647049)) (lf 122609976631447) (lf 3195139) (lf 6641602578033813061672))) (node (node (node (lf 10671480967) (lf 7084387489496965791790) (lf 10671480967) (lf 10671480967)) (node (lf 864788446912544936) (lf 1071977668599988260) (lf 864788446912544936) (lf 864788446912544936)) (lf 66528037642343) (lf 3482023)) (node (node (lf 6789122479188201341064) (lf 972875934930239496) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 9224227824150620029082) (lf 8121131061) (lf 9371729699350954491928)) (node (node (lf 53330676293661) (lf 118756785979406) (lf 53330676293661) (lf 53330676293661)) (lf 7121298999747529801888) (lf 9445872513899808129212) (lf 9150368772665060474908)) (node (node (lf 1400875) (lf 108863462883376) (lf 1400875) (lf 1400875)) (lf 66526963769369) (lf 3326223) (lf 864783493874843688)))) (node (node (node (node (lf 286739) (lf 1144006672785473576) (lf 286739) (lf 286739)) (node (lf 130304812884139) (lf 130855172161606) (lf 130304812884139) (lf 130304812884139)) (lf 69825498701911) (lf 3244331)) (node (node (lf 1220629) (lf 1135006070466281524) (lf 1220629) (lf 1220629)) (lf 93696104730989123072213014) (lf 2056431) (lf 6346382606463792283672)) (node (node (lf 33537319477269) (lf 15570722920) (lf 33537319477269) (lf 33537319477269)) (lf 106115557187765) (lf 2023655) (lf 963853889584152600)) (node (node (lf 1351717) (lf 140747421515796) (lf 1351717) (lf 1351717)) (lf 1908873) (lf 70927023841393) (lf 1116978477548699676))) (node (node (node (lf 11074084997) (lf 9371756731943835041836) (lf 11074084997) (lf 11074084997)) (node (lf 105015105904783) (lf 140752387571806) (lf 105015105904783) (lf 105015105904783)) (lf 1859747) (lf 3350935)) (node (node (lf 117108525703317) (lf 9150611986836148224064) (lf 117108525703317) (lf 117108525703317)) (lf 1515577) (lf 1648386740300070958) (lf 711652311524687896)) (node (node (lf 52229017165851) (lf 103363220307976) (lf 52229017165851) (lf 52229017165851)) (lf 9298023808194401697964) (lf 9445854497302812229816) (lf 6198817663272125448220)) (node (node (lf 8412526040113757855876) (lf 108862389141536) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 1098999269854716114) (lf 70926621089857) (lf 774706003769131038))) (node (node (node (lf 9740061028098481635332) (lf 9371900847131911159852) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446953) (lf 990882088712699936) (lf 62126769446953) (lf 62126769446953)) (lf 1892455) (lf 3211609)) (node (node (lf 14429642899) (lf 1135043453861691488) (lf 14429642899) (lf 14429642899)) (lf 16711622809) (lf 2007251) (lf 7822194189957278826520)) (node (node (lf 8191210140627843104918) (lf 8781650052977196253192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 17114325167) (lf 139105067049149) (lf 6641602571436743295004)) (node (node (lf 89464347826477860678582308) (lf 130852890460196) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 9076770979996205891734) (lf 3383707) (lf 774711501327269928))) (node (node (node (lf 1171593) (lf 95665028595758) (lf 1171593) (lf 1171593)) (node (lf 1532083) (lf 9445804941206451241048) (lf 1532083) (lf 1532083)) (lf 62129454227497) (lf 3408249)) (node (node (lf 1269787) (lf 12013748250) (lf 1269787) (lf 1269787)) (lf 35738222026805) (lf 7852433461) (lf 7084387477402337886232)) (node (node (lf 10625756967207516225564) (lf 15838855182) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 9445602264933327044768) (lf 70927023726687) (lf 810733701276532764)) (node (node (lf 1342104577880973346) (lf 127555160834096) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 14564384981) (lf 3277077) (lf 9150449844055423057960)))) (node (node (node (node (lf 1335429) (lf 6641611587432091074604) (lf 1335429) (lf 1335429)) (node (lf 130304812884133) (lf 127557845188696) (lf 130304812884133) (lf 130304812884133)) (lf 14967029918) (lf 3211569)) (node (node (lf 46732801187861) (lf 954868680561950784) (lf 46732801187861) (lf 46732801187861)) (lf 1515671) (lf 1126030764565872810) (lf 7822122132363240767512)) (node (node (lf 121506572230805) (lf 15973376110) (lf 121506572230805) (lf 121506572230805)) (lf 139100906021037) (lf 113643749955258445950943320) (lf 1116976278525444120)) (node (node (lf 55528894341157) (lf 96767358402586) (lf 55528894341157) (lf 55528894341157)) (lf 14295916691) (lf 70927023808609) (lf 1134992876326748188))) (node (node (node (lf 1006706695) (lf 9150422824656682041388) (lf 1006706695) (lf 1006706695)) (node (lf 8781505959783715651750) (lf 15973843054) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 130307766132963) (lf 3260741)) (node (node (lf 117110136348821) (lf 1144019866925006912) (lf 117110136348821) (lf 117110136348821)) (lf 8120639541) (lf 139654017630382) (lf 7084306412609045069848)) (node (node (lf 105014166282395) (lf 122054918258696) (lf 105014166282395) (lf 105014166282395)) (lf 4362592315) (lf 8389615675) (lf 7084261378811794538524)) (node (node (lf 11745435815) (lf 127554087092256) (lf 11745435815) (lf 11745435815)) (lf 1098999269854716052) (lf 141304359002361) (lf 783713204097630238))) (node (node (node (lf 11342651529) (lf 1144008871808598060) (lf 11342651529) (lf 11342651529)) (node (lf 11216124835161333678120) (lf 1062952876890357792) (lf 11216124835161333678120) (lf 11216124835161333678120)) (lf 9076870068535266394278) (lf 3514795)) (node (node (lf 18143619751945) (lf 9150621013826612281444) (lf 18143619751945) (lf 18143619751945)) (lf 94905178124558541550665754) (lf 2056419) (lf 9150359763266782461976)) (node (node (lf 18144022470681) (lf 81373390077966) (lf 18144022470681) (lf 18144022470681)) (lf 35738221944865) (lf 141304224653501) (lf 8412490002516081475612)) (node (node (lf 101716705222821) (lf 118758665027626) (lf 101716705222821) (lf 101716705222821)) (lf 66526426882133) (lf 3260681) (lf 9297933724652820332584))) (node (node (node (lf 1450121) (lf 8486529190285791756334) (lf 1450121) (lf 1450121)) (lf 33538661720085) (lf 136904835915945) (lf 3187075)) (node (node (lf 1270046982634954770) (lf 12013830180) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 33539064504365) (lf 16712114357) (lf 837753101091291160)) (node (node (lf 106113677910173) (lf 87970862596116) (lf 106113677910173) (lf 106113677910173)) (lf 1630279) (lf 141304358887647) (lf 9150422815860589019164)) (node (node (lf 11745452195) (lf 108864268189756) (lf 11745452195) (lf 11745452195)) (lf 14564384921) (lf 3244315) (lf 9150539916047970631720)))) (node (node (node (node (lf 89070240841860) (lf 9150368781461153497132) (lf 89070240841860) (lf 89070240841860)) (node (lf 1062952877965025444) (lf 14899970142) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 70925010329689) (lf 3391797)) (node (node (lf 83418980840616371656237060) (lf 963875880890449984) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 1466519) (lf 138554371768492) (lf 9150287705672744402968)) (node (node (lf 121508719763613) (lf 129756869058648) (lf 121508719763613) (lf 121508719763613)) (lf 106115557073053) (lf 141303956283625) (lf 1026904285441196056)) (node (node (lf 99517413531813) (lf 127553684439066) (lf 99517413531813) (lf 99517413531813)) (lf 5973385237) (lf 70927023611969) (lf 7084306415907579953182))) (node (node (node (lf 10134610055) (lf 864785692898099244) (lf 10134610055) (lf 10134610055)) (node (lf 1450033) (lf 6493974571253223391252) (lf 1450033) (lf 1450033)) (lf 130307766132901) (lf 3211591)) (node (node (lf 7822230218758660702340) (lf 963886874932985940) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12416622761) (lf 70926084153393) (lf 8412471985918548705304)) (node (node (lf 122606218076311) (lf 140746616209416) (lf 122606218076311) (lf 122606218076311)) (lf 12953575611) (lf 16980598971) (lf 9297870667660967264284)) (node (node (lf 15503515811) (lf 93469494558756) (lf 15503515811) (lf 15503515811)) (lf 122610110882003) (lf 141304291885304) (lf 864777997390446622))) (node (node (node (lf 148436083138566) (lf 1144008871808729132) (lf 148436083138566) (lf 148436083138566)) (node (lf 106114751766697) (lf 9445705831228323332128) (lf 106114751766697) (lf 106114751766697)) (lf 1908841) (lf 3244399)) (node (node (lf 84628054252200188107210772) (lf 1144050653250650224) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 138001394393243) (lf 1728691) (lf 7084333434206809341976)) (node (node (lf 53328528793625) (lf 93468018163726) (lf 53328528793625) (lf 53328528793625)) (lf 70922862469153) (lf 139104664395965) (lf 6641611578635998052380)) (node (node (lf 6789194545579406164104) (lf 15839084586) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 66526426882073) (lf 3211535) (lf 783718701655769128))) (node (node (node (lf 1812111379) (lf 9297996781644673400884) (lf 1812111379) (lf 1812111379)) (lf 93091568007182266614972436) (lf 15638241449) (lf 3539325)) (node (node (lf 86871888846994) (lf 16577331248) (lf 86871888846994) (lf 86871888846994)) (lf 68723570860077) (lf 16443547861) (lf 8412580072309605793816)) (node (node (lf 1335331) (lf 103364025614356) (lf 1335331) (lf 1335331)) (lf 14430036103) (lf 140203773386943) (lf 9150449837458353291292)) (node (node (lf 1417261) (lf 15839232060) (lf 1417261) (lf 1417261)) (lf 1117012018962530456) (lf 3244321) (lf 1144006672785342504))))) (node (node (node (node (node (lf 286725) (lf 9150620980841263448104) (lf 286725) (lf 286725)) (node (lf 97318390292645) (lf 122059079008326) (lf 97318390292645) (lf 97318390292645)) (lf 138553297895580) (lf 3457321)) (node (node (lf 14161207443) (lf 9150539922645040398388) (lf 14161207443) (lf 14161207443)) (lf 9002857885867424759972) (lf 2056429) (lf 3309953)) (node (node (lf 18143888236565) (lf 16577658968) (lf 18143888236565) (lf 18143888236565)) (lf 68723839311917) (lf 974935) (lf 954846690329395224)) (node (node (lf 11476983971) (lf 127553281785876) (lf 11476983971) (lf 11476983971)) (lf 15637995657) (lf 9408965512754617893054) (lf 1026906483659112476))) (node (node (node (lf 172037) (lf 810742498443296812) (lf 172037) (lf 172037)) (node (lf 61026049810447) (lf 127558247841886) (lf 61026049810447) (lf 61026049810447)) (lf 1876195) (lf 3359031)) (node (node (lf 117108525670547) (lf 1135012667535917120) (lf 117108525670547) (lf 117108525670547)) (lf 2023591) (lf 1648386740367253606) (lf 7084261376612771282968)) (node (node (lf 990895282853224596) (lf 90169080578056) (lf 990895282853224596) (lf 990895282853224596)) (lf 139100905971869) (lf 141303956054201) (lf 1134990677303492632)) (node (node (lf 8412490009117514285188) (lf 93469226123296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 134705007239381) (lf 70926889525313) (lf 7084324430306089467934))) (node (node (node (lf 1122313) (lf 954857685445673004) (lf 1122313) (lf 1122313)) (node (lf 62126769446959) (lf 9445705824631253565460) (lf 62126769446959) (lf 62126769446959)) (lf 1099005867797004452) (lf 3490133)) (node (node (lf 10671562903) (lf 136347495825504) (lf 10671562903) (lf 10671562903)) (lf 16711688377) (lf 2023669) (lf 6641602569237720039448)) (node (node (lf 122608365592719) (lf 9445471630853560107016) (lf 122608365592719) (lf 122608365592719)) (lf 12819325087) (lf 14020102025499227619388) (lf 756690505747988508)) (node (node (lf 57727649128485) (lf 122056797306916) (lf 57727649128485) (lf 57727649128485)) (lf 122609976533143) (lf 3318163) (lf 6862963506918730334248))) (node (node (node (lf 11745222791) (lf 864786792409727022) (lf 11745222791) (lf 11745222791)) (node (lf 434227) (lf 1062952877964099632) (lf 434227) (lf 434227)) (lf 62129454243881) (lf 3391859)) (node (node (lf 7969714099905612644488) (lf 12013649934) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9224218816401005428890) (lf 8389566549) (lf 7084360455804573614104)) (node (node (lf 53330676293657) (lf 14765113358) (lf 53330676293657) (lf 53330676293657)) (lf 9445602264933595545776) (lf 9335178535360133824700) (lf 9371729701549977747484)) (node (node (lf 1342097980676988962) (lf 118759067680816) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 12691792317210438565912) (lf 3178773) (lf 8412580081105698816040)))) (node (node (node (node (lf 1161947396767268868) (lf 9298275998224501112872) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 103915728511141) (lf 140750776959046) (lf 103915728511141) (lf 103915728511141)) (lf 69825498701855) (lf 3309867)) (node (node (lf 29139004497941) (lf 864793389479493690) (lf 29139004497941) (lf 29139004497941)) (lf 1515699) (lf 1958059) (lf 6641530511643681980440)) (node (node (lf 88521223397525) (lf 16577790056) (lf 88521223397525) (lf 88521223397525)) (lf 106115557187757) (lf 2023639) (lf 9150548914451132366872)) (node (node (lf 29140078370853) (lf 87971265249306) (lf 29140078370853) (lf 29140078370853)) (lf 127557845958792) (lf 70927023841377) (lf 1134992876326617116))) (node (node (node (lf 11074183301) (lf 7084387488397454164012) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 15839592552) (lf 131403384938639) (lf 131403384938639)) (lf 1876069) (lf 3522881)) (node (node (lf 99516071190661) (lf 1035933474928508992) (lf 99516071190661) (lf 99516071190661)) (lf 4362543157) (lf 17114718439) (lf 9150296712871999160344)) (node (node (lf 52229017165839) (lf 108860778528776) (lf 52229017165839) (lf 52229017165839)) (lf 9298023808194401697948) (lf 9187586568371679461560) (lf 6346391615862070296604)) (node (node (lf 3154452519) (lf 118757993938976) (lf 3154452519) (lf 3154452519)) (lf 990910679573217428) (lf 70926620958785) (lf 9371720695450234617886))) (node (node (node (lf 1188972293469052934) (lf 1026915279752134700) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11215908654132681343016) (lf 1062939682750627872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 61029942616135) (lf 3227993)) (node (node (lf 14429708439) (lf 1144050653250650208) (lf 14429708439) (lf 14429708439)) (lf 9150449853405299277976) (lf 2007219) (lf 7895981166252251250712)) (node (node (lf 8191210140627843104910) (lf 8781695088973470040072) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 17114325151) (lf 141304224719085) (lf 6862963500321660567580)) (node (node (lf 97318121824421) (lf 140748495257636) (lf 97318121824421) (lf 97318121824421)) (lf 9076798002144061472918) (lf 3178761) (lf 8412490009113151242280))) (node (node (node (lf 1319055) (lf 1116988373153349678) (lf 1319055) (lf 1319055)) (node (lf 1466531) (lf 129757943136360) (lf 1466531) (lf 1466531)) (lf 66527500738601) (lf 3424633)) (node (node (lf 10404224882845128286226) (lf 16577151002) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222026797) (lf 16980582645) (lf 7822257240352062128152)) (node (node (lf 10625756967207516225560) (lf 130851414065166) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 9445602263833815416992) (lf 115457138711704186634616894) (lf 810733702350274588)) (node (node (lf 11745468587) (lf 15839133744) (lf 11745468587) (lf 11745468587)) (lf 136903762043093) (lf 3490073) (lf 9298023796645367906344)))) (node (node (node (node (lf 1204359) (lf 7084333445201925619756) (lf 1204359) (lf 1204359)) (node (lf 846773498580123812) (lf 15839461464) (lf 846773498580123812) (lf 846773498580123812)) (lf 17047478430) (lf 3244337)) (node (node (lf 83418980732527781374738436) (lf 954868681635692608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 2023609) (lf 16980484325) (lf 702645111196188696)) (node (node (lf 121508719730843) (lf 16577839214) (lf 121508719730843) (lf 121508719730843)) (lf 139100906021021) (lf 113643749955258445950943288) (lf 1134990677303361560)) (node (node (lf 88255274378863047984037892) (lf 108861986488346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 14430134419) (lf 70927023808577) (lf 1144000075715706908))) (node (node (node (lf 4764803079) (lf 9297996777246626889772) (lf 4764803079) (lf 4764803079)) (node (lf 8781442908838841073806) (lf 17181802624) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 128108474425509) (lf 3293509)) (node (node (lf 6641530511650192507012) (lf 9298276011418640646208) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8120639529) (lf 70926084202601) (lf 7822176175558769311768)) (node (node (lf 122606352326811) (lf 127552476479496) (lf 122606352326811) (lf 122606352326811)) (lf 4228341807) (lf 8523833403) (lf 7822131141761518780444)) (node (node (lf 11342766215) (lf 15839002656) (lf 11342766215) (lf 11342766215)) (lf 1761367) (lf 141304359002305) (lf 810734800788160542))) (node (node (node (lf 1253513) (lf 9371972904725949218860) (lf 1253513) (lf 1253513)) (node (lf 11216124835161333661736) (lf 1062958374448578592) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 9076843046387410583718) (lf 3457381)) (node (node (lf 48930482233365) (lf 1117018059967430756) (lf 48930482233365) (lf 48930482233365)) (lf 105016045559979) (lf 2056403) (lf 9297933715856727310360)) (node (node (lf 35736342749213) (lf 84671925010446) (lf 35736342749213) (lf 35736342749213)) (lf 70922862567473) (lf 141304224522429) (lf 774704905331245084)) (node (node (lf 128104984289445) (lf 14765342762) (lf 128104984289445) (lf 128104984289445)) (lf 48934106603545) (lf 3293449) (lf 9371720700947792756776))) (node (node (node (lf 1450145) (lf 1116988373153480750) (lf 1450145) (lf 1450145)) (lf 93089501971846011145191444) (lf 15638257833) (lf 3219847)) (node (node (lf 87421711769747) (lf 12013879338) (lf 87421711769747) (lf 87421711769747)) (lf 33539064504349) (lf 16980549861) (lf 9150422813661565763608)) (node (node (lf 10805813401) (lf 90169885884436) (lf 10805813401) (lf 10805813401)) (lf 179226167271430) (lf 141304358887615) (lf 7896071240443822080028)) (node (node (lf 12550791339) (lf 118759872987196) (lf 12550791339) (lf 12550791339)) (lf 16711885013) (lf 3293467) (lf 92366493712424)))) (node (node (node (node (lf 1409359877) (lf 6862999537914772619308) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 15571058792) (lf 1433647) (lf 1433647)) (lf 53332690018337) (lf 3424565)) (node (node (lf 86321931657363) (lf 1026926274868412480) (lf 86321931657363) (lf 86321931657363)) (lf 1564839) (lf 1957999) (lf 6198817661073102192664)) (node (node (lf 121508719730837) (lf 78074452492296) (lf 121508719730837) (lf 121508719730837)) (lf 139101174472877) (lf 141303956283609) (lf 9150611964845915668504)) (node (node (lf 125905692598437) (lf 15838953498) (lf 125905692598437) (lf 125905692598437)) (lf 12544308436063486623764) (lf 70926889590897) (lf 756691605259616286))) (node (node (node (lf 11208351879) (lf 864785693971841068) (lf 11208351879) (lf 11208351879)) (node (lf 26941189365801) (lf 8781370836397368541204) (lf 26941189365801) (lf 26941189365801)) (lf 134705812644005) (lf 3227975)) (node (node (lf 7822230220957683957892) (lf 9150548947436481200212) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12416622745) (lf 1007733) (lf 8486258962213521129496)) (node (node (lf 105014032031887) (lf 9445372551661757775880) (lf 105014032031887) (lf 105014032031887)) (lf 12953575599) (lf 2089211) (lf 6346436651858344083484)) (node (node (lf 15503581351) (lf 96768029491236) (lf 15503581351) (lf 15503581351)) (lf 119311441748119) (lf 141304291885248) (lf 86868935573534))) (node (node (node (lf 148437156880390) (lf 9372062976718496792620) (lf 148437156880390) (lf 148437156880390)) (node (lf 11879686313) (lf 999920074293493792) (lf 11879686313) (lf 11879686313)) (lf 62129454243941) (lf 3285391)) (node (node (lf 119307280507029) (lf 1144052852273938544) (lf 119307280507029) (lf 119307280507029)) (lf 105015911211163) (lf 9224480056518695862450) (lf 783709904489005080)) (node (node (lf 53330676293663) (lf 96766553096206) (lf 53330676293663) (lf 53330676293663)) (lf 96718788228421268288241712) (lf 139104127525053) (lf 7084333436405832597532)) (node (node (lf 8560081976655523119240) (lf 130853293113386) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 66526963769429) (lf 3244303) (lf 7084360464600666636328))) (node (node (node (lf 10134659219) (lf 864790090944610356) (lf 10134659219) (lf 10134659219)) (lf 103916265447589) (lf 16712016041) (lf 3359103)) (node (node (lf 102265185861787) (lf 12617932860) (lf 102265185861787) (lf 102265185861787)) (lf 35738221977645) (lf 16443416757) (lf 864774698855563288)) (node (node (lf 2885984291) (lf 108861583835156) (lf 2885984291) (lf 2885984291)) (lf 126458200121478) (lf 9445881521099734106334) (lf 9298023790048298139676)) (node (node (lf 26941055131685) (lf 130854501072956) (lf 26941055131685) (lf 26941055131685)) (lf 139103053717661) (lf 3277089) (lf 8486529186987256873000))))) (node (node (node (node (node (lf 155655) (lf 1116985074618597416) (lf 155655) (lf 155655)) (node (lf 103915460059301) (lf 127556637229126) (lf 103915460059301) (lf 103915460059301)) (lf 138553297895580) (lf 3162411)) (node (node (lf 14161240211) (lf 98963563479092) (lf 14161240211) (lf 14161240211)) (lf 9002857885867424759956) (lf 1941675) (lf 5829873772398985314328)) (node (node (lf 33537319477275) (lf 1802419) (lf 33537319477275) (lf 33537319477275)) (lf 33538661785629) (lf 2040055) (lf 954846691403137048)) (node (node (lf 15235080355) (lf 15838904340) (lf 15235080355) (lf 15235080355)) (lf 1908953) (lf 2105473) (lf 1035913683048071196))) (node (node (node (lf 303109) (lf 9150395803058917769260) (lf 303109) (lf 303109)) (node (lf 131404458762415) (lf 15839510622) (lf 131404458762415) (lf 131404458762415)) (lf 1892579) (lf 3359035)) (node (node (lf 86321931657349) (lf 1144019866924875840) (lf 86321931657349) (lf 86321931657349)) (lf 2023575) (lf 1648379043718676526) (lf 7822131139562495524888)) (node (node (lf 1302559) (lf 93467615510536) (lf 1302559) (lf 1302559)) (lf 139100905906333) (lf 9445854497302812360920) (lf 9298275989428408090648)) (node (node (lf 8412526037914533249156) (lf 96767761055776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 121510599237781) (lf 70926889394241) (lf 7822194193255813709854))) (node (node (node (lf 1188963496369373188) (lf 8412670155297269645356) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 35737416605737) (lf 1062958374045925402) (lf 35737416605737) (lf 35737416605737)) (lf 1099008066820260004) (lf 3408215)) (node (node (lf 14429659287) (lf 138546787516512) (lf 14429659287) (lf 14429659287)) (lf 12416524441) (lf 2056437) (lf 6862963498122637312024)) (node (node (lf 7010483411371519295630) (lf 9445498652451324379144) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 17114325179) (lf 14020102025499227619388) (lf 756690506821730332)) (node (node (lf 57727112224777) (lf 127554355527716) (lf 57727112224777) (lf 57727112224777)) (lf 9076798002144061571270) (lf 3514795) (lf 7084324435803647606824))) (node (node (node (lf 11745353871) (lf 954858786031042606) (lf 11745353871) (lf 11745353871)) (node (lf 483379) (lf 1062958376327626812) (lf 483379) (lf 483379)) (lf 66527500754985) (lf 3252619)) (node (node (lf 7969822190145161576584) (lf 16577052686) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9224227823600260169882) (lf 8389566517) (lf 810731502253277208)) (node (node (lf 10625612834976808796184) (lf 122055320911886) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9445602264933595545760) (lf 9445872510601273245884) (lf 6862999529118679597084)) (node (node (lf 1342104577880981547) (lf 14765391920) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 12691900403601495457816) (lf 3195157) (lf 8486367057400671240232)))) (node (node (node (node (lf 1106053) (lf 9372062974519473537064) (lf 1106053) (lf 1106053)) (node (lf 130304007577765) (lf 14765719640) (lf 130304007577765) (lf 130304007577765)) (lf 140202699579551) (lf 3326251)) (node (node (lf 46731190542357) (lf 9298023806540972556346) (lf 46731190542357) (lf 46731190542357)) (lf 1564857) (lf 1859755) (lf 6862891440528599253016)) (node (node (lf 121506840682651) (lf 1933491) (lf 121506840682651) (lf 121506840682651)) (lf 106115557187741) (lf 2039929) (lf 1026904284635856920)) (node (node (lf 55528357437477) (lf 90170288537626) (lf 55528357437477) (lf 55528357437477)) (lf 5839167571) (lf 70927023841345) (lf 1144000075715575836))) (node (node (node (lf 90169886703749) (lf 7822257251347178405932) (lf 90169886703749) (lf 90169886703749)) (node (lf 131404458745999) (lf 130857453863016) (lf 131404458745999) (lf 131404458745999)) (lf 7047258149) (lf 3178821)) (node (node (lf 117108257235077) (lf 1116998268758130752) (lf 117108257235077) (lf 117108257235077)) (lf 3825639465) (lf 17114718383) (lf 6346436649659320827928)) (node (node (lf 52228882915343) (lf 118756383326216) (lf 52228882915343) (lf 52228882915343)) (lf 9298010295745849426076) (lf 9445854497302006923448) (lf 6641539521041959993372)) (node (node (lf 6912548903) (lf 14765260832) (lf 6912548903) (lf 6912548903)) (lf 9003002018649834406036) (lf 70926084087873) (lf 6862972508620426952734))) (node (node (node (lf 1188972293469052932) (lf 94565516967980) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11216124826914795126824) (lf 7969786161343779700768) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 108203214782563847118798886) (lf 3277145)) (node (node (lf 1253401) (lf 1144052852273938528) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 2023651) (lf 774702705234247704)) (node (node (lf 8191210140627843072142) (lf 9445777875628221857800) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1581121) (lf 141304224719069) (lf 7084324429206577840156)) (node (node (lf 92919941079177) (lf 96768432144426) (lf 92919941079177) (lf 92919941079177)) (lf 1777753) (lf 3211529) (lf 774711502401011752))) (node (node (node (lf 1450127) (lf 1135002771931267118) (lf 1450127) (lf 1450127)) (node (lf 1466515) (lf 1071984269427851368) (lf 1466515) (lf 1466515)) (lf 66528037642281) (lf 3449251)) (node (node (lf 1270031589472165906) (lf 12013797408) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 35738222026781) (lf 16712114405) (lf 7896044216647034552344)) (node (node (lf 10625756967207516209176) (lf 140747018862606) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 827477) (lf 115457138711701987074490430) (lf 7084387479601361141788)) (node (node (lf 11611234467) (lf 130853695766576) (lf 11611234467) (lf 11611234467)) (lf 119311441764505) (lf 3162395) (lf 9371810772940340330536)))) (node (node (node (node (lf 1335431) (lf 783720899605282860) (lf 1335431) (lf 1335431)) (node (lf 1062946280693907620) (lf 130856380121176) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 139652943757470) (lf 3309873)) (node (node (lf 83418980840616371656237074) (lf 9150539929242110165056) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 1564851) (lf 15906676909) (lf 8412417942723020161048)) (node (node (lf 103914654638229) (lf 17181335680) (lf 103914654638229) (lf 103914654638229)) (lf 106115557138589) (lf 113643749955258445950812216) (lf 1143997876692320280)) (node (node (lf 88255274414894044026257412) (lf 118757591285786) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 117661972979858) (lf 70927023743073) (lf 9298275991627431346204))) (node (node (node (lf 4764852231) (lf 7822284272944942678060) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959783715651726) (lf 140753461313646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 130307497681061) (lf 3342661)) (node (node (lf 7822122132367603810436) (lf 9372062987713613070400) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8120639513) (lf 62129856913457) (lf 7895963151853741735960)) (node (node (lf 122606352326807) (lf 15838806024) (lf 122606352326807) (lf 122606352326807)) (lf 4228341791) (lf 17114833147) (lf 711654509474201628)) (node (node (lf 15503532199) (lf 130852622024736) (lf 15503532199) (lf 15503532199)) (lf 52232775721031) (lf 141304358969537) (lf 837756398552432670))) (node (node (node (lf 1384585) (lf 1116987273641852972) (lf 1384585) (lf 1384585)) (node (lf 11879702701) (lf 990910676015448096) (lf 11879702701) (lf 11879702701)) (lf 9076870068535266164902) (lf 3408231)) (node (node (lf 48929945329673) (lf 1117019159479058534) (lf 48929945329673) (lf 48929945329673)) (lf 105016045559963) (lf 2056371) (lf 9371720692151699734552)) (node (node (lf 53328528793629) (lf 87970459942926) (lf 53328528793629) (lf 53328528793629)) (lf 70922862567457) (lf 139104664527069) (lf 9150359765465805717532)) (node (node (lf 128105521160357) (lf 122057199960106) (lf 128105521160357) (lf 128105521160357)) (lf 66526963769431) (lf 3326217) (lf 7084333443002902364200))) (node (node (node (lf 96767761825928) (lf 9298276001523035996206) (lf 96767761825928) (lf 96767761825928)) (lf 93091568025198314593337380) (lf 16712016101) (lf 3375485)) (node (node (lf 102815008792731) (lf 16577282090) (lf 102815008792731) (lf 102815008792731)) (lf 68723570860085) (lf 16980549845) (lf 7822284261949826400280)) (node (node (lf 12953329821) (lf 93468420816916) (lf 12953329821) (lf 12953329821)) (lf 179227241013254) (lf 141304358756543) (lf 864776896805077020)) (node (node (lf 12550758563) (lf 14765490236) (lf 12550758563) (lf 12550758563)) (lf 136903762026649) (lf 3178785) (lf 1116985074618466344)))) (node (node (node (node (lf 2483101701) (lf 7084360466799689891884) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349391) (lf 1933532) (lf 26941189349391) (lf 26941189349391)) (lf 70925010329633) (lf 3473717)) (node (node (lf 99516071190675) (lf 1035933474257371200) (lf 99516071190675) (lf 99516071190675)) (lf 1564823) (lf 69826572574823) (lf 6346391613663047041048)) (node (node (lf 846764701413228692) (lf 81372987424776) (lf 846764701413228692) (lf 846764701413228692)) (lf 139101174472861) (lf 141303956283577) (lf 1035911484695953432)) (node (node (lf 99517413499013) (lf 130852219371546) (lf 99517413499013) (lf 99517413499013)) (lf 121510599237843) (lf 70926889590881) (lf 756691606333358110))) (node (node (node (lf 13355835527) (lf 9150449846254446313516) (lf 13355835527) (lf 13355835527)) (node (lf 35737416622125) (lf 9445453623052120358932) (lf 35737416622125) (lf 35737416622125)) (lf 134706081079461) (lf 3293511)) (node (node (lf 7822230220957885309060) (lf 1117009263874277460) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 16711622837) (lf 1007715) (lf 756688307798474776)) (node (node (lf 122606218076303) (lf 8781316786604770230280) (lf 122606218076303) (lf 122606218076303)) (lf 12953575583) (lf 17114816699) (lf 6420223628153316507676)) (node (node (lf 8486285992611741450374) (lf 108862657576996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 122610110881943) (lf 141304291852480) (lf 1116979577060327454))) (node (node (node (lf 148437157003279) (lf 810743596881182766) (lf 148437157003279) (lf 148437157003279)) (node (lf 12953460909) (lf 1062977066146529312) (lf 12953460909) (lf 12953460909)) (lf 66527500755045) (lf 3309935)) (node (node (lf 101715631349909) (lf 12013600776) (lf 101715631349909) (lf 101715631349909)) (lf 7010609527555859234970) (lf 2007157) (lf 783709905562746904)) (node (node (lf 35736342732825) (lf 103363622961166) (lf 35736342732825) (lf 35736342732825)) (lf 141300197744829) (lf 9445872513900345131228) (lf 783712103512260636)) (node (node (lf 8560118009301034123400) (lf 140748897910826) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 53332287332377) (lf 3260687) (lf 810740299420041256))) (node (node (node (lf 10403094675) (lf 9298023803242437673012) (lf 10403094675) (lf 10403094675)) (lf 101716973625493) (lf 1117020816129425576) (lf 3383707)) (node (node (lf 102265051635858) (lf 13289021510) (lf 102265051635858) (lf 102265051635858)) (lf 35738221977629) (lf 991351) (lf 9298023787849274884120)) (node (node (lf 11208532131) (lf 118757188632596) (lf 11208532131) (lf 11208532131)) (lf 1777863) (lf 9445881521099734106302) (lf 954848889352650780)) (node (node (lf 33538393350187) (lf 140750105870396) (lf 33538393350187) (lf 33538393350187)) (lf 16913244372) (lf 3178789) (lf 1026913081534218280))))))
set_option maxRecDepth 524288 in
private def p19969 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fe3378a84817302fc00880b896cb04bc02d4b6380120dda5b0c2bb09fa0a1a5afc5850b792d762e085bf0a6e16125adc17100d12d6610f8a8496af0e441e44b5586862b725a9c6390b9902261c9808896a315cc2084b4f9506016a5a6c13301fe18ac2014b4b82fa07925a4c4d9088d2d1e2e6863906e92d160198a909607043457a4ae1844a0792381c17f00351a162b985bc81bf00b406f467980f603ca33ac44d06ed199e1bb8663894e197c31f465d8066016a32ac03f00d1194e00c80b48c472a0c02e456f89c6188a0d7c503035d15b60fe89ec8a0b0f8c38143b98a0a0ee228bc4ff0a2d145627f85148a3313fc28c45018a0215b2199c5010add09d6132827484ef099413b427b84ca09ea156c333055918ae1358b028c1f18ac30745e38c56178a006c6750019180633a86008c8b194c32246518cc61952261c6790985193e32886848c9b1974327463d8cce19322e1c6670c7900362e1800c958f141c57043ad8a0e0eb211bc509046d2a7e1648ac6953b141c54f4a758a0e2a72386c5070e1915f6284857c85cf09ac17342e584d60b922c2c5090b0915fe284857e85c309ac170452d8a0e14b2294c5070a51149e28385268b0714242c1408984de0222295c5070a550a1e134828688ab142c22a48d78a16235a22cc50b08b11c2e2858a7488a7142c22944578a16115a0c4c26d03110d76286835c878f14341e343c98a1a0f221e6c50d079911e623c870a81bf0aa406f827f01692d0e31885ce968315ac46d465f8ca2197a59fc56b09512cf601681a49677007406b80468baf18ac2eb4b39806a2ca20d5c1d70551068e0d5801303452c5e09c82a88beb17142fa45658b7a15942df45f18cea17c22fecb170bf92cde00c80ba966b146c2e04b3387461372598c4ed0ac12cbe0d58b0b04312cb60e4800094ef09ac53b480d901a1fe42c98810965708ac15442e384d60d141714b2981b2011a593c9af020e2662592c2d111190f2e286839107d60f2a56ec26b05c50d26208834915b92c8e28683ca9633003c58c4b218722137258fc3a708012c760e48a8c8ccb123410c44c38cca130a58dc01703492c6600b81a08eeb0f6c3ba4b178cba174a2bcc57909b92c560e48b1381b200022f3c41d01b205a22e8c0950b9e013e33a85e6809b199c2e88001809e00040264b11853e0d8a587c2550ba2199c30a4ad18a1a2b42586c4110a1a03341e545e98cce17a2585c181034d19ce248848f09b917be0b385ef0ce617da584c48b09121372583c2190e9d2aee55d8414960b0464200457b8af610522b2c4ed0ac92c0e29d82e09603107406c816e95cf06040d0460795ce181a57fc2c306c52bf632e85fc95f7181c339861095f314842df4af789ee158257ac07f01f51066286850908312bce2868509082109c613881a695e315cc20a461784de09b400d444f8ca2185a0d7c1af089d2bbe16380e68b9714241a385ca8b0314242c04aed862614ec2b04aeb84d202a415e828685bf09ac16f4ae980b6011c2ecc5d915cf19cc2e642df868a0b7a572c34106c92b8e024867d8cce1742334c6690cf92a262838a8895c30b2c5444adf867e16f256ec0cd028d0b4e1c4807684cf099c1694adb85260a3c0a3467f8cfe19f256cc507059214a256bc12f01dd2b5614f836a95a705dc1b446318cea18c21d6c47d07592b46066839107952b3e01b837700b619be31e86670bb91876337861c8c4f19fc3134acd869208c2071c29f01c52b2e5598278955b141c1648aac95930c9c0914ac78a0e11e42944ac58a0e2ab2561c2c700a6038a560c39f09b92ad619f836a8c4713fc1598ab48b931724311427984ca09e255fc5090a6e15f2321c6790c8519a633f86688c0b198c3024abd84d614fc173466d8cde19b2144c26905112aee29b85608ce318143318670957309a415c8286956f0ad427f826509c6063455ac51904ee2ace30d866a829b0e9c1ff414982920a7c0a64ab189a6157a316c5c90c592abe4d78981020a2662312c50709e60afc294461b8cf2186a2e5c53f0b010a2e2e5862505152ab627685288bdb14dc26e45c78b8e17b2142c269050908de29b857e846b08d414e823695571fac04a4aa98da60f743654aa782fe06fa3f5c6330bd719742f5456787220ec22b1c567098e158a3f0c26b0a760b92385c50709de1c32224c4f70ac9110e3f587e107ba1f8a1d7c5070e150db626384d5075d03a622184c908910396074829301c90da61b6828f06d12a963f787e30b261faa551c8a7119216ac4664aa189f61102297c2c703bd0ece28383ad859214ba0f0c3ad09960eca0eec1dd05220782386c2c90a590f4e1e987090e1a0f443894a9f859614ba385c2cb0a590f4e381870b07a61c12381c3d707ba1c0a54ec4ef0a4d2a6e3398606953304a454bc03700b5183600f81c7009117162e2860c8c1319d43044a9580660172549c0371523088c02e4a7b94f61822547c02703862a3601a8048951708840f24a8989da14aa543c2c306d518e63398638950b00dc02e4a838ce61762540c5cd14ff19cc2f74a7d8be229ee33a85da8c07199c3014a79813a029c00d4a77868e14fc17148d7837a1162402ca7711ae11ac4024a7788ba11844034a75836e114a1aec1b708ea0de422a42ad855a0bac1ae444f8846113a539c249047e21d2289c4ff0a25) (ReplayFast.packedGroup 6 0x940198b830b9a18e41ba86dd86fe2822332c5570ab627ea0bac05502ea03921c2c35d166a13e42ab84f70a9e156c276838513f619941cd836915a605e436e87810e1216a4383478187c6221404687808dbb2204382808d0efd19961cd89ed06aa224c44b85a911290e162ad84f70aae2cd41ae839b070a09844fd86650ce301d44da43858ab613dc2ab8b3506ba0e1403a89fb073626d4332c3570842224a1c2c55b09ea13dc2ab84f906ba0f3c12f81a3070a022c441438589ea13e412f81a309da156c2a784f70aae2cd41ae839b079e022c265847f08960e1433886dd07a62c8c1e3829f0cc91b760bc805501c90e161c2837907a605e4071467194ce298403a827314aa10844404665879e307c01b83770c82178c02d81270802104c0bb8a6516450d762ab835d183204644c3435d966a13e42ab84f709ea153c2ad84ed18320d744c389fb0206044c4da83570842107c50a8a27071224dc010837f14120e2449b8035133a26d41c38a2d0ce217342e9863915fa19d451986dd02ce049c094841312d60fcc037866506d21b2442688348dbb033c5b383fa8ce300d40238049170e033c0e08c03139117de01a804686bb155c2ad89fb09da156c2a784f509ee155c27c8b35183217dc26f86dd183619c41b4887d1146224c44e82b107c20d7413d818b182a086c41d435d8992137c310861b0c8a19ac60b8be3113211b422f87e306ba227a338c4ed0ab613d427b855709f22cd460c854f0bee306c26f86dd0476208c605825d04ae21f44518893113a1f8c43282b107c219c2411c4ed0ab613d427b855709f22cd460c854f0bee306c26f86dd098e208c4c38113109a272410089db166e305412c8add03f1305643e819311392cde00c8013017521360168b370351208e11d883b10462144422884d04b2098415883e1102e1f2c338c1ad08da06440e586710a311b7638787130dce1b7437c85ab0e211b761598ad318160964130823b0d9e1b7435c818d035a11b460a45f78bee044c4c34c1f80de25aa60ec181035117de06789fb0206306c4da816f0bee2a0c60e807300de267449b8bb912d530761b4887d114622842c888a714ee2234179883b043227b424684b91465306e1ab89b4983313dc2004a5186ae294260bc38f073930560e5860504f52996149836694a30d545284a5394a60d6c5324c1380662cea608c0c71645303e01a8b709737003c5cd40e38586038c1b34c0d956609ea605c25f06d1302607f8c0781f630161a282e0980700b405d8b4f8032069a59ac5570a9e28d23a5c55d0ab611021e4c11d01710c1e05780a100350c0e1e783c907a50be6181830705f221e217fc2ff05de1d2c175874e85df0bfc17782f5103d1d360198b4f00910bfe3a6881d05fe20b241aca7d13d920a62a78b3486030c04420882905d620d2180c301105a0bdc40f430185e20c0440e4c018aaa101a441c9c9130e27ec13989c9145a28541cd842f11052f1e019803712592b5e4aa807b12a529f64fd8203139104be4cd812f00f62612030c03700c1230e2718bc68cef189c33b412f930a266c4fc8969025e289245fc033009122f601680b4917711c41fa852c8a0b01ec097c109025d0f561288bd1150904be0978a7d15ad0f4e1e9850511760f641ea88be917722f41ef88c28a0b0f8428283db11752ffe093841297fb00dc1bb4bfb81fe2f6c07d4bf9821e03ea5fbc3b717eb00dc1ba4bf3826a104a5a6cb4d01f52fc601a837497df01fc5f6c2d901fd2fae2c1857d051e131c2954be988fa0fd438643ef87220fbc5914be7801e005c0d44be58442079a5f1c4e30a312f8629a826695bb0cec56e40db82e2052a060c4c509a20ec2048c0c107c2024406d4bdf8a6e16025eec34d0b090ee62098411069a15fa068c0d107711816302861e977f2efc57a4bdb868a18aa5ecc5510b812f5e00e8b8297ab0e7c1d28b76969f2d3c2e6410d821a04d457a4b75893614e45ba427189b2124a04cc27101312f4e2a883fe832b05f40ca4bd1950618425e7c13f15e92f362fa80f28a7714ec56e4bcb8bc62e3a5e4c00b03c92f1e1598514978b089454240ef80f600945c685e514fe03ba5e0cbc101292f0e201840109ee14e426e4bc1800e011a323c07b0c8d14fe29f83470afd2efe1a280fe977b049c32e4bbb806a007433a8b5317052ee6094865c976f10fc5bb4bb5872e13725d9c34305c12ec61d18b768413060410481a4965708a45954baf828605141544395872a2c8a5d6c2410f952eae089807f01fd2ea659c8035076e2d1a5d3c0ff174b15041704ba387860e5a5d0c08107820e5a58bc28f0295191e09580ee8c8700ec01e82a8827b04f458b43b9871e0ee41ce86430c8d2e7e0808b9d868e14fc1704b9b802e069a06ec0e101ba0aa253dca7b00bd2e66096841d171e05a42efcafd0bbd2e5e2e68a83171d2e361cd8b8c972b010c1544b938252016a5c8c07b01292e3e096805a971b035404a4b8b87760e5a5c4c557075210125c3c1c715192e1606c8033008d2e0e0698046970306cc1194b7f843e01722f9c5e90be52df62a88a8896f713cc15f852a825f04bc02f4b798a760b8a5bbc48516eb120c26e4b418a222d025b9c44f049d2dc61db837495c305f45704b6f890a13725b6c1c100912dae040839696d300640d24b3d967a0a1a5b3c3b506e9)) (q (ReplayFast.packedGroup 6 0x316a1f4c39907d1335e26a827097932f2404a4cd5884e114a669c12705d6059a668c44d186a12d4252c56b0949194e3298896999f2bcc1d383a107fe155c5bb4ccd803e2ca20e9c08703a5332e09f806899930eec1dc4cc7827e104a662c087171531e62a88bd597aa0ffa1b0c36118f1330e2a8849a915708044554cc1827e03ea65fc13f185932f600f81c702612d8e00581ea913300d40e388990ce9196e27c8288894f129c32c865b0c12170c5b181e4969718245a54cbb8a222312330c661169517d626a8560832f09cc0cb44cf8bea03b2222c4cf088923b647688eb055132e647b88f5055132de4e8820113e532d64fc8107136530de08e8c36996703140a54a678aba32422a5c555192114d62a58a668323064429a4cb18992124a657c3a3010202da656c03317ad010e08c804286430c8405d41d3873e0e5a0e6c1d3039a0aa2655c3a7180132a60938ae8994f0c3c080423984c60a4411c43bd877a0e5a652c3e107be214211cc28f047122ae0be88aa994706f423f4ca18fea1fec2cc87e2993f044457a4bed822a2fb25edc66d17562f6c6474c8184d2320264ec4d50abd010602083c506f92c0e1f0851895d300cc57440838032004c05e4043810604640168b0300fe010a64dc5070a1216fa1d7c4f107ee0eba64cc5dd0b862fda2bac43d09f2068a113c2270aea12ca64bc20504c50fa628783e8992b10f421a84dc99270ffc560c3a51581324608a8402989b0a0c6264c8f8226101204cc00b02f60262646c2cf1755322e08e840699130b645d54c6f82262f3a600c11d180101f603e8c6e990f07240984c858306006a641c41f06b605b2640c2b9055131fe1688be498fb2e7420a4c7b8b6a08da63cc5550b8131de0958c768bdf04ac2f7864698ef041c0b34c7587222c8a639c39b164d31b61a0858287430e8463643c9874e0f22638c54f16110b962a082e487db0ffc1f685ba9867041c1688c3298df01fc0a54c6d81022e2a261c3530985079e11081e698d7153c1ff4c69820e05ba32bc0670965130e11081ff04a106be2618657035d319e09580ee98cb0a7c151823298c713642204c618ae616fa559c2910465069e134826d034d09ee559827a989311346244c5f853a052a62ec3a909b9316e08880fe98b3091c11f87d898af04742004c55819a2d5a0f3c1ff03cd314e00c81a081bf081c06f43c985060f22628c13d00ce2a9a0d5c1d10355079e1a982d104a2079c308486386a60b444314c4f8ad622ca626c07f022222f2625c43d09b9312611084a6988f0cfc1b14c4586b609520b5c35702d5310e01c803f07192da60088b6896db00c45b6863e91af235c1c084529883307407f808716ed30fe0928c2d024530f609f8069002a0402285c50b0a1a00fc1be4211842230ee2ae849a9873103c1fd4c378aba100a61ac0350ce930ce09580f0986309a4135832e983b09bc13580fe826701fc088802d050602f206fc02d05063072021c1330086037a617c51107d109f613e81a2985b01fc0804c2b8a1a03341544c298aba046c2014a7b8506068a17cc22514f50bbe17c82ee81230ac40484b8d804a2e322b7c021165103be08280ee86db0c941b6453584ca15ba0e7c02b039d0ce619c853484f7138c13d48bb89e222ea5f1c2b317c52f8619c8be0835f11840d74c27828a0d2c0344b37862e2cda1f7c0c707dd2a7e2778a9e967b2cf40d14c25818a053a611c55108052a6e0878402912f00b444b466d82262bd22ffc5ff153607a22fcc0070bf2013c04a416981aa05a2314c66d0c51180e301860a813f027c00d4b8f80662e3a5cbc033172e2ca2323c1050c8d2e460698b27820a2e42315c4f10a4d0d0e1a1862a8e0701fc07c404380861c0a1dfc3bf082513a627482788a2b2c9c4fb42b5856a1452610c6270c3108c61a1823097d313c45f441cb835a072a60fc4e704f10a1627c8284983716e41628a88983314445164c1782362fba28bc4e30a2d3056276852698070d2c2c14bff86860b9a0f3ca9b03cd29ee53d8ae097df155420145358a6a14025e5c4fd0acd2e1e2798b86972b0cfc1b34449857e0a1a1b6c0b307fa0db42244b87857e14b25c1c2bf09e60a1259bc4fd01662ae259ac5b315112b9616285b715c92c6e54980370cde19d256ec31b06d12b4e0be8a8a94cf156c26e4a6587da159a16ac2a916560b540fc4a6181ae000252ac11117dd294e01f801a895315ac2544663889a08843314a51858e076a254c4a900b922ae16881e8913f00dc33a463f801e2c6a254c5e10cbe12a2252c63f0cbe1292331c66306ed227632085e300b91986253860f8c1e198244ccb53009504c601a8a8d16a619d2041c083026203ea44bc2830341224e0888bce839f073c0bf81a0910b10fc21b84dc84f70acc13d488397ee00dc5e5864080b718e4541803717ea016c1da8bfe86ef00d41bb4881830207e243ec43b093521361e08823810e0e5a384c5530935145e1598516808301045ca466594a2294a1c2c385115e165c45b43858b2616a4459436f827e0402071c55701c60d76039893681c701d41c28557142a13b427b855706ba19944da810b01a62cd41ab882302de011404584f50a9e156c38483fb01c60dba411c5fb0cfa2f5c0198c1e86df0d5c41185a911560dbc44b482391520dbc44a4781818a104a384cc1f076a) (ReplayFast.packedGroup 6 0x18be3178a7f0cf10f96168848713b1018624a843b143a10ec4868437087e242c4d98adb130a009421683ff08060f9457f896900c2281c5b784850726214c1c883831426104c49a80d519512bfe08f8cc707222dba030c3ff073226140128aff0ace104c1b88127090e120431789d9145e2a0c112806095ff24344858aff07fd0f9656d843b121a10fc48583ff13f226144d9810b144a0f9457fc39f16ed0f961cc843b15b6261450980d5083a10ec5098adb130a009421683710c6618dc2f5864d0bae0f941db8a0707062f0449a4adb8876243421b843f12162b6c24a8b6f07460ffa329c3ff0166100a08bc02d0506084c08b865295df09bc043888495b710ec50e4aa98b7214ea429cac1171521465548adb10a616444284adb8b2e16a442e4aa990ae216c2c9884e954b2a941a7880b0b36328222ac42708a90c8605d83211705212624382148c0b2b6c5ca44e980a62bba273c53709da16cc2b044e1867e05cc1b1409182a602420bcc17915fd130655483df07c6212213bc4fb09d1072e2708b02831b139c0c682770c0a072a145c4cb18c503de07b83450981066e191819a84b70b0412d8362839708f40e540c381860a2a321c64300d12a1e0bc8a8697c7138c1f1808d15972b2c5f14c4795b6311a690c1bb0035347e56d852c9a3b0e8c1d48b08809700d406b804a832b009c0ca4d1b804e2f922b6c9db0ada2722532c213093510162ae8a650809020e14180831a21346614182130661168646288c70b42228268bc40308020e7c29a4d15891e14d213cc09304f10c8619080b69a272b441ff4d118426029217ec2b305f90a1e27c82869a1f070c00f85c895ef14e457b4be5885e06525c4c67b117d2bee08a80fe95230204016811d05060e8c05e40f18be203c2532cb89176123ce1cd85f914c1198622682210cc1129e11084a68cf7176402e464595f62b4a2e4c033117e17645484547869614dc11b84810ac114ee162852889e30fd431543f789e20b2c1fb852a89e716d418c8364889313cc22444e589e22992260c3150a750e7627282790c421724322867b073a13042a348ed83fe2f92351c0b701760a0c09141a191f201d414d8d0f03420a34073890f120623cc47488f91a2223bc06c8907090e23d44778299052e0a3414d826b175623b40378c370d02051c35188fc91e7343c46f81a1004a23e448180d711de01bc472868115d1068647c807511de23e41c38d11004209b4134890b121e01bc47286810e9a2ba40e081c701a623cc474820f0341344668788de834300b40d04d0f80e623e21b7c26b04de0dba686c5730ac932d61fa85c08d470b443514a5f8b121634436462986b61f1a28cc6290a311e5e3cb878b14be1e223cbccb50f2e168c3c84cb58b5232d2685c33d04b20daa684c9c313ce07f44ea4d0786821602682c3410b6e0daa681ca830bc9340649489eb038e26f2289c4e107ba164c289466993f627b40ff89da8a27144c3348338900b20144fd4cff867e052a65ac59f0f25297e2ce8a5e990306140fc4b99996a266a5a1c5070a1216ea17fc2ff14be168c2c5878e94bf1e5c2d4878c91ab14241a08c8091a7040408f4805933a041c4da48018b121fea3fec7fd100a235440088d2815b0de4591409f815a027a0dac1b514bd17e65a1837082d304b45cc85f902d133f62b78a6980b6173243dc3a71609066e0cd887a94bf06c400d44e9954213641d842f585ea02342744a4d8a7a15f2468cb770a9a10e424d48cf919e297a401c421083e29a2400c46510011ff63fe88d10ffe117c40148d188da119c46847fd88de118c23487fc919f10bc5264663896e198a461c07b0212025233bc3a507fd151606a8b26845f08bc0344533872603fa133c5330a8a19dc133487b85760a121e5c37908ae0a8c1e5487984d20aec15445998b32233a17dc30905f621e217ec4e31596230a176c2ed060a0bf443d48d7838607244e341bd837a235a569c1fd15a52efe03f8bbe99f7083c43e439581960e525e0c01d1781129661a844d0949300e4358c03119101362ee81c9009933e609480ee9133007c44c4cf781a6338a67ac01f0386012266ec4b719b933ce1ad89fe988b12ec6224cf1824e03ba677c66f17e933b61a5857e888f13d4558844699d70e6c4c04ce98b22166441f4ce7945a339621789c8849b087c1268b7e82d310740b44ce3825a2ba261fc035181e2d4c59d4bf9874e23360898400916f0d5c0b74795987e03f2128c44f04a11da609a8bf88a0713c429643ed96a215cc1dd8c7107d910a609f8414884715741ff41bb837610a422a41af8a06108c0d742ff8f2a1e442c9878885df0bfc17788b70ece0bb43b448b785fa0bcc3b740c9819222dc4518599119922de2cb85af116d03d641f85af10a103262d585a90b22229a052c02d050606a2044c0c901ea02940444ad196a22b4457845e78256179a670c4f10a55294e136826f14a530760878c1c99bb2a2c1108afb95f6093a340c8e50252337230ec61d0d010cae109832a97a316142dd424d97a2093266fc03316fd32e614c8297051a0a6c65c81ff11f9065e0cb815b02a61dda0cbc6f902ae1a42011c17d0046065a66dc11d19b53376093826b04de04044754cdb8aba30c266cc1151839316e5ba855709350836106855d10f90d9e1318291053a0d9a16dc07f05b6))) (q (q (ReplayFast.packedGroup 6 0x17041a085ba81f30c7c07c44c591ae1312157c0d3055d22960e48b7314c117662ec8b3a90930e8c5e145938b261fa455488068b33212424d43098612166445245df8aba2f520b5c12d171e177c0b548459a160cf45594595885a29922bec9d115a626fa260c4c110890e1642b859510790bee24184588193032417d83850b5a166c46d4385870a0bea294c5830afa0a3c2638528928712dc62442db99b20b6a45cc8d71285101666d84048cc307f433043b394ea0eca286c5a311710c262d28a5e8603142418040978a1a025a130c2c104c10636184818c860b0ae41824c59874e322a351c02d0d45101608e84048cc312dc3304c53853a1152025c01d00952f2e2658b22974702145d141d796f62a240eb81a2847b316411e87e2976b2abc2d74ab9990a2ed2551cb4f1179232e4f989e303fe274245ac3ff0ca62f2a1d9c6250766068a422c6cf194a21123c0c3c50f01228e09f8ab88e8f23143a388c6901f228442782470fe909f6160827c8e87168c3a1480d8042009448f478b901a16342cf880e8b5f1e2c2d787910b5a1de22d7c5af1a8d1e2e3c587890b561dda3bdc62515b2068a3bac8c9118e163c450475d8022314a3a3c58911911a4634887750ef51d0e2d485af11691cfe39f87790e8e09043b0473f8e7e091412187428e7f1cfc125875c8b43168445188cb0b562292451c5a50b46167445148b98b5e165c45c4a5f8b16168c45348ad90de297c4384801901a20043fb488f869a348a43fc9f113fe07fc4ef45ed915e117c456430189ee17b217dc0c9154623142ca88a085db0bb418082fb10fe0bcc44742ed869e0bb41804d4b83fa06525f2c03317111fe63f187f90b1e1fea2ffc201004e05f45f282d10bfd1ede16887b69a9300a46a24cb785220d8a63fccb7137d2d361018201139d131663f8934888b1314222410f821e2d3213ec21304f905ae20f816a9a8f16a43bd4c07876213542998087180d302e14b8c0a96cb00dc64c8b6484a309445bf4c7f98fe07144924d4580fe006a593cb271339350e6758a0e9a83256c4ae81ff12bd34fe2428ac08af30eec2bc4d3d824e04a4336899c9307247c607898294cb15745324c5d97a62ec61d48bb085b72a4409982db18b92c762e68b1c9a772c0c5144d39890e27721bbca8508fe177422585c306ed33be112848713a92d3e0088b4e952f2bc45a88127076a33bc54b41359852043c09a4b5396a62fc23b4c5cd167509462f0821f04a104d63b4813501fa0e545ce84169a6f021c0804d0d8912345a5b9cb730ba921962458d0c8e9b007c09481c70e9908f611e886494f7084c53d470984261c2204cc005013134d615382a1028e1062699c0d312fd34c64c9866d12f122ae45589548caf15cc32b8af09a5f15445a18c789a5b32344f8835713c1183e1108ad30c1e2cfa33bc5570ced33ce30484ea994f1054615841098d30d4c6344c8f84e6000a646c35319e52c8612188148ccf00dc3334ad1859e0b445d5898c9573329c07d487d842621f2333c2250ccd129e0ff84a691db13ac4768c8d13191eee24389a48f67080457047b195a21002267c4cf03d1008e10080228f330d042da8bde8c8b2ebc32144fd8442070c0fe8644830706940d1818309fa137227dc4fd1571065e0cb879b0f62090c3dd4197832e1e64122879e832f090412587b28137065c0ae815902aa1a5204bc4fb1641000e04d8003012d2fee089807f17f6100a5edcbdb0aba323a695c205034534a6246853e9a4f120429f4d258b6608da691c53d0b0134160a58642928725340e289429993123c5798bc29953011463fc8d71a0105de0bb831b024931ee6728a1c96230a4c5884c73870e2872386c47d0e19318e54483871589098602b826103bd306e60d83871551302e14681a104760d8a5f1c31d18150ac61588be298a30a3414b8c5094a3014c5284c51834208ec1b54c0d852a0a841b142b389c60aca170c33b05c1145e14982a303bd0ace1598c0d0a2d17de24382348bdf0bdc17e404185360102279c0210bed13ae0ff8c7e84f313ac13c4305868213ca17ac2b105e90bee18282fa856f03542f741cb856e072a60ec2c51a092aa62768aa898130d0463d4b9580c63142581c4d51991010614980408087307402145ef804a31ca157c1050bdd03fe07f8aae831b0abc0c6436587ea3382185c33b05720c2c1b24aff89da14dc2af4aef867a08ca55ec34715790eae27b83aa95b70e1c5444ad5869a08da53fc44d0ccd221629a8c9290a70b04685474b83921722317c3df07c21fda2fac4f50881067e5958642833306640cf801a8be70a4c56a43e5899617d2097cad3145d018621d8a1d00c210dc21d874b121a242c0978a2515b612144c283e5133617cc6498a128be701ec2018103023626cc32385f317190f965338060825f10ec030812f1336299c50e412f80c210ec09789b318522872097c43b121a242c2428885025e049c24a8a1d07fe0e44209412f88762434485843715b601842428885130a28743a583ff073e03bc509406188762874030843b121a04bc087862f090e0f92317c54908050f965778c08825f10ec4fc8adb130a10b44cd810907ca04bc2a4862f130a19e401283708cf30e641ff412f88762b6c486890b00c2221424389d90902125403a8a2f00da100c1ff89eb02e208841c88413025d) (ReplayFast.packedGroup 6 0xe040238a0f135e25940218a030096287c03a89e700e224c45a28d0f0bb6177430689c30c1219f450d843b005a04344cc802109e6172406781c1022e082407889f68097011c50789af12ca260402589310bb201d44f3404b808e01c44d740478086011c025413588022bdc201410f8802100c27b856702e10426012839b00f62aac1b8404b92ae0e2c4da8077070226ac1c58923009634d421d8cfb03aa083c2a881d706ed012e1c5892300420e045e389ab135a268c08489b117ee18ec32086090c62175c0258973186e26a43d987ba80970e6c0258371031e121c3014109890e269402d8bc50b9a176c59d860912e61ecc61b89a881e7088c11289ce808f010c0848a590086042408c808b00e2043c03a813509d604dc111804701e60e0424e8a051846283425c856b0836300a023cb450bc2197c08c8a11008e308c016843b004228642e484b9059a070410489d281e72d142ee85c317e219f408c860d01e6308c21d802109e628ac2e480cf07b20f6c25c81c115462dec4624137826e27a2275c0750116289c09b83811412183450a413793ca04dc1c089e2826f303c5b286411a62178c5de41358086042408c849d160a100c1d1813518460e040b88b23053e04dc11b841482e3351c20941358086042458283a30232100c038810f00ea27b40b88a09026a1da20b8c381008504d65a285dd0b8619f4111849d17e2243c1da84f31992104c20883d907b608d456a85b310d9043e497807512522a6c46f8119021a2c1449083a31992249c3a58a930bb624dc3048c2909d624aa084c0710212258c4a9891d021e259c61f8134821f043c09ac38112c1043e06b801d093a00d459d85cf0b9a013c31c8bf1076a104c5f9841102e22554200840307322b544618c1712bd042603a8109026a25ec4b88075021204d44bd89e5168a17742e1897f003a17240e08047044628445fe844b142a10ec532847f13ea11242828487169e043c4cb497b870225ec5a285d90bba25f42e1898292f7278c4bc8c3f13d104d603a813513ca1da44b8c38114011da65a285dd0b86176c3048bf1142a0ed4614848717e627d44e984eb132d04d603a8ad11852121c1c081350ed22d142ec85db12f625dc679897095a301d41c087690bb2261a3b4c03313c625e402d8768821324bc4948109153724cc306874b870224b2306cc991525042649489371852121c1c08135021103ce4f48d0f1389011e4f28d0f1381010e02189af008601c44b28a1d126201d445289e68087010c4d98957008e248c07988a5134d03ce4ab89b3135a011c491803311e200844da8a9b12e618344d1802d1a6a083c243805d080a26942ed85dd13522fec2f886090c6219f4568898d009207ac0e0800b02f606942168371073203cc200460d80661d2c3064a9b80662cec3a5c5cd150634d402e404792ae26cc03989a716360e0c4d540438e9601d454d896913d62434038893500662d1468785db0bba271c304867d005a00842e480470382033c1c68043133628b40308117041227e427589d895372a6c5e68a5992d6239c4728a589aa3121c4ad4bcd80e2229447088df14b22f326a7c1c51a83121c4934a9b80ea068447d89ed14b32ec458248a5839200842e4474b80ea01c43a5896913d6261450989350bb300cc2ec8b448e971d2c4b1895d12a6247425b80d7003a072400085cf0c620e6c1b8896b085a10bc4ac8a65090e35044ad822111491d2e3a5892f12fe29644f2474b9a9e2a6c3a5891e9537353c52c8937096e088c24e8487185208d4493892b03fe206408484991535353e6a789788e9720343a54d4f925200cc59d85cd150627b402e82251a99188e2e682250c452d2e112820116952d0625a8b409a9b121c4e74bcd80e224da084c91f124201ec49584870212249c1688bcd09d5351e56a841095bf12d433344a593ae12944ef411b882a104409b8c751646046c1f283fe8e1310ec38449018a16240211ec23d15bd34d611287ba98a70e645e9898b07362862011c42f0045089e629822698d727cc085897c874b0e946354c5f937e278c50381c513a12b864df896113a2317c4ca460395c22692011c7b30c06008a5c9c9f3137e1ecc4e841c5838a2e4a638c955044a26425d6c145045619522e8c01d0ba2000256fcadf102d0c7618e8218972705f40fe8cdc95bf2eb441d4a5983922b7a521c57309660de45a84a3d9486036406b8a3c9487290c0698a5895bf00742e440f189d62752003c2d1025203c42ed80071725133e69a8b5115e215cc1e283c1028e31c456f40078012001c2674b638bb617c430480ed96c603b2084c9210212247a6a2c6771a8934fe2a88cc316860ffc2128d3e9a8b2bcc5bb45ff838e17fa66dc3c1077132964cd8985191f00b46a24c4b8922037c5488c4a8237046c2004c5f82520be2379c6e90dfa0bac3794c138216323a59fc4f70acd29061518c5e947725ac6098986929329044a480d714752ac62648ab0859b089459f425d84ba097c1664c8b86760cfc6164c8587220ffa624c3f517a529fe111803714fd309600d84d90311306610f822313b903ce08180f297ab306450a4bd1970e17025cbc8db17a12dce20186950aaa042c4f04a4f80422e5a520c0d91293293c4a480d31481297e08a8a5e85b701fc64282da956711ac1b84a5f8cda2efc6128c4c91b7)) (q (ReplayFast.packedGroup 6 0x290c57b862b146a10842d0426389120e04550848d16d2068c5d38b3706da098c45a84af082101061c08af3091a2bc420a84130af604d42578b9d095a0f141e0837b039a234c5848aa700820a043ae8b4f14ea0972013cce7139227ec013898685af287c1e780e503420b5c1edc05f126d0b5e08a848906c210045798403178602641e085330702104420982d706260c4455084af0276098c0e68ce70e1e1a5c0b186fa86ef100c548853486cf122c2b0436181aa036448f433d9a3a233217cc0330add0bce1e78a3d01aa24fa166ccd3020105a606a816884ef016403b4273876a05c212cca5f17f508e6039838c841b31f4616418f80b2063a06fcc4b086a037a100c0451291079612c884482132a7408441d7847619a20d3c6171571060e0d3818283ab075c60a41c78a72157a0dec3cf07a60e5405d41a5834a2d840d4418f879e001a0bdc04500ed043620083a319910426312862b017103b619e8cb68097072403d85d0808700845744027804e0354085827307360dc43f58002801b035408440078086001c4b28a0f001a33bc025817b0219012e0038a1d12ca0034507804301da279c58d8a030706012c498417b806619ec2b7410d871624c2078c073126103b65078073126200cc2b785cd150633bc02e400d943e001e0218151001a001c03b810d02a2127410780f101da25a4003891d12c6043410780d902f625bc1d9817d884212d465d417b8042239c472855117a6330c2018399085a2ec4081837112a604de31986370bd6175c5e040ed800e054403b810d02a2127410780ed01e3075421d8cfb041a330c0eb848308fe0e0409b40ed81da0434003849d02f629340788a191426284425a841f0ad62322078c20f01e200cc2438a4f0ade188c4eb417b841e15442438cc3087e12145cb84790a5a0b1411c40f1926624d424e8a4d07662d0449d40ed821a083c0038151093a121c57980ed01e20e340ea843b19f6083466181d7090611fc09bc1bd06ce1162076c92f13a600cc112805d0bb617742f886090cfa32b44bf840513ea2fec4cb812905a2041c07640f184762bcc0d0820f01e203640108ae9024e104c1e08bb718b503c611d81a115e6121c24e8927044a03c448f880d01aa33e41cd892114ce1214495804d06e210b46618cdb18b503c6493840517f624ac490812905a2041c078410d821a25aa08bc421185d0436003815100ee28540868007022e017e019805f15062e3c513410d821a0e0408b80d9026e008469e8ae8826f001c08681170066127402f8a830cba01740938681043a089420a8413078a0f044ed8af3040a2204339853f068e153c0e683ff116a09dc6954117800e24da020c0410551043650a8007021a045c4968a4f1409045e4418a26821b001c04ccbc706ee017e2e6856f126d015e5068ba9145500ae0e68c96800f0e2c039800712ba25ac1c1896912c6258422684b7090e256c4a184a70cb2257c027855d14ce100c4aa811d056e254a003c073000e27941c18a1316362802003c38300be01cc24e80070056278c5038a05044612dc20e85f710d500ae0158b1b021900ae09b89ea800f017c039802b093a121c579823500ae0154028800713c623fc5038223096e1b7c43580d507be25f45d88866800f121c09b805b13d601844ec86110bca2a4c53285db13f218240ff800709862a2c4cd84b902f62fec6298ca501aa026202fc38300e6017c516410d8c1a289202fc18f141100360218151022e01dc0f2805f12c6256448e800d12c20e0402f81e512c6256448e801f12d2071c21788f312a6121c61b895b12be2fec2ff8954801b036401a801f090e256c59c817d0b9e013c304800d021a30dc4af8bfb115504364a98ad70736299c609895e80bf079402f89c1021a08041c08a12840324bc00f81c70066121c4e982251711043649789c1120a28040868a11171e04b42ed85dd0c1219f4656897f090e274c17c87b303f610144fa410d890e274c5e2805b0bb617343048cad0f6625fc61b89f480bf0794086838100be079406c8033090e080400f8b8515d2173c2e68127025218c4541805d044a31c44ec866d085e25dc1cd8370840300cc4dd86230add017e0f2810d124a121c4938381044a24d4100891f00be008c4908a67125508064938c3717f624ac4908201000f041c003410d85e60b34086801f01b2338c5c28a050b9a2a0c5e2848713ad0b3606c8487059a007c5c28ae90b9e1734094860900b626545338b9285e7249449682f306c2220c4994361893a121c4938bc50bb6177430485c30f662fd449583b5042211dc242836107710bce4968935090e011c49341e592d6079450a82f3021a24dc06c801f19c6289a086c10d137d0bce17981e58702285449b89c9003e03645c28ae90b9e18c469e8ce703ca0dc2179ca15178e0b34179837780b62822179c5cd199a24da166cbc7124a33f44df411780e60e2c08b895d12b225ac1c1896912c219846a8420993a607ae2438a14822f0e0c08b81eb090e317a0f5c117070628220f2c39b130d045e0f28137138e27ac54985db0c12045a0f2ca2d031f2c6c4f641379636011c6a64117890e2b4c4ec410d9106271202fc129056e340c02f40f196c6017a026c10b073618d431985c50bd62e34001800b03ca0bcc0f5404b968a03640264047913e19bc5e240438086) (q (ReplayFast.packedGroup 6 0x9761dc853d0821096626a853d0281095e25c84fc83b30e1c1c4837f03b22892127c38904ed093649388a513b108e61bf89e2843f12e4627420d806e285a0eccbc71266281444e8c34817f02fc61a41d7978a011c2ed8b4b138d073e64f820c835f157462c418f873e33120bdc67716ed05a625a84a8829b173c087c04f0c122f22002c1c9021e001466e410f844212dc0e4824f19ba18540048ae281c719f42f48bc0806f00dc00e805b8902285201bc48100b600dc43d8a1e808313146804037890200dc02c817b02d100de50f823b0342043c02d8059074e0e1c01b814d18ae01040718366821f12044da818f00b606bc51381cf171e176c2f8899d13f630cc08741cf80b200dc50f41af80b6287c08e8b1e831f12040b4c05906ba0b4a094c02119ed016e240805a823329a4656405b930e05a40948119003a063c50a802106fe01d45168a0913da016c58e418f8252046400e8a15136a32b42e6805b0db904a64c381690232063c0108a2d00ea27b40e488bf0b9a2a0c094418f8042289c67b89b482d300741c38a14829f25fc1bf897c829328141bf8a10823324dc00e83891429042608a8d0c8133104c2bc841480a307ec68d401d829e0264028801d031e0164510807513de05a44c48119090e308c11a89dd183204241c0840314162d642ee85c3029209cc5fa4109946e0f3c51781090976144443a4169813200cc028818f167617345418cdf1a71053e00e8051031e01c449c414980a2063c5058bf71451026604c80518902014209dca1d085e270a08dc265035d017e2658c9c80a3017c028813b143e00741e78059121e282454b805b0236173451d8b05023212241d18301080504ee02f813b00a228245138c0f0c82178c094413b803a01d44f6405180be0e040108033145a01444f681c900921734541848d16fe276a094ccdf021f12344ed40ad89962d2202fc93700e20072028c0750039010e4a080d7147d009e03d839b0ba100760c7801d004e26da01bc05f04b9009e24089b5003b007409d8027006e04a40c78043127100de0c7899e804f04ec087803700e604ec0138487003a014461b818f015a105453b8059046a267c4f789dd13fa04a460c82d10f5d02b609d8059004e121c0288c37031e007462382df00b208d44cf89ef13ba27f460c8862806f04ec01b813b070602b204ac41d1435014600e813b031e01444c4407781361a1c03b8732809b0bdc133401d8276043c013801d090e053a012c48717622f6a00ec18f0276009401382f3090e299c01b818f127226244fe82f9003a0e6c08585cf009e2ba404a812700f22e7c20a4037831e24e45278a28804b063c09d8a2102920ba4013813b031e0f3c2438bfb07160e0c11c898901aa063c1cd802513de306450589dd145e0d4c0ff83d5009a00dc559824c829f299c5fd41498276009c0c78a6713f904ee2408026825b16d40a38410821f063c51040ad831e28a44418a0a80ef033c0b281cc804f009c04c40558a9604540874051831e33e44cf4029880615540a38170804f009c02c813b004e08ec02c8077025a095c05680270476016402a83690ae60e2c0288149091a322c6a4802909120d8c14881888293311c20a4029805201fc2468d491a4210540bf8acd096501560a7812d04ae02b4013823b079e01644328c8d02d229f410d8055107e05245c1802900fe0e2c54e862b017505a6432816902461454246823b03ae2c1a0b4c23b079e01fc24681d70432015441f83b316f607640e7883d0f8e05a4590405580aa1b241f1883a829f04b412b80ad004e08ec1e7805904ba0e2c24681d70432087c12c8c8d029d087e1b48c4715e1053e24683cf00b220ec210814f102a087c4ef82599a262bc4630854f1a3d052609185150e9d04ee11d838300ed04b60968045027504b612c80270476095c10d8a7d144e095c0568059143e09740a4841d025a1eaa12ec48d17f5096649b848d0706095c013823b03ae086450f80ad00b2096402c8149004e095c4fd835304760f3c12e81290f4a0154588869f0f560f341ec87a884af04ec50f80ad004e016408e805f0706095a12eca491106291a12bc3cf133a28244418a99144e17841c584030f62193c5168543146a0d6c21084bb17aa16c202fccd900be2bcc19e423184ea18741994227861a0b820e6c6a90f72057c39b4169959a08c4080414f895e0d2420a414788022cfc2014141961a1052056c0ad0277009c11d8276815b261c1c580ad145a0e0c1cd80d514122a5c02d8a350c92045a056c0270476016403b8a270706220c504402793da009c04cc18f1465009e0d08a1f004e01cc04c8af3067a02b41c08bc7027604a44908cfd132904ee0218936822704741bb40ad943e009c69e8a1f013212340d0802715e60cf405682e500b2010408989fb133a28d44ed84210f6d044e50f8099091a06840138af3067a02b41728059008218144fd899d146a276c1ab8421164902b65798d1d18ad026603983da80870364021405f822619b45df814f054e0cf2020cb5115e203340a384cf044d009e0398027130e33e44ce4027901a0b5c013805f125624cc48f810b073605a2013c2d7143e0f3c07281a115e602641c08027008204ec0a081cd04be21341ff8b0909ea13e427681a3173609741e98257185602b4553425f87020f3c131825f04ae) (ReplayFast.packedGroup 6 0x120449c80070aa224ec210801e849f093c2a88c9284b701b400e417183ae13c41f8817107fd093612e825904e20932128caf308020e445e1424f8cee08145818b76849b2c8c0a0829f0afd08e61f28c8482330464119423589b60814591422589da157a111c15105d20d4c1b486b2843b262c08589b88087011402180d301b22912021c04314b503c607885a70b36204210ac51703ba14bc561803d02fe0c1a0fecb510cae15541f683791a25001e0118923070e001c49d801f084224ba00fc92312760d6c25c849d1142121c0f2801f124d001e5a18381070e001c21c84770b8207f414d84db051a238c6058b2301ce30dc1d883d283fb10e4219843b12460ffc2438b6f124e24bc49283910746125c1b081fd01ca084636786cd07ae1b4a003c923070e2d0c1c0823b17a6126c2428487073207ec2018103000e237c496892f124e2ec41b08221123e2034087864b0cb208442b484ab0896085441485c10ace143c1f383b71266331c2098cf1124108561a0831b0b6e096c23f4211968616f42dd831b05c213ec23e84710a46085408f8b4f172a0402107c115174908363c988b115ba2162102c389070e0dfc10288f9121623fc46f8021190e243c2408912840b08ec0d042038696348a0e7cbff05ce0d14034418f896a053e40588070b1220220a4c60715a504665c08ca281ef12ec3fa40f391ae203c3e582490fc503c63f7858d0fd902d65a984f2805700d40108353161e012200fc22110d50076015818f029e001c1c480f3031e053c00381cf029202d407b812906fe007463c811919a2007c07841d9874a2c220ebc4f1182a0ffa0e7c387000e053c0c7c48101e505ee02e8c3b152210fc5b740ed81da2bba04cc127013105ae0f482cf059905a61d183a90ce5007600e8960829f00744b64149803a25a2094c01d1239046600e896e81ef007447340f3803a25aa078c01d12cd02fe00e893c816b007447240858972183a03ac395184a2c8a039c2a705460a7c1498645174619cc6324071907e20dc1f086c880b3091412586b0808f0bc417b86e4806f005400780b4805700744b24023803a24c40358964803f2c0c0bd401d803a007c50a8387003e00dc5198a2d004627b425b802b14fe2822015c01f003a0dfc50a4023803e007450a86dd003e28b401b8a33005601cc65e8936803f007c03880731262021401b8a2100560e1c50e837f197a280a00fc085006e01c4039837f008e2fe400f89391416262403a89b7023200dc49c89b7025228a200fc07100ea02141c38047010a01c411d81a1003e063c6a2401f810a011c5fc807106fe01cc015801d004626ac502892d029e007c67b4023810a011c5338bf900e201cc0158059125624d448f80231a81016665e89b3144a04a44c2404780e20214039803700560e1c023807500b1011e015818b00e2021411d81a1070e02fc03a8046817f084422285de80b324e44cf8a2f0e9a26da023c085070e01c4039837f0056062c05f848700b2011c4fc81d713b1016602c8c7f15c1011e0158047197a249a05fc923135632f44d94085803a016405f4071803a016405f824f010a30a4078824f00e200dc0158a211a1e24c2042c3870056062c02c824f01e201c401b804103ba03cc4fe8203090e306404240f381e200ac1118d0f049e01c4015818b03ba010402c80f1006e24ac1018487010b08d404240f193ce00dc4f7824f00e200ac0c58059070e30a4243804103ba27840798235169a021610a87c0805700ac1314033810a0ef2015c01d006628540a4803301e227b41ae8033006e28cc00e8a15143e03c44f6837f1412227c32085e3121e24440b48a27008e276c0c082050922123c560840107fe2a1410e81f901ee10541df853f068e16d40154169806600dc519801d142a03c44f6837f1412227c32085e3171e19c2078c033003a28540788149870e28b2078c01d142a0dfc5048037163628ca019c01d00b200cc05fc007041900ce01980bf13ce31cc01b8a21114a0e2449840bf806600dc5108cef029203c401b8a2106fe02fc501414998e600ce1c4803280bb13642648b76806700cc46f8d2f00660524243892706fe24b402e8929127612e40b48387126905a6226866682930174019823b041e0684039837f070e34fc4968487126a24ec2268adf124d017601b8033071224e2019c037006605244f7838700b9052601b80331226083c69f8033006e245448985df13fa28dc241848500ea2b044db840107fe040c2ab816b1a762dda02ec0330042121c01b8a2f039230645f2403380ba121c0a48387121634bc0308a650936083c019414980ba121c2a8855d02920e1c019c03313d6276451889f909720d540ff8250829315742a885490aae00dc02e8487047606841c3848300ea24344ec8a3113f22b0426e89b3044a100458181d9020605aa02ec48708b6011402c805d049a23dc47a89cf18f20dfc4e8844d186a19042f1814900ea269454a8119159e2ee44bb8127039e31c20a4c9d113be12d4252405d80ba2294023823880bb0174112823b041e06840238d3f06fe00cc00e814902d2283202ec225006619dc579837f04ce08ec03a81a1008e01744d585dd0cfa2f5c4be848307422dba133c8a5008e278a131c01d139227041c38487138e26ec00e89c1006e272c1bf8047137d097e2b5841f114d))))) (q (q (q (ReplayFast.packedGroup 6 0xbe603782f884af01bc12b421580de19a200ec01d00de085218ec06f06390216042801c81ab01bc06a420b80de082a076c06f01d90836037820c823301bc08c41fd83fa0072111c06f044516de0378b2e839f073c00e40f781ee0072006c00d003901ce00e806f00e516c6660801c8b5b01bc65445a180de2ad22cccbad0039163e480801c8b13332c00e458580de2bba2bdc06f16e515e603785988ae701bc43f456d914600722b4c06f1195150e0378d2c8a6b195c00e452f8c8a007228bc06f14a1143e0378b108a1701bc606430b80de0c2a214c4290039138603784e0833f067c00e417980de05e2282c06f0be513d6037856c89d7190c00e44cf80de2a1a182c06f06090dbe1b7801c898b01bc60e404180de0102261c06f1a1112ae03789e0895301bc4f8422f845e0072253ca530039129665f801c893b31bc00e44979126007223ccbaf003911be285801c88d32e5400e446780de319209ec13d0039119661e801c88c7195400e4461984e007216ac2d50039117e0378adc88bb01bc572444d80de1992225cbcf00391116595801c887f2d6c00e406980d20072032c065003900f601e801c807700ec00e443980de27b221ac06f11f508ce0378232886701bc4c9422984520072116c22d00390d8e037836286d301bc1b4436b80de0daa10cc06f0431086e037821a842f01bc10b422b845600720efc06f03bd076e03781da80d701ac00e4039807200720eec06f03b90fee03789bc827f04fc00e4145828a00720a1c1430039018e031801c80cf019c00e43e780de27a21efc06f139d0f6e03789ee87b301bc4bc43d580de278a1e5c06f134d0efe03789e4877b01bc4f5403f807e00721dbc06f13e2072451843b380de30341b1828d16110bc603782f085e718bc1794347987e25ca17bc2f7068e1ca42d38700868f16342cd86fe840301bc00380e504020d1a1d3ca37141a198c4ef43a580de20d21c8c6c10d720f5c35b438b8f9a1f4423487ce861f01bc4f342e180de0a4414e836a84c7098c38f872308be1c6a131c30f04c5035e06b82e113590e263e587d30b3e1f421c1c06f13d228944eb8a29038a271217ac2f518422f820bdc21302f50dee21088b686ef020464a43759a0a00721b6c293162d0d9e29e858480bb007409f853f00ba08da1b0c4d5099615845768afa86bb16843a1835d0b4e167c457435d8e8622c42d688d886130c243ba4139803a0a4c14f81390c850d5e00e813d0c850d2616382c907f50d1e1a483470d7a11ac38c43498e3e1afc230871a868f117423286ba868b0cf439186bf08ce1c7a19ec33d0d7a118c360433d88ca11bc390430f88ba11a439040f9862203e217dc4e50b81012e4d6899705c2012c4f242f9842e15b439e42f78e2e1c542c786f885e71b041ee86b885e3269c0e489b285cf007412d82e702422abc1e7806b000e039406b83cf03c233ac34940d781b2035c4b94257936e269c4d289b904ae268a173c3cf0249055e663801c824b283c00e8d4300de0b7c0f0806b04b60394003813f08320dbc4d789e714420b84353870505ce1c1c0ab8421096e1a4c5118a1f143a049418d830f01ee2342173c6a70e0a057437b42e181b234ca16fc20f0902287a16bc6cf0d3e0574364420f803a0dbc09f8415091a331c2bd84af091230f4107825085a7283451889cd113228da127c483090a2bcc102824e859b157443e42819886007213bc5f515420ffa139c01d00d6001a138c25b1369099e12d823b890226d2037c06f003903a6022823b042e03a40ee88d7119e1f320e6c25b135d026e53c8307080101de03b809b039a05840b186a484c71c64231871c83c713b429641d189b213241d84129848a09043e7410f898e32c207bc13f1a6d02160c0803d03a208a40df406d876a2c8c1ca837504e200c40c0801a80bb040400a8c26800f001c49b40238a820b9a003c0071a81003609f8429173a1e52003c02301ee098c4918929001a001c1ad893a800f24a41318923090224e41108007126a003449d88df11c2021413381e300da03540ff892b0aba01740bd848519260ecc49780e50a220d8439140d5907a211440c400d8252249446f80d50aa2098c4918b430806040c495854b14ca017408e8485124210b4649891f001a24ba06ac263124615441ff83990806040c5a18481000e24a40ff8939126a088425b848509062ec4649880d123e130c49780d5021e184a133c1291249087e07b8006825304a410f806f000d087e240893901ee24a46a7893481ef01bc094406d9252001c240808504b6248c07b821f00d90216042894f096e254207bc35b191a253c07b8950843f040c01181718932100a036c06d04b607ec2408007004605c412e84970932082c1ff820d08060f2c56e88a11152167c2f6894e841722bc56e8790810b12e425d894c80db12040038929043e01b449d808504c6248a042c35b010a252c4a6841f017f12ec450408586b612e44588a4d11661634450406d8902001c04280bf129e2544105806d1245082e494815106d203de1058213128e07144a240858902001c494826312460da4105821303ba021445c894b129a107c07b40859266249c042892484c701b4094421f82521204494806d17c624ec4918abf06b624e410f8932800f0e1c003401f89020bea003c929126200740368923125e) (ReplayFast.packedGroup 6 0x77e0b8827304b603943c080e709d20a4415e8209091a077a104c03f013609b40f5842b002606242db838104ed07ae5798bb107020ffc5d0817d0932316a0f3c42b04da2bcc66b8493178614e405583fe83bf096c0b882730f02039c165828f01ca00fc04d826d09d22bcc0a084090096121c2488181021a07bc1d280ab07fe2e84339854f0afe077c221883b107e210c41b81070a25077e243854304e1075e0f98232828309cc12d850f029a05c4096811f1816077c0eb814105820d8c27083410829075e32982b9060a075a0efc2c508ba075e27084148283096c0b8850f029a04b408f83690a16012c62e8141020e0bcc0eb86b50fe20f8c3f941d788b602c41d183a90ce60f5410a82190b6e33943e6414184b605c4287814d025a047c285804b028200b42db842504ee10f41c08259166606f20a0c25b023e022c1b48587074a086c26083fd04e2036436986c50bde1b52096c25b06d2308c2008403025a0e8c1d485b50b7210540a08411067e0e041bc836307aa0b0415c8aa30ffa0e9410d8b9919ce1d4a0d5c30f01b21a6c344868d09c6070c083827b056905c64cc89f705a227542438a1e829b0b0c07340a3827e087a02dc291051e08ca025ca0f00b628541398021142e053450981311402028c0258422829b08241df8a17029a286425c80a304e613f44e082cd142905360518a1704e60efc2aa8381140207ac4e98a1510fa27040a4c149151d028e50b814d02e2028c5094171829a09cc0028208829b27d41df81ff0411028e0518a19142e28541398381140200d4010825b135a0efc4818905090e15444e98bd3080608841cc8bb1020625fc06b814d17ad028e1df8a1704e612e405189c109fa0822051c25b0b0e0da40b880a303ae03220b8c3bf142e12e42c389f504b626b429f8a4d0a7a09742078ced0afe118c14f83951646040411c8997090e079c4e940a384b6161c1b483bf142e12e44d689f506a6240c482825f142209742148415028a03344cb806303ce274c24881ab090e060405182391929028e0b8811f005a006c0518b0a82e3100c09a8401024a2ec42ba8566824b05c409a404b8096299c092404b8096096c4d6404b870209cc5098399120624145d88151132e25fc082804a824b121c4e98481142e0efc4fa81ff070209cc0028a1280ab125c16f805502490116022838c81cf0114073402f808a00ba072c04501c9077602281de83b701140ed4039808a0772003c039000d0b4e2d682d2874f0e9c0014129847e04a21bec2051925003612d800c80e70a6c0394005800a000a10fc25b0f29036e06d846280a72c54001401d80a60072100c2051a5d07a659680028393041c5304131820e04c20dfc107151905f624a85c282730a6c09c416b8b662bfa02ec05d157d04de3318002822f32e40d0410f807a06fa035c06b043d042e09f80fc820f072400140e395e2120455d4079807e0df2023c2e10a0a0b52020c34105820daa012c067190211e2005c03f007631d403184128013043c66b83b080070c3c21a825b07960364001810308b6011400485fb0cfa18f421c80010082002c1ec8c230736045c254400b835e11bc0d0802502f6041c255400984b60f2c21a80d908b600242548511088212d42ed400984b60f2c21a800907ce107406c800302060f3c022800b01ca15ec1ec400b84b60f2c21a800907ce107406c800302060f3c22d81af08de00fc0d0800b0a9630042aa8433109204ac269816d069e011c0e78bd10659011e24384388017040c0d7846f034212ac0838bfb119a123c424400984b60f2c0018103080600242aa84ab0216041c24e83d88013000c0818401086a096c1e580d9079e116c0d7846f008a068425481d7084214440be871307b63474072400388720c3c21a85d901b2116c00184a90a22110425a848107b5000e21a85d901b2096c0d7846f004206842a88545090e0f7c20183ff07322ec41ec80e30bf6182c09b8371085a299424d84ab023e07ec00485cf009e2e340018079001605aa004c42d04b6011421a83cf01ca036422d8a610ade0704236846b00120804391872503d222ec5c382c5008d15162a884350bb2036422d8021008a0fec020842f0002173c318867906e111061e784a90842231454e8710820f041c21942db805a0b6a21ac3bf06fe06ba1eac42508810c861fa83f906410dee5b58b76835f0c3c1ea85d9006a06bc2e7863b0ade0efc01a8387077a19d42ed41af8a8a0f642ec85dd006a00840d08435086606bc1f385df077e2ca406c85d315fa10e461b8bb117a612ac254810706f5177e0d08ccf087106be2ee84330be200845d483bf087206bc2558c33090e0f7a2eec02117f212741f38ba9077d176612d83ca8a8b17641ea830f04b60f2c01a8bd707ce173431c854516ce055a2a2c4330a8a0efc12784388a8b0e6c01a80210a8a17ac2e9856e8bb30f5461f85d904b60f2c1de8bbb0bb70f6c24084388bb30e1c1df424f8902093a2e4c11d17dd15f6501857d04b626aa2bec18b0b922804035800703862c4c50485cf0902182450584870af917261c388ff140e17240358bf9000e265459685d314122bf40d78ccf13e628141a98c768b9301ac1c645c588f2105a078c0f10ff1170e21285f485a7271c09889ca846b0b4c069898a80df0a6c11a406d8c7201b2025c06f0095)) (q (ReplayFast.packedGroup 6 0xee1398025027e10641b782df01d6096c025803b01461294085810101ee105407280d70022005400c853d08c215fc0ab858900fe01341fe854f0ce634940ef404d80fe161c20a853d07fe22d40e880090ace025c0f684df034a0e94363869f0d8a1b5419b804c80ff096c2438bd30aa203b417d403b804a00ec00681f500fd021636886c904961aba03fc02506de04fc20c82dd09d6012c243807f058e0b2c01d82e7089602a4034800f0522118c16f848f02ae07c422c8c1115ce021203fc02505ba012c01d82e7004a04fc034800f06de106427582910272118c03f82df091e055c22c8b2318ea02ec43c82bf04fe0216056847f008900ee012813f04b6127420a80d7173a055c24381f5076a118c05a8a08804b09cc01281cd007601d602580d9061e26644fb8c69004217ec33e805316722874036c381140500ee025802500760734173808b04b6048c28a8421061e288c036833b06c60b0415c8073058a06aa036ca770a8215942de85bf16aa1534386873e8077096c01281230a2a00ec025806d0d1e03644d7406d8096009412d81230a2a00ec039876f00da039c0a18731135e05743b8406d84b6048c28a82cb058e0af43b987410ece041c4d782e70116096c036858705fa0d4c18740738a1e0532036c3690a861dba012c03b04b6012c1398af300ea021405080d9004a02ac1d483a3016601b45d88169042a0864363406d834223f460583530dd50096025827300ea028406c803b07fe14e406a8025090e126405781170161009601d8273009601d405080d907fe14e406a808501961234092806d0de21bb401283dd052601cc37a854f151101b62468539018e029c04d803f0062018c032841303f201b410d4125830207bc1d280b0804b0ffc29c804b0de21bb41e883dd0dde1bd42768025034e158206ac2e314ee1052058c25b0161032e12d821504320b94058c6c7106220bc06380e707ba0b2c41940af95e6096c2438c5d09320b941b48543105a2234210857281432bcc12d85d9135223bc1388267090e2ec462e89b7134a0ffc4dc84b9044207fc24c835501a9021603a804b04e62bcc12d8401010a03644778bb104e1021620080750076021405883ef014202bc01f801b094e10ac12840b195e601d420083a9074602cc01d812d016102ce135867305c902c620086f10d1e1bac0928163184609c2042c40107460ea42018af3082607ac5bc890f00c62f0c339842b042a086418386c680eb012c139803b04b6039408f80d70806051c29c818908260b8c37a86f107ae1bba01dc17104b62bcc03a808500760a4c14d829f05460f141e180cb0a5e329c12c84af19da119c0eb86731992006c2a7811f01620ffa03ac17115e6050412d841300ea06241ff8403023e02cc058819f037a05a40318616837b0b3c0f3419f890e2ec447e88eb05a223d20c4c41103d6139a03ac171082601d4579827302820b3c12d804b07a6067c1fe84f703d60624487806300ce043433980d7072606f41448199110107ae208853d090215441dc41bd93f6201434882eb0d19067e208853d037a0624246819e837b104429e8481033f17041dc4189842a086413880d9042102160b88141059e096c0c48085033e06f41ff8403116a31d408f803f0162185c0f581e784320bb44fd41bd809605c4139802100ea050416781bd07fa051c0928551042a086413880d903c71b3c36481630d1504965798135024a2ec413482ef11f906f61da825b0802047c0ef8bd30aae125424c84c10ae6045c06481eb0a8e103c2b48069006a003c0de8285168e2db20efc215043213020cfc1df033e0ffc5448b7d07022c8c238853519ad067e1c08c74810b06240b882cf033e009624381df15e60e04238806f18ea0ffc59a8415004a11e4042821a83bf078c28183fe833f05c4247848703122bcc0a082cf04b6077c0cf8281121e11141288069004a086c0f7811f15e605a41ff854f0ce600b4040801a833f2bcc2df8381081e15dc037819e83bf1244246848704722c8c2cc857f03bd062603a817115e609cc0a0825b051a0a3c0c48487091a123c2488251023e05a41ff81a70afe158427681df819228d20d3caf3051a05a41ff84870096069c2a786730782077c1d2821b0981077e016827f0379069e1468af30a3e148c33983c10089062603a8273028210240258189042a086413880d905ae1b3c364840f0842150c36b833900ce1a0c36185bf0da218b415f8245055a1b120c4c28f05220a3403a817115e609cc0a0825b0096121424084830466094408f8bb118ba07ac1ff857f035e007c24a8499008a038c23e84c1019215ca071c04b047a11fc0ea825701b210842a185730d9101d60b88af304e6050412d80e503be096406380e709d20a34148828f057a0b2c0f9818918ea30441ff84cb09b201d4031841501c608dc62e849280eb031c63a8401014e0ffc608809b00ea069c0f38c610471069e24a849903450626579841300c6026c2158189034e120462e83b8834f026c215801300322bcc0f385b71a3a09dc21e81a6818f050c063841283e705c4246848703be0964139825b01ca05041678293051a0b2c086809d0156029c0f9801b0062018c032841303f2086c138806d809615bc2e6806d141107ce24381af009607cc0c081ef047a0e9410481c3139108263e883dd0f91) (q (ReplayFast.packedGroup 6 0x15442a180b7083e28940108131090228a205bc0af00ae09cc1bf81af0aa2096c1b48387114212ec25c8481145d02be02b827306fe0e1c2a88089946228340108131090228da02bc5570aa2096c1b480570112002c06482810a8e01a42408ad4811309cc2a8825b06d22b1c5448c15075a11c4240838108ee06bc243805b0932038a02bc55104b60da40378557092a126404483fd0076015c2838a89182a033c06540898932120c24a84810aa2096c1b4806f0112015c128825c8113126424a855104b60da40ea83ad0111015e2ab8551001612042438a4d00ae02dc1fe80c904e615cc057805b01e6068c57580d4815f121c2a880570902293405b80c90ae60ff4139800b01da155c21f8069015e011423780cb06f2033407b80db119a039402184c104c6284a07bc28f01ce03562608a18816f002c02b80ed0902121c2ab854904b609cc05b80d5180a01a205bc05b08ce039c07981a3167a2da4143801302fe075c05b8caf0542060a079c1b303b903b601e800717ce18fc15d81dc81ab002c2a88481149a096c2ab806901aa03b406489fe81db0bbc13982871756290466a81dd0ffa2e6439f83bc81ab0a54620836c80af096c2a88481149a121c0058057019209cc25480f311ae02241fe85730716082450940898aa227fc243840101120bbc13482850cb60a545d840898aa227fc25487e106862fec10e873e80af00e4139400b80de096c1c3848100ae15445a188db17b216ec1b18367090e016c5e9840318ba002c2c4811e80af096c1b4838100d60e1c044835d009600ec4dc802100ad0226240808909020e04035838704b60a7c243849901aa00ec52640d586d206bc06489ff0ae600ec51583cd13720d4c421883b081620e2044c25b06d215242bf80c90702121c24a84990ae627fc12d836900d606bc1c38487023200ec51589b906a620f440a88431076128420e8a6a80b327fc03481af04b601bc24d857907fe100c5d880890086066437989b900b2088c12186da819f0a4c1c083cc81972ddc1bd8823023d031e16580e6816b0ffc200853909da15840be83270ef502ce12d80b1804e17644d880b1135600d411d89b7136a26bc059838700962dc431d86410c12175c05a8cf5134502d64d589b10096176424382cd134a26a44768346816726dc4d589b3026e1eea058c9b5090202c44d289b706fe012c4d785d9070226cc4da88f1004201bc0e28005134607fc4d4817b12e60e6c0e485cf0c6216541b840b1890e26d2013c27104b6009c01d824f135d009e13880b304b626cc17880b1131a008424089b7026226ac1bf89af009630dc014897301ae040c01340b384b602cc1c089aa8167096c2ec8271070e00ec05989a3151e099c2e789b7090e182456989a481670b344d740b184b601541bf89ab01620e1c4d940b1804204c411d89b680ab015401d406f84b623bc058836f120e0814146825b053609cc07380b3016a0e040378413024e23ac01d80ef11d230dc48740b5899a0a342968045016a041c48540b585320a340ee80d907221afc1bc833d121502ce102890281630814146825b04e61334058852d070223bc481802112122ea447f40b1840a241c12d8273015e0a3414d80e709ae133414b84db04d209bc05883630aaa2e5c246890306060ec408e88bd1862120410b40b1840a241c12d8273015e0a3414d80e7052e136c2e08b5d0b7e15440588303123502c6102828d120e096c14d827301ce133414b84db04d609a41d883fd175600dc257814b00d102be14684d7099a0a5c2c0852b06d6032448b40998a720892011ca1f0046012c1c380988143107c2b5825f03ca21c204cc023009609cc01080a1145a28cc09886dc804709c421c8273079e008c51a8099144e10744888151042a13d401080d91752282401f80b1133a0b6c0728711097602ba058c099144e00845d48a0901b2008c51a812b190617ec33e8053015f0e0451640238132289c10a84f503f615542a5899d18ce261c141811d06620cbc1af8022814302645138911121e10e410a8387021228b44ce825b136a09cc01080a1146a32ac1bf89871412191c54081be8143085427a812b06b60abc4c383c9019e07a42fe8c82813324444878439042a13d412d8273136a02845168107015e083c0fe8489133a28d4089835b130e034c082807b03d217442e9839907362bf41ff804b02ce156c04c40af84e6028451681070872096c4da802113b6085451984b702620884504837f00960154029899d0b9e1754027844f056e094c4c3835b015b172451a40a1842a02840568387009502b61e783810157096412684930aaa17240e883fe8143096c4da84f504e60084488890f042a0e04244820f070e2824089899d00962ce44c385cf0736013c5c840978a82073a04acb1908f62f9a041c01d009501d61ae85c1095101b623981b705920772026c17308bd0076139801d143600845d4806c803b05441398095079e0c3c06c804d1436287408381e9143e173c2e9860115fa00744cc80750bce04ac081816d19060d3c5118553090e275468c89c30986346a00ec15104e628740f485d315fa173c3188601143e00744fb835302da05bc093810315e900761398a1d020e008424389d5003a0dc46a583990266270a00ec111085a04ec0418c4d003a29ea026c3cf04e6078467580e50e09) (ReplayFast.packedGroup 6 0x2c4025800b0012009420e8050801300bc014825b04e602c402580d9004200240378001008a018413981af0b1e037c0294025801200bc0058c8904e6096c01480b100960e04028827301b200044ce8439145a04ac0f485d315fa1934641816d146a0d3c2aa8c0107d21702005c27304b600bc01480b100960004005802500e6014402a841d0eee10e41a989fa801709cc12d8029009602c4010800b070209cc000805900c32ea4513405980022822005c02f0052096c13980b100960364004806f008a11bc028841d0d2a002c02ac001100900be014825b04e602c402580d90002039402a802f144e10744028694805f096c13980b10096036402a802900420024000848d0806100402c839909ee2bdc043853301f60b740f881f7024e018c00d802f00c22d741a7836309f60b040d1842d05160dc41c086330c6e2bf42eb816709e631aa030c4490e1a068c23b828a80ab002402a8bed010e0166004848f00de10040608bc280ab096c02c827280530024037810d00760154014400b82d22332004c0090002008c12d82730162012c06c800b17f62eac64883130622078c012c8cd0cda018c037825b04e6009404d842b1091002e00580090a96096c13980e50162012c06c800100463244200855b0762021c29983610622078a005c0090806100427b8c0680130004011825b04e6002c0728061043202dc00480d70096289c20e86ce801301840058001026a10040a38b510011018612d82730016016600080b1009600a451389870002319c4ce402984e6096c06b80b10096016401481470826104409384ad00f22654077897c80b309cc01080011672173c027840107322c9c4c340518002289a005c27300420004005821900a20e04025825b04e602c4000805917522822028c04b04e6096c05880d90002002c10c802300a2000c08381e90baa113c62280ac80a300045164025854e0a54073400b84e600940d78021016e002c02580d900a2014c5d4805980de00044888a2718ae347405540538afa26fa028c025016e002c0008a0904e6012c010806f00022ea44888a2702261224055402584e60094021c00307020ef2012c00b0002008c237806f04e6000462b8849084a10ac052838111ae339c01c87cc8017000412d880504e6096c0008023004a02c402580d90d1601cc005874f0e5a05743a84025804a0a3c148825b06da010c02882b9006e02e403483a907460ecc2c240518086096c1b6827300ee02ca021c28f05ca00040bc82bd05de27ea005c0c501cd000612d800b000209cc058837f070e157462c8043004201440c58481040208d2028c481000209cc1c3837f00a20b4c4df4051800209cc1bf80430016121c532806104020e9a000c25b0016012c028854b04e602c406c8053059a0e0400089bf131e13cc2e7804f186e0adc4ba40018016121c025805104e6096c058805309020e040d780d90a96070c00085cf009e182402c8c23020601fc5698977132201ec5c6407f933e0adc4c4405384b6002c13980b10aba012c010807f14ca018421683ff00a60e642fc407f80a209cc010825b0162012c06c80390b5a00042e786090c62016407286bf0112120403f89cb138e12dc1fd407f87320dc4243807f085e2762044cbd300a101fe1cc8371090210bc09783bc80b3002c2ae8b4300de2ec460040518016012c021825b00de121c4dc891913be299c13989a101b201641db8a310002173c0278601056e262c0bd840500a2273202cc0430016121c4ef84a9059a12041c089cd146e052450640578df21c4412586b88087096c005855d0b0e09cc058805700960364210805916f6010c1848d27065a04740ba86f90e2a1694388404380b2015c2c3804280b3096c00582730162015c025842101b2161c2ae80590a0a053403ac7150e2216743894059801615741ae40578b0e002c2ae805907fe015c1fa835c80b3002c2ae805900d70fd41ff40598b0e093c005855d070e1204526825b04e602c4037848706ba0b841308059086e01842428c93020e063c48a4059870616b420f880080af096c005855d0936117c2014043801615741628ce107fd002e05b815100ae01bc021824f090212141ff840315e6032c5d8800b023e0a040ab8589085201fc676404380ae0164035804309e20ffa021c273016e0544035836900b2015c1ae83b700860dfc044404380b209cc022828100d6015c05b815106d20d7448c8a2b13fe01d40578543019a01a4067848100f209cc037815107fe100c2418bb10e1605d40218222819b080c06640cf98aa0ffa066c06701e60332057c05900ae09cc1488295052601bc24083ff090a120c66a8ac116ae02ba066c7e30fde10343cd406b80ae01ac2dd88db09020d9a035c05700b201aa057c079008901ae240806b090a02ba035c3ff1892140a02cc06f016e054402b800b0a0e0164291851b08ee11c423e84870af212141ff8b7717620e4c2018449023e2e6c2348101176601a202cc00b070e12045f5800b070e2dec05b815106d2141c037848100d6015c1c0847708fa0ffc243857917362ec41fb8ce1051e016c5d2805906120bdc2108d32819701bc28383ff08062ec42728157023d02de12d80b104e502be14782c516bd015e0578057049e09cc1bf825b0aa202c42a180cb016e107c50240cb815e015c139824f070e)))) (q (q (ReplayFast.packedGroup 6 0x19c1b482e9110e21ac132818d035a213c026830d0f2e22440468d23066a307c207861901862302035c07500d61c9c2d4872480d7168c2cf872280a700042c3833f009e010c2d082c30572314400c80510912120424680230712013410b87971a4614f4113810b155e02e445e8aa306ee2a82027c0010b0e09cc12d805300d62dec03f8029016a030405780c505c21414162804f1a16053419d852b19c201a4231848f0996137c2778015001e005c1e38459017607e40bb800b0ebe1e3c3c187870e8a1e343b587850efe14c41c784a3023503162c3805300d601fc02a80c1891a2faa05ac25b00fe161c044888f00a9022616285a080ff01ac029825b0b0e022403f8055028a12342c3805080ff161c12d805300d609cc03f80b5091a014205ac58704b6014c035808900a901fe147822b19c201a400a800f00fd022628282c5098a013c2d0852b082e16645e5406b84b6161c044806b058a13142d083f1082d01ae035808907e2104a035c089028a02bc2c3806a81130224057c48d00a502262c3825b0112013c2c18054815b060410382d481130e1c0298587015a12341bf8088815b1234294408980aa014c115828f04b6161c2d0808900d102ae0838a1c80e700041398073035d0296312838716f5014e02980a18902026e0008a1e80e70e0450e405380e60a74029858704b607941a0833f08c601a4044800f002a09cc147829f00de141c1b28387029a2dec29580bb09962c8c2e280290142026c38a40a184b6035c139409b8e22162c38b408984e606bc2c3853b0c4a13bc5cd88d700b2202c404858d0fe9016613981af097612e4517405380e60a3c12d82730b0e01640298a4d069a0d2c230836508c6005400781af00fe12ec25c8387145d01660008073051e096c139858700b229341a6834b08c20d942318015001e06bc03f838707f20fc431280bb02ae0484043caaf0e7d01fe000829f16f6031c05d807b85ce012a039c25b0b0e013c035c05100ab0164029c50d0611014629e857e809f0b141b5404780020c3a021c78b100100be00083aa805300044018a5d0836295a008c5430165002e000810301fd00266748384800300bc00880290b0e2934000825b00de010c01485870012002c1b48019091e345a00cc29505420daa005c009000200a406483f50801000612d8051009e00a42c3800100160da406480590a722cc2005c25b00de010c01780290b0e045400580190a0a0c7c22f8cff0012096c028804f00de00bc0148273070e0984023874700a6053a023c0430052161c28382c5008e342c00b806880330064028804f00520324283805500b3016418485a70b36237202ac06f1a2a010a00cc25b00de010c01780290b0e002400084d109aa13641cf803300aa0f9418f8115064a0c9c005806b072e006416a83490eba01440278029001209cc1c3880f11ae202c2cd87e880d700a400483f10191018640587f50b36164a02cc30911661634458405586fa0022021c04300a3000421c40438052161c0178011149a0004139825b01620d6c02189db144e0884050404f802200a40048001097212ec1c38a70808700040088a32805f00241c3802f002200a4004827300020dfc0d784bb097229c2017c0110052161c004825b04e60dfc12e81af07d60fcc1f8840107fe14e401780c919da15fc56a829d051e07740cb802706b622840ad86fc805f0c7c1b44011891a00241c3825b0052161c139800100460dfc0d7802f002221441fa804315522ab405a804e808700240008023005201ac42840118a120044004848b09120df2008c509005e09cc004837f035e010c1c3806f04b614e42ad805109122c240be8d1715822e2c18f8325002200640d48039009d0146021855b0a7200bc139800906fe06bc1c3825b0052161c0008203111e348c6838069053a0a3c0ee804f07aa03b2027c001004600a413988d70c5203a2017c009008601bc0178509009e0c9c686404f801200a4027806b06b9013e18d8402805f00240218051009e0e1c12d80290b0e09cc017845f01920154164806d01e612ca017c2730012010c62c8c910002096c014840707ea0bfc01780b080ab00a413980f10612014e0838a25083e02c2028c043009e00041398009070e01bc12d80290b0e0c9c18e80c90a0e0fe4562810906da01dc058404f801201bc579848b08220eec24488848087000410c80290b0e096c1b48023008620ec41e85a90b46165c07a884109ce210a021c02900021132014c273005202ca017c987020a2672014c00906fe0004014802f146a00040218a09000228b40008273004204c45194043800209cc03780210012261c4888a2d14120fb40df80510b9e17342f8863917e2191c1da899d03a60762017c02904e60004037802100122fe40178cab13f624444ce8a2d141204c40df8a330b9e12342f883ed13b630cc513402f800228d2014c387001309cc0048025808606ba004c029070202dc139804b004a00240818001005e27ec1a9803b145a01440f485fd160100be0148381016e09cc02580250012000408e8115005e173c0f48a2c805302dc139804b004200240008029023a045401785cf16722822017c04f130e0adc4ce4029816e09cc0258021000201645d4803b144d009613980b701b2012a005c2a3054a0a4414e822906e90026014825b04e6) (ReplayFast.packedGroup 6 0xa40ed82ab016e0d6c40f883f00e22b2a014c0010046002c2c3805f00de014c180816b04b600f4151829d00d2052c61c84c10095009e0538517013a06d200cc00b0b0e0c7c1a084cf0171005639f8327091a008c007400d800e12040068007091a085a006c00d000e00942468022801b001c0068481003d003e0078015107a04a440c401584962c82007c7cf0f8209143e3400d80020064081825b000e09cc0058587098e13dc27c84ed0ab20ca400782d90012172c2d880b7027e00541878069045a12c403b851700190026004884310ba16ac42d400f8002040c557848d001e073a00cc0010206096c005831900322abc012801f09ee02e41618049001f005400780bc804b1204003401f8002161c0e3800a8033161c12d800b0622040c00c808901f90066000800b000e161c24081c70002161c00584470622040c085879901d6096c1708019063201bc13982e909be13dc00f813d05560b04161802510ba212c42a882b0dae1f541f081070321009601280270d9620bc17a8846804f09e430c861b0c4e19ac5f086c70f8a20cc08381ca804b1b143e1881d1042209c1f081070a322f8200fc00b0622040c085879901d60c6412d800704e60ba42c3870301f2009400a8069045e012442984cf0556009c01486c50f861e844108153011e007a014c0290d961f243d38153011a007a014c2790c32188431385c717c21e8c36380911065009e3d6884b10561b5c3ea809302a6007e0e18a38800f09cc00080070062096c00f802707020e1c0d78029005e070c0418a4a805f002c3fa8ca10ff6306c2c887f6804f000401b88d7004e12ec25c8a6e804f0184005401f8002001c0058587009e007c22380270702000402982910016161c22c809908fd009e000801f00a6161c005844700be001c018804f0522114c01381af00b2235c63d87fe804f0004005858706fe305401780c90ffa0c7c18c82c3142602e4173401f801612540058559000e00c402782910b0e007c15f82c50596009c293803711ae0dfc22b805900aa0144193873f0d7e32840b080b280ab019c20a40518002235c059835b0fae1fbc3f287dd0fce1f1c251819314c5009e003804f003e0b140058387090e016c1c081af093208f401380010842283a00fc007009e0a44028847f0702007a028c05100161564018825b00aa013c148806f00d62dd466a83c100f101ae01b88d700a2001c018804f0522002c22b80590ffa2a943ff87cf138e0c640c987de80ab161c2838019019101462c3825b00162f8c028404984b6161c02440538002002c2c38ab0809f00c40058587009e318c028c0310191013e12d85870b421052024c5a11a1601a201bc00100062872018c0010016161c29b80310992120c2af40318002002c2c38abf04b608dc14b8461007e06bc00780150a6e33b4604805d000e00c419183270932017c18080bd010d00c62c3800b046e0a7455f8461007e1164284829f052e0a3c00b81af0a6e33b4604800705aa003424a803100b2235c3ed87cf047e1fa2018c00b0b0e2b6c23f400d8002002c2c3844702d602dc011835b0f8e11fc46b40078016161c0068abf046e118414e828f03b6001a006c2730072003423e80c8801b161c160825b05c2076c139400b84b6002c00682c10b0e0b841b4836b04e600440ed887d006e161c006801905c20da400582c10a0a31441a785a104e6076c056885308c606bc0e0802304aa1854034867d0062008402440378b0e0034170836900160b042d0827303b60dac008885308c606bc02084b910fa28cc23a84b2801b09cc01b825b001a02c201bc00b0b0e00dc1ae404d949a1184028403786fe0eb2006c00104b609cc006800b0b0e06bc1ad804d06ba0eb45f4847d014a0fe41f88055079e004401b8ad902ae014420484df091a2af419681210116013c44a86fd01a2226a027c001097629b2026c273001a002c2c3835d153e126c109847d0071004614e828f03b90036000800d0b0e09cc12d81230a2a00443bb877d0b461de2021c29d051e076a006c001008610a42c380a31a520032021c0550016161c139835d08fa00de1648ad903ba131c14e85808017096c005804f06b9002e005804d082a00042c38341099e141417088d5008e002c026827306d2013c028805300d20054007856d006e0e1c256841307d602dc05d804300d500de005858706d20d04028804d00a601a424684cf0a0a0b8446a827300e600dc18d8481016e008c02580d908421b3a039c00100f501ae090879680a7161c1a084af00a1010e0008a1d0976041c1a281530f3d002e021804d01360284029858718da09cc027848703ca118c005805911ae053a005c04d0b0e02841b4809b090e07940348017002a31b402782131632225c185831700160bfa021c04d01360284029858718da013c24381e5070e010c0148747048622b2029c2730b0e06bc231848703c9013613985870b420b0c0278053020e01ac02685870b420ae4033834f00e6168c2cf88751112063442b80b702c2082a039c5870b420ae4033807510ee2364121807280eb161c1b482e9069e16a41f1888b05622adc106404d8b0e1684161806b00ce01344378107118e090c0d785d907020dfc06c8a12809b0004033804d10da2314121830e809b16743a3859d09fe161c2d082b90586041c03582ab067e)) (q (ReplayFast.packedGroup 6 0x130c0ca400f8506154c68c8111090e025c195400d800a02dc000803b0105002e02580058002001c511800304e60f3c04580b7069e0dfc0d78353000a038429285c100160914007800d057600440b2886d0046217a008c6e100461b62007c00304e60dfc0d7800b049609241a780050a4a170407080b706a6326c1e7808b001e00440b1815d002e005434480130109005615d80230029005e03386ac802b019c3504011801e000c070828f016e0d4c13983cf0116005438982bb00461b9a007c28f016e0d4c0018273079e022c0b28159002a0aec03387bf00461ed2005c003000a038405b800b001e05940ac8018801f02dc388815d00ce1aaa005c34f000a14942e0800301c202dc139837f035e0d4c1e7808b001a009c15d81650dd2008c39140058002000c139837f035e0d3c64d806f016e0544002800f002e007c2df8af900da00440ee8039007a0a8c0d88c8f06ea102400d800b047e0fe4012816502be213c5648788804b02dc0a880250e22058c34c4025800229e409183270da1002e05b886b02c60594005401b831602dc1a8835306b2022c12482450052058c0b2802b0036009453c86c2803709140c580b706a20d4c1ac808b033606740168275003629e436c402d800e186430f867f0ca20ccc28084b7093e12fc25e843110e500ae3b28a790dc500a60038871102e21a40cd849f0462217a00fc003001e005c00280b704e60dfc0d78353079e022c2d9801f00520924122802b10da205c011819b10bd00ae0018273079e022c05b81650026206c36180230152204a014c00301160f3c139801f016e0d4c0138165002600a411f8a730dbe008c05488608053022c42b86d1004602a44124027816e0d4c462886b004608fc443819b109d007e05b801f03360094013816310d608fc42740278ec208fc3aa4025816e0924122874902c6205a00fc0b706a6007c122801b004621b40b187628037006c05b401f816e007c011888702c61db200fc01f016d008e00382fd0566116c0c58038803f1e440b188c48037217c0b1875a802f09cc1c380f2801f0014139837f035e0d3c64d800f0b7e00341a5801500ce02dc0b1815d002e000c037801b00ca29e40dc80dc802f019c39c824b0e55003605b827306fe06bc1a9834f0019004e193801e801f001405b827306fe06bc1a9834f002e003600981630e7e007c193800f048e003200fc00113ed005e05b827306fe06bc1a7801f002e05641fc8056803f019c139837f035e0fe400dc0b702ca057400f400584e60dfc0d7834f0b82148400280f3069e16f41a585c10a42326c001806f016e0d641a9801502c605740b2806500ce006c00fc6ab04961a7200dc007079e022c06e83af0372027c53c87350e5e0e7439d4015802a005e00b824b0033019c3de401780ce1e7200ac00300de02dc1a7815902aa015c06e803d037229e43a2824b0f1100161a785c10a4216f41bf80b704e606bc002834d0022065c0ae80138026092c12287d8802721ac12087f4800b0dfc13981af016e0d3c2e085211936000c03784eb000a08fc1238249001a21ac03181dd02c605940d8800b8ec229e436f400580de0d3c64d84eb016e09cc2e0851d0a4216f40018151000a077401c803d036200b4647801b148202042b884dd0906026a002c005069e170428e85bd1936000c037800b074215c429784dd030e043a005c34f0b82147464d800300de002c65a83f106f5002e1a7837f04e606bc007800500de326c275800b06ae11a40878185042d002e037834f193613ac05b8151000601f41bf8273035e018c00785c1029632cc0058013000202dc0a8834f196a1a8c190400b869e170428e8c9b000601bc00d802d042e32d40198672800b0d3c1bf85c10a42002c00282a308a9002e1a785c10a3a16f464d800300de0e842b8842709b90016005834f193601bc15484eb06fe09cc0d780b70b8201b40318521037614742de800302a20dd464788d7001a003c0028485196a2f74411845109b9003611f82490fb5002e1a783f10b81001610d8a55042d000e0018387000201ec05b80010105000e0008a1d000202dc139800900060d4c00280d31301001604d81e90b9e0004318802113ee121c2a989d509022884002813103f6280c24d837f085a350c1b840098002288c003c00104b609cc0588009010631cc000825b04e602c40048a1b083e0c3c00385870a860da405f400980020c3c00389f704b609cc058800b0b0e158c243803b13aa0e1c1bf81ff143a280c25d81070055001e0008a1f000e125400540078016002418c8007042609f45f380488013000400382130016161c00484810876096c1c381d5019201740268017012a34441928bb48013001c10984810012002c2ac8587092a1dec064400984e6002c2c38237009a004424a863e800f001c2408015000e0034005848d042e008c004831f003e1d543ac84ed0b221d5a004c001091a008c2c3800b0132002200ac007008e12bc003848100020064006825b04e6002c2c3816b002a01040218bdf0b5e000418a8465024100560008007002a002c0b58587088e12b423f4015801a001c139800b0072235c00a831f091a0be200cc025087200040058587004a017c0378053060214dc2af84f90032137c0b5808b001a001c13982e9002a00e422d85af064e04442468023004e) (q (ReplayFast.packedGroup 3 0x2001c003013500060008a1c800f000451040058002280a001c0b3000e00040018373035e00d40258a230ade00842e78ba90c12286c01d8045090e1c244ea89c30902004a001c001140600041c08037000612042438a2104422752001c25b01620014001804a800b000405540038006000401b8b130baa113c1298a1d096e120451040038002000c006800b04e60024002834f001e01143848a1e801f00fc007809a801700041398011035e0d3c005800d016e036400489c3140600742798a1f0b9e121c2a9860913aa1a14009cad314410046000800b04e602dc18789c303860e045898a1f0276173c243860113aa) (ReplayFast.packedGroup 0 0x4e6026c240800100060dfc0028007004204c2000c003070e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19969 : (runProg 6 (evenMask 217) (s19969,get4 s19969 0) p19969).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h70 h72 h98 h103 h104 h112 h117 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u38 (R u37 Z1873 37) 38)
  have u33 := (R u38 (R u37 Z1874 37) 38)
  have u45 := (R u38 (R u37 Z1875 37) 38)
  have u53 := (R u38 (R u37 Z1876 37) 38)
  have u5 := (R u38 (R u37 Z1877 37) 38)
  have u102 := (R u117 (R u101 Z1892 101) 117)
  have u97 := (R u117 (R u101 Z1899 101) 117)
  have u109 := (R u117 (R u101 Z1901 101) 117)
  have u69 := (R u117 (R u101 Z1903 101) 117)
  have u46 := (R u38 (R u37 (R u34 Z1910 34) 37) 38)
  have u54 := (R u38 (R u37 (R u34 Z1911 34) 37) 38)
  have u6 := (R u38 (R u37 (R u34 Z1912 34) 37) 38)
  have u100 := (R (R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112) u120 120)
  have u57 := Z2912
  have u121 := Z2913
  have u36 := (R u100 Z1818 100)
  have good : Claims4 f s19969 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5405,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1100,(R (R Z7002 u6 6) u70 70),Z1100,Z1100⟩,(R (R (R Z2377 u102 102) u109 109) u112 112),Z3489⟩,⟨⟨(R u65 Z441 65),(R Z5618 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1348,(R u117 (R u101 Z2729 101) 117),Z3883⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z6068 u6 6) u70 70),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,Z1513,(R u57 (R u27 Z3012 27) 57),Z5011⟩,⟨⟨(R u65 Z862 65),(R (R (R Z6911 u6 6) u46 46) u70 70),(R u65 Z862 65),(R u65 Z862 65)⟩,(R u104 (R u100 Z1850 100) 104),Z3260,Z5162⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z5434,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z1152,(R (R (R Z7025 u6 6) u46 46) u70 70),Z1152,Z1152⟩,Z2454,Z3569⟩,⟨⟨Z489,(R (R Z5734 u112 112) u120 120),Z489,Z489⟩,(R u91 Z1389 91),Z2815,Z4924⟩,⟨⟨(R Z719 u70 70),(R (R Z6715 u6 6) u70 70),(R Z719 u70 70),(R Z719 u70 70)⟩,Z1543,Z3095,Z5048⟩,⟨⟨Z930,(R (R Z6931 u6 6) u70 70),Z930,Z930⟩,Z2147,Z3277,Z5209⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5462,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1206,Z7231,Z1206,Z1206⟩,(R Z2588 u98 98),Z3651⟩,⟨⟨(R u27 Z518 27),(R (R Z5819 u112 112) u120 120),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u91 Z1425 91),(R u57 Z2924 57),Z4949⟩,⟨⟨Z766,Z6792,Z766,Z766⟩,(R u91 Z1586 91),(R u121 (R u117 Z3149 117) 121),Z5076⟩,⟨⟨Z989,(R (R Z6952 u6 6) u70 70),Z989,Z989⟩,Z2207,(R (R Z3316 u112 112) u120 120),Z5313⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),(R Z5517 u120 120),(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨(R u72 Z1244 72),(R Z7536 u54 54),(R u72 Z1244 72),(R u72 Z1244 72)⟩,Z2651,Z3825⟩,⟨⟨Z607,(R (R Z5956 u6 6) u70 70),Z607,Z607⟩,Z1495,(R u57 Z2949 57),Z4976⟩,⟨⟨Z790,(R (R Z6892 u6 6) u70 70),Z790,Z790⟩,Z1647,Z3206,(R Z5111 u120 120)⟩,⟨⟨Z1041,(R (R Z6971 u6 6) u70 70),Z1041,Z1041⟩,Z2239,Z3388,Z5364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5413 u120 120),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1128,(R (R (R Z7006 u6 6) u54 54) u70 70),Z1128,Z1128⟩,Z2382,Z3519⟩,⟨⟨Z455,(R Z5647 u120 120),Z455,Z455⟩,Z1358,(R u117 (R u101 Z2738 101) 117),Z4905⟩,⟨⟨Z677,(R (R Z6082 u6 6) u70 70),Z677,Z677⟩,Z1518,(R u121 (R u91 Z3038 91) 121),Z5026⟩,⟨⟨Z878,(R (R Z6915 u6 6) u70 70),Z878,Z878⟩,(R u104 (R u100 Z1862 100) 104),Z3265,(R (R Z5174 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5441,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1186,(R (R Z7029 u6 6) u70 70),Z1186,Z1186⟩,(R u121 Z2529 121),Z3593⟩,⟨⟨Z497,(R Z5739 u120 120),Z497,Z497⟩,(R u91 Z1393 91),(R (R Z2830 u39 39) u53 53),(R Z4930 u112 112)⟩,⟨⟨Z726,(R (R Z6719 u6 6) u70 70),Z726,Z726⟩,Z1547,Z3100,Z5056⟩,⟨⟨Z934,(R (R Z6935 u6 6) u70 70),Z934,Z934⟩,Z2162,Z3281,Z5214⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z5478,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1216,(R Z7389 u54 54),Z1216,Z1216⟩,(R Z2593 u98 98),Z3725⟩,⟨⟨(R u91 Z550 91),(R (R Z5849 u112 112) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,(R u91 Z1429 91),(R u121 Z2932 121),Z4955⟩,⟨⟨Z772,Z6822,Z772,Z772⟩,(R u91 Z1596 91),Z3192,Z5088⟩,⟨⟨Z1008,(R (R (R Z6956 u6 6) u54 54) u70 70),Z1008,Z1008⟩,Z2219,Z3339,Z5318⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),(R Z5567 u112 112),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z7818 u46 46),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2658,Z3858⟩,⟨⟨Z617,(R (R Z6034 u6 6) u70 70),Z617,Z617⟩,Z1500,(R u57 Z2955 57),(R Z4987 u120 120)⟩,⟨⟨(R Z799 u8 8),(R (R Z6897 u6 6) u70 70),(R Z799 u8 8),(R Z799 u8 8)⟩,Z1656,Z3211,Z5116⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z6977 u6 6) u70 70),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,(R Z2249 u36 36),Z3415,(R Z5369 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5417,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,(R (R Z7017 u6 6) u70 70),Z1136,Z1136⟩,(R (R (R Z2429 u103 103) u109 109) u112 112),Z3545⟩,⟨⟨Z475,(R (R Z5689 u112 112) u120 120),Z475,Z475⟩,(R u91 Z1380 91),(R u117 (R u101 Z2746 101) 117),Z4910⟩,⟨⟨Z703,(R (R (R Z6092 u6 6) u54 54) u70 70),Z703,Z703⟩,Z1530,Z3069,(R (R Z5038 u112 112) u120 120)⟩,⟨⟨Z898,(R (R Z6919 u6 6) u70 70),Z898,Z898⟩,(R u121 Z2093 121),Z3269,(R Z5187 u120 120)⟩⟩,⟨⟨⟨Z88,(R Z5447 u112 112),Z88,Z88⟩,⟨Z1195,(R (R Z7033 u6 6) u70 70),Z1195,Z1195⟩,(R Z2563 u54 54),Z3633⟩,⟨⟨Z503,(R Z5748 u120 120),Z503,Z503⟩,(R u27 Z1397 27),Z2850,Z4938⟩,⟨⟨Z751,(R (R (R Z6725 u6 6) u46 46) u70 70),Z751,Z751⟩,Z1552,(R u57 Z3106 57),Z5061⟩,⟨⟨(R u91 Z964 91),(R (R Z6941 u6 6) u70 70),(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z2167 u98 98),Z3290,Z5224⟩⟩,⟨⟨⟨(R u100 (R u72 Z174 72) 100),(R Z5491 u112 112),(R u100 (R u72 Z174 72) 100),(R u100 (R u72 Z174 72) 100)⟩,⟨(R Z1225 u8 8),(R Z7431 u54 54),(R Z1225 u8 8),(R Z1225 u8 8)⟩,Z2633,Z3756⟩,⟨⟨Z570,(R Z5853 u120 120),Z570,Z570⟩,Z1455,(R u121 Z2937 121),(R Z4962 u120 120)⟩,⟨⟨Z777,Z6883,Z777,Z777⟩,Z1614,Z3198,(R Z5095 u112 112)⟩,⟨⟨Z1019,(R (R Z6962 u6 6) u70 70),Z1019,Z1019⟩,Z2224,Z3353,Z5324⟩⟩,⟨⟨⟨(R u104 (R u72 Z397 72) 104),(R Z5571 u112 112),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1307,(R Z7849 u54 54),Z1307,Z1307⟩,(R u100 Z2681 100),Z3862⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z6044 u6 6) u70 70),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,Z1504,(R u121 Z2975 121),(R Z4995 u112 112)⟩,⟨⟨(R u72 Z805 72),(R (R Z6901 u6 6) u70 70),(R u72 Z805 72),(R u72 Z805 72)⟩,(R (R u34 (R Z1736 u33 33) 34) u36 36),Z3240,(R Z5131 u112 112)⟩,⟨⟨(R u117 Z1077 117),(R (R Z6981 u6 6) u70 70),(R u117 Z1077 117),(R u117 Z1077 117)⟩,(R u100 Z2257 100),Z3443,(R Z5383 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5427 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1145 u70 70),(R (R Z7021 u6 6) u70 70),(R Z1145 u70 70),(R Z1145 u70 70)⟩,(R (R Z2434 u103 103) u109 109),Z3563⟩,⟨⟨Z483,(R Z5725 u112 112),Z483,Z483⟩,(R u91 Z1384 91),(R u117 Z2788 117),(R Z4917 u120 120)⟩,⟨⟨Z710,(R (R Z6100 u6 6) u70 70),Z710,Z710⟩,Z1539,Z3076,Z5042⟩,⟨⟨Z914,(R (R (R Z6926 u6 6) u46 46) u70 70),Z914,Z914⟩,Z2117,Z3273,Z5194⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5456,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1200,Z7188,Z1200,Z1200⟩,Z2578,Z3642⟩,⟨⟨Z508,Z5752,Z508,Z508⟩,(R u91 Z1421 91),Z2868,(R Z4945 u112 112)⟩,⟨⟨Z761,(R (R Z6729 u6 6) u70 70),Z761,Z761⟩,(R u27 Z1566 27),(R u121 (R u117 Z3136 117) 121),(R Z5069 u120 120)⟩,⟨⟨(R u91 Z973 91),(R (R Z6945 u6 6) u70 70),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2193,Z3303,(R Z5261 u112 112)⟩⟩,⟨⟨⟨Z300,(R Z5504 u120 120),Z300,Z300⟩,⟨(R u72 Z1235 72),Z7472,(R u72 Z1235 72),(R u72 Z1235 72)⟩,Z2646,Z3820⟩,⟨⟨Z583,(R Z5869 u120 120),Z583,Z583⟩,Z1481,(R u121 Z2942 121),Z4966⟩,⟨⟨Z783,(R (R Z6887 u6 6) u70 70),Z783,Z783⟩,Z1623,Z3202,Z5101⟩,⟨⟨Z1031,(R (R Z6967 u6 6) u70 70),Z1031,Z1031⟩,Z2230,Z3382,(R Z5333 u112 112)⟩⟩,⟨⟨⟨Z406,Z5587,Z406,Z406⟩,Z1330,Z2688,Z3875⟩,⟨⟨(R Z665 u69 69),(R (R Z6054 u6 6) u70 70),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1508,(R u121 Z2979 121),(R Z5005 u112 112)⟩,⟨⟨(R u72 Z820 72),(R (R Z6905 u6 6) u70 70),(R u72 Z820 72),(R u72 Z820 72)⟩,(R u100 Z1799 100),Z3251,(R Z5144 u120 120)⟩,⟨⟨(R Z1089 u69 69),(R (R Z6988 u6 6) u70 70),(R Z1089 u69 69),(R Z1089 u69 69)⟩,(R u100 Z2269 100),Z3470,(R Z5401 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5408 u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1106,(R (R (R Z7003 u6 6) u46 46) u70 70),Z1106,Z1106⟩,(R (R (R Z2379 u102 102) u109 109) u112 112),Z3491⟩,⟨⟨(R u65 Z443 65),Z5619,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1350,(R u117 (R u101 Z2732 101) 117),Z3886⟩,⟨⟨Z671,(R (R Z6074 u6 6) u70 70),Z671,Z671⟩,Z1514,(R u57 (R u27 Z3014 27) 57),Z5021⟩,⟨⟨(R u65 Z866 65),(R (R Z6912 u6 6) u70 70),(R u65 Z866 65),(R u65 Z866 65)⟩,(R u104 (R u100 Z1851 100) 104),Z3262,(R Z5165 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5436 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1158,(R (R (R Z7026 u6 6) u46 46) u70 70),Z1158,Z1158⟩,(R u57 Z2490 57),Z3570⟩,⟨⟨Z491,(R Z5735 u112 112),Z491,Z491⟩,(R u91 Z1390 91),Z2824,Z4925⟩,⟨⟨(R Z721 u70 70),(R (R Z6716 u6 6) u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,Z1544,Z3096,(R Z5051 u120 120)⟩,⟨⟨Z931,(R (R Z6932 u6 6) u70 70),Z931,Z931⟩,Z2150,Z3278,Z5210⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5463,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1208,Z7276,Z1208,Z1208⟩,(R Z2590 u98 98),Z3708⟩,⟨⟨(R u27 Z522 27),(R Z5820 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u91 Z1426 91),(R u57 Z2929 57),Z4952⟩,⟨⟨Z768,Z6804,Z768,Z768⟩,(R u91 Z1590 91),Z3158,Z5077⟩,⟨⟨Z1001,(R (R (R Z6953 u6 6) u46 46) u70 70),Z1001,Z1001⟩,Z2209,Z3319,Z5314⟩⟩,⟨⟨⟨(R u72 Z331 72),Z5521,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1249 u120 120),(R Z7555 u46 46),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2652,Z3830⟩,⟨⟨Z612,Z6002,Z612,Z612⟩,Z1496,(R u57 Z2950 57),Z4978⟩,⟨⟨Z793,(R (R Z6894 u6 6) u70 70),Z793,Z793⟩,Z1653,Z3208,Z5112⟩,⟨⟨Z1042,(R (R Z6973 u6 6) u70 70),Z1042,Z1042⟩,Z2242,Z3390,(R Z5366 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5414 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1130,(R (R Z7007 u6 6) u70 70),Z1130,Z1130⟩,Z2388,Z3521⟩,⟨⟨Z459,(R Z5648 u120 120),Z459,Z459⟩,(R u27 Z1377 27),(R u117 (R u101 Z2740 101) 117),Z4906⟩,⟨⟨Z683,(R (R Z6086 u6 6) u70 70),Z683,Z683⟩,Z1527,(R u121 (R u91 Z3040 91) 121),(R Z5029 u112 112)⟩,⟨⟨Z883,(R (R Z6916 u6 6) u70 70),Z883,Z883⟩,(R u104 (R u100 Z1863 100) 104),Z3266,(R Z5175 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5442,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1188,(R (R Z7030 u6 6) u70 70),Z1188,Z1188⟩,(R u121 (R u117 Z2532 117) 121),Z3613⟩,⟨⟨Z498,Z5740,Z498,Z498⟩,Z1394,(R (R Z2832 u39 39) u53 53),(R Z4933 u120 120)⟩,⟨⟨Z728,(R (R Z6720 u6 6) u70 70),Z728,Z728⟩,Z1548,Z3101,Z5057⟩,⟨⟨Z935,(R (R Z6937 u6 6) u70 70),Z935,Z935⟩,(R Z2164 u98 98),Z3282,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z5480,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1219,(R Z7405 u46 46),Z1219,Z1219⟩,Z2594,Z3726⟩,⟨⟨(R u91 Z554 91),(R Z5850 u112 112),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u91 Z1430 91),(R u121 Z2933 121),Z4957⟩,⟨⟨Z773,Z6876,Z773,Z773⟩,(R u91 Z1597 91),Z3194,Z5089⟩,⟨⟨Z1011,(R (R Z6957 u6 6) u70 70),Z1011,Z1011⟩,Z2220,Z3341,(R Z5320 u112 112)⟩⟩,⟨⟨⟨(R u104 (R u72 Z386 72) 104),(R (R Z5568 u112 112) u120 120),(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z7832,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2660,Z3859⟩,⟨⟨Z618,(R (R Z6038 u6 6) u70 70),Z618,Z618⟩,Z1501,(R u57 Z2956 57),Z4991⟩,⟨⟨(R Z801 u8 8),(R (R (R Z6898 u6 6) u54 54) u70 70),(R Z801 u8 8),(R Z801 u8 8)⟩,Z1657,Z3219,(R Z5120 u112 112)⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R (R Z6978 u6 6) u70 70),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,(R u100 Z2251 100),Z3417,Z5370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5418,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1139,(R (R Z7018 u6 6) u70 70),Z1139,Z1139⟩,(R (R (R Z2430 u103 103) u109 109) u112 112),Z3546⟩,⟨⟨Z478,(R Z5718 u112 112),Z478,Z478⟩,(R u91 Z1381 91),(R u117 Z2748 117),Z4912⟩,⟨⟨Z704,(R (R Z6094 u6 6) u70 70),Z704,Z704⟩,Z1535,Z3073,(R Z5039 u112 112)⟩,⟨⟨Z901,(R (R Z6920 u6 6) u70 70),Z901,Z901⟩,(R u121 Z2100 121),Z3270,(R Z5188 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5451,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1196,(R (R (R Z7034 u6 6) u54 54) u70 70),Z1196,Z1196⟩,Z2568,Z3637⟩,⟨⟨Z504,(R Z5749 u120 120),Z504,Z504⟩,(R u27 Z1398 27),(R (R Z2857 u103 103) u120 120),Z4941⟩,⟨⟨Z753,(R (R Z6726 u6 6) u70 70),Z753,Z753⟩,(R u27 Z1554 27),(R u57 Z3112 57),Z5062⟩,⟨⟨(R u91 Z967 91),(R (R Z6942 u6 6) u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2169 u98 98),Z3291,(R Z5231 u120 120)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R Z5493 u112 112),(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1226 u8 8),(R Z7441 u54 54),(R Z1226 u8 8),(R Z1226 u8 8)⟩,Z2642,Z3763⟩,⟨⟨Z576,Z5854,Z576,Z576⟩,Z1470,(R u121 Z2939 121),Z4963⟩,⟨⟨Z778,(R (R Z6884 u6 6) u70 70),Z778,Z778⟩,Z1620,Z3199,Z5096⟩,⟨⟨Z1026,(R (R Z6964 u6 6) u70 70),Z1026,Z1026⟩,Z2226,Z3355,Z5325⟩⟩,⟨⟨⟨(R u104 (R u72 Z398 72) 104),Z5572,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,Z1324,Z2682,Z3866⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z6046 u6 6) u70 70),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,Z1505,(R u121 Z2976 121),(R Z4998 u120 120)⟩,⟨⟨Z806,(R (R Z6902 u6 6) u70 70),Z806,Z806⟩,Z1765,Z3245,Z5135⟩,⟨⟨(R u117 Z1081 117),(R (R Z6983 u6 6) u70 70),(R u117 Z1081 117),(R u117 Z1081 117)⟩,(R u100 Z2258 100),Z3445,Z5387⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5428,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R Z1147 u70 70),(R (R (R Z7022 u6 6) u46 46) u70 70),(R Z1147 u70 70),(R Z1147 u70 70)⟩,Z2441,Z3564⟩,⟨⟨Z485,(R Z5728 u120 120),Z485,Z485⟩,(R u91 Z1385 91),(R (R Z2805 u102 102) u120 120),Z4918⟩,⟨⟨Z713,(R Z6642 u54 54),Z713,Z713⟩,Z1540,Z3089,(R Z5043 u120 120)⟩,⟨⟨Z920,(R (R Z6928 u6 6) u70 70),Z920,Z920⟩,(R u34 Z2132 34),Z3274,Z5197⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5457 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1201,Z7190,Z1201,Z1201⟩,Z2580,Z3644⟩,⟨⟨Z509,(R Z5789 u112 112),Z509,Z509⟩,(R u91 Z1422 91),Z2877,Z4946⟩,⟨⟨Z763,(R (R Z6730 u6 6) u70 70),Z763,Z763⟩,(R u91 Z1580 91),(R u121 Z3138 121),Z5071⟩,⟨⟨(R u91 Z977 91),(R (R Z6946 u6 6) u70 70),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2197,(R (R Z3311 u112 112) u120 120),(R Z5264 u120 120)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R Z5505 u120 120),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1238,Z7473,Z1238,Z1238⟩,Z2647,Z3821⟩,⟨⟨Z588,(R Z5870 u120 120),Z588,Z588⟩,Z1483,(R u121 Z2944 121),Z4968⟩,⟨⟨Z784,(R (R Z6888 u6 6) u70 70),Z784,Z784⟩,Z1626,Z3203,Z5102⟩,⟨⟨Z1036,(R (R (R Z6968 u6 6) u54 54) u70 70),Z1036,Z1036⟩,Z2233,Z3384,(R Z5336 u120 120)⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5596,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1331,(R u100 Z2689 100),Z3879⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z6056 u6 6) u70 70),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1509,(R u121 Z2980 121),Z5006⟩,⟨⟨Z830,(R (R Z6906 u6 6) u70 70),Z830,Z830⟩,(R u100 Z1800 100),Z3257,Z5145⟩,⟨⟨Z1095,(R (R (R Z6989 u6 6) u54 54) u70 70),Z1095,Z1095⟩,(R Z2272 u112 112),Z3471,(R Z5402 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5409,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1122,(R (R Z7004 u6 6) u70 70),Z1122,Z1122⟩,(R (R Z2380 u102 102) u109 109),Z3512⟩,⟨⟨(R u65 Z447 65),Z5622,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1355,(R u117 (R u101 Z2734 101) 117),Z3891⟩,⟨⟨Z672,(R (R Z6076 u6 6) u70 70),Z672,Z672⟩,Z1515,(R u57 (R u27 Z3015 27) 57),(R Z5022 u112 112)⟩,⟨⟨(R u65 Z868 65),(R (R Z6913 u6 6) u70 70),(R u65 Z868 65),(R u65 Z868 65)⟩,(R u100 Z1854 100),Z3263,(R Z5172 u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z5439 u120 120),(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1164,(R (R Z7027 u6 6) u70 70),Z1164,Z1164⟩,(R u121 (R u117 Z2519 117) 121),Z3572⟩,⟨⟨Z492,(R Z5736 u112 112),Z492,Z492⟩,(R u91 Z1391 91),(R (R Z2827 u39 39) u53 53),Z4926⟩,⟨⟨(R Z723 u70 70),(R (R Z6717 u6 6) u70 70),(R Z723 u70 70),(R Z723 u70 70)⟩,Z1545,Z3097,(R Z5052 u120 120)⟩,⟨⟨Z932,(R (R Z6933 u6 6) u70 70),Z932,Z932⟩,Z2155,Z3279,Z5211⟩⟩,⟨⟨⟨Z141,(R Z5474 u112 112),Z141,Z141⟩,⟨Z1210,Z7277,Z1210,Z1210⟩,(R Z2591 u98 98),Z3713⟩,⟨⟨(R u91 Z544 91),(R (R Z5847 u112 112) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u91 Z1427 91),(R u121 Z2930 121),Z4953⟩,⟨⟨Z770,Z6805,Z770,Z770⟩,(R u91 Z1591 91),(R Z3180 u54 54),(R Z5081 u112 112)⟩,⟨⟨Z1002,(R (R Z6954 u6 6) u70 70),Z1002,Z1002⟩,Z2214,Z3326,Z5315⟩⟩,⟨⟨⟨(R u72 Z332 72),(R Z5535 u112 112),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7640 u54 54),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2654,Z3835⟩,⟨⟨Z613,(R (R Z6030 u6 6) u70 70),Z613,Z613⟩,Z1498,(R u57 Z2952 57),Z4980⟩,⟨⟨Z796,(R (R (R Z6895 u6 6) u46 46) u70 70),Z796,Z796⟩,Z1654,Z3209,Z5114⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R Z6975 u6 6) u70 70),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,(R Z2245 u36 36),Z3412,Z5367⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z5415,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z1132,(R (R Z7008 u6 6) u70 70),Z1132,Z1132⟩,Z2392,Z3524⟩,⟨⟨Z471,(R Z5656 u112 112),Z471,Z471⟩,(R u91 Z1378 91),(R u117 (R u101 Z2742 101) 117),Z4908⟩,⟨⟨Z698,(R (R Z6088 u6 6) u70 70),Z698,Z698⟩,Z1528,(R u121 (R u91 Z3041 91) 121),Z5033⟩,⟨⟨Z894,(R (R Z6917 u6 6) u70 70),Z894,Z894⟩,(R u100 (R Z1868 u98 98) 100),Z3267,(R Z5176 u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5443,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R (R (R Z7031 u6 6) u54 54) u70 70),Z1193,Z1193⟩,Z2541,Z3619⟩,⟨⟨Z499,(R Z5743 u120 120),Z499,Z499⟩,(R u27 Z1395 27),(R u117 Z2843 117),Z4934⟩,⟨⟨Z733,(R (R Z6722 u6 6) u70 70),Z733,Z733⟩,Z1549,Z3102,Z5058⟩,⟨⟨(R u27 Z941 27),(R (R Z6939 u6 6) u70 70),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2165 u98 98),Z3283,Z5221⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z5488 u112 112),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1222 u8 8),(R Z7408 u54 54),(R Z1222 u8 8),(R Z1222 u8 8)⟩,Z2600,Z3727⟩,⟨⟨(R u91 Z557 91),(R Z5851 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,Z1446,(R u121 Z2934 121),Z4958⟩,⟨⟨Z774,Z6879,Z774,Z774⟩,(R u91 Z1598 91),Z3195,Z5090⟩,⟨⟨Z1016,(R (R Z6958 u6 6) u70 70),Z1016,Z1016⟩,Z2221,Z3351,Z5321⟩⟩,⟨⟨⟨(R u104 (R u72 Z388 72) 104),(R Z5569 u112 112),(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7837 u46 46) u54 54),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2662,Z3860⟩,⟨⟨(R Z639 u5 5),(R (R Z6040 u6 6) u70 70),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1502,(R u121 Z2973 121),Z4993⟩,⟨⟨(R Z802 u8 8),(R (R Z6899 u6 6) u70 70),(R Z802 u8 8),(R Z802 u8 8)⟩,Z1658,Z3234,(R Z5123 u120 120)⟩,⟨⟨(R u117 Z1072 117),(R (R (R Z6979 u6 6) u54 54) u70 70),(R u117 Z1072 117),(R u117 Z1072 117)⟩,Z2252,Z3437,Z5371⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5420,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1142 u70 70),(R (R (R Z7019 u6 6) u54 54) u70 70),(R Z1142 u70 70),(R Z1142 u70 70)⟩,(R (R (R Z2432 u103 103) u109 109) u112 112),Z3547⟩,⟨⟨Z481,(R Z5721 u120 120),Z481,Z481⟩,(R u91 Z1382 91),(R u117 Z2784 117),(R Z4914 u112 112)⟩,⟨⟨Z707,(R (R Z6096 u6 6) u70 70),Z707,Z707⟩,Z1536,Z3074,(R Z5040 u112 112)⟩,⟨⟨Z906,(R (R Z6923 u6 6) u70 70),Z906,Z906⟩,(R u121 Z2106 121),Z3271,(R Z5189 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5452,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1197,(R (R (R Z7035 u6 6) u54 54) u70 70),Z1197,Z1197⟩,Z2571,Z3639⟩,⟨⟨Z506,Z5750,Z506,Z506⟩,(R u27 Z1403 27),Z2864,Z4943⟩,⟨⟨Z754,(R (R Z6727 u6 6) u70 70),Z754,Z754⟩,(R u27 Z1564 27),(R u57 Z3118 57),Z5064⟩,⟨⟨(R u91 Z970 91),(R (R (R Z6943 u6 6) u54 54) u70 70),(R u91 Z970 91),(R u91 Z970 91)⟩,Z2170,Z3294,(R Z5240 u112 112)⟩⟩,⟨⟨⟨(R u100 (R u72 Z185 72) 100),Z5498,(R u100 (R u72 Z185 72) 100),(R u100 (R u72 Z185 72) 100)⟩,⟨(R Z1227 u8 8),(R Z7458 u54 54),(R Z1227 u8 8),(R Z1227 u8 8)⟩,Z2644,Z3780⟩,⟨⟨Z578,(R Z5857 u120 120),Z578,Z578⟩,Z1475,(R u121 Z2940 121),Z4964⟩,⟨⟨Z780,(R (R Z6885 u6 6) u70 70),Z780,Z780⟩,Z1621,Z3200,(R Z5098 u120 120)⟩,⟨⟨Z1028,(R (R (R Z6965 u6 6) u46 46) u70 70),Z1028,Z1028⟩,Z2227,Z3357,Z5326⟩⟩,⟨⟨⟨(R u104 (R u72 Z399 72) 104),(R Z5581 u120 120),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,Z1328,(R u100 Z2683 100),Z3868⟩,⟨⟨Z645,(R (R Z6050 u6 6) u70 70),Z645,Z645⟩,Z1506,(R u121 Z2977 121),Z4999⟩,⟨⟨(R u72 Z814 72),(R (R Z6903 u6 6) u70 70),(R u72 Z814 72),(R u72 Z814 72)⟩,(R (R (R Z1787 u33 33) u36 36) u39 39),Z3246,Z5140⟩,⟨⟨(R u117 Z1083 117),(R (R Z6985 u6 6) u70 70),(R u117 Z1083 117),(R u117 Z1083 117)⟩,(R u100 Z2263 100),Z3447,(R (R Z5399 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5431,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,(R (R (R Z7023 u6 6) u46 46) u70 70),Z1148,Z1148⟩,Z2442,Z3566⟩,⟨⟨Z486,(R Z5732 u112 112),Z486,Z486⟩,(R u91 Z1387 91),Z2806,Z4921⟩,⟨⟨Z716,(R (R Z6713 u6 6) u70 70),Z716,Z716⟩,Z1541,Z3090,Z5044⟩,⟨⟨Z922,(R (R (R Z6929 u6 6) u54 54) u70 70),Z922,Z922⟩,(R Z2140 u46 46),Z3275,(R Z5201 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5460 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1202,Z7200,Z1202,Z1202⟩,Z2582,Z3645⟩,⟨⟨Z510,Z5793,Z510,Z510⟩,(R u91 Z1423 91),(R u57 Z2915 57),Z4947⟩,⟨⟨Z764,Z6747,Z764,Z764⟩,(R u91 Z1584 91),(R u121 (R u117 Z3142 117) 121),Z5073⟩,⟨⟨(R u91 Z980 91),(R (R Z6947 u6 6) u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2200,(R (R Z3314 u112 112) u120 120),(R (R Z5294 u112 112) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z5507,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u72 Z1239 72),(R Z7474 u46 46),(R u72 Z1239 72),(R u72 Z1239 72)⟩,Z2648,Z3823⟩,⟨⟨Z595,(R Z5871 u120 120),Z595,Z595⟩,Z1487,(R u121 Z2945 121),(R Z4972 u112 112)⟩,⟨⟨Z787,(R (R Z6889 u6 6) u70 70),Z787,Z787⟩,Z1628,Z3204,Z5104⟩,⟨⟨Z1038,(R (R Z6969 u6 6) u70 70),Z1038,Z1038⟩,Z2235,Z3385,Z5341⟩⟩,⟨⟨⟨(R u65 Z434 65),(R Z5601 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1344,(R u100 Z2693 100),Z3880⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z6058 u6 6) u70 70),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1511,(R u121 Z2982 121),(R Z5008 u120 120)⟩,⟨⟨(R u1 Z836 1),(R (R Z6908 u6 6) u70 70),(R u1 Z836 1),(R u1 Z836 1)⟩,(R (R Z1817 u97 97) u103 103),Z3258,Z5146⟩,⟨⟨Z1096,(R (R Z6990 u6 6) u70 70),Z1096,Z1096⟩,Z2374,Z3472,Z5403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5412 u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1126,(R (R Z7005 u6 6) u70 70),Z1126,Z1126⟩,(R (R Z2381 u102 102) u112 112),Z3517⟩,⟨⟨(R u65 Z450 65),(R (R Z5634 u112 112) u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1356,(R u117 (R u101 Z2736 101) 117),Z4904⟩,⟨⟨Z674,(R (R (R Z6078 u6 6) u46 46) u70 70),Z674,Z674⟩,Z1517,(R u121 (R u91 Z3029 91) 121),(R Z5025 u120 120)⟩,⟨⟨(R u65 Z872 65),(R (R (R Z6914 u6 6) u54 54) u70 70),(R u65 Z872 65),(R u65 Z872 65)⟩,(R u104 (R u100 Z1861 100) 104),Z3264,(R Z5173 u112 112)⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z5440,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z1183,(R (R (R Z7028 u6 6) u54 54) u70 70),Z1183,Z1183⟩,(R u121 (R u117 Z2525 117) 121),Z3589⟩,⟨⟨Z496,(R Z5737 u112 112),Z496,Z496⟩,(R u91 Z1392 91),(R (R Z2829 u39 39) u53 53),Z4928⟩,⟨⟨Z724,(R (R Z6718 u6 6) u70 70),Z724,Z724⟩,Z1546,Z3099,Z5054⟩,⟨⟨Z933,(R (R Z6934 u6 6) u70 70),Z933,Z933⟩,Z2156,Z3280,Z5213⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z5475,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1212,(R Z7367 u54 54),Z1212,Z1212⟩,(R Z2592 u98 98),Z3718⟩,⟨⟨(R u91 Z548 91),(R (R Z5848 u112 112) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u91 Z1428 91),(R u121 Z2931 121),Z4954⟩,⟨⟨Z771,Z6817,Z771,Z771⟩,(R u91 Z1592 91),(R Z3181 u46 46),(R Z5084 u120 120)⟩,⟨⟨Z1005,(R (R Z6955 u6 6) u70 70),Z1005,Z1005⟩,Z2217,Z3337,Z5316⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z5555 u120 120),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7702 u54 54),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2656,Z3854⟩,⟨⟨Z616,(R (R Z6032 u6 6) u70 70),Z616,Z616⟩,Z1499,(R u57 Z2953 57),(R Z4984 u112 112)⟩,⟨⟨(R Z798 u8 8),(R (R Z6896 u6 6) u70 70),(R Z798 u8 8),(R Z798 u8 8)⟩,Z1655,Z3210,Z5115⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R (R Z6976 u6 6) u46 46) u70 70),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,(R Z2247 u36 36),Z3413,Z5368⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5416,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1134,(R (R (R Z7016 u6 6) u46 46) u70 70),Z1134,Z1134⟩,Z2427,Z3525⟩,⟨⟨Z472,Z5661,Z472,Z472⟩,(R u91 Z1379 91),(R u117 (R u101 Z2745 101) 117),Z4909⟩,⟨⟨Z701,(R (R (R Z6090 u6 6) u54 54) u70 70),Z701,Z701⟩,Z1529,Z3052,(R Z5036 u112 112)⟩,⟨⟨Z896,(R (R Z6918 u6 6) u70 70),Z896,Z896⟩,(R u57 Z2067 57),Z3268,(R Z5177 u112 112)⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u98 98),Z5445,(R (R Z87 u70 70) u98 98),(R (R Z87 u70 70) u98 98)⟩,⟨Z1194,(R (R Z7032 u6 6) u70 70),Z1194,Z1194⟩,(R u34 Z2557 34),Z3632⟩,⟨⟨Z500,(R Z5747 u120 120),Z500,Z500⟩,(R u27 Z1396 27),(R u117 Z2847 117),Z4937⟩,⟨⟨Z739,(R (R Z6724 u6 6) u70 70),Z739,Z739⟩,Z1551,Z3103,Z5060⟩,⟨⟨(R u27 Z945 27),(R (R (R Z6940 u6 6) u46 46) u70 70),(R u27 Z945 27),(R u27 Z945 27)⟩,Z2166,Z3284,Z5223⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z5490 u112 112) u120 120),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1224 u8 8),Z7427,(R Z1224 u8 8),(R Z1224 u8 8)⟩,Z2616,Z3729⟩,⟨⟨Z565,(R Z5852 u112 112),Z565,Z565⟩,Z1447,(R u121 Z2936 121),(R Z4959 u112 112)⟩,⟨⟨Z775,Z6880,Z775,Z775⟩,Z1606,Z3196,Z5091⟩,⟨⟨Z1018,(R (R Z6959 u6 6) u70 70),Z1018,Z1018⟩,Z2223,Z3352,(R Z5323 u120 120)⟩⟩,⟨⟨⟨(R u104 (R u72 Z389 72) 104),(R Z5570 u112 112),(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z7838 u46 46),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2665,Z3861⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z6042 u6 6) u70 70),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,Z1503,(R u121 Z2974 121),Z4994⟩,⟨⟨(R Z803 u8 8),(R (R Z6900 u6 6) u70 70),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u38 (R u34 Z1729 34) 38),Z3236,Z5127⟩,⟨⟨(R u117 Z1075 117),(R (R Z6980 u6 6) u70 70),(R u117 Z1075 117),(R u117 Z1075 117)⟩,Z2253,Z3441,Z5372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5424 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1144 u70 70),(R (R Z7020 u6 6) u70 70),(R Z1144 u70 70),(R Z1144 u70 70)⟩,(R (R Z2433 u103 103) u112 112),Z3550⟩,⟨⟨Z482,Z5722,Z482,Z482⟩,(R u91 Z1383 91),(R u117 Z2786 117),Z4915⟩,⟨⟨Z709,(R (R Z6098 u6 6) u70 70),Z709,Z709⟩,Z1538,Z3075,(R Z5041 u112 112)⟩,⟨⟨Z908,(R (R Z6925 u6 6) u70 70),Z908,Z908⟩,(R (R Z2112 u97 97) u109 109),Z3272,Z5190⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5455,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1198,(R (R Z7036 u6 6) u70 70),Z1198,Z1198⟩,Z2574,Z3641⟩,⟨⟨Z507,Z5751,Z507,Z507⟩,(R u27 Z1404 27),Z2866,Z4944⟩,⟨⟨Z757,(R (R (R Z6728 u6 6) u54 54) u70 70),Z757,Z757⟩,(R u27 Z1565 27),(R u121 Z3132 121),(R Z5066 u112 112)⟩,⟨⟨(R u91 Z971 91),(R (R Z6944 u6 6) u70 70),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2175,Z3297,(R Z5251 u112 112)⟩⟩,⟨⟨⟨(R u100 (R u72 Z186 72) 100),(R Z5503 u120 120),(R u100 (R u72 Z186 72) 100),(R u100 (R u72 Z186 72) 100)⟩,⟨(R u72 Z1230 72),(R Z7468 u46 46),(R u72 Z1230 72),(R u72 Z1230 72)⟩,Z2645,Z3786⟩,⟨⟨Z580,(R Z5863 u120 120),Z580,Z580⟩,Z1476,(R u121 Z2941 121),Z4965⟩,⟨⟨Z781,(R (R Z6886 u6 6) u70 70),Z781,Z781⟩,Z1622,Z3201,Z5099⟩,⟨⟨Z1030,(R (R Z6966 u6 6) u70 70),Z1030,Z1030⟩,Z2229,Z3359,Z5329⟩⟩,⟨⟨⟨(R u72 (R Z400 u70 70) 72),Z5584,(R u72 (R Z400 u70 70) 72),(R u72 (R Z400 u70 70) 72)⟩,Z1329,(R u100 Z2687 100),Z3873⟩,⟨⟨Z647,(R (R Z6052 u6 6) u70 70),Z647,Z647⟩,Z1507,(R u121 Z2978 121),Z5003⟩,⟨⟨(R u72 Z817 72),(R (R Z6904 u6 6) u70 70),(R u72 Z817 72),(R u72 Z817 72)⟩,(R (R (R Z1788 u33 33) u36 36) u39 39),Z3247,(R Z5141 u112 112)⟩,⟨⟨(R u117 Z1086 117),(R (R (R Z6986 u6 6) u46 46) u70 70),(R u117 Z1086 117),(R u117 Z1086 117)⟩,Z2265,Z3469,(R Z5400 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5432,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1151,(R (R (R (R Z7024 u6 6) u46 46) u54 54) u70 70),Z1151,Z1151⟩,Z2445,Z3568⟩,⟨⟨Z488,(R Z5733 u112 112),Z488,Z488⟩,(R u91 Z1388 91),Z2811,Z4922⟩,⟨⟨(R Z718 u70 70),(R (R Z6714 u6 6) u70 70),(R Z718 u70 70),(R Z718 u70 70)⟩,Z1542,Z3091,(R Z5047 u120 120)⟩,⟨⟨Z926,(R (R Z6930 u6 6) u70 70),Z926,Z926⟩,Z2144,Z3276,(R Z5204 u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5461,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1203,Z7201,Z1203,Z1203⟩,Z2585,Z3649⟩,⟨⟨Z511,(R Z5799 u112 112),Z511,Z511⟩,(R u91 Z1424 91),(R u57 Z2923 57),(R Z4948 u120 120)⟩,⟨⟨Z765,Z6762,Z765,Z765⟩,(R u91 Z1585 91),(R u121 Z3144 121),Z5074⟩,⟨⟨Z985,(R (R Z6950 u6 6) u70 70),Z985,Z985⟩,Z2203,(R (R Z3315 u112 112) u120 120),(R Z5295 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R Z5514 u112 112),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u72 Z1241 72),(R Z7483 u54 54),(R u72 Z1241 72),(R u72 Z1241 72)⟩,Z2649,Z3824⟩,⟨⟨Z603,(R (R Z5954 u6 6) u70 70),Z603,Z603⟩,Z1494,Z2946,(R Z4975 u120 120)⟩,⟨⟨Z789,(R (R Z6890 u6 6) u70 70),Z789,Z789⟩,Z1636,Z3205,(R Z5108 u112 112)⟩,⟨⟨Z1040,(R (R Z6970 u6 6) u70 70),Z1040,Z1040⟩,Z2236,Z3386,(R Z5348 u120 120)⟩⟩,⟨⟨⟨(R u65 Z437 65),Z5606,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1347,(R Z2695 u120 120),Z3881⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z6066 u6 6) u70 70),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1512,(R u57 (R u27 Z3003 27) 57),Z5010⟩,⟨⟨(R u65 Z859 65),(R (R Z6910 u6 6) u70 70),(R u65 Z859 65),(R u65 Z859 65)⟩,(R u104 (R u100 Z1849 100) 104),Z3259,(R Z5158 u112 112)⟩,⟨⟨Z1097,(R (R Z6991 u6 6) u70 70),Z1097,Z1097⟩,(R (R (R Z2376 u102 102) u109 109) u112 112),Z3488,(R Z5404 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19969 ok19969)
