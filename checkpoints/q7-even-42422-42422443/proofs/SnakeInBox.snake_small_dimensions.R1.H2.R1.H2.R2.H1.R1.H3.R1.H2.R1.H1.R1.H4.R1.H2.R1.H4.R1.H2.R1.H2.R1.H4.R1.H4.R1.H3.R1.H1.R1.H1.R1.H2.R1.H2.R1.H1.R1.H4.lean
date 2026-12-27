import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34262 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023841401) (lf 990888681219186736) (lf 57349)) (node (lf 122606218076303) (lf 878300893584719896) (lf 8781442890692871716878) (lf 122606218076303)) (node (lf 35738221977645) (lf 1144050657881211000) (lf 8707863122861712195676) (lf 35738221977645)) (node (lf 105785658228184424664121374) (lf 9298194927933650157598) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 1122313) (lf 3440925) (lf 8117206978352254140424) (lf 1122313)) (node (lf 15503581351) (lf 783718703467708456) (lf 8781532965983954173972) (lf 15503581351)) (node (lf 12953559225) (lf 1116994971833925690) (lf 12953559225) (lf 12953559225)) (node (lf 16712081577) (lf 9372026949020989390894) (lf 16712081577) (lf 16712081577))) (node (node (lf 1812127763) (lf 3244363) (lf 990866693402886152) (lf 1812127763)) (node (lf 1450033) (lf 837768496066019380) (lf 1071941382300352538) (lf 1450033)) (node (lf 15906480325) (lf 9150422813661565763608) (lf 15906480325) (lf 15906480325)) (node (lf 1974385) (lf 882780301741817864) (lf 1974385) (lf 1974385))) (node (node (lf 17044376608787) (lf 3506553) (lf 8191237151226128269324) (lf 17044376608787)) (node (lf 466967) (lf 136352529055816) (lf 120959567364166) (lf 466967)) (node (lf 14430134423) (lf 864776896805077020) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 792714906264010772) (lf 974935) (lf 974935)))) (node (node (node (lf 1138823) (lf 70926621089889) (lf 891820486345408580) (lf 1138823)) (node (lf 105563720745104) (lf 1144021517937393688) (lf 8781650056275731136526) (lf 105563720745104)) (node (lf 139101174472891) (lf 1026906486611935260) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778806307) (lf 1035920280117837864) (lf 6778806307) (lf 6778806307))) (node (node (lf 1171595) (lf 3506473) (lf 666607520231620616) (lf 1171595)) (node (lf 12416524453) (lf 1116999921246863400) (lf 6493992588950267789338) (lf 12416524453)) (node (lf 11953940565910645915652) (lf 1135024763506229334) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040943843) (lf 9298276004821570879540) (lf 16040943843) (lf 16040943843))) (node (node (lf 83418980732527781374738436) (lf 3244381) (lf 8117234002149041668108) (lf 83418980732527781374738436)) (node (lf 106114751783081) (lf 1135014320561684532) (lf 8781442902787499622436) (lf 106114751783081)) (node (lf 14966972615) (lf 6641539521041959993372) (lf 14966972615) (lf 14966972615)) (node (lf 958563) (lf 806225706555179020) (lf 958563) (lf 958563))) (node (node (lf 51131384569883) (lf 3309953) (lf 8781713105571002810380) (lf 51131384569883)) (node (lf 1368215) (lf 1144030866671910996) (lf 7305793455477668479024) (lf 1368215)) (node (lf 6241869907) (lf 1116978477548699676) (lf 6241869907) (lf 6241869907)) (node (lf 8389615675) (lf 846761400327438362) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1112518865097424988) (lf 1409392645)) (node (lf 88255274414894044227608610) (lf 954870333855924252) (lf 6936714443421567451156) (lf 88255274414894044227608610)) (node (lf 9298023808194401697964) (lf 963862688898400296) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15369789605) (lf 9297996777246626889772) (lf 15369789605) (lf 15369789605))) (node (node (lf 25840603750407) (lf 3359031) (lf 8707601867903835865096) (lf 25840603750407)) (node (lf 59926403915789) (lf 963864887586111532) (lf 130852219371546) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 8412417942723020161048) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139104396091565) (lf 9298185939426093072448) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 5838675991) (lf 3457381) (lf 6493992581253686394892) (lf 5838675991)) (node (lf 8855301943827497320592) (lf 1144016569262653498) (lf 891802894763343908) (lf 8855301943827497320592)) (node (lf 14430150867) (lf 9297915703657241051164) (lf 14430150867) (lf 14430150867)) (node (lf 2056419) (lf 666610813599121422) (lf 2056419) (lf 2056419))) (node (node (lf 121508719730843) (lf 107214867136570) (lf 84671925010446) (lf 121508719730843)) (node (lf 12416622745) (lf 131954482479200) (lf 8117450201319434911804) (lf 12416622745)) (node (lf 1810525) (lf 8486258965512056012830) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 12013830180) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 7231862348606289805445) (lf 3244303) (lf 6936606350433440595976) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 810734803673841694) (lf 6936768486617095995412) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 1135001673762045996) (lf 12953575599) (lf 12953575599)) (node (lf 15504007367) (lf 9372062976718496792620) (lf 15504007367) (lf 15504007367))) (node (node (lf 97316511015049) (lf 3547567) (lf 8781442887394336833544) (lf 97316511015049)) (node (lf 26941189316623) (lf 864786795295408174) (lf 8191237158922709663770) (lf 26941189316623)) (node (lf 1679499) (lf 6862972505321892069400) (lf 1679499) (lf 1679499)) (node (lf 110621361578709332567834670) (lf 135799215906830) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10330428896601853558792) (lf 3285391) (lf 130851279847436) (lf 10330428896601853558792)) (node (lf 93091568025198314593337364) (lf 1116998270033264704) (lf 129754184122416) (lf 93091568025198314593337364)) (node (lf 14295916741) (lf 9150368772665060474908) (lf 14295916741) (lf 14295916741)) (node (lf 7852564533) (lf 999897533097164814) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882915343) (lf 131954482741360) (lf 8707601871202370748430) (lf 52228882915343)) (node (lf 855787295844221082) (lf 1135032463510175844) (lf 990899678751719492) (lf 855787295844221082)) (node (lf 139103053717661) (lf 9297969747952281223198) (lf 139103053717661) (lf 139103053717661)) (node (lf 1139548161054703804) (lf 13288128563) (lf 1139548161054703804) (lf 1139548161054703804))))) (node (node (node (node (lf 155655) (lf 70927023808625) (lf 1071955129416925232) (lf 155655)) (node (lf 10671595665) (lf 878307490654584856) (lf 7305793436785970806798) (lf 10671595665)) (node (lf 68723839311901) (lf 774702708455473176) (lf 1062970466929311836) (lf 68723839311901)) (node (lf 140202699579551) (lf 7084333443002902364200) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 9740205143286557491204) (lf 3440927) (lf 639585922467348488) (lf 9740205143286557491204)) (node (lf 26940786647049) (lf 864783496760524840) (lf 8781541973183208931348) (lf 26940786647049)) (node (lf 565315) (lf 1135012668878323776) (lf 565315) (lf 565315)) (node (lf 136355549855912) (lf 8412553066105004310580) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 10403111059) (lf 3375445) (lf 1062924287440945160) (lf 10403111059)) (node (lf 62125695688745) (lf 107214463893556) (lf 108862657576996) (lf 62125695688745)) (node (lf 15906480269) (lf 9298122867041077215256) (lf 15906480269) (lf 15906480269)) (node (lf 70926084186161) (lf 990866692798906376) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 85232590957988797898440714) (lf 3375485) (lf 8117459182130410602508) (lf 85232590957988797898440714)) (node (lf 93696104730989123072213014) (lf 139647305891912) (lf 129757136912476) (lf 93696104730989123072213014)) (node (lf 9076798001593970114710) (lf 85768350007324) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 891794098066341908) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1204363) (lf 116061638510497148659695712) (lf 1071964475467087940) (lf 1204363)) (node (lf 11208532131) (lf 774704907143184412) (lf 84672327663636) (lf 11208532131)) (node (lf 139100906021037) (lf 1144000076923781148) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 9298185926231953539112) (lf 15772475619) (lf 15772475619))) (node (node (lf 1206988890263601156) (lf 3457327) (lf 6936669400828223897608) (lf 1206988890263601156)) (node (lf 11879653513) (lf 1144021519011135528) (lf 8117306067439661121562) (lf 11879653513)) (node (lf 1026937276495052932) (lf 136349106503776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792478821) (lf 1035930175722291258) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117108525703317) (lf 3162463) (lf 666609719254876172) (lf 117108525703317)) (node (lf 132503030849681) (lf 878307492936286266) (lf 8707709969688055742500) (lf 132503030849681)) (node (lf 14966972559) (lf 8412426952121298173980) (lf 14966972559) (lf 14966972559)) (node (lf 1007699) (lf 16577036300) (lf 1007699) (lf 1007699))) (node (node (lf 51131384569869) (lf 85771571781660) (lf 6051198666989325418510) (lf 51131384569869)) (node (lf 4362543157) (lf 1080981567642140758) (lf 8781532981377116962864) (lf 4362543157)) (node (lf 6376087579) (lf 8855464061865049227292) (lf 6376087579) (lf 6376087579)) (node (lf 17114833147) (lf 1112497969947000858) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 135804585246814) (lf 4630683653)) (node (lf 88255274414894044227608580) (lf 1035935127148740636) (lf 8191093040436098662420) (lf 88255274414894044227608580)) (node (lf 1564735) (lf 1144006673993547816) (lf 1564735) (lf 1564735)) (node (lf 15906676901) (lf 954857685445673004) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961593105863866925062) (lf 3506487) (lf 107761266884616) (lf 9961593105863866925062)) (node (lf 103915728511117) (lf 1026915282369413164) (lf 7305703371390492999706) (lf 103915728511117)) (node (lf 180324806475784) (lf 6346391613663047041048) (lf 180324806475784) (lf 180324806475784)) (node (lf 9298240007368016167084) (lf 116554675683400) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546515) (lf 3424615) (lf 8117306059743079727116) (lf 10671546515)) (node (lf 483379) (lf 954868683447631936) (lf 990882086565675044) (lf 483379)) (node (lf 1744981) (lf 774704904257503260) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 738668407637180430) (lf 1859763) (lf 1859763))) (node (node (lf 12684861581) (lf 13087408200) (lf 7305604285601620901902) (lf 12684861581)) (node (lf 16711688377) (lf 138547794247776) (lf 8117459208518689669180) (lf 16711688377)) (node (lf 68725718605909) (lf 6862963501421172195358) (lf 68725718605909) (lf 68725718605909)) (node (lf 68726792364093) (lf 891811143516471332) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1543626759) (lf 3195157) (lf 8190984947447971807240) (lf 1543626759)) (node (lf 1368103) (lf 963877533244899358) (lf 8191147083631627206676) (lf 1368103)) (node (lf 12819325087) (lf 963865987433283630) (lf 12819325087) (lf 12819325087)) (node (lf 15503777959) (lf 9150422825756193669166) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456911) (lf 3260741) (lf 8117450172732132589576) (lf 11879456911)) (node (lf 61027123585039) (lf 954858787842981934) (lf 8117459189826991996954) (lf 61027123585039)) (node (lf 1695883) (lf 6862999526919656341528) (lf 1695883) (lf 1695883)) (node (lf 140203907735787) (lf 135804450734131) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10268893321) (lf 3359091) (lf 7305703363693911605260) (lf 10268893321)) (node (lf 103916265447573) (lf 1144019867797536832) (lf 108864268189756) (lf 103916265447573)) (node (lf 16443482325) (lf 7896017197248293535772) (lf 16443482325) (lf 16443482325)) (node (lf 16712114389) (lf 78073915924494) (lf 16712114389) (lf 16712114389))) (node (node (lf 10551960982613777367054) (lf 138551552508028) (lf 107761669537806) (lf 10551960982613777367054)) (node (lf 1126004372998078618) (lf 1117019160754192486) (lf 1062957272789778500) (lf 1126004372998078618)) (node (lf 1135028616763637916) (lf 8486340030305348829214) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2089087) (lf 14898937907) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 286739) (lf 70927023743041) (lf 891816085010481203) (lf 286739)) (node (lf 12953313425) (lf 1026927927625547800) (lf 882783600880680974) (lf 12953313425)) (node (lf 68723570745373) (lf 774704907478728732) (lf 1071986462277091436) (lf 68723570745373)) (node (lf 1144036915530023070) (lf 8486313014205142695976) (lf 1144036915530023070) (lf 1144036915530023070))) (node (node (lf 756683911430455428) (lf 3457315) (lf 6493920521460625080328) (lf 756683911430455428)) (node (lf 10920724715757726105608) (lf 954855489308098600) (lf 8781641052375011262484) (lf 10920724715757726105608)) (node (lf 1614019) (lf 138548129792072) (lf 1614019) (lf 1614019)) (node (lf 7315742819) (lf 864790090944610356) (lf 7315742819) (lf 7315742819))) (node (node (lf 1220629) (lf 3408215) (lf 639588121490604044) (lf 1220629)) (node (lf 62126769446957) (lf 1026919680415924276) (lf 130852890460196) (lf 62126769446957)) (node (lf 5302181903) (lf 8486529178191163850776) (lf 5302181903) (lf 5302181903)) (node (lf 1974511) (lf 1112518859460280328) (lf 1974511) (lf 1974511))) (node (node (lf 8043618171440365453450) (lf 3359103) (lf 891789700623810572) (lf 8043618171440365453450)) (node (lf 1515671) (lf 116561319559252) (lf 130856782774366) (lf 1515671)) (node (lf 16711852185) (lf 8412670146501176623132) (lf 16711852185) (lf 16711852185)) (node (lf 1693419988264583224) (lf 98416223846420) (lf 1693419988264583224) (lf 1693419988264583224)))) (node (node (node (lf 1597587) (lf 3162371) (lf 990900775847247923) (lf 1597587)) (node (lf 29139809902627) (lf 810733704162213916) (lf 7305604288900155785236) (lf 29139809902627)) (node (lf 106115557073053) (lf 837756401773658142) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930162520133) (lf 783720899605282860) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 95118293082253) (lf 3309873) (lf 8707556831907562078216) (lf 95118293082253)) (node (lf 33538393350181) (lf 878300894926897196) (lf 738675009874329626) (lf 33538393350181)) (node (lf 98531217821735768226848834) (lf 1117018061578109028) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 68726792429613) (lf 1135009369001033786) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6641530511650192507012) (lf 3375457) (lf 7231817308207136849932) (lf 6641530511650192507012)) (node (lf 132504104607917) (lf 107214866743354) (lf 8191237164420267802660) (lf 132504104607917)) (node (lf 16107815116) (lf 9371657643955939688476) (lf 16107815116) (lf 16107815116)) (node (lf 111830139851395718072385586) (lf 990890333708189708) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537361557) (lf 107213659177000) (lf 7231790287708884205582) (lf 10537361557)) (node (lf 4362543145) (lf 1135024766928781398) (lf 8781541988576371720240) (lf 4362543145)) (node (lf 16846135515) (lf 9150620974244193681436) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 1112511164086730778) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074084997) (lf 3178765) (lf 129754385612908) (lf 11074084997)) (node (lf 99517413531813) (lf 1116999920441557020) (lf 96766955749396) (lf 99517413531813)) (node (lf 8523358271) (lf 94567664255020) (lf 8523358271) (lf 8523358271)) (node (lf 134706081079461) (lf 1080958476085887020) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 7600770206283894702214) (lf 3440955) (lf 129751499767816) (lf 7600770206283894702214)) (node (lf 130303739076749) (lf 1080971124496269356) (lf 7231970438291049119770) (lf 130303739076749)) (node (lf 647179) (lf 9150296712871999160344) (lf 647179) (lf 647179)) (node (lf 9298240007367613317292) (lf 139646433230920) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14429642887) (lf 3178861) (lf 738667313292935180) (lf 14429642887)) (node (lf 1532083) (lf 105562445185088) (lf 8781713118765142343716) (lf 1532083)) (node (lf 51132995510293) (lf 9297933718055750565916) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 846754799298174990) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506572181645) (lf 117660831580246) (lf 8781343811501069385742) (lf 121506572181645)) (node (lf 1531963) (lf 139647305891936) (lf 8117459212916736180292) (lf 1531963)) (node (lf 53332555767837) (lf 8486276979910565527582) (lf 53332555767837) (lf 53332555767837)) (node (lf 139105067180253) (lf 135800692932644) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11208302727) (lf 3408153) (lf 5460875831733246869512) (lf 11208302727)) (node (lf 3154436131) (lf 1116979578335592478) (lf 7305757411287486660628) (lf 3154436131)) (node (lf 17114325151) (lf 1144009972528431150) (lf 17114325151) (lf 17114325151)) (node (lf 16711999717) (lf 1080959575597318190) (lf 16711999717) (lf 16711999717))) (node (node (lf 11879456909) (lf 3211591) (lf 882780302345797640) (lf 11879456909)) (node (lf 131403384938639) (lf 1026916381881040942) (lf 891797397205205018) (lf 131403384938639)) (node (lf 1794187) (lf 8486313005409049673752) (lf 1794187) (lf 1794187)) (node (lf 140203907735727) (lf 666607519627640840) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1253525) (lf 3506547) (lf 8781442889593360089100) (lf 1253525)) (node (lf 134702322458773) (lf 13087014984) (lf 130854501072956) (lf 134702322458773)) (node (lf 16443416725) (lf 837755297430192156) (lf 16443416725) (lf 16443416725)) (node (lf 16980549813) (lf 693635714461679636) (lf 16980549813) (lf 16980549813))) (node (node (lf 14966579355) (lf 878287699444989976) (lf 129751902421006) (lf 14966579355)) (node (lf 35738222026781) (lf 1117024662070427760) (lf 8781641079862801956934) (lf 35738222026781)) (node (lf 53332690034775) (lf 963857188119035934) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634616894) (lf 15972810803) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1138821) (lf 70926889590849) (lf 1071960077420576828) (lf 1138821)) (node (lf 12953264273) (lf 1116999920173121560) (lf 8781541969884674048014) (lf 12953264273)) (node (lf 95509714830349899516968988) (lf 85771571232796) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 1585337444088922204) (lf 9150422822457658785832) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 106507) (lf 3326245) (lf 8117233999950018412552) (lf 106507)) (node (lf 97318121824393) (lf 1026927928699289640) (lf 8781713109969049321492) (lf 97318121824393)) (node (lf 1613893) (lf 1117009265485086804) (lf 1613893) (lf 1613893)) (node (lf 13355992209000642732130) (lf 1135006070466150452) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 46731190542357) (lf 3539287) (lf 6493920523659648335884) (lf 46731190542357)) (node (lf 11216124835161333678120) (lf 1080971125033140276) (lf 7305703376888051138596) (lf 11216124835161333678120)) (node (lf 1695943) (lf 9298194924635115274264) (lf 1695943) (lf 1695943)) (node (lf 16175177905) (lf 98415418540040) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537051025429) (lf 3539327) (lf 990868892426141708) (lf 33537051025429)) (node (lf 1466519) (lf 1117009268907638868) (lf 15972958318) (lf 1466519)) (node (lf 16644751512) (lf 9371909845535072895004) (lf 16644751512) (lf 16644751512)) (node (lf 2039993) (lf 792718200235491354) (lf 2039993) (lf 2039993)))) (node (node (node (lf 872488965) (lf 3260675) (lf 1071965570952183878) (lf 872488965)) (node (lf 55528357437477) (lf 878307490923020316) (lf 8781343814799604269076) (lf 55528357437477)) (node (lf 139100905971885) (lf 1134993977180651550) (lf 139100905971885) (lf 139100905971885)) (node (lf 13134604257418382426148) (lf 7084360466799689891884) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7527046280383705464964) (lf 3424565) (lf 6493992579054663139336) (lf 7527046280383705464964)) (node (lf 59927477755949) (lf 878307491996762156) (lf 108861986488346) (lf 59927477755949)) (node (lf 98531217821735768159698950) (lf 1144050654458658936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 9150620990736868098106) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 3539297) (lf 8707556834106585333772) (lf 7822230220957683957892)) (node (lf 132503030800529) (lf 1116994971498381370) (lf 8117459195324550135844) (lf 132503030800529)) (node (lf 16107815056) (lf 756690505747988508) (lf 16107815056) (lf 16107815056)) (node (lf 2007251) (lf 1071955127001006092) (lf 2007251) (lf 2007251))) (node (node (lf 103914386186389) (lf 107214061830190) (lf 8707529813608332689422) (lf 103914386186389)) (node (lf 8120639529) (lf 125357412614240) (lf 8707863098672456384560) (lf 8120639529)) (node (lf 14967070875) (lf 9372062967922403770396) (lf 14967070875) (lf 14967070875)) (node (lf 9372081034554964132026) (lf 1071941381696372762) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 13221601413) (lf 3293453) (lf 5682227753418909384712) (lf 13221601413)) (node (lf 125906229502117) (lf 1144021518205829148) (lf 120956211920916) (lf 125906229502117)) (node (lf 4228243487) (lf 1026915282704957484) (lf 4228243487) (lf 4228243487)) (node (lf 61029808365639) (lf 9150620983040286703660) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 79724190736521) (lf 3326269) (lf 7305703361494888349704) (lf 79724190736521)) (node (lf 1062952877965025420) (lf 1135014320024813612) (lf 8707709964190497603610) (lf 1062952877965025420)) (node (lf 1695949) (lf 756688306724732952) (lf 1695949) (lf 1695949)) (node (lf 69826572574823) (lf 1117019159478976608) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 31337759285257) (lf 3309933) (lf 108861046964236) (lf 31337759285257)) (node (lf 33538930286613) (lf 1035933476740448320) (lf 107763951239216) (lf 33538930286613)) (node (lf 12544200348022960848916) (lf 7895990175650529263644) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 8389566565) (lf 882783600276701198) (lf 8389566565) (lf 8389566565))) (node (node (lf 1302559) (lf 125357412974692) (lf 6936714440123032567822) (lf 1302559)) (node (lf 11585104750433446281242) (lf 1080989264223535204) (lf 891820486949388356) (lf 11585104750433446281242)) (node (lf 12839366271999406669852) (lf 810734800788160542) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139104664527037) (lf 12616958003) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13355835527) (lf 3522841) (lf 6493893499862860808200) (lf 13355835527)) (node (lf 15503532199) (lf 1144001176099864606) (lf 7305793440084505690132) (lf 15503532199)) (node (lf 11806208975238779568176) (lf 963872584503050298) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16711999657) (lf 1144009971320225838) (lf 16711999657) (lf 16711999657))) (node (node (lf 1450129) (lf 3408201) (lf 8781541966586139164680) (lf 1450129)) (node (lf 1071953480082833550) (lf 1135002772938129454) (lf 8707863086577828479002) (lf 1071953480082833550)) (node (lf 1810637) (lf 7896044216647034552344) (lf 1810637) (lf 1810637)) (node (lf 8855513644349823500462) (lf 9127223304) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12416393353) (lf 3408249) (lf 8117414146134136815628) (lf 12416393353)) (node (lf 9002839869819446395028) (lf 126456924258376) (lf 122058944790596) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 8486340029205837201436) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 1112479277846396948) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579343) (lf 774702708119928856) (lf 7305703364793423233038) (lf 14966579343)) (node (lf 68723570860085) (lf 1144046259834699888) (lf 999907977518104646) (lf 68723570860085)) (node (lf 69825364451415) (lf 1134993975838244894) (lf 69825364451415) (lf 69825364451415)) (node (lf 1148555360443678910) (lf 1466496) (lf 1148555360443678910) (lf 1148555360443678910)))))) (node (node (node (node (node (lf 155653) (lf 70927023841393) (lf 1062946276330856496) (lf 155653)) (node (lf 122608365592719) (lf 837753102903230488) (lf 7231970431693979353102) (lf 122608365592719)) (node (lf 35738221977629) (lf 1144052853146370172) (lf 8781650099156684619868) (lf 35738221977629)) (node (lf 105785658223678075989245982) (lf 9298275992726942973982) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 40134925950981) (lf 3490077) (lf 8190993954647226564616) (lf 40134925950981)) (node (lf 8486285992611741450374) (lf 810740301231980584) (lf 882786899415564308) (lf 8486285992611741450374)) (node (lf 12953559217) (lf 1135009370343440442) (lf 12953559217) (lf 12953559217)) (node (lf 136355549855972) (lf 7084387492795500675124) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10134659219) (lf 3260747) (lf 8707863076682223829000) (lf 10134659219)) (node (lf 26941189365801) (lf 878304193998700596) (lf 96768029491236) (lf 26941189365801)) (node (lf 13758931085) (lf 9297996766251510611992) (lf 13758931085) (lf 13758931085)) (node (lf 70926084202605) (lf 891787497708085256) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 32437673631771) (lf 3539321) (lf 8707745985290935238668) (lf 32437673631771)) (node (lf 417831) (lf 138547794247752) (lf 129755660517446) (lf 417831)) (node (lf 14967038151) (lf 9150449837458353291292) (lf 14967038151) (lf 14967038151)) (node (lf 2040055) (lf 846758097833058324) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1204359) (lf 70926621089857) (lf 1112510067393658948) (lf 1204359)) (node (lf 105563720712336) (lf 711654512359882780) (lf 999877191192526862) (lf 105563720712336)) (node (lf 103916399665325) (lf 1035913685866692636) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913024035) (lf 1116985074618466344) (lf 6913024035) (lf 6913024035))) (node (node (lf 1269899) (lf 3522857) (lf 6051225685288554807304) (lf 1269899)) (node (lf 11342749833) (lf 1134999474403246120) (lf 6936714446720102334490) (lf 11342749833)) (node (lf 1026937276964839618) (lf 1144031962760986710) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16846282987) (lf 864793389479493690) (lf 16846282987) (lf 16846282987))) (node (node (lf 83418980840616371454885892) (lf 3277149) (lf 8191020978444014092300) (lf 83418980840616371454885892)) (node (lf 132503030849705) (lf 1144013270727770164) (lf 7231970443788607258660) (lf 132503030849705)) (node (lf 16040714439) (lf 6862900449926877265948) (lf 16040714439) (lf 16040714439)) (node (lf 958547) (lf 806234502648332300) (lf 958547) (lf 958547))) (node (node (lf 33537050976269) (lf 3342721) (lf 1062926486464200716) (lf 33537050976269)) (node (lf 2023591) (lf 117657073090646) (lf 8117450194722365145136) (lf 2023591)) (node (lf 8255152219) (lf 1134992876326617116) (lf 8255152219) (lf 8255152219)) (node (lf 8523833435) (lf 882790193923776538) (lf 8523833435) (lf 8523833435)))) (node (node (node (lf 2483134469) (lf 3514795) (lf 1071977669606621276) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 85771235885084) (lf 7231862348601457147924) (lf 88255274378863047984037892)) (node (lf 9298023808194401697948) (lf 92368641196072) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307497681061) (lf 9298023798844391161900) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 43433863667727) (lf 3408183) (lf 738665114269679624) (lf 43433863667727)) (node (lf 59927477723149) (lf 963877534184423468) (lf 10335813658) (lf 59927477723149)) (node (lf 8486466157489704943750) (lf 8486204919017992585240) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 132507057627309) (lf 9372026958916594040896) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5838725143) (lf 3539301) (lf 6936714439023520940044) (lf 5838725143)) (node (lf 8855301943827363070096) (lf 1144021520219095098) (lf 8191345250811324891172) (lf 8855301943827363070096)) (node (lf 14295916691) (lf 6420241642551826022428) (lf 14295916691) (lf 14295916691)) (node (lf 2056403) (lf 693632411363393550) (lf 2056403) (lf 2056403))) (node (node (lf 10537312397) (lf 105562781081664) (lf 6493947546356924235790) (lf 10537312397)) (node (lf 16711622837) (lf 136348770959456) (lf 8707746011679214305340) (lf 16711622837)) (node (lf 53332555817045) (lf 9150341752166807830558) (lf 53332555817045) (lf 53332555817045)) (node (lf 70926889492541) (lf 806241101328810020) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1105927) (lf 3260687) (lf 7231754255613330292744) (lf 1105927)) (node (lf 8412526037914533249156) (lf 864777999202385950) (lf 7231916391796985692180) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 1144008873016803372) (lf 12953575583) (lf 12953575583)) (node (lf 15504007335) (lf 8486313017503677579310) (lf 15504007335) (lf 15504007335))) (node (node (lf 9731956873) (lf 3178821) (lf 7305757404690416893960) (lf 9731956873)) (node (lf 34637904994319) (lf 878307492130979886) (lf 8707745992987516633114) (lf 34637904994319)) (node (lf 1695939) (lf 7084333434206809341976) (lf 1695939) (lf 1695939)) (node (lf 110620845065368920025317422) (lf 135800021213210) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1261038683667218440) (lf 3309935) (lf 9396289548) (lf 1261038683667218440)) (node (lf 93091568007182266614972436) (lf 1116999922857476160) (lf 130853695766576) (lf 93091568007182266614972436)) (node (lf 14295916693) (lf 9297942725255005323292) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 1112511163281424398) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431771) (lf 136349106659448) (lf 738668412804562958) (lf 52231030431771)) (node (lf 1126004373065261234) (lf 1144039659006836836) (lf 8707863109667572662340) (lf 1126004373065261234)) (node (lf 1135028616763703500) (lf 837756396941819934) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 1139548161054572732) (lf 13289021510) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 286727) (lf 70927023808609) (lf 1071953476324278320) (lf 286727)) (node (lf 12953313437) (lf 107212584845336) (lf 8191237152325639897102) (lf 12953313437)) (node (lf 33538661785629) (lf 1143997877900525592) (lf 1071977666184069212) (lf 33538661785629)) (node (lf 1144036915530088654) (lf 783718700582027304) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 9740205152082650513412) (lf 3490079) (lf 5682263782215928414216) (lf 9740205152082650513412)) (node (lf 31339370061833) (lf 878307491728326696) (lf 891794098670321684) (lf 31339370061833)) (node (lf 581699) (lf 1144019868133081152) (lf 581699) (lf 581699)) (node (lf 136355549839528) (lf 8486340042399976734772) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 14161207443) (lf 3391829) (lf 1071931486695702536) (lf 14161207443)) (node (lf 62126769446959) (lf 954870335466537012) (lf 120957285662756) (lf 62126769446959)) (node (lf 1695823) (lf 1026904284635856920) (lf 1695823) (lf 1695823)) (node (lf 16175194349) (lf 999873890375589896) (lf 16175194349) (lf 16175194349))) (node (node (lf 6862900449933387776138) (lf 3391869) (lf 8191246158425383026700) (lf 6862900449933387776138)) (node (lf 1515699) (lf 139651063988296) (lf 130856648556636) (lf 1515699)) (node (lf 16711868629) (lf 1080949679992668188) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 999880487445356564) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 116061638510497148659695680) (lf 1112519962998456388) (lf 1335435)) (node (lf 15235063971) (lf 878296495806578716) (lf 6493947549655459119124) (lf 15235063971)) (node (lf 106115557138605) (lf 756691608480841758) (lf 106115557138605) (lf 106115557138605)) (node (lf 15772442787) (lf 9371972902526925963304) (lf 15772442787) (lf 15772442787))) (node (node (lf 1206988891270258698) (lf 3178801) (lf 7231817306008113594376) (lf 1206988891270258698)) (node (lf 12416524425) (lf 783720902490964012) (lf 8191093043734633545754) (lf 12416524425)) (node (lf 8412670172895966150788) (lf 138548129792096) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 59930565189677) (lf 1116994970222919738) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 99516071190661) (lf 3277151) (lf 6051225687487578062860) (lf 99516071190661)) (node (lf 106114751766697) (lf 107214866546746) (lf 8781496945983028166692) (lf 106114751766697)) (node (lf 16040714383) (lf 8486213928416270598172) (lf 16040714383) (lf 16040714383)) (node (lf 1007667) (lf 882803942651101196) (lf 1007667) (lf 1007667))) (node (node (lf 10478164998020038606868) (lf 107212853870620) (lf 81373390077966) (lf 10478164998020038606868)) (node (lf 3825639465) (lf 1117010364661170262) (lf 8117459201921619902512) (lf 3825639465)) (node (lf 104576584825608357357961242) (lf 9150611967044938924060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 990890334647713818) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 1071986465699643500) (lf 4630814725)) (node (lf 95119098552483) (lf 1080949681804935196) (lf 8707601874500905631764) (lf 95119098552483)) (node (lf 4362592315) (lf 783720902826508332) (lf 4362592315) (lf 4362592315)) (node (lf 16443547845) (lf 9298113870836938735660) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593105864873598986) (lf 3522871) (lf 108860778528776) (lf 9961593105864873598986)) (node (lf 130304812916909) (lf 1026927928967725100) (lf 8117360110635189665818) (lf 130304812916909)) (node (lf 180324806459400) (lf 6862900447727854010392) (lf 180324806459400) (lf 180324806459400)) (node (lf 8855504637150434525356) (lf 1135023662652096584) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14429642899) (lf 3457383) (lf 8191093036038052151308) (lf 14429642899)) (node (lf 417827) (lf 954870336271843392) (lf 8707863092075386617892) (lf 417827)) (node (lf 51132995625029) (lf 8412490002516081475612) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 806234502782550030) (lf 1728691) (lf 1728691))) (node (node (lf 14832345229) (lf 116557897359444) (lf 8117261024846317568014) (lf 14832345229)) (node (lf 12416524441) (lf 138546787385411) (lf 8781541995173441486908) (lf 12416524441)) (node (lf 51133398294557) (lf 7895981169550786134046) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 1062947929356861476) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 4764852231) (lf 3227925) (lf 8707493781512778776584) (lf 4764852231)) (node (lf 2751782947) (lf 86870747512862) (lf 8707655917696434176020) (lf 2751782947)) (node (lf 17114325179) (lf 95667176079406) (lf 17114325179) (lf 17114325179)) (node (lf 131407143297191) (lf 864786790799114286) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 3293509) (lf 8191237149027105013768) (lf 9731940489)) (node (lf 11142328850567662002214) (lf 963865987097739310) (lf 8191246166121964421146) (lf 11142328850567662002214)) (node (lf 1794243) (lf 7896017195049270280216) (lf 1794243) (lf 1794243)) (node (lf 140203907735783) (lf 806222407751811080) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1253527) (lf 3391859) (lf 8117360102938608271372) (lf 1253527)) (node (lf 101716973625493) (lf 1144021520621748288) (lf 120958896275516) (lf 101716973625493)) (node (lf 14832803989) (lf 810733701276532764) (lf 14832803989) (lf 14832803989)) (node (lf 16712114357) (lf 98415821193230) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671579287) (lf 139647641542782) (lf 108861181181966) (lf 10671579287)) (node (lf 1548349) (lf 1135033563021803622) (lf 1071964472044535876) (lf 1548349)) (node (lf 9298154428528259072156) (lf 9150422816960100646942) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70927023726687) (lf 14899634270) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 548899) (lf 70927023611969) (lf 891816092325429308) (lf 548899)) (node (lf 10537345169) (lf 1080947482781679640) (lf 8117459183229922230286) (lf 10537345169)) (node (lf 95509714830349899919687708) (lf 783712106733486108) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1144036915261587614) (lf 9150395800859894513704) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 756688309476966532) (lf 3178789) (lf 6936642379230459625480) (lf 756688309476966532)) (node (lf 10920724719606218145800) (lf 92368305651752) (lf 990873290472652820) (lf 10920724719606218145800)) (node (lf 1630403) (lf 139647641436232) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 9298023803242437673012) (lf 8255283307) (lf 8255283307))) (node (node (lf 15944596496403) (lf 3424599) (lf 5682263784414951669772) (lf 15944596496403)) (node (lf 11215908654132681343016) (lf 1026927929504596020) (lf 11006902308) (lf 11215908654132681343016)) (node (lf 7449862223) (lf 9150611964845915668504) (lf 7449862223) (lf 7449862223)) (node (lf 16175194289) (lf 1071955126732570632) (lf 16175194289) (lf 16175194289))) (node (node (lf 8043618172539877081226) (lf 3383707) (lf 8191345237617185357836) (lf 8043618172539877081226)) (node (lf 2023609) (lf 1026937276360065108) (lf 14899216478) (lf 2023609)) (node (lf 16644751572) (lf 9150539909450900865052) (lf 16644751572) (lf 16644751572)) (node (lf 1693423836756623416) (lf 135799619190804) (lf 1693423836756623416) (lf 1693423836756623416)))) (node (node (node (lf 1597603) (lf 3195139) (lf 1112510067527876678) (lf 1597603)) (node (lf 55528357404707) (lf 878300893853155356) (lf 8117261028144852451348) (lf 55528357404707)) (node (lf 139101174472877) (lf 963857191340261406) (lf 139101174472877) (lf 139101174472877)) (node (lf 59930162520101) (lf 9150368781461153497132) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 112711552868493) (lf 3326257) (lf 8781343808202534502408) (lf 112711552868493)) (node (lf 26941055082509) (lf 837764098019508268) (lf 96767358402586) (lf 26941055082509)) (node (lf 98530627489893313900199942) (lf 1135032460087623780) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13429788193594314408036) (lf 8486529196882861523002) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 7822122132367603810436) (lf 3440993) (lf 7305604284502109274124) (lf 7822122132367603810436)) (node (lf 132503030833297) (lf 1026927929907249210) (lf 8707745998485074772004) (lf 132503030833297)) (node (lf 13826097296) (lf 6346436651858344083484) (lf 13826097296) (lf 13826097296)) (node (lf 2023669) (lf 999876089398845452) (lf 2023669) (lf 2023669))) (node (node (lf 10537361549) (lf 94567664803884) (lf 7305577264003856629774) (lf 10537361549)) (node (lf 4362543129) (lf 1144031962425442390) (lf 8191345257408394657840) (lf 4362543129)) (node (lf 14832853147) (lf 9298194926834138529820) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 1062947928685772826) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 135805524770924) (lf 13221568645)) (node (lf 95119098552453) (lf 1134992877333479452) (lf 103364025614356) (lf 95119098552453)) (node (lf 4228341807) (lf 954857688666898476) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 1116987273641721900) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7600842263877932630150) (lf 3506491) (lf 130851011411976) (lf 7600842263877932630150)) (node (lf 846773498580074636) (lf 1116987274916986924) (lf 7305757414586021543962) (lf 846773498580074636)) (node (lf 876611) (lf 9297870665461944008728) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 1135039055815114824) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 3195245) (lf 96766418878476) (lf 7895918115861830975622)) (node (lf 1466531) (lf 107215269396544) (lf 1062939680603734052) (lf 1466531)) (node (lf 64327672045589) (lf 9371720694350722990108) (lf 64327672045589) (lf 64327672045589)) (node (lf 8121131109) (lf 846775145766289422) (lf 8121131109) (lf 8121131109))) (node (node (lf 121508719730837) (lf 9664815200) (lf 693632416530776078) (lf 121508719730837)) (node (lf 11584834534455804051482) (lf 139646433230915) (lf 8191246189211708604484) (lf 11584834534455804051482)) (node (lf 68725987057693) (lf 9371720695450234617886) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067180221) (lf 11811577904) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 13355786375) (lf 3424537) (lf 5682236760618164142088) (lf 13355786375)) (node (lf 6912532515) (lf 1116999920575774750) (lf 8117414150532183326740) (lf 6912532515)) (node (lf 9371810785588751483038) (lf 837768496401563700) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15504023721) (lf 1144009971320029230) (lf 15504023721) (lf 15504023721))) (node (node (lf 11879456905) (lf 3227975) (lf 8117459179931387346952) (lf 11879456905)) (node (lf 131404458745999) (lf 1035923581135798318) (lf 8707854079378573721626) (lf 131404458745999)) (node (lf 1925259) (lf 9297969744653746339864) (lf 1925259) (lf 1925259)) (node (lf 140203773452463) (lf 693629112828510216) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715094446217) (lf 3539315) (lf 792710508821479436) (lf 101715094446217)) (node (lf 6936804533563976614036) (lf 125353654517832) (lf 12617515068) (lf 6936804533563976614036)) (node (lf 9003002017000365523092) (lf 7822257242551085383708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 738671706172063764) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546511) (lf 711652313336627224) (lf 130851414065166) (lf 10671546511)) (node (lf 68723839311931) (lf 1135039056821846128) (lf 990900778263347270) (lf 68723839311931)) (node (lf 69825498701911) (lf 1026907583170740254) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204578824415) (lf 15973376110) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1204357) (lf 70926889525345) (lf 1112519962461585468) (lf 1204357)) (node (lf 864778000343957648) (lf 1134990678310223896) (lf 891790800135438350) (lf 864778000343957648)) (node (lf 106115557187765) (lf 954848892573876252) (lf 106115557187765) (lf 106115557187765)) (node (lf 193522637217886) (lf 1026913080728682536) (lf 193522637217886) (lf 193522637217886))) (node (node (lf 122891) (lf 3375401) (lf 8191020976244990836744) (lf 122891)) (node (lf 11879653543) (lf 1080956278874701864) (lf 1062930884510711828) (lf 11879653543)) (node (lf 55531042054213) (lf 1135023663994601556) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040960235) (lf 9298185932829023305780) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801155093) (lf 3490139) (lf 6936642381429482881036) (lf 46732801155093)) (node (lf 11216124835161333661736) (lf 1116991672963498036) (lf 8117360116132747804708) (lf 11216124835161333661736)) (node (lf 1827023) (lf 9298275989428408090648) (lf 1827023) (lf 1827023)) (node (lf 16175177905) (lf 74775381598216) (lf 16175177905) (lf 16175177905))) (node (node (lf 51129237069845) (lf 3178881) (lf 8707863078881247084556) (lf 51129237069845)) (node (lf 1564839) (lf 1135023663659057236) (lf 7231970450385677025328) (lf 1564839)) (node (lf 16644735128) (lf 1026906483659112476) (lf 16644735128) (lf 16644735128)) (node (lf 2056315) (lf 792718204798894106) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3326211) (lf 108863664685126) (lf 1409359877)) (node (lf 55528894308389) (lf 85771235688476) (lf 693635715065659412) (lf 55528894308389)) (node (lf 139100905971869) (lf 1144001176435408926) (lf 139100905971869) (lf 139100905971869)) (node (lf 13134604253569890156580) (lf 9150395803058917769260) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046286980976582794) (lf 3473717) (lf 7231862342004387381256) (lf 7527046286980976582794)) (node (lf 59926672416781) (lf 107213927022636) (lf 120956614574106) (lf 59926672416781)) (node (lf 1035945575865442498) (lf 1144052853481914492) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429788193594314358828) (lf 9298194943326812946490) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 7822230220957885309060) (lf 3375461) (lf 8781343810401557757964) (lf 7822230220957885309060)) (node (lf 132504104607889) (lf 1116999922454822970) (lf 8191246171619522560036) (lf 132504104607889)) (node (lf 16107798672) (lf 8412471988117571960860) (lf 16107798672) (lf 16107798672)) (node (lf 2007219) (lf 1071933685114978316) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 98965711314996) (lf 8781316789903305113614) (lf 121506572230805)) (node (lf 8120639513) (lf 126453166162016) (lf 8781650074967428808752) (lf 8120639513)) (node (lf 14698569883) (lf 9372080982320913285148) (lf 14698569883) (lf 14698569883)) (node (lf 2072701) (lf 1112519960179884058) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11074183301) (lf 3326221) (lf 6051162634893771505672) (lf 11074183301)) (node (lf 125906229436549) (lf 756691608145297438) (lf 122055723565076) (lf 125906229436549)) (node (lf 8523341871) (lf 1035922481959714860) (lf 8523341871) (lf 8523341871)) (node (lf 13208400242012121219110) (lf 9150666019036560490540) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 9731956877) (lf 3350935) (lf 8117360100739585015816) (lf 9731956877)) (node (lf 1062952877763625100) (lf 1144008872681259052) (lf 8781496940485470027802) (lf 1062952877763625100)) (node (lf 1679555) (lf 8486258962213521129496) (lf 1679555) (lf 1679555)) (node (lf 69826572574767) (lf 1144046255204073568) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10330428896601853558792) (lf 3342701) (lf 120955675049996) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 1035935129564659776) (lf 108863462883376) (lf 33538661720085)) (node (lf 12544308438262509879316) (lf 783712103512260636) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566549) (lf 891790799531458574) (lf 8389566549) (lf 8389566549))) (node (node (lf 17044242358287) (lf 126453502009446) (lf 7231862345302922264590) (lf 17044242358287)) (node (lf 11585104751532957909018) (lf 1080989267981631588) (lf 8191345268403510935620) (lf 11585104751532957909018)) (node (lf 12839492374438441861148) (lf 8412526032412612132894) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 139104664395965) (lf 16577429564) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13355901063) (lf 3162395) (lf 6936615357632695353352) (lf 13355901063)) (node (lf 11745419427) (lf 1144021518340046878) (lf 8117450179329202356244) (lf 11745419427)) (node (lf 11806492703664705601592) (lf 102264245846074) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16712081637) (lf 8486529190285791756334) (lf 16712081637) (lf 16712081637))) (node (node (lf 1543675923) (lf 3490121) (lf 891787501600555016) (lf 1543675923)) (node (lf 1071961176731410574) (lf 1135014320159031342) (lf 8781650062872800903194) (lf 1071961176731410574)) (node (lf 1941709) (lf 837753100017549336) (lf 1941709) (lf 1941709)) (node (lf 9372026984762365821102) (lf 12013600776) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1253513) (lf 3424633) (lf 8781496932788888633356) (lf 1253513)) (node (lf 9002857884217955877012) (lf 131950724382792) (lf 129755526299716) (lf 9002857884217955877012)) (node (lf 12618104422856248573974) (lf 9150422815860589019164) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 9932529684) (lf 991351) (lf 991351))) (node (node (lf 14966841503) (lf 878296495538143256) (lf 8117360104038119899150) (lf 14966841503)) (node (lf 33539064438813) (lf 1135043454868357240) (lf 8781713137456840015942) (lf 33539064438813)) (node (lf 69825364451359) (lf 8486529181489698734110) (lf 69825364451359) (lf 69825364451359)) (node (lf 1148555360443547838) (lf 882803945067020336) (lf 1148555360443547838) (lf 1148555360443547838)))))) (node (node (node (node (node (lf 286725) (lf 70927023841377) (lf 1062947930162167856) (lf 286725)) (node (lf 8191210140077751713934) (lf 878304192119652376) (lf 7305757407988951777294) (lf 8191210140077751713934)) (node (lf 68723839311925) (lf 1144052856904466556) (lf 999920072146010204) (lf 68723839311925)) (node (lf 140202699612375) (lf 6641611585233067819048) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 40134926082057) (lf 3359007) (lf 8707502788712033533960) (lf 40134926082057)) (node (lf 1384489) (lf 878300894658461736) (lf 8117459186528457113620) (lf 1384489)) (node (lf 12953526449) (lf 105562780729408) (lf 12953526449) (lf 12953526449)) (node (lf 131956832239784) (lf 837768491569725492) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 10403094675) (lf 3293515) (lf 8781650052977196253192) (lf 10403094675)) (node (lf 62125695688749) (lf 864790093830291508) (lf 103365099356196) (lf 62125695688749)) (node (lf 15906611405) (lf 9298113859841822457880) (lf 15906611405) (lf 15906611405)) (node (lf 62129856946225) (lf 891787500996575240) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 85231410240267290920763402) (lf 3187075) (lf 8781532961585907662860) (lf 85231410240267290920763402)) (node (lf 516135) (lf 138551552344136) (lf 130855172161606) (lf 516135)) (node (lf 14967038103) (lf 9371810766343270563868) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 882803943187972116) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1335431) (lf 70926620958785) (lf 1062957276212330564) (lf 1335431)) (node (lf 105563586494608) (lf 878288799225069596) (lf 1071934785230585870) (lf 105563586494608)) (node (lf 103916399665309) (lf 1116978479159509020) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 8486529186987256873000) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3359023) (lf 84671522357256) (lf 1155085)) (node (lf 101716705222793) (lf 1135014319756378152) (lf 7231862351899992031258) (lf 101716705222793)) (node (lf 954875284410613892) (lf 125353990062176) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1126030764565946594) (lf 9298023806540972556346) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 83418980840616371656237060) (lf 3293533) (lf 8707529812508821061644) (lf 83418980840616371656237060)) (node (lf 106114751783057) (lf 1144021519816441908) (lf 8117414159328276348964) (lf 106114751783057)) (node (lf 13893165199) (lf 7895918118056491204636) (lf 13893165199) (lf 13893165199)) (node (lf 958515) (lf 1112479277309526028) (lf 958515) (lf 958515))) (node (node (lf 51129237020685) (lf 83572548526104) (lf 1071933685718958092) (lf 51129237020685)) (node (lf 9076653869361316282518) (lf 117660831187030) (lf 8191237171017337569328) (lf 9076653869361316282518)) (node (lf 6241869851) (lf 1144000075715575836) (lf 6241869851) (lf 6241869851)) (node (lf 8523833403) (lf 882790197346467866) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 1071977665580089436) (lf 4630618117)) (node (lf 88255274414891845003001860) (lf 107212853477404) (lf 7305649324896429572116) (lf 88255274414891845003001860)) (node (lf 9298023808194401632412) (lf 1116985076229275688) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 1080958476085690412) (lf 16443613413) (lf 16443613413))) (node (node (lf 9961448981879698046982) (lf 3424567) (lf 96766150443016) (lf 9961448981879698046982)) (node (lf 103915728511141) (lf 94567328907308) (lf 6936768489915630878746) (lf 103915728511141)) (node (lf 40136939708425) (lf 9150287705672744402968) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127590573) (lf 9298276011418640646208) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671562903) (lf 3359079) (lf 7231862344203410636812) (lf 10671562903)) (node (lf 1466419) (lf 105562444988480) (lf 8707854084876131860516) (lf 1466419)) (node (lf 14430134419) (lf 6862963500321660567580) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 806229005224329230) (lf 2056371) (lf 2056371))) (node (node (lf 12684861589) (lf 107215269789760) (lf 6936669404126758780942) (lf 12684861589)) (node (lf 12953526441) (lf 136352529055840) (lf 8781532987974186729532) (lf 12953526441)) (node (lf 68725987057755) (lf 6420241643651337650206) (lf 68725987057755) (lf 68725987057755)) (node (lf 70926889361469) (lf 882803944261713956) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1006706695) (lf 3293455) (lf 7305541231908302716936) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 878307491057238046) (lf 7305703368091958116372) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 837765197866680366) (lf 17114341567) (lf 17114341567)) (node (lf 16040911047) (lf 9297969756748374245422) (lf 16040911047) (lf 16040911047))) (node (node (lf 11879456911) (lf 3195205) (lf 8117414143935113560072) (lf 11879456911)) (node (lf 61026184060943) (lf 95666840338478) (lf 8781532969282489057306) (lf 61026184060943)) (node (lf 1794255) (lf 783709904489005080) (lf 1794255) (lf 1794255)) (node (lf 110621361578709332567638062) (lf 98416626425882) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1261038683667202056) (lf 3342703) (lf 6936768482219049484300) (lf 1261038683667202056)) (node (lf 93091568025196665124454420) (lf 1135012668542779456) (lf 11812208688) (lf 93091568025196665124454420)) (node (lf 117112149942421) (lf 9371729701549977747484) (lf 117112149942421) (lf 117112149942421)) (node (lf 16980582645) (lf 1062947927880466446) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551816850382935736334) (lf 136352529252472) (lf 96766553096206) (lf 10551816850382935736334)) (node (lf 9224227824150620029082) (lf 1144039662764933220) (lf 8781650085962545086532) (lf 9224227824150620029082)) (node (lf 995415378645057692) (lf 837756398552432670) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 1139548160517701820) (lf 14764703795) (lf 1139548160517701820) (lf 1139548160517701820))))) (node (node (node (node (lf 548871) (lf 70927023808577) (lf 882808893070671932) (lf 548871)) (node (lf 10671562897) (lf 83572212629528) (lf 8707745986390446866446) (lf 10671562897)) (node (lf 68723570810925) (lf 711654512695427100) (lf 8781713150650979549278) (lf 68723570810925)) (node (lf 1004422578034032798) (lf 9371729708147047514152) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 6198790635083801870468) (lf 3522847) (lf 6051198663690790535176) (lf 6198790635083801870468)) (node (lf 10920724719606218145828) (lf 92368305455144) (lf 8191345242015231868948) (lf 10920724719606218145828)) (node (lf 680003) (lf 9664462920) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 9150422829054728552500) (lf 1925227) (lf 1925227))) (node (node (lf 14161240211) (lf 3473749) (lf 78074720927756) (lf 14161240211)) (node (lf 35737416605737) (lf 98965375418420) (lf 122056797306916) (lf 35737416605737)) (node (lf 6375989319) (lf 1116976278525444120) (lf 6375989319) (lf 6375989319)) (node (lf 16175194349) (lf 999873892053663752) (lf 16175194349) (lf 16175194349))) (node (node (lf 8043492070650799079562) (lf 3416479) (lf 8707754992490189996044) (lf 8043492070650799079562)) (node (lf 1564857) (lf 963886877818667092) (lf 14764998748) (lf 1564857)) (node (lf 14430150809) (lf 1134992876326420508) (lf 14430150809) (lf 14430150809)) (node (lf 1693423836756623476) (lf 1062947928283119636) (lf 1693423836756623476) (lf 1693423836756623476)))) (node (node (node (lf 1597579) (lf 116061638510497148122693696) (lf 107764153057348) (lf 1597579)) (node (lf 1017911383462019235) (lf 783712106397941788) (lf 6936669407425293664276) (lf 1017911383462019235)) (node (lf 106115557138589) (lf 774706006990356510) (lf 106115557138589) (lf 106115557138589)) (node (lf 8634112179769926238370) (lf 9150620980841263448104) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 9887652997285959254020) (lf 3211569) (lf 7305604282303086018568) (lf 9887652997285959254020)) (node (lf 6789194545579406164104) (lf 878297596391964716) (lf 8707601877799440515098) (lf 6789194545579406164104)) (node (lf 1630279) (lf 139647641436256) (lf 1630279) (lf 1630279)) (node (lf 68727060930661) (lf 1035930175722487866) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 117110136316053) (lf 3318163) (lf 6493947545257412608012) (lf 117110136316053)) (node (lf 132503030833321) (lf 954870335869190202) (lf 7305793448880598712356) (lf 132503030833321)) (node (lf 16174932113) (lf 9150296715071022415900) (lf 16174932113) (lf 16174932113)) (node (lf 811091) (lf 1112496869495832588) (lf 811091) (lf 811091))) (node (node (lf 10478164998020038606860) (lf 107212988088350) (lf 6493920524759159963662) (lf 10478164998020038606860)) (node (lf 3825639449) (lf 1117010368419266646) (lf 8191246178216592326704) (lf 3825639449)) (node (lf 14967087323) (lf 9298185919634883772444) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 1112510064575086618) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 1071986461673111660) (lf 9463472261)) (node (lf 99517413499043) (lf 1080971123422527516) (lf 8781388850795878055956) (lf 99517413499043)) (node (lf 4362592303) (lf 837764098355052588) (lf 4362592303) (lf 4362592303)) (node (lf 16443547813) (lf 963864884700430380) (lf 16443547813) (lf 16443547813))) (node (node (lf 81605370723245044522893318) (lf 3359035) (lf 120955406614536) (lf 81605370723245044522893318)) (node (lf 103915460010125) (lf 1035935128222482476) (lf 8707655920994969059354) (lf 103915460010125)) (node (lf 745551) (lf 711652310450946072) (lf 745551) (lf 745551)) (node (lf 9298240007368015970476) (lf 131948912312392) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546503) (lf 3539303) (lf 8707601870102859120652) (lf 10671546503)) (node (lf 417811) (lf 963875882702389312) (lf 8781650068370359042084) (lf 417811)) (node (lf 51132995624981) (lf 8855211860285916020764) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056518695862450) (lf 9529876494) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832607389) (lf 116561319952468) (lf 8191048001141289992206) (lf 14832607389)) (node (lf 16711622825) (lf 138551552344160) (lf 8707854098070271393852) (lf 16711622825)) (node (lf 68725718605853) (lf 774706003769131038) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 1071955128611618852) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 9597689991) (lf 3277077) (lf 8781280757807751200776) (lf 9597689991)) (node (lf 3154452519) (lf 107212987695134) (lf 8781442893991406600212) (lf 3154452519)) (node (lf 12819226783) (lf 1026916382216585262) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8855301942174068244526) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 3342661) (lf 8707745983091911983112) (lf 9731940489)) (node (lf 97318524477583) (lf 95666840535086) (lf 8707755000186771390490) (lf 97318524477583)) (node (lf 1925315) (lf 810731502253277208) (lf 1925315) (lf 1925315)) (node (lf 132507192058031) (lf 1112467182413004808) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10268876937) (lf 3424627) (lf 8191147079233580695564) (lf 10268876937)) (node (lf 103915996881045) (lf 116561319460936) (lf 122058407919676) (lf 103915996881045)) (node (lf 16443416773) (lf 8412526031313100505116) (lf 16443416773) (lf 16443416773)) (node (lf 16980549861) (lf 78073916481550) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671579279) (lf 139651064135806) (lf 120955809267726) (lf 10671579279)) (node (lf 35738222026805) (lf 1144040758518464614) (lf 8191345269503022563398) (lf 35738222026805)) (node (lf 1135028616360984732) (lf 9297996769550045495326) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 70927023595583) (lf 15839158380) (lf 70927023595583) (lf 70927023595583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 70926889590897) (lf 999902477677985843) (lf 77978150488493595035746308)) (node (lf 12953297049) (lf 1080971123154092056) (lf 8191246159524894654478) (lf 12953297049)) (node (lf 95509714830349899919622172) (lf 810733704497758236) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 70925010329693) (lf 8412553059507934543912) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 756688309946753158) (lf 3227941) (lf 7231790284410349322248) (lf 756688309946753158)) (node (lf 97318121824421) (lf 107213658783784) (lf 8707863083279293595668) (lf 97318121824421)) (node (lf 1728707) (lf 116557897007188) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 954862083492184116) (lf 7449960547) (lf 7449960547))) (node (node (lf 46730922074131) (lf 3473751) (lf 6051198665889813790732) (lf 46730922074131)) (node (lf 11216124826914795126824) (lf 1035926879670681652) (lf 6936768495413189017636) (lf 11216124826914795126824)) (node (lf 6375989263) (lf 9298185917435860516888) (lf 6375989263) (lf 6375989263)) (node (lf 16175194289) (lf 1071931486091722760) (lf 16175194289) (lf 16175194289))) (node (node (lf 1286173) (lf 3441023) (lf 8707854071681992327180) (lf 1286173)) (node (lf 1564851) (lf 1035944471856726100) (lf 130857722298476) (lf 1564851)) (node (lf 14363033752) (lf 9298113862040845713436) (lf 14363033752) (lf 14363033752)) (node (lf 2040053) (lf 10335182874) (lf 2040053) (lf 2040053)))) (node (node (node (lf 7158066364012550996100) (lf 3227907) (lf 1062958375723958342) (lf 7158066364012550996100)) (node (lf 55528894275619) (lf 837755301926486044) (lf 8191048004439824875540) (lf 55528894275619)) (node (lf 139101174472861) (lf 86871083057182) (lf 139101174472861) (lf 139101174472861)) (node (lf 64328745918533) (lf 9371729710346070769708) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 6346382602072256233604) (lf 3375413) (lf 693629117995892744) (lf 6346382602072256233604)) (node (lf 59926672416805) (lf 878304193461829676) (lf 103364428267546) (lf 59926672416805)) (node (lf 98531217785703672605851654) (lf 1144039659342381156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429734148749317144620) (lf 9150611983537613340730) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 7822230220957885309074) (lf 3490145) (lf 8117261023746805940236) (lf 7822230220957885309074)) (node (lf 106114751733905) (lf 1080966174479351866) (lf 8781532974780047196196) (lf 106114751733905)) (node (lf 131955221430416) (lf 6641584557038233780252) (lf 131955221430416) (lf 131955221430416)) (node (lf 2056437) (lf 999897532962947084) (lf 2056437) (lf 2056437))) (node (node (lf 12684861595) (lf 107213927612460) (lf 8117234003248553295886) (lf 12684861595)) (node (lf 8120705081) (lf 1144031966183538774) (lf 8707854091473201627184) (lf 8120705081)) (node (lf 14967070931) (lf 9372026939125384740892) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 1071941381091909658) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 130853897240686) (lf 10000375941)) (node (lf 125905692598437) (lf 1135014318951071772) (lf 107762072190996) (lf 125905692598437)) (node (lf 4228341791) (lf 963864887921655852) (lf 4228341791) (lf 4228341791)) (node (lf 9003074083391570215076) (lf 1135001672419639340) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7600842271574581174410) (lf 3522875) (lf 9127854088) (lf 7600842271574581174410)) (node (lf 1062952877965025444) (lf 1116999921515298860) (lf 8117414153830718210074) (lf 1062952877965025444)) (node (lf 876635) (lf 6641584554839210524696) (lf 876635) (lf 876635)) (node (lf 62129856929895) (lf 1144046255204073544) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1253401) (lf 3244397) (lf 103363488743436) (lf 1253401)) (node (lf 1466515) (lf 1026926277485690944) (lf 1071946879858491428) (lf 1466515)) (node (lf 64327135043605) (lf 6862972507520915324956) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 882783596854009870) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730829) (lf 13087408224) (lf 90169483231246) (lf 121508719730829)) (node (lf 11585104751533025091634) (lf 139651063988320) (lf 8707755023276515573828) (lf 11585104751533025091634)) (node (lf 68725718556701) (lf 783713203023888414) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067049149) (lf 12013928496) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 10134610055) (lf 3473689) (lf 6051171642093026263048) (lf 10134610055)) (node (lf 6912598055) (lf 1134993976845107230) (lf 8191201126827155750932) (lf 6912598055)) (node (lf 1581121) (lf 98965710962740) (lf 1581121) (lf 1581121)) (node (lf 16712081639) (lf 1080959575597514798) (lf 16712081639) (lf 16712081639))) (node (node (lf 1187977) (lf 3342663) (lf 8191246156226359771144) (lf 1187977)) (node (lf 855780697969049742) (lf 1116988374428614702) (lf 8781641055673546145818) (lf 855780697969049742)) (node (lf 8634058124478226382986) (lf 837753098406936600) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 9372026984762366017742) (lf 738665109102297096) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10268876937) (lf 3252619) (lf 7231970430594467725324) (lf 10268876937)) (node (lf 9002857885867424759972) (lf 125357412614216) (lf 108864805060676) (lf 9002857885867424759972)) (node (lf 1761367) (lf 837755299040804892) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 806234503185203220) (lf 16443547829) (lf 16443547829))) (node (node (lf 14966579351) (lf 878288798956634136) (lf 9530507278) (lf 14966579351)) (node (lf 33539064504365) (lf 1135039060579942512) (lf 8707863110767084290118) (lf 33539064504365)) (node (lf 53332690001951) (lf 1035914782559698974) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 15972884590) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1335429) (lf 70926889525313) (lf 891820483057057843) (lf 1335429)) (node (lf 86871888822416) (lf 1135014318682636312) (lf 990869991937769486) (lf 86871888822416)) (node (lf 106115557187757) (lf 963856091828633628) (lf 106115557187757) (lf 106115557187757)) (node (lf 1859683) (lf 9371900844932887904296) (lf 1859683) (lf 1859683))) (node (node (lf 221195) (lf 3408169) (lf 8707529810309797806088) (lf 221195)) (node (lf 11342766217) (lf 1080971124227833896) (lf 1071938083765469204) (lf 11342766217)) (node (lf 11953868501719538221060) (lf 117657408634966) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 15906726115) (lf 9150620987438333214772) (lf 15906726115) (lf 15906726115))) (node (node (lf 46732801187861) (lf 3178845) (lf 7231790286609372577804) (lf 46732801187861)) (node (lf 97318524526761) (lf 1116999922052169780) (lf 8191147092427720228900) (lf 97318524526761)) (node (lf 1958095) (lf 6198817663272125448220) (lf 1958095) (lf 1958095)) (node (lf 1974449) (lf 135798813884424) (lf 1974449) (lf 1974449))) (node (node (lf 33537051025421) (lf 3211649) (lf 8781650055176219508748) (lf 33537051025421)) (node (lf 1564823) (lf 1135023667417153620) (lf 8707709976285125509168) (lf 1564823)) (node (lf 1794139) (lf 1035913683048071196) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 1112485875318915098) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 108860242059334) (lf 2483101701)) (node (lf 55528894341157) (lf 107212853280796) (lf 90169885884436) (lf 55528894341157)) (node (lf 139100905906333) (lf 774711504548495400) (lf 139100905906333) (lf 139100905906333)) (node (lf 15906676963) (lf 9297969755648862617644) (lf 15906676963) (lf 15906676963))) (node (node (lf 7527046286980775231620) (lf 3506485) (lf 8117306057544056471560) (lf 7527046286980775231620)) (node (lf 33538124849165) (lf 954857688331354156) (lf 122056126218266) (lf 33538124849165)) (node (lf 963883583311200390) (lf 6862891440528599253016) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104396091621) (lf 9298276008120105762874) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 3391845) (lf 693631317019148300) (lf 1237015)) (node (lf 7084346957107568115856) (lf 1135009370007896122) (lf 8707755005684329529380) (lf 7084346957107568115856)) (node (lf 5839167571) (lf 8486258964412544385052) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 1112519959240359948) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186381) (lf 107214464483380) (lf 666610818766503950) (lf 103914386186381)) (node (lf 12953526453) (lf 126456924258400) (lf 8781713125362212110384) (lf 12953526453)) (node (lf 16846119067) (lf 6641584558137745408030) (lf 16846119067) (lf 16846119067)) (node (lf 68727732019293) (lf 84670985691162) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 13221666949) (lf 3162383) (lf 76974940848136) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 774706006654812190) (lf 129752305074196) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 1080958478233501740) (lf 8523341855) (lf 8523341855)) (node (lf 13208400238163494748198) (lf 9298239971626505338924) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 9731956877) (lf 3375425) (lf 8191147077034557440008) (lf 9731956877)) (node (lf 8707709976289488437388) (lf 1144021519279570988) (lf 7305793443383040573466) (lf 8707709976289488437388)) (node (lf 1794253) (lf 9150341748868272947224) (lf 1794253) (lf 1794253)) (node (lf 69826438291503) (lf 9150621013826612281444) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1261021641035644936) (lf 3211631) (lf 122055186694156) (lf 1261021641035644936)) (node (lf 93089501971846011145191444) (lf 1080969473014235200) (lf 120958090969136) (lf 93089501971846011145191444)) (node (lf 12544308438262509764628) (lf 8412499009715336232988) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8389566517) (lf 990890333842407438) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 126456924602470) (lf 7305649321597894688782) (lf 52228882915351)) (node (lf 105016045559963) (lf 1117018061242564708) (lf 8707854102468317904964) (lf 105016045559963)) (node (lf 12839492372788973043740) (lf 8486313008707584557086) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139104127525053) (lf 13154803780) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 13356032135) (lf 3195163) (lf 7231763262812585050120) (lf 13356032135)) (node (lf 15503515811) (lf 774711504212951080) (lf 8191237155624174780436) (lf 15503515811)) (node (lf 12953575613) (lf 1026922979286351930) (lf 12953575613) (lf 12953575613)) (node (lf 16175112361) (lf 9150620984139798331438) (lf 16175112361) (lf 16175112361))) (node (node (lf 1812111379) (lf 3162443) (lf 8707854069482969071624) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 1144009972192886830) (lf 8781713113267584204826) (lf 8781505959783715618958)) (node (lf 1679501) (lf 8412553050711841521688) (lf 1679501) (lf 1679501)) (node (lf 9372026984762097385646) (lf 16577003528) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1515673) (lf 3449251) (lf 7305793435686459179020) (lf 1515673)) (node (lf 466995) (lf 131954482479176) (lf 130855037943876) (lf 466995)) (node (lf 14967038163) (lf 9297996768450533867548) (lf 14967038163) (lf 14967038163)) (node (lf 1040503) (lf 12013699092) (lf 1040503) (lf 1040503))) (node (node (lf 87421577519247) (lf 783709907374686232) (lf 8191147080333092323342) (lf 87421577519247)) (node (lf 68723570860077) (lf 1135043458626453624) (lf 1062958372301406278) (lf 68723570860077)) (node (lf 69825364418591) (lf 9150611968144450551838) (lf 69825364418591) (lf 69825364418591)) (node (lf 1148553160883421374) (lf 891809487940640816) (lf 1148553160883421374) (lf 1148553160883421374)))))) (node (node (node (node (node (lf 548869) (lf 70927023841345) (lf 1062946277069520944) (lf 548869)) (node (lf 10671595673) (lf 864774700667502616) (lf 8781496933888400261134) (lf 10671595673)) (node (lf 68723839311917) (lf 702645114417414168) (lf 8781713149551467921500) (lf 68723839311917)) (node (lf 140202699579599) (lf 6862972514117985091624) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 9740061028098481635332) (lf 3408159) (lf 8781289765007005958152) (lf 9740061028098481635332)) (node (lf 26940786663433) (lf 837761898996252712) (lf 8707754996888236507156) (lf 26940786663433)) (node (lf 869299194305118384) (lf 1116998270368809024) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 136354878750888) (lf 837768493180338228) (lf 136354878750888) (lf 136354878750888))) (node (node (lf 14161191059) (lf 3342667) (lf 8781713103371979554824) (lf 14161191059)) (node (lf 35737416622121) (lf 878307492533633076) (lf 107763145932836) (lf 35737416622121)) (node (lf 14832738445) (lf 963853889584152600) (lf 14832738445) (lf 14832738445)) (node (lf 70926084202545) (lf 990866690986631176) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 85232590831888008332066826) (lf 3219847) (lf 882782501369053196) (lf 85232590831888008332066826)) (node (lf 319511) (lf 139646433034251) (lf 122060555403356) (lf 319511)) (node (lf 14430036119) (lf 954848888547246108) (lf 14430036119) (lf 14430036119)) (node (lf 2023655) (lf 891794094777851924) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597575) (lf 70926084087873) (lf 1112518863486812228) (lf 1597575)) (node (lf 10699552943005363372067) (lf 756690508633669660) (lf 6051225691885624573972) (lf 10699552943005363372067)) (node (lf 139100906021045) (lf 1134992877669023772) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 9150611973642008690728) (lf 15772459235) (lf 15772459235))) (node (node (lf 1206980094170578948) (lf 3440943) (lf 6493947543058389352456) (lf 1206980094170578948)) (node (lf 12416589993) (lf 1144006673658003496) (lf 7305649328194964455450) (lf 12416589993)) (node (lf 1026932878448541828) (lf 126453501706336) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 1026922976333332538) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 3342685) (lf 8781316788803793485836) (lf 99516339658901)) (node (lf 132504104607919) (lf 864793392365174842) (lf 8191201135623248773156) (lf 132504104607919)) (node (lf 16040845519) (lf 711654509474201628) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 12013633548) (lf 1007715) (lf 1007715))) (node (node (lf 51131384569877) (lf 107212585435160) (lf 5682263785514463297550) (lf 51131384569877)) (node (lf 1515577) (lf 1026938372113596502) (lf 8707746005082144538672) (lf 1515577)) (node (lf 8255168603) (lf 8486529180390187106332) (lf 8255168603) (lf 8255168603)) (node (lf 8255266875) (lf 1112496870435356698) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 1071978769118249054) (lf 2483200005)) (node (lf 88255274414894044026257412) (lf 1026927927893983260) (lf 8117306064141126238228) (lf 88255274414894044026257412)) (node (lf 9298010295745849426076) (lf 1134999474738790440) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676933) (lf 1135001672419442732) (lf 15906676933) (lf 15906676933))) (node (node (lf 9961593097067773902854) (lf 3473719) (lf 103363220307976) (lf 9961593097067773902854)) (node (lf 130304007577765) (lf 107213927219244) (lf 7231916395095520575514) (lf 130304007577765)) (node (lf 180324806475844) (lf 6198817661073102192664) (lf 180324806475844) (lf 180324806475844)) (node (lf 9298240007368016167116) (lf 9372081002112122585152) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14429659287) (lf 3408231) (lf 7305649320498383061004) (lf 14429659287)) (node (lf 434227) (lf 107215269199936) (lf 8781641061171104284708) (lf 434227)) (node (lf 8043744303020015894674) (lf 7822194192156302082076) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 1112473779885522958) (lf 1859795) (lf 1859795))) (node (node (lf 14832345237) (lf 9664815176) (lf 7231817309306648477710) (lf 14832345237)) (node (lf 12953526425) (lf 138546787385355) (lf 882808889648119868) (lf 12953526425)) (node (lf 53332555816989) (lf 6641602572536254922782) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329366109) (lf 1112496871106445348) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 4764803079) (lf 3326223) (lf 8117197971152999383048) (lf 4764803079)) (node (lf 8412526040113757855876) (lf 954870333990141982) (lf 8117360107336654782484) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 95667175882798) (lf 12819325103) (lf 12819325103)) (node (lf 16040911015) (lf 8412553062806469427246) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187983) (lf 3227973) (lf 7305793433487435923464) (lf 1187983)) (node (lf 61026049777679) (lf 107214061240366) (lf 882790197950447642) (lf 61026049777679)) (node (lf 1925327) (lf 9371729699350954491928) (lf 1925327) (lf 1925327)) (node (lf 110621361578709332299202606) (lf 2023475) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10268893333) (lf 3482023) (lf 7231916387398939181068) (lf 10268893333)) (node (lf 103916265447589) (lf 1135014321366990912) (lf 107764756545596) (lf 103916265447589)) (node (lf 14832804037) (lf 6862999529118679597084) (lf 14832804037) (lf 14832804037)) (node (lf 16712114405) (lf 1071955127135223822) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777399830) (lf 138548129915004) (lf 103363622961166) (lf 10551960982613777399830)) (node (lf 1126003273486450842) (lf 1080990367493259366) (lf 8781713136357328388164) (lf 1126003273486450842)) (node (lf 1135028616763703452) (lf 8412553054010376405022) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1139544861982818492) (lf 14765416540) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 286731) (lf 70927023743073) (lf 1112496872717058108) (lf 286731)) (node (lf 12953313433) (lf 107212585041944) (lf 8781532962685419290638) (lf 12953313433)) (node (lf 68723570810909) (lf 756690508969213980) (lf 1071978765695696990) (lf 68723570810909)) (node (lf 1144036915530088606) (lf 6862999535715749363752) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 684626317392527492) (lf 3359011) (lf 81372987424776) (lf 684626317392527492)) (node (lf 10920688686960707141640) (lf 107213658587176) (lf 8707854076080038838292) (lf 10920688686960707141640)) (node (lf 811075) (lf 125353990062152) (lf 811075) (lf 811075)) (node (lf 7449976939) (lf 9297996781644673400884) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3490133) (lf 6936615359831718608908) (lf 7748434236364146507923)) (node (lf 62125695672361) (lf 107214464090164) (lf 129753378816036) (lf 62125695672361)) (node (lf 7449731143) (lf 1134990677303361560) (lf 7449731143) (lf 7449731143)) (node (lf 132507192107185) (lf 1062947927477813256) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043618172539944263818) (lf 3441021) (lf 8781541968785162420236) (lf 8043618172539944263818)) (node (lf 1515687) (lf 116557561462868) (lf 129757271130206) (lf 1515687)) (node (lf 16711868569) (lf 954848889352650780) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 81372450807828) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 1335443) (lf 116061638501487749844697152) (lf 135802840416324) (lf 1335443)) (node (lf 1351717) (lf 878297595318222876) (lf 7231817312605183361044) (lf 1351717)) (node (lf 139101174472885) (lf 783713206245113886) (lf 139101174472885) (lf 139101174472885)) (node (lf 1876069) (lf 6641611587432091074604) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 3260721) (lf 8117261021547782684680) (lf 95117487743109)) (node (lf 1417261) (lf 810742500255236140) (lf 8781388854094412939290) (lf 1417261)) (node (lf 56630687899719) (lf 1035953268285292644) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129722662957) (lf 1116994970223116346) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 117110136348821) (lf 3342687) (lf 6936669403027247153164) (lf 117110136348821)) (node (lf 106114751766673) (lf 102263910301754) (lf 8117450188125295378468) (lf 106114751766673)) (node (lf 16174915729) (lf 9297870667660967264284) (lf 16174915729) (lf 16174915729)) (node (lf 811059) (lf 891811141905858572) (lf 811059) (lf 811059))) (node (node (lf 10478164998020038557708) (lf 92368641548328) (lf 6936642382528994508814) (lf 10478164998020038557708)) (node (lf 8120639541) (lf 1135024763170685014) (lf 8707755012281399296048) (lf 8120639541)) (node (lf 14832853203) (lf 9371972895929856196636) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 999883785980239898) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10000343173) (lf 3326217) (lf 1112519965682810988) (lf 10000343173)) (node (lf 125906229436579) (lf 1116978478823964700) (lf 738671711339446292) (lf 125906229436579)) (node (lf 4362592287) (lf 864785696119324716) (lf 4362592287) (lf 4362592287)) (node (lf 15369543845) (lf 9371909854331165917228) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3391803) (lf 122054918258696) (lf 96217938927759)) (node (lf 130304812884133) (lf 1080958477897957420) (lf 8781442897289941483546) (lf 130304812884133)) (node (lf 876623) (lf 8412426949922274918424) (lf 876623) (lf 876623)) (node (lf 9298226494919463764140) (lf 138546787385416) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14429708439) (lf 3391851) (lf 8781388846397831544844) (lf 14429708439)) (node (lf 1482931) (lf 963877535526600768) (lf 999889285820432420) (lf 1482931)) (node (lf 64327672045637) (lf 9150359765465805717532) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 12013649934) (lf 2007157) (lf 2007157))) (node (node (lf 103914386137229) (lf 117657408987222) (lf 8707556835206096961550) (lf 103914386137229)) (node (lf 9150449853405299277976) (lf 139646433230859) (lf 8781641074365243818044) (lf 9150449853405299277976)) (node (lf 68725987057749) (lf 8412490003615593103390) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852565098911132447113276) (lf 98417297588260) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134560903) (lf 3375385) (lf 630578723212591112) (lf 10134560903)) (node (lf 6912548903) (lf 1080971123556745246) (lf 7231970434992514236436) (lf 6912548903)) (node (lf 17114325167) (lf 1035923581471342638) (lf 17114325167) (lf 17114325167)) (node (lf 16175128805) (lf 95663954657326) (lf 16175128805) (lf 16175128805))) (node (node (lf 1187981) (lf 3162439) (lf 8781532959386884407304) (lf 1187981)) (node (lf 105015240155279) (lf 107214061436974) (lf 8781541976481743814682) (lf 105015240155279)) (node (lf 1925339) (lf 8412526029114077249560) (lf 1925339) (lf 1925339)) (node (lf 140203907735759) (lf 666607515064238088) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12416393365) (lf 3473779) (lf 8707655913298387664908) (lf 12416393365)) (node (lf 134702859460757) (lf 9328918600) (lf 129754989428796) (lf 134702859460757)) (node (lf 14295802005) (lf 8486313007608072929308) (lf 14295802005) (lf 14295802005)) (node (lf 16980549845) (lf 135799216537614) (lf 16980549845) (lf 16980549845))) (node (node (lf 12819095707) (lf 702645114081869848) (lf 122055320911886) (lf 12819095707)) (node (lf 35738222026797) (lf 1117024658312331376) (lf 8707854103567829532742) (lf 35738222026797)) (node (lf 1826911) (lf 954849988864278558) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 16577822828) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1106053) (lf 70926889590881) (lf 1071960072789655603) (lf 1106053)) (node (lf 12953297041) (lf 1116976279800709144) (lf 8707754993589701623822) (lf 12953297041)) (node (lf 95509714816837451367415836) (lf 837755302262030364) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 193520556818524) (lf 8486340035802906968104) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 756688309946753156) (lf 3309861) (lf 7305577260705321746440) (lf 756688309946753156)) (node (lf 11342766245) (lf 1026913083346157608) (lf 8781650059574266019860) (lf 11342766245)) (node (lf 1859779) (lf 1026937272937513044) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 9298122882434240004148) (lf 8255299691) (lf 8255299691))) (node (node (lf 29139004497941) (lf 3490135) (lf 81373255860236) (lf 29139004497941)) (node (lf 11216124835161333678124) (lf 1080962875944468532) (lf 7231916400593078714404) (lf 11216124835161333678124)) (node (lf 7449731087) (lf 9150620972045170425880) (lf 7449731087) (lf 7449731087)) (node (lf 1974509) (lf 74775381041160) (lf 1974509) (lf 1974509))) (node (node (lf 15944730714125) (lf 3473791) (lf 8781641047976964751372) (lf 15944730714125)) (node (lf 1466535) (lf 1117009265149542484) (lf 15838740588) (lf 1466535)) (node (lf 136353804877976) (lf 963856088607408156) (lf 136353804877976) (lf 136353804877976)) (node (lf 16712114361) (lf 12013748250) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1089541) (lf 3252619) (lf 1071965574978715718) (lf 1089541)) (node (lf 29140078370853) (lf 864776899690758172) (lf 8707556838504631844884) (lf 29140078370853)) (node (lf 103915996946589) (lf 1116979578671136798) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930162274341) (lf 6862999537914772619308) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 7526974222789667537028) (lf 3391797) (lf 90169080578056) (lf 7526974222789667537028)) (node (lf 33538393350157) (lf 864785695783780396) (lf 107762474844186) (lf 33538393350157)) (node (lf 98531217821732469624815622) (lf 1135043455203901560) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788193594314407980) (lf 9298185936127558189114) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 7822230218758660702340) (lf 3514795) (lf 8191048000041778364428) (lf 7822230218758660702340)) (node (lf 132504104607913) (lf 1080971125435793466) (lf 882795695508586532) (lf 132504104607913)) (node (lf 131955221430416) (lf 6862945485923151052828) (lf 131955221430416) (lf 131955221430416)) (node (lf 2007267) (lf 1062947927746248716) (lf 2007267) (lf 2007267))) (node (node (lf 14832345243) (lf 95667176431662) (lf 8191020979543525720078) (lf 14832345243)) (node (lf 3825541145) (lf 125353654517856) (lf 8781641067768174051376) (lf 3825541145)) (node (lf 16846151899) (lf 9298275991627431346204) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 1071955127940530202) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074117765) (lf 3260685) (lf 5460866824533992112136) (lf 11074117765)) (node (lf 125906229469349) (lf 1144000076588236828) (lf 108861583835156) (lf 125906229469349)) (node (lf 8523341883) (lf 94567664451628) (lf 8523341883) (lf 8523341883)) (node (lf 1892455) (lf 1144008871808598060) (lf 1892455) (lf 1892455))) (node (node (lf 7600842271574514024582) (lf 3309885) (lf 7231916385199915925512) (lf 7600842271574514024582)) (node (lf 1062946280693858444) (lf 1135001673426501676) (lf 8191201130125690634266) (lf 1062946280693858444)) (node (lf 12175328519692063621130) (lf 6862945483724127797272) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 62129856929839) (lf 1135023662652194900) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 13745439023113) (lf 3260781) (lf 107761535320076) (lf 13745439023113)) (node (lf 1482805) (lf 1026927930309902400) (lf 103365904662576) (lf 1482805)) (node (lf 12544308438262509879364) (lf 7822203199355556839452) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8121131061) (lf 882803942785318926) (lf 8121131061) (lf 8121131061))) (node (node (lf 8117414155484147122316) (lf 125353990381668) (lf 6493992582353198022670) (lf 8117414155484147122316)) (node (lf 94905178124558541550665754) (lf 1035953267949748324) (lf 8781541999571487998020) (lf 94905178124558541550665754)) (node (lf 12839492374438441861204) (lf 6862999530218191224862) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 16577331248) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208351879) (lf 3490073) (lf 78074452492296) (lf 11208351879)) (node (lf 11745435815) (lf 1135014319085289502) (lf 8781496937186935144468) (lf 11745435815)) (node (lf 70922862567473) (lf 1026919680751468596) (lf 70922862567473) (lf 70922862567473)) (node (lf 16175128745) (lf 1116988373153349678) (lf 16175128745) (lf 16175128745))) (node (node (lf 11879456905) (lf 3375433) (lf 8707754990291166740488) (lf 11879456905)) (node (lf 1071961176731410598) (lf 1116999921649516590) (lf 990876589007536154) (lf 1071961176731410598)) (node (lf 1679557) (lf 7822257240352062128152) (lf 1679557) (lf 1679557)) (node (lf 9372026984762366017710) (lf 738665113665699848) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 12416393365) (lf 3375481) (lf 7305757406889440149516) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 126453166161992) (lf 120959433146436) (lf 9002857885867424759956)) (node (lf 52232641470535) (lf 8412553052910864777244) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443416757) (lf 738671710735466516) (lf 16443416757) (lf 16443416757))) (node (node (lf 12819095695) (lf 756688309610414104) (lf 7231916388498450808846) (lf 12819095695)) (node (lf 33539064504349) (lf 1144046256076603504) (lf 8781650087062056714310) (lf 33539064504349)) (node (lf 69825498701855) (lf 1116979577060327454) (lf 69825498701855) (lf 69825498701855)) (node (lf 1148555360443678942) (lf 1048627) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597573) (lf 70926889394241) (lf 891820490371940420) (lf 1597573)) (node (lf 105563720745112) (lf 1143997877564981272) (lf 8707863079980758712334) (lf 105563720745112)) (node (lf 106115557187741) (lf 85771571429404) (lf 106115557187741) (lf 106115557187741)) (node (lf 6913040483) (lf 1026913080728879144) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 3457321) (lf 8781316786604770230280) (lf 1155211)) (node (lf 11879653541) (lf 1116985075893731368) (lf 90170288537626) (lf 11879653541)) (node (lf 11953940559313576148996) (lf 1117010364996714582) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 9298194940028278063156) (lf 16846266603) (lf 16846266603))) (node (node (lf 83417800140907063963435012) (lf 3195229) (lf 7305577262904345001996) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 1135006071473012788) (lf 8707655926492527198244) (lf 132503030849709)) (node (lf 1695887) (lf 6420178592157042720796) (lf 1695887) (lf 1695887)) (node (lf 1007733) (lf 806222408020246540) (lf 1007733) (lf 1007733))) (node (node (lf 51129237069837) (lf 3277185) (lf 999876091680899084) (lf 51129237069837)) (node (lf 2023615) (lf 1144030862913814612) (lf 8781496952580097933360) (lf 2023615)) (node (lf 6376104027) (lf 1080949679992864796) (lf 6376104027) (lf 6376104027)) (node (lf 8389615707) (lf 846761396367941658) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 135802974634054) (lf 4630585349)) (node (lf 88253503491431971867082756) (lf 954848892238331932) (lf 6493992585651732906004) (lf 88253503491431971867082756)) (node (lf 7084401006900703232156) (lf 837761899331797032) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789637) (lf 7084387488397454164012) (lf 15369789637) (lf 15369789637))) (node (node (lf 1171471) (lf 3522869) (lf 8191093033839028895752) (lf 1171471)) (node (lf 59927477723173) (lf 954870334929666092) (lf 129752707727386) (lf 59927477723173)) (node (lf 1035941177349128326) (lf 702645111196188696) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507057823917) (lf 1135012667535917120) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2080579607) (lf 3424613) (lf 90169349013516) (lf 2080579607)) (node (lf 8855234388183685070992) (lf 1135014320964337722) (lf 8781541981979301953572) (lf 8855234388183685070992)) (node (lf 6107619411) (lf 9150341751067296202780) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 98415686975500) (lf 2023651) (lf 2023651))) (node (node (lf 121506572230797) (lf 102264246198330) (lf 6051225688587089690638) (lf 121506572230797)) (node (lf 12416622761) (lf 131950724382816) (lf 7305793462074738245692) (lf 12416622761)) (node (lf 9224371956933029675162) (lf 6862945487022662680606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 11006271524) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 13221798021) (lf 3211535) (lf 6493884492663606050824) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 878296495940796446) (lf 130851816718356) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 1116987275252531244) (lf 12953575611) (lf 12953575611)) (node (lf 16040911075) (lf 9372026947921477763116) (lf 16040911075) (lf 16040911075))) (node (node (lf 9731956873) (lf 3440961) (lf 8707655911099364409352) (lf 9731956873)) (node (lf 1433647) (lf 810743599766863918) (lf 8117450182627737239578) (lf 1433647)) (node (lf 1925325) (lf 6641602569237720039448) (lf 1925325) (lf 1925325)) (node (lf 110621361578709332567834702) (lf 9298276032309361573990) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1261038683667218452) (lf 3260783) (lf 129751768203276) (lf 1261038683667218452)) (node (lf 93091568025198314593337380) (lf 1080971125838446656) (lf 122057602613296) (lf 93091568025198314593337380)) (node (lf 14832804051) (lf 8486285986010308657180) (lf 14832804051) (lf 14832804051)) (node (lf 7852564565) (lf 999877188910473230) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870927) (lf 131951060148336) (lf 8191093037137563779086) (lf 34636696870927)) (node (lf 138001394393243) (lf 1117018065000661092) (lf 8781641078763290329156) (lf 138001394393243)) (node (lf 12839492374438441811996) (lf 9150395795362336374814) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1139548161054703836) (lf 16577495108) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7305658333200028598407) (lf 3277083) (lf 7305550239107557474312) (lf 7305658333200028598407)) (node (lf 11745419399) (lf 878296496611885096) (lf 8707745989688981749780) (lf 11745419399)) (node (lf 12953575601) (lf 1080966174814896186) (lf 12953575601) (lf 12953575601)) (node (lf 16711983273) (lf 9298194936729743179822) (lf 16711983273) (lf 16711983273))) (node (node (lf 5570207763) (lf 3195211) (lf 8781641045777941495816) (lf 5570207763)) (node (lf 1071961176664227982) (lf 1144021519413788718) (lf 1062934183045595162) (lf 1071961176664227982)) (node (lf 14832738501) (lf 8486340027006813945880) (lf 14832738501) (lf 14832738501)) (node (lf 9372022478413690945710) (lf 882780298319126536) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1269787) (lf 3473785) (lf 8117450174931155845132) (lf 1269787)) (node (lf 516153) (lf 136348770959432) (lf 13154385988) (lf 516153)) (node (lf 14430134471) (lf 9371783744745506291740) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 792714901700608020) (lf 974951) (lf 974951))) (node (node (lf 122606218076311) (lf 810731505138958360) (lf 8707655914397899292686) (lf 122606218076311)) (node (lf 68723570860061) (lf 1144050654123114616) (lf 1071965571556163654) (lf 68723570860061)) (node (lf 105785658228184424664186958) (lf 9150620975343705309214) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9408965512754617893054) (lf 891809491229130800) (lf 9408965512754617893054) (lf 9408965512754617893054)))))))
set_option maxRecDepth 524288 in
private def p34262 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x520453e4a8d810a0a24a3f8aab061a276a4fec09f00560064131826108720b624edcae1043227f247dc09f005600645468ae505120c1ca3f8b4504c6098421782d886bb008427484bf09c2006401684a706ba008427484bf09c2006401684a70a66276c5788b77171a2dcc3d488fb15d52e364098aed0dba2eea5bbd3b1098a4ea25b9caa717da2f8c0428a1f0b1e16445d98b9f095e126c9d04af1813e00ac00c8b7304c6098457882d896e7027c16b842514fa2adc042821913f12bc60158019087210bc1308425156d276e2708019005a129c051809f00562ddc5728b7316de276c51d8aeb17121b748b893bd259e4ea431b8197033a4c84936939f06da098a575c78309e213a427087a90fbe1fdc3fc85e503f62ba62c5860c93b7085c5a2881317121ea447dc7df039a1f821aec4e909c20d742998213042e2284264808517062dbc40f8b449143283450d881f140d0d761ae88fb09e213842f48b6f11422f2247dc4f109d2138429985e911f62e0c51d85d326b923ee27084f10bd213a404288a11436294c2c78591041a2ebc5cd860d14ea17442fa93b29143132c26293ab0f824eba265d3a70f824e8a1aec4f109c22a345518a27152617a42e993a3098a4eaa147c7110e2e027c015801913b60d743cc867b0f2a2ba416c82d7045e098c2158439086e0db414784c995122a8c40f8a92851f13c4270802100322bac1368af10126163c2c885e915e60c1c14788a1108623ec2648b83103e2dba264c4c909962e342578bd709362e525c6cba709362e32579c4e1003200b4253802109d212fc5a28b5916aa2d945a88b4d1692173c257849b27a12bc601084e9097e432c8628307168a2d642578b4d0b16163c27884e10146027c2f58af1169228fc18390db20be067c8534af189c2006401684a715e20c1c5a28b55146e281c24d811921292bc686d90d70aa24242575cae115f2207c5764ae989c2006401684a7004213a425f802b04c22fa45728a8115e62bc45558239216e024c2c7859115d62ba4257849b26592fa600c802b04c2027c5f48a7d084a5206a3f82b5283f0acc8af4be9803200ac13084e1005a129c2788be9060e0c0c55b8ac9158a51fc11d8aaf069e0dd42178379085a2b5c2f4941f1452174c874863721f951fe05091d505ca4c425f4c01900560984270802d094e10945f48ac8a83f008400c817501252fa69b093030c6e4d62212c09f28290d764ed8717013e2a7c5f48b7f0d0e2bd4136835d15a60c0c2129415a6064d841609152884b2a7c57a8ad3060609b40158019045e0974147889b108e2334212809f26c2454c5bdc2c326ad1096569836d16f6293c21d8425085a2fec59c8b610f42507a5bdc3eb069e2bd40ca8b7b17f650545b0841b1672506e22987a107ab0d241ea541597f6028c23a8807088a2ffc5d5c7b528352dee1f5809f085e109c5b0941516720d241e99153032e49421aec09f05b20b5c1f5822f04b22c6c1a383ab05222274450883d108622dc47d835f06ba13243ae8763095e2fec5cb8bab087a16345278117142d276e38b86750cde2bd45bd89db17852dee5ee8a9f005600641308ad304720c0c98149db813e00ac00c82d905ae098c215843916c2207c5fd49cf85ae10ac13142fb85f61c444d249c7895e439a4d2c4e909c214c2194c23905190bee05082f9134a0bec3c3828105fe11844e783290cea278a4d2c0a105f22dec19489c685f7028417c82fb134a2fbc3c189df064a273e5ae8bbf103e204c5f98bf708de26be3d487f8934b0ca433d89e285f70c04342868706520c7c19389db003200ac1308021012226bc137877f09c2006401684a713ae270c4d983b104720a3444d82fb0c3e211c4e78945095e197217dc58b0b1e272c4d2849b010a42ea17cc2f907360beaa3ec171038e0892a3dc229050521b64b0886ca8f316cc0c64373869e0dca3f3c7e70e6a1f921f3c3510f5e0f9aa3bc35107c151d60e58059016d51ce23287fa8387015ca1240558386027c02a80b6a8e3160c25e546f813e0b442848057017151b64aa88e792ea239aa35c39b090d15ee3c0857a83a3141c02a81d1016d506602c9418a8d325f446244bf892612faa33c09f00b2140c05c546597fe2f0c4098b60932f0f141e582229153265c4b388a8a8c702840695461862a517e42989871159509604f9424906f02a442a883711ce127aa2ec5db28b7215ca2cc9611245515e24486370096127a13ec27d04f61be2a2ac71b0a6d514e4758897925a225aa28c5b50e99513e23683a4a89b0b94a2154238086508c054544b8a3a512638885348153026405454478e2e1b2aa22c04b05121314033808aa887026c0645441879a0ab2a1fc5790e622444a1ec98d12d523be4c288eea8771c1435a5439871222d4a1bc993118150d603580c8a86713ec38694318a3a14d2a17c851285b261442e416982d20e92a15c98510f550a643e898710bd509e4ac892d10b1509627e80b8a847090c42a889592ea2252a10c51f01a514ee26f84e70a6514e629c84d90a7524d649b8934a83f112c1a483ef07a9507629e8578a83711ac1f443e588d61ed41f254198a06129a379c7850de6505e140866c828f16240a3859a854f187c31c429b854e0a6c1d254158896113473454138c3e196a125c24b04a600d23c6c77b0f1939663bd877f1cb1) (ReplayFast.packedGroup 6 0x1f9c3d486cb0eda1f8a212c9ff08492dfe5df880917a11096a578b2f1526028c52183fb084a2efc5bf8b9f077a4986243846314d6060c95a4b9f94862a4c157802b0052006412e8b0d026208dca544425901220545e88bc928fe1ea45cf8b0c86f713c427084250bca071c1bd4b7f8676274a5a4c82110162fdc1988ada86f70a3c3c584250b2e138427885e30bca0dec5018b49042e2dfc41089b3013e528c16c87d7292a52725bfc4e109e217942f18a03013e2b14a50832f0fae0b625a4c09f291e2d245628bd116a227f441194a504452d2604f802b003220945b28ab70ee21db43eb826305b5280e21a843d29150dee147878b084a165c27084f10bca0dec40589ff291d0dee05184e109e2178c5bf83e70bca1dec1bd8a93171e2f4459783b90eaa27f4535845514062d4418683ef140f11e446f883f12f61e42501c4e109e217944ffc21713a527de0b189bf908626021bdc0a307ce0abc0158019104220941bd87350f522a9c50f8b691682525410b825d29262c8c1fa8a0286f7028c1f382af005600644ff87d7137e2d7435e8261140e0d3c1bd49bf81460f9c157802b0032525410b825d13ee26fc5438a8315362a441fa86bd0236521c54b49bfa92a028c1f39493140626ec1fa89be940749044e5811b137527fe05183e70fc21dc43b68a07042e49844fbc9f713fe2d245015261855e00ac00c825d24c22a1c5418a91152e0fd408d9487847a4902930c9bb137e2d261fa947e940f0abc015801904ba2d245448a07164e2c141bc811b07ea4902212c28f0ad615a493081cd290e1f543ee8425043e5224a47c80b101a2d42a44c28f0f16523ca448bd0a91f0a3c3c5882516d252264fe8598884b0fac147877b005600642178433090611f4240825d084a28a455789f9022e0d1c1d78757291d10961478425294e525c40594891525529e18788211525525e21280a102a60c0ca3f8b1716462b7c7bec6f105f1054e015802113ee2a0c54d8aa7144e1e143fd81170ff2054c37586f105063df41d2526180560064a4b82af24c2525412e94af294e208440b880b29622a8c5418a9b154e1784a5687a9144e1f84a5486bd047a2a5aa58c2af0056006412e94b1292652b498254b1963e520aa57c0a3172b0d445ca54ad814617841f3840b295a28c258fc0a3163e300c1fa846528ee2cf2a56c3fb1601524e157823709922c5ca498b22a9571ea43f054a98146027c92092a3032e450aa53c2af0056006412e8a93141a2cbc586823707ea4904a4181170bc2290a930c0a3245a17841f3821f294e2d449308823101a2efc5e887850f5211c43f0870f0ff1529e410880b104a2da45ae87850f5211c43f092c58e161fe2930c0a3013e2a4c5a88a43165e0c341f79261258a065c8b25497813e525c56294a1245a2d442f08823044a52965df83332935528604f802b0032525419782d305b2098ca4e86bf179220545df432f865e274aa4fc89f12ce25faa4bc4f109c2208440b880b16ca5254a4b81950bd2527ca50832f29470cc44ef54a1959e0cec4d9549f81460f9c015801929321ea43f0949d14fa27e45598acf155e097408b83f70d7a1324920549d813e00ac00c82d30d8a098aa4cc09f17ee526c56d5497a92e5262a4ac34f077a0dda5b2d49516c9526604f94990bc2292c514949b8d820b62a4cc09f0056006456b8bf305a60b6435f8262a92f525c2f08ad706622fcaa4bca4b066228a2a4ac821101620945b48ab716ba1ea436087e0a9271ea451ac6bd0fc1102e20583f5146952463c284650ff1523e1b088b7107a25e43c8548d885e10e4a45cab7104a2b12a44d47f1619521e1f584f109c217a4916843117f652142169482a90b2a4c40b8aa2a90751fca40cb0d102e2c7aa3fc3b90ef60d1c3ab8237283f1e441af939f96e625e2916cb65179220645a84b65902e20945b24bfb958a205c56b4be9805200645ebc56b02712bce3c28af297571d043ef49fd88e227f25d3d22d033e49ca5cfc7710fc521ce4be8872972b117c1f049fd814602840a789fc922b24544a5c96712952e365bb815e92d3211c4b4873096ff13c427081cd0bc92dde4388b73931a22da5b7c7b50ff52d1642388c1071125164c9894490ef00ac01087f90ff61bc4375858510ed2c460af8af5871250dc4374af388ca1ea456487fa94f3028c52b8a7915b62d04578c18307f64ad2575c3b70526058c43ac89f12ce21d20a9c029004216140fa815295cb2e8c5dd84af16dd2b2627884e9041e183254fc66707492a363ba82fa950305ec0494a1796c2209c5e1428f851e1c044d2487785060e92147c4e909c20a3c38e85309087210c43b49fd8c1208124edc351175523ee1a887850f6a1d32450c3950e9913262648239046e2c42264cac904762aba1bccb5504722ada1aec34f06e90bee1a78378851f0bec4d284f109d213840518711051e0d7454f8b7f13c62bd40428a1717860864106821316c251945388a4f060e207c3c28bfb0f521fdc3fc860d08d6163459c8b970bca060c2e892ca86bb1c4438b84e909c219ec33a87950a660d7447d84c915ca2a0457c8aed010a207c4ed44c989e2138404f802b003227f4131826105b210dc21585e909920c1c5a280851142163c2c88af293fb027c16b947f05122a5c5518a7d0d62507a47dc09f11f627f416b8a8d1502)) (q (ReplayFast.packedGroup 6 0x270c14788250992054c1b0884110422d74453858d0f5213c4270809f0056006410985e506f22adc19986c105b20b5c3ef948d0c9a098a453ca8907721ea43c2877b09e213a45a689c30426083451b8a630c1a17d40a187fb089211ac2378b2715c20d240c1826d10ef079c1c4946911112106a478b148993054c0b88361051e289c10a8219041e13241f58421086626a4453817109e213842c685e5108222fc4dd44c982a6083c10a817d06c20a3c27884e10992290c452882115e611943d48a4b0b1a21dc2f287e28993054c10c8361051e1324453caf3113f274c40589ea899352bc0a9820f043208541b08171144e0a3c27884e10b1a17943f388410992274c41089de9083028c5498a911506296c5ac8a868993028c04f802b00321af43608263099252a44f38199034620f60d3913486c3054c147877b245a52144538aa7078e0ee43c287e908ca2abc56b8adf159205ac0b88219041e21dc42083a5069e1d2ca4085730eae1e444bc883d116e0d841978bfb117e104458f4841851e229c5538153245a0f1c232820f10ee08640b88ad715be2a5c3c2948507721dec27884e900560084134828312921ff4306858d154619bc3c8897912fe20f442088b7113e2be4a408361090e0cbc18084c905190d861a383eb06c204744e54af980560064a4a82fb08560982564c4650f0a0f1c0b58af915921fec3fe874512920e9257cc4e1005a00642c684a495bf290c40b8a5295af0a3c916821502a521de3c284f109d21cd439d87fb10ee1832557c28f245a054c27884e1042a17a2551c7510eaa2e6a45fd47f13651f9623587e4908b211445f4a9b868e0d8253ec7850f521fda485c98d1215289e1a7842f077a1dc41bb4a1b86660b5a503c99312ed0dee3bd837a91831bac23782fe908f259c44f431f81420c7c7be47e581460f861a887b507d10dee4bb8790865f027c19882d9013e00ac00c83310d7e098c1694153851e027c015801906f6054c1f08a93141a2b141dc884715be0cbc91688a708ca2a5c1988aed04da1f9416c82d3090e1afc1de82628fcb2f243a8922d0ef60fac2158431083a52045218b2f068e045c229943906c10cbe5628847141a2a4c015802900321ea41978b5110462efc36087e50fbe5234501876d161a290c0988263176e045c11d89e6865f10cc3f387e30ee20cbca4e4847954e2f44404948f108e2efa1f0c15306f60a3c41088171016281c46083e11692289c56d8433293123065518a7d1536211e21986c58d821f9a1f0ca0708ca0a3c40b81530ef6028c1dc86c515ae229c50d8a9715f209b45578b691706058c437884711820e242298b3d06a210741f04b8381460d141a3834929022cf421583e096d302145c14aaf828204fc5d789fd14e91b16503828f1042054c1bd80a3013e00ac00c87a9155e2b3c21994af0fce2e7c3f181d7166a1b143b88a4b04c62f6458b83f704764a8a557ca0708ca1e143d487f906f60a3c3c58aaf17e6165a557ca0708ca1e143d487f902a60dec14789fd16d22abc5f9c76f0e1a1f7a5b4c4650f0a0d3c1de8876955f00a400c8137155e2af638587e6955f028c501842108662af45148ab314ba2abc5acc11d0ba2060c9194a07851e2094405882102a60dec3c5922d156e2d745b486c10f521f943ef843d0ede165c4fe821e82a70a3c0a9948f140e2c565b4882517a1281e1478153245a0dec3d4837915262d444118bbf061a0ee43bd861d161a1dc43f187df07d6109c35e8b2f176e112c3a98a0693ff237c390c97d12f51876200947e86f30a3c91682af014620844128b5d15120de4582947f07d60fd41f38b2686f30ee43d487850ef613c4274834f0ee21f7c35386bd06f22d543a9879112f220f449e86390c3a187c3a68b590dd61fe43fb842588e215f4306415386f60a3c2128153154e2c5440b8721085a27fc5294b15851e054ca42837b084a0faca418aa7085a27fc5214adf828204fc5d189fd14d52a9e5138bd110022f22513c8171016300a4ffc8a7290a289c40b8a9715f2120c4ff4a9781420c9c7be4a278142120c4ff8f7d15d927fe051809f06064d74959819f22a5252601580210dd61bc414148a7914e2efc40b8bf2914f20544108bc88e43521421283eb2905054e147837b084a0fac157802b003210d4217842104ba054c453872128fe2c02453c019005204c44528949101628344538b0c9293287c59188a7822e08dc4f348a59486202c52b47218f0a11943d487f928fe1b4c1dc877b161a208458b86eb0de22c5456f826f0606114c17588a5114e211c41f897712921e44390865a93cf028c04f9247244e067c88a4153803200a4147837b084a10d42178131152620844058aa708ca1ea42408152884b0abc051809f00560064a5784251042205c40589ff13ce2a8c5438aa70fce1ea45cf86bd0fc6075c1308a970ee2289c54183fb047a4a8a4f3c2af084a208440b880b13fe52bc4f38b3d1682119496249e7855e10944108817101627fc0158019290e522423292c514a60fec4f38487077a0974a4082372545279e19d89e6a547028c04f92a2a58b1e143f387a92589522615780a3013e00ac00c8a5718060fec3f386bd04c22f8c11c92a3a64a4a8c0cf9142a90f085c4f5809f0146085c0eb89e7173f00a400c87a90fc61dbc3b8813693ff13cc2708bf717e6) (ReplayFast.packedGroup 6 0xcae1a4845503060caa147c757051d0cae3bd83bb027e21da18ec5830c19051e2af874c825309dc17a402b82a61a0409483eb09d2028c0148021003219dc25f802b0e661ce43a7876f0fb61dc42cd8593028e0c742108433086a04e41ba89fd06562c6c5e1837916710dd627884e9041e1842195c67d043226ec4eb89b3068e08f4147431d8e22054c340802b0ede0c74399877102521f6c3a787350ff20c7423583750692164c4fe859b0cfa0fac1f383390442274c4f18a03065620945aa823d16090f9e0b8831d108211ac1ba834907360f2c05182ad116e08bc1958b1b17860de65cb8a7116b2293a195c479051f1dec1d7941e805700b4279802b02a619f433b862d0d020cac1c983c5051e0c72195c1530d020cac3c28789063a166410c83fa8657008427481530cee12fc33e8681025213c4015801906560de418e8337086609941f382ad07420fec10c82110b36166430885410b110fee44f89e287cf008400c817b01ea023a1bcc02d09e600ac0a9867d0cee18b4147c7110f521fe414788a0865700b4279802b02a619f433b862d0d0204a427884e1069e10bc21d831d0f521d34147870b0fbe157c2f2428f8f5213c42748a7d084a1fe2094c153134a1a040a98129069e0efc3b8837706561ea414787e30ad6166a1bacb39164e2094597432b934a04a40a9834f077e1dc41ba825106ee028c1f3831d066e121c0b88463065604bc2cd432b89d213c430880a314f20de419588a510162b145788a6a86f32ce44058b2e8657028c5698bc314e2293c1fd88a68253054c27484e106f204a218fc46f0df104a60a98129063e0f144bd832b1786203c45f8bfe865725ec0a98129063e0f14015801911be26a4232848706560994460497b82a604a418f83c5005600645f788df08ca121c19588c11386099218fc31f177e2fbc4128b5c863f285c18f882116a1230609480a307ce054c4bd89c313522f0c40788c117fd26a60a984f309d2237c18f88210f0a1ea44d48b509387054c27984e9177e2fbc41288df16ba1e143d489a9878a11943fc8487064219cc37c497b9352138427986cb16722c6c5ee8ad312f62fba4d4c9a910422c5c59a8bd913862b3a4d4c4e109e61b2c5978b0d177e2edc562897b847a0fd43579328863f208c4128bbe8253028c1f381530056006418f87a9099204a4196894904ca26a44e58825165e2c345db897b1589272e00c802b04ca2c9c5828b55156e270e11e83f5260926a600c802b04ca2ce458d8b6117ba2b4c4bdc3ed047a4c124a4c76d146904a60a98129108200ac00c8949073625ec1c682ad0cfa09924bdc09f2935252618f87a90f0a04a427884e10ff225242f28abc92930c7c0a984c90252166c45bc21313c6274c41289c2908305ec2cd44c9878a11941b0c337090d0c7e0948153063a0c7c10a859a863f0c7405183e709e2138401480190bca04e445b831f0fcd0c7642094648253054c051809f0056008400c876f063a17843f187e703ae1ea409484c906c221041e2821711be1af4360833704ca121c1cd808f0559237e5bf882110162fda264c15309d213841bcc6810a610d8605183e709e213a4015801917862ce458d8bff28ca203c1058bef14e2184435e86c10bee2f745698265047a0fd4993431d8ede028c1f3815309e613a427080a1005a00ac00c837909921ea43f187e117d2157c18e8b391636293c1fb88c10d7a1b045ee836115a523065f78a17078a22fe2328487066a278a18ec7850d0219e433f862d0d961d341ca83970ff21be418e82f48993054c27884e90052006426494650b22162c098860b0d0219e446088bf16a220445df44c982a613c4274802d0042132445b85910b1612f430586810cf2230445f8b2f161a290c5068ae507ee045c93848c189d2008401684bd16822c8c52b8bb31712287c5f683f7022e12bc93848bf901e284c5d48b1714962cd408b85f307ee49d245bc3c509e213a40518bc316722c6c5278bff07ee203c5f78337090e118c5388611114f17dc0c192d6899300a400c840a86f300a400c8379081705c409843798ede0de40a9840b0fc61f9c3d4831e8817054c3b78379078a028c1f384c90f521f44452840b114e2cbc5e883f710122efc19b9260914f0f1404f882110162fdc19b848705b2118c53c44c98ede0de40a987e109920c7e452831f08172c344058b22863f028c1f3802b0032102c410880b17ee2d0419b86bd0d820fdca4c8265063e2f8a205c0a307ce00ac00c8b2f17a20fdc404840a8993054c1e284f309d213843c284650ff2121c190870f06561be433986ca86f321043d487e317d20de423ccb0d104a2c121bcc8410f521f8405183e7005600641bc8b2f14862d441f6882308172efc35e86c104ca2edc18f8ac486f3028c1f3802b003220844128b6516ba28dc157840b0d7a2d541b0c265063f08f4a54428f89e213841a7877107820ddc3f18127025a17920a9c36102a60a3c3bd817d02e21324420837915262d441dc8823177e229c18f84790e4a1d3c3aa8757116e2e3c586820d0b1a0bec5358ba3045e113c0a1883f851a0e24a1b889a88f30c7c1dc877b01461e444bd89d3107e084c10688df148629ac227847907d60fc41f38b2e863f0c1c1868aed063e2b1245bc37913a5229e050826904de09b45dd88c115d90de614784c9104a))) (q (q (ReplayFast.packedGroup 6 0xd1c1af4363868e0d8a062c09b0189033604d80cc818f026c06344b3891612ca053c099014d02ae04c80aa815b026405648e186a22cd246ac8e111a9228e47088a2911b2384446487991c221e2480c97d1201223e4be888e91b725f449f483b91b620ea46cc8db11b1226646d889890cf236c43348c9930e2322419c987106516ae49b85aa922f24dc48b490f926e243a441c9371105089e4b382269283259c4a0494f931a25aa34cc98d0d3124f64c6898a925b263449e48cf931a233a41cc993107122164c98884925324b44d048d7925a235a48dc961133d20d64ba883491e725d447948c5930a2312418c985106124164c289288e6325cc398490392e21cc2480c96d0e6123fe4b787308d33253c34c45ab923616aa26bc90309ad23f648084d6919323fc26b48c7920a135a462c8fd09ad0e2646483889123231c1c4488f918a0e22113c891044d20e64478226802b20e400a48339066005241dc83b002920d641a8014906320c400a5489836602dc26e818ca86b144404d9434a90f014c2534a5788b6295a4d7c785135d12a624884a8a8e71e14a395479814651e20c7c0a3031d062e051818a8323028c0c841938146064a261c493098512ee24984ba81af028406b47f78f0a1fda1f4c35107d11ffe3c287fe8ff31e143fc418d814606322a3c4950a8d02ee04f80ba817b027c05e40b5813e02d2252c49109491ff63c287fc821f0d540874377869e0ddaa0bc787282d19b63c3866c8983124c26044bd892612f2316c4970c59128e24884a28957124425544a78922129a116c3530459035605080d481a3028406854218142508205cc09f017102de04f80b68b131e242c440d38a56034aa42c51f15d9074604f81d0a8331244a0c54838a9217924afc6e50c02257c495c961125526ce04c819701fa26cc056548180e651d60b6804f011d51a61d2816f06d604c22d8c8e5109516be2d885ae962b13fc58a431d8a420c72a32c4d909ca1792a24c2ed0749258e49689628c9718fc325874ca87b1fac372409781e6025aa1bc05b04c10326035809b0916212c42f88f10112022c06380c90966050422c826d107d507e02282c10c6e20da9e3c06f278d4b1607592c4a78f01c41d253278d1e1b9241fcad301120edc41f52d7a8da1ad2962c09f0a0e072c02680b6909f236c42752a389fe027ca3a5275811249c62ba81550b29025e0bd82a9012b025400b809680bf124427f856700be1292930c7c90bb5230e0338ad285e30e24398943d1185099e15083a484bf099c00e825e81a7028403b82f101a516be2d7874c85570aac1d248cb87122384465522d9aa2085c721487d930e21f28e5c7650fc1270e24884ff00a6270a643c49109ee1292601c2bb22a92ffe4258853930e214a5fdc49509e92fde15d936e97e7124402f84a697df4f043e093c697db2fb40d081a7234d2fb68da819923950f961a883e497d32d4c5b5880b16c5248e491896111d10f8e1a885bd07c52f8e3d987fa97bb1f2435b4bd9a8be0c6a5e8d45f062d2f0e036804f01192efe59a85e89777322c642880b190d2ede06a86f10c212ece2b585e2975f05ec11148b391b622ca1e3c221043a0f1c2434ba98a821d324b5c96b0e612e8e0128260911724dc4454b9f8c5e1ad25cbc05d1713124427b84aa970715242f54869930e21a25bfc15504452dbe091886b92ea21aa5b4c72112652d9606e8532922725f44894b6181ce2d325aec35107c52d562d685e881b301b402680d901212d4635186a10e992d3627c8532969300c427a4b418fea184259eca25042228e259ac7af07c52cbe24b874c92b318542ed487b86ae0922268c4d1099a25444ac8985125a21ec42c8187000602b24f1c4d1099a278a593c4f928912c8e3f38c60963f15242ee4b1b81ba070a58bc2b9056e463242dc8db10b52c562b385e4923f261c48f4b058b5a184257cc507039616b430885e50bd21fcc579c76f0fc12bc6051810528f12bb6050806d01be0342572c03901512b862678aae95bf1e243c2860a95af07341124ad38072022a567c133085a04da43fc96110fd2b2611782d6957b0aec557ca9301512a9e3e482c303521adca1380aa924b184c4924aa386aa0d4c01a4a93a84e1ada548c289047d22c649688b091bf011446f4a8983e607dc1d24a8784de504a541c041015a509c35a4613925a2562254c05f0951183e30984e50c1d29e627384ef0c1929c637786e909e9298e3c2846b16dd1fee3c287fa94b710a43d787e094af1e743be88030db61fba093c34f024e0f041bb4a4f8112217642e89851091292e0b88224946f0e441c68204920f241c26b4a358792287e2328486940f02a442a808b109b25d44264991940e264250bc85f12a7261c4a94a138d0216621ebc34903060f5a501c34907ad237646e89eb932626424f3c5a903c2061a4f1c0fd030d277e46680a893af217c472c98711c9272e3ee85e89387159c25249bb8e2214c24d9c187135350ac42848df91be029a4bdc56b0bc9237e24e88cd90b6236c47648c191e625d443048bf932623341ea48b981423df245bc97d1171229e08d8a9a914b264c46647938ef61e4a450c19f245d227e014801902e204ca1bcc46106f1210631e874c88f34e7c54d4425822e0fee5c68a9a87cf197c3a6437984ee0c8417a402b805626921bac347051d) (ReplayFast.packedGroup 6 0x1eae3d587ad09e9574e22d87eeaba3005c012826485e70bcc0fb80d4ab9f141c0e585e4ab9b1ea43ef55cb89f214daae4c7570f21571e03c852528c557163ce87eeab871d6c1d98405114d570623786f1135d11ee403845108f556fe37587fcab7b29c43fc548789ee521aaddc43b024d27fe08d815e889f113c40c83b50f1e27fc23d55b98f521feaadbc0f1017556d628c84a3094a19bc00b84beab671c5cad8c4fb0a6125662cf8958aae7026c0f085a92ae6031aad7c0432b5b0b0405455ab88e21ffaad4d49d0cb5569e03580c6ab4b17942f6859d0f76568e46289510d6d56862738a790c1611c43fc559f869620caacec8471175553eaa7941e913b227431c559b81ca07e4111559989de1b2aacbc1b72b2b16cc2f2489d925a2272ac9c4ef0bc956462d98190ab1f05f40b583a4ab1b1eec2f4558ba98e2122ac4c19f0b4a1762ac3c4d728b2175aac2c1b103e2507aa87c6d10d961eaca87550d8b725432ac1c29f058e0d0aac0c83510a955fe29481f901a1226644c895aaafb00e435a957ba84e02a2abcc5a5119155de02080a8aaeb50b4455557390ce241aab0c7752ac1522ea4588c6aae3002c04554af898a00fca57556f856a1a3cab58298a8a7514c121556d909e022aa57d4450c6e52baab5c613118d55a62db84f4aacf012c31b84a0aacb01ac28880c6aac7161c25e556184b20d72065c2e50195557e0398960aabb01cc152544d8a2e5132aadc507037e02daaacc3af0f1d555e31b94c2aaab17a42f2876f0f561d324b0c49312c1554e2f28549093955463da846b0ff124d649a8902aa9f11a40c854e9809253a2aa6d45909ad552e42f895328755526371954792c62192a24c0590a06159c25242998c6e50ea0b9c06d01c2512414c817297870764a0f417382e62f0aa1dc68f28750aae14e82aaaa8b144c462544981a25124a31554387820ddaaa0c49b16ad54fe2d685e4a89311b4a2447b789ea06443db8b5caa7b212c429941caa771294253863f0ad924461278034921b2504486455b8a7a15e42ad890b122154e63b5879906b954de012826291372d1444d8292aa6b016c1ae49e78376279aa99c07d0749278e4f180c6aa6303f4090552f8afa151aa96c0c7285e029aa95c065011154a6a8a80a6854b148c15255278c2a175a284c6650d090b4628482d100ae02f2a92c8cd2919548e053952190da215a260c6690981547e15980a8846b08d4091551d83c225caa89d5132869546e28a81e101955466473887b0941545e098877702652bb60fc852915d95456466849eaa27217c42980a8aa231a7ca87c69d0e9954360f8818caa1703f40cb896aaa1312d4a83c2df0cae1be243dc549093621ec09a55058922140427a55038a2a2a0a329c5010ca55406a51885d010d53b628a94eca9ff08ac330862ca9fb00bc13046538ca62fcaa1bd43706ed53ee2728b14918312d409dc8c1286904d609d801b026953e6159828915ca2ffc56954f7855e02a2a7ac2b315c92fee3eb87d10b5e2fec3a654c583da526a322c5050c8a18f42d785e90bca1f440a34a078512281a387c19729891a6e34d82c70e1d53ce159944517fe2b92a78c85315c953be0d2855111bd533642f886110a6239442694cd15c953b60f080c6a9d71544090408d85320232a74c5510939539e42880aca9cb11ac3da87fe9083191442054e38c72250447f54e189b2537e27386caa9bb252c44854db81a201d41d2470f8e1e1b2aa51c517294553662448067098a20ec476849c8b6316c424e54d78d3e1a742b6c5610ada1d320bcc5a5031105a60bc8168a9ab23b4a69c85b014d5346259849d299f23bc47154cd808a13144618239093d532e38c86490d9553263b787e2829b03f40cd8186829305240a68034a98f50b406354c581fa061aa61c7c10e121aeaa60c631136552fe35485dca97b11d410f54bb8cca12eaa5cc8e30b4a2312a5bc62f094d12ae0238249024618bc2a484aaa96b01cc01a54b38f821c2435b54b18b0612ea5bfc47516fd52be2d8849e95f3149c57c54ad82aa0482a54c4c50939529e4218162a94b140c02c80b6a9470194a264a8784562a1aa50c0f3044552764a78946a93706c4a0f54998aea12e2a4bc59f120d266646a8998a927069402080aca91f06c44f3548d8aa21282a34c05b28d1522e4b186e2a8e303f40c4541f820a0632a0ec039014d504e29186650df12efe2d48972976f01940634b4185762b9259ac16702de0e92543c6410cbe18b211ac23510612a0e032944293cf041409949b3844e22424d0c7b508d62d724cfc2e52869264e0f0896b0012031a4c6c68f05ca1b92152c665097d0a6614c82a50749262e292807901a1261e0328851285a510a138c22711fd09ae138826b062920fe01c883e930b0d445df497d8a562eda46fc09911bd25d604c8a82906f011441b4973808226ca4b8c2b9180525be244941e92db149c5a0496b813a279a4b3c77f150d25862909470927f1dfca09465d8efe197232dc77f0cb51276244849c89431224250449f8912127a1edc34907b50f4e1a483d28af31e042bc49378f0250723c7c77b0f1d1e463bd87908fe31df43f847ef8efa1fba25cc48b09710f661a483d8830b02740c24189813a0622258c48b096112de24584b6896b122c25a4187813a061a065c09b01950d961a3836486bf)) (q (ReplayFast.packedGroup 6 0x1454063556daada23b2b80c51b0a6d551638e85389333167caa247ef856602b237ec4570f4a0f544cc87ee8def1bf427386f6a73f5b649cf9558adff04140c556fd8b0a1832b7dc7fd14c6119422247cd8f421f32b7cc76115355bde0cb819b232924de2fa8936aa871ddc0969542adeb0ee43c756f38f4a0f52b78c56b06ed5bbe390878eaddb053c10256eb8ba64aeab74d42701555b9e2c88130adcb229445a56e3a456067c88c56e1810a0a4ab6fc7510f1d5b76136828cadb71d7454d56d98eae0d7ab6bc3bd2dab1dc41ae56d3916e2a6ab68c7a114055b3e23787fcabff201c3cec79d0fe15076aff941cad9b1e3cb65c7cd127b24f44bc56978a2e5a5aad6c0452b5a2334ab356c988de56e2b44c5a52d1226a405556c78f4a1fc2a9ec03900ca54f404556c5877e1dd412b82fa95d702145754bc99792061ab61caf502c55b0607e8122aa130f0c1bb54958a2254225e4c4cd018d2e3e3bb812f2929294e5298bc90baa2e3ab5fc4f109c21792a91c84d010d2e6e3ee86cc939707344e5411faa46047a529ca530ba2174c5cd4a53947e173c52956bd91ce23f24e9c9d513a600d2a44c1ed0366522405b802309b20342a2fc31728be02b2b5dc5ef01ea1fac65687fd08ca11c45d7492f90ce24bab5cc4770f8a20b2b5bc31507620c5a9e1d3c3056e460ab5ac1d52d415ace021951ead631f6c3a656af8b5a146c30856ad85120acc18d56ab83da06d40c580d507ba0bda080c101027e061ab54c0e72be15a9ea5182e52ae958fe28a963eaaeb55d418a56a180ae5a82b52c4fd01de02da02ac4fd01de0152b51c057059a02e237fc4ed0dfd5a8616680bc930b26140c8437387820dcab4fc52129615a5eb4b9442acaf2a0c1368065018e00e4044813f08b2595ab4ec4ed0069049e3b58126ad370884032815503b2562eac58088ad331fac6494ba3802e2e8ab4bc86512c61b92b4ac517288501ce28c8073097d5a4e0369420ad235184055564990be214caf04ad789062b5a0f5c507037e5922084c10903d60632b47c1c901695a361b6825cad1701e41525689833e061ab43d45b0155194632886430e99257e068946303b20b7c4af559989ba5662b42c3af06c55a0e3e4868f15255a061a48455119559fe137865cacfb016c1b68263005e0d4c11494688cbb187c32e567b88661f9a5a4c0a30b7a0f7c5a4566d8a2259b2b3cc71709f614d2938c855109a214447780670a1e022493884b2acef13ec3ee81cd0d9e17a432886430b5d2ebe07a8bae97e713dc5f956758d1e1a5ca71550980d650b44779509288559ce022849cace3159cb1c566f89ee128aa4ec61f0d26527449f566d91de50b403595eb018e59ae2ba95faacd313e429856678a3214cab32c0670969598e15d80a8a9070654a41566185762b82491c49d1246175aafbc6490d91534e2ed94d3124d1c8e07c85388abb57dc05645598aba1c8c2ac49ff875a27fa49bc143126d05962e7875b0ab905760b2838102b954d627e9648898301f4260553380f654ca281c135020a1dac1e195350265129628184a4ab2b06fcaca565f93262142b2ec5190a361622b2dc9830f21596628e89baacaf0edc5885655833a264ab29c067098a0222a4fc28d293e1e42b28c5830b25593eace8362ac9b01e429284bca977148ca5d564b84c60b525a4cb490321592602680b6aa6f005ca9b56478a3614cab22c02f04c5590e2ba96418a2257aab1fc1e1176d58f60d180a6ac770af4056563989fe128ab1bcc191836126c6105635991a325424d8ca4ac67147c06856318a0e072c05d562f83a604d2b16c7550f1d58ae23887fc9c871dec1dd813f111d3906032958b01152f5e1a7835517ad21fe07e804110fe062271fc079097d38f615b8b7b26c138e671c8e431c7a0fb47204e39ac5638fc1fc8e38ac570fcc2028e36ac530ae415a9304851f0d1c1fb828eac4f17d42ad5625828a08129cec12d2739588e02280a8949f01945279442932750aca16851513255886032806b20c954a60229528ac13052c01a487f90fe215c056539d8eee0bea8b2d60922c94c5616182c126294ca6994939d057a4c7a994c2b705664ca2b0fc065018958760358511019935b66d68d6d07f235dab0dcd4d1a961ab46a8561985760ad415c9142ac2f0aecb0955598eae5562b0ac8a51311584e02289df0939584627784e50f0e1e1437a560f80d6019486c560d80ca022ab05c19d0155582615f9140ac0f01ec25f560580b604c2081c103026120de2448836aa3703f4a8d56039a5e34841fc8d22ac0303f40cc951baa3625aea14896aabff0194a63d4c710a157f615d87050d6d57ee0ec860c81d70134075808eabf30694af095f7a8b61762afac5a50bb517b603584b48bcf179c26e85ecabe711b417b55f18a3e14ca300c7eb0c0157be00d80b695272a4c05655ed836e51e2af5c06b096557a62dc81f10c19579e3e485dc829b16940a648d9924617720fec8d9124d05ce0fe8172abcb07b406855e386d204c2046c0f30119578602081a5014d577e03384b2abbb067caedc045014d52fe24480450aa20694053885110aa215c46288e728b252fc25055d98126163c25e55d786c62ddc0b055d584de0a42a27c67b04c11b463a9878c8d931b2426f86d08f5b16e40c7427b806a2a8c13d83a48e7b1d1439e8281289d) (q (ReplayFast.packedGroup 6 0x3de38c80f701e505ce0c48f4881ef1f7428286cd09ce03da079c7191ef63f9407994d902e6139c7fbc6cd01c20d241a382a91fee0cfc1a182ef0d42238463940f38e320aa407954d989b23f940b98f7b812e3d3220bc045014e216446b8349068e0af40c284170c5e1eec3644173ae725cfc070806d01a2518c23683451f2a3b9c0b98f7aa8a7012ca2954cb85865a0aa50c3ad2bad523628a9572a91300fca6c497d814225f200ac099002951d653e96faa8ab067cb4454378b52547243fc19710fd113e3a8844e931b1c144c64aa781322a9a0c4c2c703112a4601e8a90a73f1444af5539d875e4e7a529c19514a54c5640a96dea5af1d4c3c850318586582a71ec3eb1c79404615d931496f70aec5bd50018e32560a7fec4f72b693fde16394ca9fd31224a7742278696089a41cc34b10713f86024948c9f170ebcb6c4ef381b65222228c4512bfd17b628885ec9787115cb634b9b8eae5a125c7c4fd2b6d2e0e1d795c885e714ac17945b58b6a54ba5b7d2d7093d080e294820308de035a578c5072d692a1e0719692912710b45c746a1885e5b5a252c05909491a6e1e0939c85971dc4add42478d422a1a122c4e70d99025e022848901360d341a58097048a1a6a04bc097008a122404d834d06960d1c12394750a0a1f74165869b055e0b3c054885910a2225c4b1883100d63f84aae8ff10a2e3f4c7df82e50e2e08fc36382850d1a1a1432b86e30e0e3fda34dc2470596025ca3a87dd0d331c5c36442cb8c5e19247df86991fa5091e04d869b09be13bca3a80970fba1c6416586c90c5e224c035824691270114244834d069620c4ac088e3032a2e0c250469b8e32025c165811f28e91a660228ef2823f14145cd40f381e6120c1a14097812e047c1234175a86e097a04bc0971fb205d4022848901360d341a59001056e02a4428883100d63e2c8184413857a3efa08fcfd9023e0114244809b069a0d2c0358511106a560443081950346031c7bd81d915e23e52122c2af015209144284097812e091e7c58fe083131414154871900a2532c324869b04c208a411584e7004a1a1434595d90cd9061602282bd0d3202a204bc0450912026c1a6834b00d620c442894f71fb20114244809b069a0d2c035883510c220c4471889310a2144408f94750a0a025c0c284ef1f2a58f4ac080c71ef606545e141858e3201141a583470d96532c317849f098a091c77a411f823e06747ec416d81f2515208fc34d0692576c428942b132606140c481d90b3a047c18e8fe8823f0d341a495db10a250ac0c4859d030a076442c88d701361224ac0806500d605d41a3901120623c0c282811f1ef605b40e3821f0bd211d43dd8412823f0d341a495db10a250ac0c4859d030a076442c88d7068e2dbc08f854902aa178c3dd841708260adc23a94a11ff926a64d48184a8eb05d47f24f8f8b6606dc2f44b6f808a0d341a38b6f2bb53e2e0ba8f8b1fc903de07b94549f171c5c7c1c5192cd13be607a972e9de7547c159869990b2225cb9d42459062019477c41759f063bcc0ba82451fe2145c022848901360d341a58f8b106a218406381d90d313e2e03194748d333e0c244809b2b02065434c4ef3ae723e0c1228ff10a2e0114244809b069a0d2c7c78f8b2abe3e1c03588352b0221840ca81a9289a031c0ec8ef29f1f3e0cb9c82451fe23e3c30a96baab4f5ce47bd4f83848a3fc428b80450912026c1a6834b1df2019441a97392b0221840ca81a92946031c0ec8ef30e563f4a779cf7f1f0603e424182208e5705c407c821c848b12d4122469981ea087225ac71101ea14e2122d73f2e721b4c022848901360d341a5824500d6144441888352b02214443080a92b4e076425a84c51de63bbca4d84dd2cb112d61a58489069a20cc478883111c620ec39583830e5e127424f84b50b96196c48389470d561a62122cfe101360a94ba197390a3a0114244834d068a0d2c011801700c620c4ac08893032a0914a9987110cca0c7c26f8530854305dcaf1424586960d1c38886650f321a0c344862f050a0f2c15083bf048a04c47b957438f1252ea123c2bd048d5d060d881ef2dfe117c10f547581ea51d2b9fc19f2bba26a40bcc34d069205e2ac0c34d06960114ac095da863f0c7c37a4015869a0d2c1a38041034a0054091573d91c6127a234c041014d02360828191283e11a4027816d02120232b9cc045069a0d1caf085512e715a3602d968caa4b0114a9295e0ae770d2c1a38043048d5ce60d28b6f96de2152a41d6732906576a46fc48911bd0056436801495230d2c1a38a90823f0d341a38041023d57c627c95f085330ad414c57378b5a178ab9ac1b507ba07bc0c5573383e216e40da818cae63249c42d95e0ae5f13e4b33572d8cfa14d2b95c51b2cd15ca607194852be65a4aa4cc65729321832b93c8cd29255c9639088d0ae4701bcb2e8598aa6b03b4a9a5721831a1394068571f8a26522aa2ac4fb28a95c762c194ba965f12545974b658a3e2d92b8dc8ff128218eab8cd4951091193e3278bf2a8631c54a1857178916167c28688c4ae2b18bc25155858b725612b89c5b3036e2c52b88c6472ce15c36280970cae1f167c2ee570d8c8e129ab85c5010c8e128ab84c0ef2c6156562839594a8a7514c24f57078e3a59a2af5c4c52bd552c6a58866f0a615c162c18594ae07) (ReplayFast.packedGroup 6 0x5d3e28a88c4a9771f04b6b4b5190b62b922bfc665054a148ca5d85090d1215fc326879916a20c7ca99574d82e2140c2cd574b804a0074047574989ae5d1ea2c85dcae8b07ec30647db9332561c4a8849b2e7d151e3a187de897b1f543ed85af0e9a157c2bf94650a8e008c25e574381f25512a5cd4b929d15cfe34787030d655cee27c85e8ae731f0c35d558b80ca562a37bc7850ded55c61b69570ae4f109c0c8568d834606a4949558182e2071c2b595812d5551a60829468aae355c4b4657218b5a59b2b8fc7030d1e5bee3e181a315255b7e0228aaeadb318bc44e9732adaf1c0ca6d4f958c6e1c0c7ca56c795ca2ffca95483f8a2e01944288855285a21340639443107e0222abdc0452af55aeea9989608b9b026447588e311da184c462885b0d72173405654cb8352532a312c68b0d12189432a483f827e1164173883ea067214c472948282ef05dc2b8859a828f15a40a34ee3808a178c2f48549032a0e0a36fc77d0efe1b7a3bcc36d1dc50dc63ca83710ae21de25d9c4f91765130e2619032acfb0714b3e56b5832e58bca734ee1836e3b82af3c5510b3e579ab55c56b0bcd238622f842111c109c61a58270ad2705c40e385e7043e1a8409a568f8b36158c2c443cf8f320f3aae4c1710ad65722a1ec1a50f822a4a80bc5a910fd20e626288c28d2f50f404442ed8a1a0bb2310c6211072405a2d3c6970b4e2312b44c76d0ca90d9e1b383ce8b575184b3140ff81fe03f42d55685839a179ab41c2b3267959e61de83a4aceb1e642cc563d85664c3ab05c09d0b525c7a779c0572c15149603c8525097e571c1408b6081b7036c779562f8a260bb2a45c68f2915249649286ba81b7005c00d80db03da06ccb90421b81a2008c09883bd0435582e166968eabff0ae4a8fc09d0b4a547aaf9c7890f0a183aaf5c2b90f921aeaaf1c7bb2bbf15242f3436986d20f3aaecc2ab02d20252aebc8c912b9572e15c917aab93071c09955bb82e207141b68134ab6f1e641d255b58d2a59d2ad3d54306ee1dc42f355a388c2121aac1c7830b315606b6a8134aae7118417b49398d1e2662446c88d127155c60179604aadf1a3c28788c4aabf1a3c28788c8a8a700fca2b8637056a0a244769453109e55c2a1fc54f0a9650faa97c2b92a3f1f247a8551d88ca1ff2083c563020d2f762b58bdca9fb075405d45ab8b56240aa7bc57d0e99041e08385b4845708ac31654efae3a4e0aa6dc68f0d6d53663f987b8a8f7098c0178138a87b04544185433929625fa71fc5251c7d4c564a2837aa02f24ec31c42a7854e24fc4a2893aa02b25a44bb4fd98d1e1c147ec50018c5e1a1a7fbc43704c53f9647586130d752dbe31b8b6e9fb3012c31b82b516dd3f4e1a7835304c53efe34793629f7b1a3435b4fb58eba52827d7c1b9032105160a283a49f3f074c2f24f958d1e2dba233c46705ed2f761b6962e89871494261422d85722f72100c529040208b40c94f7b893617727a8c68f0e0a568a7a6c4892add099e14b82669e83012c31b82991132090a774c66728f53b9e30986b89d871fac7614ee3820a06e4b024ee18b66063a176c09d05d931fe31b82b50d6931ceaaa84f496c3262caf995c6966b26a42f287db0b5d26a62f485e70ad216ba488c25b1221227600d94fc8e5f0d3c1a982648e4b01140cf863d0d93516c056463d8b4a067c2ed44c38f0e1e2403c84c2882f105c0ce81a925e9105e96d819f279d104e0ce81a321150e0e05688cd09390df6b9394e886831e1c261424589b20912194c50f2bbd0bb62d488c485270d3c1a88446812f0d541a88190811b025c7a6851f16c2147c04682af069a0d2c0228489013202a4428883100c6039c1a0408d812e02347a6422d80460342046c0e70a3e0df4ae5870d011a0bb47e9834d06920114194957f01a207640f681f70ffa0e0c11682b7033a26a4054422d811a4054116901705264dca1c1cf9f1f7a3ed47d782b705250df628f80e706520d0606881ed06810ca6176834d06960114244809900c620d442a832885db039c28f8b4d0682039c28f808d03da0bb4068810500ee50ccb55435d8fba13ec0e085b30bd103ce07180f286833e54b9f8fe486530234022822d01510bb6ad38fe48553137427786ce845b3f4c15b8fd8811b02347bd41898a5207e406a4185803e00cc12e408d8e32023208fc77506b9042e54494da811b0234074830106fa0e0c392872f06921a9c085808d01d20d341a4834b008a122404c8fd9082602a462688511062018ca1082ef11c23efc364862f0309042e1178649053e1b2419f82ef11c2313461f8c7d113a0ca2046c0e9011a0aa408f84e72b950236074834101d20d140468499014a0bb41778ee709060d0c0c480a1053601d406884d909c6139c36686cb0fb21f4c31e874d045a042c01a8061038a2cd410d42a985520d06241834085530d14177848303e607b41a1829b1dc65cfc77441898c92400414f86c902e710bc12f40f78a2650f2079c51f2cf1023638c8097031203cc0b9809703123b8407b8f51069a0d141a580450912026415e8185082e02a43178195033a068c42895991e863d0441880630119062638c818885271fac631418981ee03cc070850501020c041be838306920d1c0c482a91fee0cfc1a1869f05de2d7461f8c7318fe0a4ca9c86a11146320464189832629))))) (q (q (q (ReplayFast.packedGroup 6 0x1cd43a08654b04f124c28c84f48f6f51dc5ae81050b7a1edac12c39b071a0ab2ba2c4fd01da591ab82c5830a4205c408389612e0a5a7c2cc85710cc21e643a695330b6e5d12bb2c56b2ec9579607395e4b0471464ad95723838e5c8ac10c7111f055eb645296f2ae4705c4bd696ab28fa087421783bd08c6121aa85d723290d50a6a8594292c7d5d462dc9750b03f13dcb23581d82f60872c0dc4fd2c8d52fe04c859f0a2a52fabf9c7170a7155a626e84912ad254eab91c0f500a6321c2b0817b2ffa0254bf9867f2e455f0e0ec814cade35ee4741c19f2cbd1f2e3d087cb2c2a280a727c3bf2da939361e196f09b9b10341fe8e829b97372c7268dcd0bfa395a6e5ce4f1b9617cc6e94e4f8bea17dc7274e3d87de101c2008e8e90ef38f443b4ebf901a3afa3cbc2b32f851426388850882ef1e5c0bb43718c9a0dc2176c48b05d95a4e2b596929dd30a5c774498d8a2e2632bdac0ef2f6950c627e9430aa9f0414aa756f388ae5bcabe5c5072f95606627c9646ad57071cb5540c98a2203224afc51312bd08d60238234a93b18d4a4e47b781461eda43dc04b10f559de1679676aaab13bcaaa58178f6213d2c0ace752d9e3b6ac09c0f502f601cc04a86770a71604642895dab01f217c42996b2854f153c15354b183665a92a11c5192961002e14480392d66508c42a800b2a4515962b2864ab01b17d49b648c18df61bd416f86571181034e06982f3021555be245956eb01713dc07a964690ef2dec9b7415788b20edc136815710ed60263e09372aad71a3cab5943ab00f50ec50b899eb00b0c7c17a5803a88a1314b8c55fd8d1e57f2c00c4e70d8d5ffe2629494af7b0b04381868f2f795f7e02e97deaffb13dc2994b278a3a2c9abfdc4f92d515fe62a495a48197145c06557f781ba57c20f5c0ed03d516c62d8952a9ffb3e0c2b38ffcafeb13e424985190f5656cc3f057f380a6023abf8c7c10f924dcab41c2bb2d0558f615d963cafdf126c62957ed8f5e0fa2a2ec1a528ba524abf5c043015159ae26e84d92c3a59acb2057e9a58e4e940f091f69fef3fdc13053298de211bc3fc4bab8eda2eac32a5011a0224ca2b12c46d2c495f9e15982bb26895f96bdd82f6af0b52149bd4ebf9002202c75f432186420f14ad154d5808a5e14056548585820aec98b4baf808a53542504aeda6f6459c15a9144864705ec07a80950a720c8c13b8baf0d021c4433b85990b360bf4039854115da52140f98588975f11842368baeaaeb55d4a2157e383c20534a149564afc3022c588952aafbf15bc64357dd89020892bedc5b303761792becc0e32be13ebe2de8faeafaf51f40e397ad0d425aaaaf3c1a72bcd1a5e01d8696afab50b4a2657d3808a122404c85a5118a2144bdc483f90a250b4a51883e88cf01dc23380d4afa31a3c382822caf9f10f43f357cd82e25c12be5c1cb016d50c60789430a4e3152493857c9807202b2b2dc13f2d02596abe3ca9b0356220c45e4b9b822e2e6abe2c35f2b3a0a429cdd39b056e0acc991539ba7360af498b57c3857a4d5a897c05b06da099288dd1792236066c89757c19dc632b2bdfc69d0c595ef63e08aaeaf77518c23680d0af73067c05357b7833a0adc05657b589fa5c020a5c5450296043ab81c0652e055eb60e381712f595ece43e8186af630d441aa81ed0362062abd7c34f06aa102abd6c56b02695e962dc835106aa5e92bd5c7dd2d095ea61a9834f00b6098abd1c2cf2f455e9e0db8ea2af4b07c40c957a386a20d3c3ee81cd088d5e864a588baaf3f3fcc1728f4e8a03140432386c6af3b3c4c1448fccaf3713542ee54b5813e52d2bccd42f2bb552d6026835306aa124ca5a42018b7208021bfc37f07a93ac638587f89d4716cc04b4e9186a20d3c7488ea31d620fb474c4ea386a20d3c1f984051d0d3a461a8834f1d223a8c1fc8ebe9f5f04141ef8faeaf2f006c0c957958eea1d32bc9c7eb2331569e1e095a6af0b5e1442a5791807202245ff95768b6b006c2da578f820a3ebab9fc7c12e7d226644c86b4ac77010cb1d578da60e0b048ab578b956208ec5655789a6ce0af498357879e523c9c1d2578591ce1282bc1c19725a95e06825904f07495dfe3c48596974f2e9c0ce81a924655ac63f58caca15310a40c840e181c255123eac7d52d61424e3f087370d49104e20990a9032e424a9e6c1c50fba5aaa96cd2d9033a06a497952d9a5b2067c9e6577d886e04dabb9c0f92ee55dee0e28a4aa90713e4b90885111c6520ab93c25f113a5c9abbcc1ef07ba3b82bbbc17117b95dd627c85b312f55dce0e2848314955dc613d827f07490bfe1c782feaedf2394bb6c11909395dae0cf8992aed3146429857218a365c8217fc38d05fd2c461db80651506031c1368b10aecf04140d88190aecb16b40e385e4aec7146cad947198e321c8a364c04503521b24baf5761838a120c112575f8f8a2562baec51b0a612c4609f845916215d6e2b594652cd106060c088308c03145c2d481e10c015d663f585feaeaf119437d46898f0e1e0c3445755869e0d4c12e56798e3a3e0aa34c34f2cf13b8e3f48bbb101a204c65446d98db239ca242c1b128d10bbe3dd8ee281cb03940c482ef03f257ccabf80770a521212acdc26f293f0ee4a4f4485ab1e042c242959aaea7172c24e48cda92623347f0575183e20c72abdd57b0d75) (ReplayFast.packedGroup 6 0x2da444e86b11962325c63e88170ea21e841ed898f13121c84452837f2c5922764f58449271118ce05289eb0892047c215842d083610bc1e087830ed605ec2c78219126e18cc17d8483041e11f42549469052e130444e818b1212314cb1b8b6918aa0aec35890db275613146474c55a51e5bdc9794c53a7ba0aec9d1490998a231646268c1118a630b424d818325bd18ce08f842f085a086449b858f13d61124215841b022204ac1b68b891a3e314462a8c5918c231346298c570f0214f43ac83490f42126c0b2932f27ba242431989689a3f047c1b680a50892347c51d4d4389c6136c2984d1f8906047a659c2bb2711325627e80bc9787595c64a8bc31ca932562ea85d31c91306ebf39195056a45225e1c5d11c9513ce6308c4d18be1d443e644f189e65a7201ac4f109d600d25b4cc9b1966126c6484a3bac7a50524f5c11f085a10bc2f3869b0b1a0864107841b1dc211f4216842f147660fca34860f13d528ee216842f0bce1ddc1a78a3b2e75295e3a882ca947708a41d184ef0b5e198c31647cbabe627aa2a1c543186a115463d4543986a32ac6548c7b195a060c3a888010f95043e0a5810f0a86164a4f5c7830f1230cc7d8904913231e7434c4937992a60ea3dbc7b7033e066c89447b7a332065c949479d8dfe1e340c18c1f102e309a3c6cc83102e31ea37fcc35102e30e234ccc251902060c61b461989b613b4367447f80ee0342092c1a52bc254840924449823e10bc215869887af11541eb43fdadde263a1edc3ff0f990a6e5b48618823f0a6c08f83c128d50dce51d8a3d0069077627186fe823f047c0b88a2683a330ecbae411f842a60e46a48463307e1edcaa183c1023e558460d81d11aee34a46d78d911b56366c2fb83731321074660d821530723524231983f0f6e550c0ee81d11afe0f6cc29911b1b410746aa19839042a306c0e881dd8ea61d7c6c941d1aa861edcc1f8d490892118cc1c8215023e44841e0956103ba306c0e88219182e61346128991185107466c78da11aea368c6d2875f0f1a25dc4f58a572b8a367c36e8d9d0cee349c6d08d3903a236921edcdbb309e368c4c88db683bb355c68f8d551aca358c6ae8d5b0ebe17dc402879d132226546b08913126e163c6ac41d18f420d243bd826d07725bd44bb88a513d62d143ce81dd07b5047e10a98391a92118cc1f829b0f6e047c6a181d12a8611fc3af85e707fa2f0c2e7935c978735f46dd984f132236dc9af858f0c1d07463db983903a20854c1f8d432a8611fc5e182b70bce0ff48ad85cf0432309a4c8c80b13212f0ec1c82151785350e60d8d4298074d5c601936e9a874dcc10c8c27185220046124d338606303a60dc3c10ed6444a5e1c2191821047e0e8821530724484c1f829b0f6e2f0c9ab811f2a72306c12b867b1a8a350c69983091a99306e6ae8d4b060a0c0c6d486811a75047e9ab95430782047c6bb8d5d1b5e36b46a58dab060a0c0c40086fd1b5234ec36e86771b4d047e08f825718363516601864926dd306e6a88d471aa635146a78d330eb62004bd689772de92f0e10a98390f6e0f046cc877522250dce3aa875b1b6d0b464f58bc283a308540e842cb860636520e8c2cb04320744ad342cb87820dcc16596d505a21f9a1b9d8391a92118cc1f82150432550c60d821504320f040b8837306ee015c3b580b71876307c61385cf30a2614e40b88051b716146c269404b09f368c69785f71b750ff66ba83fd1b45613660f8c0d0bee30a24c8c78d13222f0ac1cc1951a92118c3db821902e260e4c25c18f3093139426e8532b0730654ad38373306e20f264ac195192a60e2872d0af20ce06748725845a6ae06a40d0912c99470ffc8114c3b89b213743084c33b08a328c61d85f31865328e2fa85f7194535261e08d48a2430f042308d49a24251a213fc46104fe51a21fec3fd1a91611e4058dbaaf0736846d1911b90023692811c81726e5403e1148260974f403c0d49022907b20f488d8ba7034a5e0a88dc83d22353656136949e85371c7414d447f9a8e35cc1fe8d948537611c3ba876b0e660d3c345847f0535611e1e09112b08b32b464e85fd1869610ec208bef26dd61063e287c327b93636161937a9b0f361c6c685cf1b1160fe3c2846528d160f62308787050251a2890c733222705c41bb483db07a20f488981a1224120f60cc883cb07b068c5d34d7f9aea35ec4058d7e9b3336b46bb83fd1a95365e2ea85d3172134c601c96c6992b17542e98c9496bb0b0c3e48d508f6f083c10a8b5d08be1edca0f94768f6f139427587b69a4b34946988d970bfa3692698c5f70bea3662692cd271a4a17cc698563380ee58ca5aec3c108be0ddc39a8b5cb07760e460f85cf183560e66138c9b0ba232aa9e1d3c305720aec8ba56579a9235442e78d46aa7b00fc28a953d1fd2595c053583780ae5a92b2bc855109a2144a169656b06b1f044ac47b789ba1edac18c58312c260c418e58338fd618547685721898a5c82c18c1fb306157ee04d942d118a031c2ce95fab04f19ec2cd54838b5a520a36ac6d52cc951be077946eaa2b16ccc134e6f807e545457248c180d614444604e6b9cd639bc4098e72b0631304a99982fab1e59d2727c2511c9d60b61fb81172df157e63d887f6ab271544afc42498e1a56c2120c4df2b2500161248005048160aeba38956b053)) (q (ReplayFast.packedGroup 6 0xbf413d82a39cd60a8c0428ce719c6204c67242a39c1a38244098e0a81db0a8c7a780731fc61c4413d83950e8a1fe438b839705fa1c04a1a886511620c5c1aa80ed05ae38d471888131ff10d56039874b0732312c6338c6f05ae12bc27e8c692c8e1622151c07305450b2e13797c48547092c37e80512eaa1afc3178f4f0e223fcc7f698071fc509eebcf8fd484971c4433b82850e021d1439d8397072a0e2c1cc867d0d021c5c3fc827b0546092cbc0900920aa3c4c16584870fc2406423b87c31d8e3afc76242cba0120b2c79c8ae510b222c4bcf83148597015c166872e84973f5438087110cee19f4340871704f60d3c1258519097e574403182a3072a1d143fc82850716094c7b28eeb06aa121c1654355859a3c7cbcf946116810b2e7b58f650e8a1cec3f08f5308ee1f0c7488ec710163b12129c2e50a2e55d2125c7010e2219dc33e86810e2e09ec1518397072a0bf41cc835500fe3f54bcf8253137226dc1258c4a84a71c0414287170e2219dc33e868104f60a8c7ea87930d1e0e5c1ca82fd073201fc3a287f92f3e0a1418a88ad10a6254c35b80ef0596094c3ba878d15fa2bfc551478d9002201473b47759e7e2b9478c42cb86a60d3c1328e331c6a00dc40080a91e7d09ee1cb838b055a03d41cb838b055a01cca4383950e8a1fe414282fd07320d441a7878d04f65e0482a8fcd205218dc63e8c77196232d40c583af0eae0b2cb79427b8eea1e4c3ce86371e9609ec7e4479d9eae09ec80f47939eca09ec81a478da0123f0c7fd90050c6e1dd66578c6d0dba32d237fcbff10711bf60288fd28d37187c4a3892d0c7518e623b83168c1350b4a5143d98c5e04921e9d56f10a10f063478ff2877355642e996ca84f701ac28882e52ae9096eb3197eb008a3f12127ce271c3e38ac40586fc83171d1439d839507160d441a783eb0f86121c3f08ec11d360fb475b412b83925292092c0571fa5047e3048471029e1fec3a18588821f116409f8b44806b086401a410d9d5e060c6fb40b5995232ac4008cac806b049408f842b085a0f0401a8ef3016a04ac5464035823e083c01a8639024a0f040b88a8d021e1e242c6842d083610bc1278991085e10ac20d842d09065b14127825b126e0d3c8ad893707d609ec965818b031e043425485bd0ca24ed213dc2bb04f632dc6418c47193630e422a83d307721d54165d7250f2109ee13d878d102e1d443d083d9111e310a13dcc8119321e841ec875b2c2a1f3a12dcc610f3a317a127c9372719043e09283c102e22a3411796c5023e083c01a8639085610b420d842f07d6043a096d0db20be0694848410f821e309c6128c17181e30746068c110ea21dec1dc8349028611543c882cb12ee304c5a2983d04de308a087c10f18f632046418c7918621e342e985f50f6e4bdc3d69404821f043c61a8c2b186e30e437f83b90ba61f32087c18308aa04b413c810f195504b6650810f8f421e4a01ac639024a1dd408f842b085a106c21783eb0782179c34d812d049e096c2c68219041e11f4770810f04f600d4467891084f73b8408785e70abe096c12b8775069e008401387cb28d209ec134822f0c821d343cd8913127a1e4c46d8c27184a303c3a8949e8f27060c3c9493d989a320461f8c8314ae3192489cc2d185630dc6178a5718711e4e1eb88d10e421e4c6548cab18860ee43a887908f27115413c8c41193e32841dc88170f2524462f484e11221242e9ac82bb22ad242602289df0941236e6098d331821233e24a849109b617a42b9489d8f722cba3e5c7850f95223e4688721110f0ee43c847cd8ea20ff43e64729a2b609fe9ae82b3261509ee230827f04f518e6092867b043214e2254c2bb26b911263d9945086ff44c48bf819b223904961bf8591023e120c1bf869b045e04b42a48449023e10ac216841b085e0fac0aa8219113a12a42c6820f0249150e8b987c122dd09e60a185f50a8504961ab812504f232ac6418c39194217d40c184550286150e0f38889110e244c46785790e520f5a13cc5d3194a30d462b8c9d18f632a43a986b1030611543c0814306921e842a18a03307e234413488db111e18e41dc861f188609e46534125984230446138c25183e1ac440b929b024a468a254c9eb089224242548cb326b912a610c84a89213047c216842b06fe1a6c10c889d121112a608f842b18be31642178c6108360fac254490993d6456a44ec05701691e7640b8c568c6718cc6c346d1a32a45fc31b914886ff086408f842d085e24dc1bf4699833644b2279d415056a44fa1bfc11f09061a6410c837f13d61b448ad8ef309e51b4608f820f04320dfc4f5842b085a106c368879d22fe2e24251801b09ba31346088c2d0322060c89a479d98a25fbc62c46d1a94a1b4234cc21913d6112434c811e8da302d405d801b09ba06444844699885a10bc49b93888c6718cc2ea85d11d9d18ce76585d31d9113ce9ae82b526150dfe10c837e824b0104092437f8c66047c215842d083610bc1f5837f1786317c62c8c610953315c40b84a909e50dfe08f842d085e24dc1bf44a9927a1b421bfc9eb06fe12a45c493768953047c20d844913d60dfc9c482c10576083c319842d085e006c0c584a925be1a643ce93e0895312a4241931a8aaf25fc4bc8941121618ec396855686ff18cc08f842d083610bc1f596352c6e) (ReplayFast.packedGroup 6 0x13e40cb9659097a0b140ca8041140e017c032873f0e9230741208c2d289a217c429966325da13149714241832a065c6088a070e921cfc60e864109f25964162804100be08bc1208fa31f4a4b8c972833d907e598a120c195032e304450387490e7e307425e82c509f2019402082410456195c56b885311ca40ccb3196730b5a4bf408c833d05ca293a56bc85f11e251342f692ee848313bc12090330a92217cb09944d05764bf225ec1951822065c27c851918265da407684bd0e6e281c60e82c5008259645ff833d0c8219845cf9607097617942c5858d0d0e099c23e821f03b22edc42f88532cc64afa19ec51718610b160ca819700823044503805f05fa30e461f84f900ca02fc61b8c4101f20b142418ad72c8e08840aa81d92c4a031c19e8861050a548a620d2c7098a4b2261cc22f09f20264b2c8c3f186e30e49638f9b1f323e7496492cf0912307406492cd20661674aaf4c3facf24aca25ec4bd135130e607c84832d362b5a61bc50b0a2214cc07c92c89863145497d4c23af463eca503c197253e30440cb8041032a308c5038c2fae864aca503c0650566281a615c4f92cb1309607c97fc984730946118c2b29f62d3407c92b2985b4b9426292ee98574adc26292b8984713e461187012cd253ec95b94f32571309627c8519169a03e495985190a621c04611c2b305125a9cb2c92c0984328ec5724c1d8fba59dc277973a982f16bc6394c138f121e1c25d4c11834a065c95d4c0dacc650bca26464b8c9659c2005c2b300152ffe2d69830973f139427785af0cc218b401284be96d313eca234b65823a2a6a5b0c11d0ba25f1a1e6c3cb079a166257fd77d02650f161de83c504c52bf680a878e95e71f6416786188fb31f4c3ec8b2e951b167c3e0952694af0a2401e850093ff1eac57949eb84ea1b7449f49df84da232c4c18b829373115450181e71116234a4dbc26d060e0a324c8c47705620c5a4c7c59f0f2526263e089253069261e2a4971492b70aeca1d895112b650b442d944d0002598a4bfc2b526ad24f615a82890f9d24b63d083d69227146c29784f4819f033c7be4911ac7e07842d480fd2f66217a483c5750975236e46d8d831b0a202c6c048db91b636e44098da091b720344128da4911f1824471466b9ce25b3c76a45bf8a2a0b943f586e68ac301f433584be8a030194b06885d2899128e27d864709465c3400c84910e2e535c2b385612ec61404a8287ab0b7d1f3e38296a68f9b0b0457247cb80ce5c6404544a789ee129a3cec7c929a51e4e04d974e8f1b045c0af89bf2ab11dd61dd87512d991d2e1b6805b28f5051623681448e5f0f0c3b581752a711bfe2db860a82d705040b1403582d600d20adc08502b51bf63b595088cdb1dac1e182fa82a30544b04429d885e121a148c13f13fd05a63b0823b2c9e0a42038c01b031901be0b4807100de57620b4c08f01220a740b444d18c5e24221ecc4c52cc90f063478517120d0bf617e8fd486a750bcb8142fd81f203b429c42f78a3e039c29a42cd8a92237a151c6470d0903b6076871d1fa903b638b82a301da3fb415a8fc085471c5c07682a301da0abc1cb839507160d4c1cc834f05ee19f4166826485ef03b41578397072a0e2c1a98399069e0974166c0572f0d0a8e15d8fec81db1c74076425b930e2b92127c5c52add03b638b80ec84970bdc0c440ed81da3fb2100c039098a49c4b0940ed81da039c0768711072e092c5b0824f0402096c7f3809d01da0e54388839705ee2a1c7ea85a51fe63bec7f183d31681096e04e87111faa3ce47978f310a1e122c2d28f510f823cfa100c24f072e1c440768b61072a0bdc54383c104963f541a88efb1fc63c9c7cb8fe71682026410088512e2e3faa127d5f101d9092e27e8b6501d9049601c86ff015103b67ea812501d9062e5729427287504967a78711072e1d2433687170cde195c1258125296a1bf4a438fed0e221c047f982e50a2e1a3c371895d10a6254c12d8f2305323caa092cefb072a1d1438887f90e2e092c1cb82fd0e020e2c1cc82a32f0241540928f3915ca2144a1688590c2609ec1e08a832c3e52cc28a81d909a1049682a83950e2e0e641cb838b2f021d143fc866f0cea0d4409294192f3a3f3481486370316093c70a42a380ca0b94129872f062e0a2416640ed9e9e1c44bcf80ed1df60a8c0aa80ed04960e5c1ca871105fa1c0403287170e5e0c5c18a8289059a4154bce84770c9e4064814803f06aa3ce457296c710a21314a16903728865a7c28a904686ab13f407796a2859b528c42f886510a6254c4b18ae5059a3f3c7e58f23131a204c0778c6a859b0b34347898d06aa3cfc5cf812486ab201cb6b42cda0a23cdc23b805726de0b34baa42a381da0d541ca871104960e5c17e827b1df61c5c1ca87450e221fe4380872f062e0c5423a82890e96528c42f885312a60a8c8288fcf28760f643ba474b8e020c5c23a83950e8a1c443fc82a320a91cbe03283950e8a1fe41cb838b073222b44558953285a528cb0f94432f0241540ec84cf0a2a52cc268d0472d5e410a1aac717072a1d1438887f9072e0bf43808f671dd60d5423a827b09a203bc18b8f1f29e222b2268cf650d1e3dac63887eb1ec2591cc0c97a5303613dc61d8f5d1e8a3c7c7ab81d929765f4c0cf84d086ab3bac7b58711072a1d143fc824b072e))) (q (q (ReplayFast.packedGroup 6 0x1afc4a48b55035e0ffc76c8e9d1b62345c6ff8edf0ba618143ae8183022e5f1a1ffc64d0d820ffc1fc8d6e8d834dcc9b787c1102e4b546fa81831b3919366d98e011cfe1e3468c460587ee0fe46d941af9c423844716885d0d8102be19d84650b02132410b832f043208444d093290ff2226c3fd8487074e28d43bf80af035e25243028dbf19ae38647078e070a7709d429d46058efe09bc16a86051d563a346808e69010a0d1c09f84592d851816137877f0c0a3a146748e8f010a04fc3a889f70f21181629d8cfb197a1cb4681453b868e04fc5c1838912ee045c0878d54878b045c1c4cb83137e057a16acdd71bd6348c6658ded081e21e20d7c6d3035e0b546eb8deb1bce348c66589670476251c5b98b9a85ab09bc3bf86d305aa3ad47468d011cd2259c1a3813f07890b5636982d51d12259c3a9931485ab1b4c1a382d507110f1622c94dc871309bc3bf86d319fa3384502896708b229c44a6860511960dee0a18cf885ab0d1c137877f170625dc4a2810f12ce399a0d7c77f1b7e335c70c8e0f1c0e1d5c1a38275021e0dea057c4651d6211d419d87e908ca160451a84c9042e086424383a726521fe43fd85ef065e08444d086eb0da606bc29d889b0f0a03b416c82d5015e2be4b3d8247071229c40198b2f0c9a0f121c4c22f04de11541a4877f0bde1e14302844910561d3c3268389115e04fc5a288b506c60d7c08b8d6c915f34546608d0b1a261cb640b840f26e50e26677845506921dfc09f88cb0712253448c888b0cb6079c39681830af235a2415c26f0efe259c4a69681027e050c4158cea913702cc36182d89057259c4a28977128e2dcc11d876106be0fdc5c18cc48a7720ac800853a905734d466a8e131136381229dc2af0e0221749b99357063622bc4bd891b1a7e388c66e882b0306174c29d497b8d8234e466c8e0b113709d4195485d87ee0fe46a089491a751b06157870126e64d5c40b831b115a254c35d936f0d821afc71441af835e34746e18dbd198e20f61fb8878835f20f442e889b1bee33446fe8d2d022e1afc4a483f71c06174c0d796da91371d5c44d8d271be633341fb86bf1292045c9b9936f1bf22a6c3e081af917a220c0d780a505b1226e44d8d29129234bcb01902291370fdc9b9881710f2333c4a48cd290f31d5c08b8479170521766ef8dd91bb634844a48ca31bc120f64b38947128a2dcc4bb883d25ae377a41ec76104760d7c1fb8b831a590a3e3fc86eb0ff61eb42f793290e7220f46ff8dc11bba34ac6fd823b051d20f641e8d3d1c22336c7128117305a04fc5c6483d907a217476e8d111cf61e346d3485d88aa0d2442e8e7d1b62345c13683f7030660b409f8fa12871217611d885d051e330a42ec77b08aa0d2409f828f13be357a41ece631d3a35bc678878d84da0caa39cc7391d1633fc75c8d791c2e3ab409f8757022e1e340af881710e23aec5b987a912920d8c11d8eb28e7326846f44581877a10ac243453b822e1d7420797c689e71e1c14083a488b71bd414086fa889b113413683b11135107e2cd85950f2a53da0ddc1bb2ee90d8627c897a8647528c17285172a910b4642e960c85570b44498417b950e09dcb9440eb85ca4df204ac4f306c1013e0bd80f50e7e025429c80ed009e088c4cb8337302620f49e3808f01d6014419187170e220aac1b0ca3b22bd0c8e0bd80f50e7e025402789970a7203b4c09883d278e023c02880eb04460cdc35384f30d4e03d429c8711055703d429c817b012a013c11183370e7e265c076883d278e03ac047805105ae14ecc2483230cee0d8420f8a130b0a0aaa1b0c17b01ea14e40278223012a265c1b0441f82f60254111821d01da5d2c39f8081083e10b421a8a130ffa1ee433e8681055618b472c813d0b021d343a7845b18b621e439c8e2f1c6e38ec66f82750776596a43cc45d08b238d239ccc09068e0eb40b1886f10f22d144c182750f2238ca22dcdc51b92373c6e98dd11992371c22d89eb069209d41d694dc809f03d429c817b012a013c5094073980621dc15c9152809f03d40bd873f012a14e4076804f0e72053c155814f03f6162433b807289e728ec279406f8d1e4e12027c14f01ea14e4076817b012a1cfca8586810b361504b2e8a07169a16242b981fb009e01ba503c0f51df252042b9483db09214e41ce822308ca284c3a385410d02166a3a3c5892cba184239fc7892b05051613b814489a30114b3144bd8a921342100c201032e069408880a5032a12f441e90af01ea3eb47d5817b012a08741128539050a11d4241848108c61c0496593c7011e014495482b317b25aca25ec201032e065485280f509f205ecc0e97d92c8e0254112853908c65bb45094345a85a1a3c462800d2899090607a97f28403065c02081a3032a304412082012ff64712100c4f9067a5fec7a38f45239e1d241009743238508063a087370e8e598c42c861305763d147a384f90c9659648e391d12bfa0804a1d87bb239218bc5cf973a8217042cac797dc867b1f74b9d82c589ca56ca120c19703464ad425e82c5032a065c0208c11140e017c11784f92cb2090439f8ad70e920d147728fb7067a308a56bc7890f063ea47dd85990a220b940aa8a4e8e9326a459a855f0fa91cfe0328c2d289a217c429966318461cfc2628fa7183a4b8a39fcc231f52307497642419822) (ReplayFast.packedGroup 6 0x367405986c3021e22d4564835e821b02bc10881630676119410c8433086210741f585810636044409a816514d633346ec8df9068e0eb43ae83890f42375445a88bd16e6114c452884312f204320b2c33b08ca08642c080af08620c6c09a85490222058c21983eb08aa060c0b28d0f1d322f2c5e3813f06ca220444488d1035607940f383d70a2a167c3d3958686cb0eb4439815e82cb058c0c1833b08ca08642c080af063604441f5892d11a222dc0b28ced0eba5b6c1b283af07fe34320b2c8b702c61e8419d84650b0202bc218811107d610742198211051e04fc4dc85ef2a3a0e24586816487130eb4b6d431b82c602bc21983eb067611942c0831b07120ee41e28e951dae0eb408b875d125a5b9454d43b982c60e240c1833b08ca160405783eb083a10c42198211051e063c10c8d0f0f4224b446988830a761b0c1dc8201247606ac3e09236877302cc0d683b9084914ee506846514e256f4a8e87b10bde13d44dc86070286341a212c0b30d8644e21ffc67b0d02342c11d8cd8878b058c1c48183015e10742188211031e48a419d84650b0202bc1f584310866058c108841d031e0e24b9d813f03060a3c10081171d322c343d0892d1372234c2f7888328e654740d687430e6a1ec43778a710ae65414059913907731f0489e438986360cec2328581015e0fac20e843302c6084410c8a6b199a37646fc8def075a045c3d0875d2db622d445e8b73114a210c4bc83471baa114c086ca0302be05046f8858b0f2204321a3c33b08ca160405783eb083a10c4219816304220a3c1a3431b855e0cec2328581015e0fac20e84310866058c108828f031e08643f4870108ea15242f3831b14d633346ec8df902320eb4b6d88b5114a506c6ea8347a6521ec41bd431b8692060c18d8ced1a1e04742ea923286370464919922b24763dc42ea8e99105a0eb43b189a3153622cc45a831b07fe0c5a147c18f08ca086423a8031003e136c09885e9051e1fe439a88cf068e283c5368a45179a2e4408c81831b2e48ca1a3c34705a90e062e88b590306280408c9232835f060c0d7434789b617a400f80310262063c1c0834714cd0b564f88b3d1466295452083ad0522046c5bb96da851f136c2f4801f006204c40c783490da61bac37882d5051e0e0452489f1167a28cc517877f04ea115409f83ad15ea0a421c0c5d124b2047408c8a00851f0b5400f803102620a3c53b8a2513ea299c3d088cf07121da4539428f803e00c40988347149227c45198a2f14821dfc13a83ad119e0a3c3b9894d127e291a1a3c4db0bd2007c0188131030648a41a396eb14390d1e08b8b2116161e8446783890ed22c7216ac349141e2ef45368b0f148a2f34577813f0efe09d422a83ad022e50e4b6d429b8ec208ecbe241638422058a0b2c52f14e1058e0578433086210741f5833b08ca160414d816502c63a3459d8deb1af63af459c8347075a045cb6d88b505aa1ecc3d8837b1cd2043c75c89132b7d0dee37889132a390b5699487f91cd21bac75c810f8efe043a0b1c165067611940578433086210741f5858105aa19ec3408163070e0e0409f8dd71b7e348c6f18de7022e02140b441638d0219ec232837b1c1e2c0c5808e851d120edc042816310de25144b386d32a3a1fe43d983a78f62244a1bdc3b9074e0dec3b0875d1d6d0e9e1d68d71074e3a9a1dcc3ad1a6e38541d3c117171a5be21bdc3ad04de02140b197c510e208ec5b98d771d6e045cb6d42d58cf61a0433a8e171d523a2c6f48d791d763acc042823b022e04fc7da416585360864057841d1a02059433a8cfe82cb02bc20e833b08ca086414d8d0119f616046748ccb086232f42198d0319ea0fac16a85f519f2162c0b242d5815e107419d846504321604665829b1a0210c42198cf507d60e9c2c5837b05a90e9e67a8d03197a33ec674816599ee05943408cd682cb04743ae83ab16ca22f433d890f19fa126c0b242d58b1619ec3408cf919fa335c257967f122a15ea14dc33b08ca08640578433086210741f5858105aa1fec99487f90bde1b4c375829b19d232f46818ce119fe33ec1d7881704ea0f141dc429b8ef60fac1dd829b1ace35e4691853b1aa90a6e1dd829b027e0e9a14dc3bb065e3a3c7438751102e174c14d878e821f09d408743ff84da043a1e2c7272ab250cc32d42d5815e107419d84650b020b541d783bb19d10e9e43c8dd685ab02bc1f5841d086210cc19d84650b0211d416a83c51d0e35d46f283a719f50f1614287b3031e1e6c39a874307d60abc38083c51ace35f465e881726ca1dd4aac831b0b82173c2e28979115a35cc5b9885310fa5b6c0559471022244f42b9867d28310f163cd83b9878a33a46818757102e0ee21e2c3891bda3a3c1d3c13f065f1d5c21242d58f361e2c0578433086210741f5833b08ca160416a832f074e359c6be8cbd1a6e1d5c40b813f26ca1e3c9ce89810512529a1d3c3a719d2340c3ab88170ba65b321d3c13f078a3a3c1c4c8170ba61dd2197c0af0862107419d84650b023a1c6ba8cfb022e04fc1c441af827e26e2057c33b08ca13242c0832f015e1ecc3d887a90e6a085c10c8a350a5e14b40d7428f827e5a020d7c4f50062007c09888cf0b3502be19d84650b02132410b82190422268424383a7146a11d43fd93290ff217bc3d686eb113602bc39c828f0c5e)) (q (ReplayFast.packedGroup 6 0x214442a942d285621ac387812103b205541ac936507b75964b5493eb133e48421acc0f90906088a185c16d018e12449f081d7009e1244878803909b6029c4d5885101ce03e4a16921126ca528cb2c93ea83af1244817902d09da136c2718195034a067c941830b25cd031e0b680a50a92013c275802709c600c424981d7032a0d6406393f3098a59cc471942d07b61edc97b818d2bca0764ab2921c87b7124c9f9801f006205c4098836d269253cc9b283d181f25d82063c195003e00c424981a5033e031c1fd92f12e8605c4098936506da53cc95840c78a9213b427584db004e138c0188493012e0634af28b4903b2031c94591bd098a55944eb9672818f00c4b99849302e215c43bc8b2f207e41247e88f6f00ce1434a6680c686b3065427684db09c6440478e8f19034a067c85090b5061715c45a48b2e83af05b42a4804f03ae06d42528425059b136c24988df2bb613141ff88512d524ffc304921a83af01140b68549009e136c2718493059a5aa4299853101f203b4aed936510aa0ff447382bb0566128431781d7098a56cc9fe41d79e3a442457990c282db4dcc0b683db09b65aa20b6d373014a152402784ed09d6136c2488495004e138c0188493032a13a42b981d70e9e1dcc3b787770ed257941ac93d921e24f84941921100ce00e428895e12a5a216442881d911ae50b40c9943507a20c2c9f4816d0d8e4d94386944d27d50c2e16187c90a5a10544f484d501f22a9c185936486b34dcc02780450946440478b8f1b21424224297910905865fc429694d516422ff42d185a10c620d6457e452f809e124c87d804509da136c271816d0d8e4d941a3870d2a260b9488544e9832a15240d884e926e6013c24884e321e24f8497380390b4a14b4ad993e88a5b0b0c3e480ad28b61772274d3730a92013c25184a5a20242d4027849321f6136c27196a90a62422438895b30a225f4c885868f2211128e02284db09c6124c46f84c507fe14c49f993ff2b661c04a6593fc87f7080491d43db87960f6c1e583eb09224d941a383fb26fe0ff624983fd243642242628a3c87fb02ac428942d09260ff487d94a327fe0ffe26d965887fb02ac428942d09b6138c4cf8a3d098a14c4388910a87f70f2c07a89aa87b703e44d543cb87d613ac24880310926068c0ce81a907b60f2c1fd818d03b20ff49f093f300d614441ff8425ae864d921ffc045056e531c05443fd806213ac0d1819d03520fec0c8809709b6007cb9d87af0bca1dbc59795c91f250fee00f803125ee572491d43db8352067401384e301ce57945a692f6879713ac26d8031243a46f48e9954f13090f160d1963a877306d41d3c1f10f590e1e2f1812f0bd10dee2cf861512450d9660888a124f50cbeb9885dc86570cac1978e571012394a09dd111232241bc09d939e86c71e0c2c94347a6e60adc9b2432f901e2084730432b9cb6397c4058e50826f04dc57f953884a71294a0c85490c5e24942ee40018e0a0aec12982e5000216aa0a2c3cb02890c6e3d491ca8597304434c916a851f1784a64416995f6206457b415b875a1d8411d836302d222f41c3884302b509e6231846101a9058e3ae823706be56740b14269875a045c3ae840f07f506ae21c8e4e82c70c0cb6e410dada206ac44188d2816712bc87940af88ca027c3d98278813f027c54b8346813f0cec05784650b020fac20e84310866058c108828f01de027c05982190a5e14b4165973b04d204345308a7513e6045c2e992588597605cade426980520064098410d813e058c0c180b3067611942c080af07d61074218843304220a3c0c78219052217442e982cb021a09a43cd8165027e050c682858b1a1109a63fd87f90dd21bbc306858b14a6244a086c211015e10c420e818f0166027c0b1818305220b2c2e984550676119410c843307d616040868d1b1d4204fc1d6811702ca079c38f96d311110436059809f042202bc218841d031e058c0c182910ba6120419d8465043210cc1f5858104d233cc086873504f31c443fc426983060a4416585d308aa0eec09f832b04f20cbc74b82691cc90b2e30a923b040244f2134c78501da09a413a83a51d3e1614adf4291a466080489a41ad8306174c49697c711a6080444181ac821b0ebc3ab883d021a334c2e9881707fa0f6a086c3af107a1d5c3c280ed03062d84148892d07ae34143cd87fb0ff21bbc385810d17521832148c8d10e422e0a0f2c883035608040d64165830626e204fc711013d043612382d6813f0cec2328581015e0fac20e84310866058c108828f043254743fc87b1013e27bc489409f88ca1fe43d8951d0676160405783eb083a10c4219816304220a3c04f8a311225027e19d84650b0202bc21883eb083a10cc0b18211051e54743fc87b102ca0794086809e83cb28b44894165867611942c080af07d61074218843302c608441478a9706f5043e11d8085059504363b0875d0eae36b433d8db6813f0eb423287f90f621e6c39a87432a3a0cec2c080af07d61074218843302c60844147818f04321e140768913005213a400c809f09c2288c09885e9021a21bc45a829106be28fc117857309460b5a086c453117d02ce0578431021a290c1a38d5b0866368c19d84650b0235ac3ae8219197e0fac20e816304220a3c1a480b32a3a0e9c3fc40b3875a349c52186eb14e2) (q (ReplayFast.packedGroup 6 0xb542658b3f179a29dc1c08b9c899712442658d970e124f72210c4eb0ed2233a193c4eb09b612442f4836514aa206c522429d890619342488843053a085c1bf89b4853b0a7400f803108160a7442181ad0906193406384eb09b6125c248849500620c9c210819106fe28ac1b285e5107a16443c1830b1f0a1f52193c843035a120c32680c7064e22b214ec843035a120c06b864d09d61244018842f083610b40c888af06fe0d3c06384db092e124414e8a2b0f0626a41b248af885e210c24180c706da0254456cad910362b1a0d6c0d70c9a13ac2488031035a210c56888b3115e10bc20d819111120db445648b3842e2782457c8b3003e00c409888ae916708644f048af949a2b44421848309d6125c2488495006222bc210819112160d9481290270fa922be42184eb006222b40c6821113c106b61f580d709d600c42158431083a10cc58c8a4d03222cdc5fa875d113622b411f8211043229bc50a8bc1075a06b2456ca4d09d6136c24885e906c9226e063801f006204c409c85910a5d223eb3487e687b700cc00f876d07b52226bc6937a910f0a7c0c2488389da138c40ac4612ead0e3e2719668864308f4999429d95b22b5440a8ad081af136c271853301de035c326829d06620b64019867b003e1a044e740d78e3a193414e87830d020c844218033003e513c33a83c90922222451a95a301ae2ab40ee80ea8643210c07684eb09b6125c248801f004e00c4241832714fe2aec4da821704220864515818d13f6024c0429063214a067c3a490e8853b1934248937b01da031c44d88430642223c241829d064f12441bf429d88fa120424188430c9a031c24b8491003e12540188ad5158e28ac405881715ba2b643c295b90f520a743ea97330fbe0d943b781388643226c421864d018e12441c780d7064e118419095a3077a06144448ad5158e202c44186f115b90e3e44d88430c9a12441c7833b110d220e405881715ba26bc56c438f871e220c23082f49107226c421864d0922220c556871101d5210e26d801f1085226e326801f0662226c45687e705b203bcbe548ad818e136c2718881114302bc299489b89d600c42158431083a10cc0c880c709d6124400f8031059a5cec44d840b06c9226e52a8a51102e2912447c483092210c421a890b15aa2b6440b8ac691135e145764887936a220e8ab8d8d26cd0dfe485937a86cb0d941bf48819102220c5ea88011799220e4058817180922065fe8c01100a2f120d7ca6d148a2cc40d78a0e90f31e3498348718a5e031a42ecbf5163228545268a6f027e09a2421c0bd042e02e241ecad510422b1a415c76f0ae51ede24893068f5b221c5b147a7892e124c37694168f1f060c968478daf1608dc11c8b128ef712449ac477596ce031c3a9cb5f10362d4a3a8d74326b115ee5be867b0af5128e2518b848e731c9c396cc0510262f32393c81f100e2f52390c01f004e2a0238fcbf910262f02387cb6b10162d4a386c3bb25ad1c2e2578b4e8ddf30044038bfc8dd32a844128a948d8711c44d746098c121b065fe88251799182630480c68d7f2d9c34ccb63102e2d4a075d1e901d64d62326c4e32b65182640c881f1789035e01384e328c6084406b438f871e51aa303c7850f522cba302c11b2485179e2648217088d17169cd917522ce0ac48a245938b262a922d5c67f04b9164e5458819154115ee5a38b8110322e12252c7a9094914ee27584db0b22178a20ac41517ea2fc440c8b5e8a5f14bc5e28bcd102a2f02297c52f17ea20845fe452f9036205c5f8450d8f5212945fc880d17e113a6587881316491296252881110463002252cb6b10122d8a251c0851439105620a8b67102a2d8a20ac823103a2ff2206c82317890ffe0cf92d087fb1c44bae43fb89d6136c2f443ef8072293a1edc77104c50f3eaa08b4a87970f2c55c83f5160d0f2e1f783ed15610d661ac8ab5081a2cfa1acc3f507f22b6211fc4db003e02e421880b68023004411f430b93f628ac08b8ab08277563c1e740c789b6138c2998359018e013c26d849301ce03e4077936507960c2c09d9659234904ee8379191098a019c88894a305ca218409d884d24e90f2e02780c706b2039c07c83ff26ca136c27185310e2e011424983db07f6019c2628b6d16e20f2c42588f1011205542ca85752c820ca491243fba4364ff49ff82bb015250bca5143db808a43ec844910922160aec17295128797011427584db10a640ccb3195db0ba250221acc04f092243c426d84e32e864d94b5485332cb256cc90880ef27d64fa48c394a30576075ea178ae4818f109402780c703ae0c2c2a484db09c6124cb2c96a90a6603bc8c8906f234a4444262888f09390c2e01f804920de015485042cd83925a920ebc0c709b61244271918702db03bc29940c78a92007c01880c72b9205b49b982cd084a013c24890f109264f640eb84db056e5f24428942d07b50b36018801f2b9205b49b981d7009e136c24980452e864d941a382cd015a43ec428942d2d524224b2c899f2215075e0ca83ca82db109427581cd2e7605b43ee804f092e125424981d70faa40fc78e9053098a585a0ebc4eb039a5cec0b6804f1d463c647c88201059905b624b8491092a40b481787d4818f152402784db0922124c0b680c727b243c49f0803903ae0c2c0e281b525064b9c2d280fd2bc2) (ReplayFast.packedGroup 6 0x27920e7c0c70c9a070412882d510322c840e7861d15b1070605c864d09d6136c24b8491038208e432a876d0ee6178a11cc1c10172170416a80d70c9a031c24b849516ae08e4076825516ce17845a98b4b0ebe097454586770d022d6c5b1880b16d61e14ae087d515c6095c13a8b07170625dc2ab8945047a24fc55c86d3065a26bc53e82dd2e8a609212ec0d716ae09545b3864d092208e49bd80ed038202e416a8497092a0c4421e825d0faa1e347e343118382035c12a8b6716a6095c583823b0f6d095e06b864d018e1dc4a9c87e116c61ea44058b6a84ab035c063869901ae1934248823926f6031c3e181c101720b5412a8681151509560e68491264654e411d8b068473070405c82d501ae1934063849116be09545b384150d5a4ccc12b8a8b047608e4583832b1571095e06b8605018d095624b8491092a2d4c407882116d62d8c3c2831b1fba1f520e0c2d50066007c0e082550622095c21d843d04c90c4616a81c104aa0fac06b8b570c9a12449bd825d160e1d8418884cb16c5097621d843716ce1ac455c425581ae031c12a8b6704ba1a62188cb57045e00cc00f8b0704c63e2c33b88bb16b6250430f863a84bb095412b81c1017213ac26d8033003e178c3b48e4d085509560e080b90b820b5406b864d018e17845a98b4b04aa2d7c407882116d60c6c5b1425581ae2d5c3af822f0c9a031c12a8b6310162dac2ab87a917061f843b88b0684ab2d5c3af822f0066007c340867504c62d6c37e861f022218ec48685588383035c32680c7038209543b687e116a61ea45b5880f10162d7c33d8b6284ab035c3ba80d716ce031c33d8698838308bc16a80d707d6070421e843704aa2d9c5838a8b0eba0eac1af8b7312f2095c26587ac84af035c3ba41c185aa02e40ea81c101ae1934063849115720c445b3825d04ae2a2c1bf83010eea08bc248937b099619bc3df8b632b362d6a12ecb67018e00cc00f844104ba19fc5b1880113b62daa188c1d5092210ec443837e81730b5406b864d018e00cc00f80b906222d9c3f3843b087a0c8412e82650eda19f433f87df094a2d7a190c0d706222d9c32687e7087a2ae421d8b0709222eac1908b5686231244063864d06220e04c2180d70a6e09445ab8605151608ec11c850c8c0b1a043a9453781ae1a64063450d957210dc5834311818e035c34c80c70c9a12441889843099700cc00f867b0d023fda188c0c701ae1d4a05cc311017110ae340826287034ccc3e0932e864f124424993d50f824f42188c491018e19349bd87c126ed06f604289c681730b5406b864d018e00cc00f81bd06221f9c21d843d064e02e4132876d0cfa14343ef40b98c9a1f9c21e80c7092202e4444842a817319343f3843d018e136c00f80b9070210ae56a8825158d0e0624887b726f60ad40789358864f0c4416a864d0fce10f4019843b07d606f40638491003e09745d5838111120c9c019801f04ba2a141908a98864f136c00f80b909220c343c6832687032b545588a7f076a203441187570f1a2b74568835f2b8222ec5568847136d0c460de86c1018d073e06380d7082a19344f480b18162286a0dec2d5037a073c0938311065710dca9c4311824e031c1888681046d0c46590864d04a22f843b08491154a08ec9978311018e13ac24884e3179a163c30a9331040e1832188c491092a2874188858b0ed215cc5d881110282128ca504311943a124400f8031173a04dc3024251892e12441954127818e0e04019801f024e098c0aecbcd018e209c3408bf4824f08bc063843704a21bf40938aa5022228741d88bcd104e2fd433a84a317d6057443a95d4839f06f432684910066007c56c81cf08562f841308681053e2fd418886af274d10ae06383818cf608de5fa88271799073e0de8ad905aa193424b8491039e08dc195c7670ca9073e24895390cda073c4444237837a2f8456c8321164106f616a864d018e1f9c3b2843b087a0cac11b81bd177210ec5878811087610f4019801f0eca08dc132849106422b44340887914fd0c86248823d260d06f616a864d0fce10ec21e8033003e1d9411b82650fbe1ea42488add164a06f45f286af064108de24b84910caa19fc0c241bd8eca19343ef87a905aa1f9c21d8b25087a2b74019878b018e124400f882917f226749bd8681123e513c554978d046e06f495295f5265d0cae3b2864d0fbe00cc3f3843d08761ea406384db0922007c413881309d22b745fc937b0d02513c554978d061a08dc05c832781e24c5a16ac0d70c9a031c51c82d5064e2944522881f1026295452c87652b990c9e06b8a39064e031a16ac0d71472031c16a8a51064f209452242d581ae28e41fd864d018e125c24a8783148a209c4098a4d14b206b607687d50635035e26d84e301ae06b410b8536835b035c26d84e3035a14da14ec80b17e106b60d6829d09d60844a4d801f0062086409883bd2a2e2e5409982d5064e119407c8486864f0d3c0d6864d09da13ac19387831c9a2cbc3f387b8864f06b406b864d018e124407c82d90ef64f0c19542d5803e5a9214ec1ad01ae1934271888f01ae136c2718537018e035c29781ad0dfa084410c885d006213ac108818d018e007cb528326835b035c23a864d018e13ac26d803107d6120c0d6829d085610c420e84330322226c193823f0422086429785e90842)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9409c80b1032a193427684db0922138c3f387df1692097492a4139823a080c0588195003e00c409b411d8162065406b864d018e13ac26d8491003e00c408e8163032204e43f38439017a0d94128836d11122ae44098ac682730474101876b069e1e0c058819509d6136c24b84950faa39342f2411d8172031c08e8727018e02e4396811d8172035c06380cf96d62d9c4028b528173080c058819501ae193406384eb09b6125c24884950062124c08e80cf16ce02e43b588fb03222ca45a985e91036174c19392df16be060c33a8a65168e2d6c08f870a8173080c0588195003e00c405c8137adce04e205cc0d7023a033c5838b67040602c40ca864d018e125c248849507f6610c22188fb0ed22d2c2ea80b8823b080c05881950c9a031c27584db0922007c3b287a90c0e1f7c1a780ed204a2f5c17e8f850bca1c242c881bc819f080c05881950c9a13ac26d8491003e00c406781370b2217ac09c81ad0162065400f80cf0062080c09b859102722c845ce811d04ad04de09b80b1032a033c00f803102620fec3268491035b06b49bd41bd9632045c50a41ad818e1f040588409092249ec16a8bee826f02c40ca80cf003e00c40988a1d1642045c12b40cf840602c40ca864d018e13ac26d84970922007c24a80270062124c3b588fb032217a409e86810cea06b4067809306ca04cc2c5835f143a2ec45c28aa5037a2faa067c203006202c40ca84eb092a125c3b588fb0322031c09e8675035a136c2f4864d0922007c05e80b706560ccc09981370b16610c06781d2835b02c40ca84eb09b617a4101864d018e124424985910b1e0d7c5d88b9d170a2f345f584af0ba24f4209bc4db0162065400f80bd0592080c195836d016e031c018813d01ae04dc2c580cf043d04f60d68236819f11c4058819509d6136c10185e907860d3c3c1864d018e00cc01386810cea033c14183a5027a0cb41afc81f064e2e945b884af17790cb650e8b85154a2bec136830715d50cae33696a10df905760ae8be88407035c06381270d7e031c093860883a7124459f820314ed049e063812703a60d3c3b8860702ba0d3c3b8860701ae1c3c0634251869e1dc430384db0922007c21c836d017a222456e41d38162065400f803103a604e42b5825086431e143d480ed165d09460588195003e00c409c876f01ae193406387df0f52057438741d38162035c3268491092a074c58383af0eae09443f383eb170625e45b98b6510562d2a128c0c70c9a035c058831104a21c3a188c49101da40945af870905f909463d48785032a13ac26d8b2f0ede17920e9c0c7092e124424a8825101a208c0e9876f0ae605745e087850f5203b40a341d38162193412887e704ae074c16ac0b1032a13ac018825d03220a36b998a6284bb12449bb819b256d095e248925484a302c40ca84eb09b61792101c3f10f1d074e5d0811d1649049e05880d7018e049c5b141c18faa49ba0b1c7710f5e109c3f04127832a13ac26d8491003e00c40ae8bc50f0a1ea410180ed165e1dbc3b885e502722e6458e85d10173047493d40b18c9a031c27584970066007c24a82d501720704058812702c618242f0815d0f0a1ea41288bc5040603b43ea8b2f12920f6c132829f03a5094606382d50172070405881270c1205743d487850bc208bc2e08497092a0ed4412882317822e4407687550faa25240e785570f21074eae782d882c7031c0e081270c9a058c16a4127806602c4128801f024e074c05c82d50cf6098c0e386fc824f074c0e0864d018e049c18d82558e3e209c4088bd4824f0944058822f038202e416a80d7018e00cc00f82550472098c0938671103a14ec5f38b19142a2a742bd826f075210143ae80852f8909560e980b909d6136c1c386fc84a31a0412842398066007c2d5826483a70b5405c80b109c6132cb3440b181720b5405882392a72074c33642398162070416a864d018e058e30480c708761dc4a55815c8163070406380b10c1202c40e080c702c6080c2068bc08407209c4128bf082c7031c0e080b105aa02e40ae87850bc2058c3268497092a03b43ea8203104a2c7411c823b047a1ba456a832d03960b7211cc15d09b6124499183ed1676565c1f24203818e057438895c115de124401389af14fa080c38e80ea82bb05745ea880d178905764128813180102c60e0864d018e02c40ae8239063609443408a9510262aa2128c38f017108e63c180b9092e125427187d502d303b4b34415d81621d9416a80b902c618bc0e0864d018e12440ae87451f8a1f8421e878c82bb1d943c18497092212543ea8b2f06361ebc274823b26460fb45988813168502c60b181c1018e02c459083a90ec20574552823b046e19d45f5826f0c3e18ec4a1884511460d7c23b828c82bb05740e040b18382031c0b481ad018e1934248937b0f86058c35880b905aa08e455880b1137908e6248823b039a4c8a0d6c81f103a2f020b4c1c1018e207c40e8bc10382031c40f86811529058e0e080b901ae193406381ad02c608e41288168847310542c9867d17c220645ef41ad892e12440d69689039f2ee44128bde835b125c24a878304a22ee4413881317b606b45f241638382031c0b1816997c2207c5dc416383820ec416a80d70c9a031c248982904a210549bd81cf17fa1bbc58e87c3265205a40b18ad50162) (ReplayFast.packedGroup 6 0xfb62fb89ac87c3125c24a834f2f290f6e24a8493029e162205cc0b905aa2d9a0d6c2d5035a30121dac5f517690ec68ba87c922fd0eb627795a085070b0c141417b807e594a070c0e102f50eae3b18b6487530eb445342a38e2e0a8a1c7c78508910e262038dcc84bb16b412e42578082095a1c3c045093d0e0632094fe86bf146425f43338a3e5792124c51d04910cb627c953e865703bcc0d43278a461582188c465135d0b563dd8034819300e4064429b807220fa10dc6890afd05be0b7821a85230104b5a40ff869a03fa146c68f29390a0e02096fa84d30104a1e426189be555212ec4f91f3d095e161971e837b144c2d3415b8916557a08ec2b51e81043e01a89e8821b033c05840d78f1a2a64542823d14fd033e4ec89c909362732059c0d7172100d60d680b9018e13ac26d8493021a00d45b58b5310362d7c33a8b5b037a28240678a39043e17a42e9811f169e1a043908a8b168e021405940cf817200d408680c716a6206c5af867b16ae02c4087811d019d043e05c810d006a031c5a9881b16be06f4583810f02b506f633d8b5701621644067415b960e031c40d8b5f0cf62d5c0588a0902b6033e0678b4a82b719ec5ab8491092a1da42b98681168e04445458137810a056a087c0b9006a04340638b5310362d7c33d8b570eb206b45b5867516b613ac26d85e3039a06dc2c883e514121a045a38b29075a2a2c1fc810e806b04340d684eb092a138c2498035073a0e54232846308be06f423e8bd5168629ec308876b0b122c945da83f9301900d6ba1810d0792121c12b801f0062350c01a84310b0204dc218810d084219ec0d680b109b6138c45081c084af13ac26d81cd0bd100d60869743108619ec30c80b1004e138c01a8195042a085c105842d038a034411c8095158e2ac456589fb14be1d7409f8251157e046c2e7849b0922124c3688045015a21444779627236a59049424251892212543b48572806b06b408697430cf618644218251079200cc00f80310926111c3b586810cea1c8413082fb012a00d40998ac7145629fc5668abb13f6162c2e9808501662b0a128c8430062080c11c809515ba0a3412841af83ea5bf2086c0c7021a205c05c8b53018e043440b84eb0066007c0138031046e0654440852f13a61194057821104322b1c536818d141e10441288b3106921e8422a892d035e23442f78e432a3a56fc3788bbd04ea2bba11bc033003e009c0188a45042e274a101c45f077a106c243410d835a02e45b18c0108ca04341de82030b02121c56a884313ca10b4528803109d6106c0c88b3b09b608445e285e914e6174c394818306da0a42101c0b916c6031c101852e821b2c7405c8b63021a103c12b410d81722d8c58e8237021a28641c4811704af294410b89e4821b2f1405c8b63035a300427584db003e00c410c820f042a29cc0c68a510bd202dc2e98251167611540c1829102220432128c46507c108de05c8b63035a300423284eb006222d445282371432083c10a8a73031a294449683e1167508de0d68c01092608dc09f814114e6047c5d6423781722d8c58e89e5042e09a452841ad818e1fa40d6888084070cec4f241bd89da13ac1cf845f113906b606381ad037a200c4028bc0837b2fd44078bcc835b19ec0d68be10fd202c4275801f004e138c2498b8509362e7433a86810b22162c5e68beb154a024c2518bb10c1617cc25790f4835b19ec06388051772031c40287e90efa13ac00f802709c6124c0d68b71172216442c58a0f0d022e943058675152a024c0a08bbd010a0edc257826f2cfe3c0c87a894d0fda232a0d6c0c7100a02c424d8b70819f126c5a340b9818e11d405c87e9019d05ae33d8b85173a126c5f040b9818e02e4304413d91f62cfa05cc0c7017219ec09e40b9818e02e409e4139928a259a05cc0b9180a19d45f58be10162125c24a8681154a2e1424d8b9d0ed223ec59f826f0efe112c1a48591143a0ecc042858b1762050457a816a823b1da40de40b9818e125c249881f027202e40d68a450e7204f437993290cf62ef439a87b517721a045988a9507e60ec41378b71023a1644507808505362c3c0dec3c3025e0ddc26582fa835b02e40de81ac83832e2c5f2849b174106f6063881f09261ce409e8aef023e2e9434080c7027a2a541d8826d060e19d433d8bbd17722dc408e84af0b221974507894d11465b820d6c0b9018e207c09e8aef14da1a0454a8307018e04f439c8497092a19d45de8b710efe04742c88769141e23ec09f808516620d2422641639596126c55f4139818e207c09c860902c6164408e8b7082c704440ca80c7092e007c24a80312a2e04cc2c58739027a283c5098ba511f619d41d98a950f0205045988bbd04de057c1a4844b15e904e605c81950842031c40f8b71018e207c08ec0b1018e04f45c8867b01af126c5dc40b98c12031a058c0c701ae02e405880cf8e72033a058c139023a02e410187830162065406b864d018e13ac26d8497092200cc00f849500621d940b181ad03822cbc3ea87af032206f405e80b703a61a0433d83332c95074e12a8b6b101e2d7a0e0c0ed04aa0c420dec1bd040245d40cc9130837b49bc917819d223906b60b18139023a02e410187830162065406b80c709d6136c24b8491092a17945a98b0f0b2209542018a0f01da045c0e041638406)) (q (ReplayFast.packedGroup 6 0xdb405e8add0e3a025205bc4eb09c6182c3be80b716622d4c5d28a0f152a0d2422b8085076605040b0886f168a09b41378aef0f4e2ef205bc49310262a2c5048b4f016e021487a8675095e2d6a059c0b3022d035e32680c702ca0c6c0ae802d03a61a0433d818501de00cc00f826305b2035c0939304830b19343f3801f0062572437e41658c9a138cb8387e682bb0d443d7815c821b08bc08686a101ad05763c18765165d049e1e58b2906422c0a086c49709225a22059c0b3021a0f3a087c491003e12540188591024d043640981c0815f02bc063810d02ca02bc0d6876d0d7a19f408780c70e3a057411e820307260e7c2438433030908f63f3967b030b10bc0c24165805a03d40b2423b85ca08de022951282cb136c271853102ca02bc0168033003e031c0d6815d0676080c3c38393073e0e8c3438487055a10cc2178264840702bc063815d035a00b410182190b3105960b280af09b6138c29880c7035a05743b780cf086a10bc11f4203818e0794086c29d180204345fc41e5805a13ac24b849509c6124c076833b0faa0844308858907220e7424341cf839e2f541da8a7a839f073c53685f314d1073e2fb85fd1749059608b80af03820ebc063880b016502be6a18785005a13b426d84e301da073c232833b0432031c16a8237047628745fe80af16420ef410183e1090e2cfc3cd8211042e0fac5a48bcd14ee295409f818307ae0594469861503c902be016821905aa03b411d8a1d092e12543ab8b8312f22dcc05788fb0ee62e744d083eb075102be1ab802d015e0b5456c83590bce51fc5524237839e0b540168219015e045c27684db046e1b3c56c8a1d17fa2f84386849b12f22e745b98275164208f45cd821714a909d601680af05aa2b6419d846509d6136c00f83bd11261ddc24380bd012a0db44674237805a073c10c80af01da045c30382750e9e1dc41d788e1046e0bac24d8379066e2b2c5c183bb02360fd423c42eb96162e4c55f823d07ea0dd2147d56728da31fa11bcb2d09362cca0e7c0ed039e08ec05c41cf839e045c0768b57093608dc5a541cf81da045c06386090c0e09d43b681cf09362e444128b9884771db4303423784ea02e20eec0ed051d045e11b80ed03ba08ec08b828f875602e208bc1dd168e2dc408b8b8084772d1c5b88b8b1026031a11bc1dd168e2dc411b8b7c83bb00b426d84e307b6077410c853101da181c3b787650b35077617583db16e2125c019801f092a00c45c5828f01da031c4058b810f061a041e4867b0eca19d43a687af03ba10bc513872f2b921b120eecb2b16ea2a3c26d8033003e2c24131823b03ba10d421987d9157602f404a41dd96f22e2c0168033003e009c01882172b460dcc57381dd07ee1b74995428f97162dc41478b7c85d70f6c5b8802d06020cec192833505fa2df45738a8f04da2384595845307da2e2c40786db0f4a574c45482ea87db181c063876510422e021edc2d517090ebe5cc8b8109362f7a1bcca0b0936284219bc76d0ee22c4a198c4390d890c862008ab484ab1e0cbbf4237904e031a08bc825018d00b601680c6821f125c24886bd0ca900b6016810f138a045c4ea410f821e1d9411b89d483a7074c12a8b5284732c940978ba0846f00b44e2810f104e204c4f0832113d9045e41289e4819f1c5c3f340b7969e17cc5b5402d822e08e401683bd090e00b411c80cf139a550c11b8463043900b611c810f019e27343b782371356045c26d801f016e13b424b8033005a009c2718031137a08fc4e98331073e0e5422f8bfb13820b641fb8c0313690cc611c810f019e27343b78117018e121c1c583c90c0e279440589ec8473043c06789cd0ede045c26d801f046e02dc1f5842f086626f44da823f0fba0254117823906ea279211fc491003e1254018840b0ae5049e0988572822f0c0408782fd047e1dbc30389ed13aa138c1bc833706620c0417e810f047e1dbc30380c7003e08dc24b8033092a00c440589e50f0619ec2c8858b289e1d3437f86a101ae04c44d38127137a26ac08b9248853b0a74407880917890a7614e8bc086f30ebc063837913a90ebe18082fd021e08fc3b7860713d90eae3b2860686f3203c4f0428f901e031a11fc0cf139908de11f823684eb1dbc3034237821e10d40ca80cf139a08dc4f080c7101e0a3c3d489ec847f082c0878435032a033c27584e3139a08dc4d6828f112617843d787a9137a1b144e089ed0c2226d42fb83f526d90436404882117a9033e086810f092e00cc00f8495004e00c406380cf0f0a1ea4232831113a609d44f0823f10421d343b289e484eb1b4c08787a90f0a125c24a80ed0dd61d344ee876d0eca1dc44ec89e5137a259ca198b82847f043c1c582fd06020c3c24384331369033e2a489ed13aa02c4063880b101e27944f0867b019d049e1ed83ec821b152408789b1024e0c444f6810d13c2031c058880913ca19fc067410d8cfa0432093c9b1021e049c0768681018e279413a823f0c0d09d64f6880b13a9049e4d88549021e13b427182750dea19e433980cf024d09d6441810f09da009c27195b9016255fc1bc86f90ce6033a11fc10f0ee21db439983370cee03b4019801f06221324ae086d307d608fc21a84330fb2099404a8acd15622ab45158acb075e09d41d597a1127d0f6e2f785f307b627421f8ca1f0359) (ReplayFast.packedGroup 6 0x67c95945458b9a559a29dd36726f212ac95b4231856e2fda0c3c6372e71048e15d8908818303f404e8123030e08c4060883a8a6f0aec25e80a88a5f2c5c9b782bb22ed14ae4b8887722bd12f642c84bd10a1148e3178bae88af11dc22b450d856e2f440554505889212e227ac2b70082068ca2f44ed834a1f04a49826910ae1354ba344eb838a1f9a274c82b0ede151a21fc2d7087d138e172938a89b7120423e83a489b31fa4b4b44d3836a0882206c48b09250dbe1b7840c899716942cf92ea8993010c3f744bf9d065aca1ffc3ff2782067496f43ff83520ffa25ec8b112c650b400044b1857655da257c2b50576451219ac423066912aeb2a885120610a3e347828e894b15243dd8fe52acd060e1cc839700fe060a251c37f15c9125e0928309046d05462cd81510b3111c6244847129451256245952e82a315040a8449388e2267a23cc479068912460d8821c890b214442b879328b2120e354970e88f326342fd80ca88bb4a2408292ee847f553c11f411783525a1c08b41ef83de0f740c7441f8df2102c54f4069805e107a000c2bb0e0a1a3c172851712b60004a26898d133e032cb5b86e304de59fc034845d29b911c643383c085e31a7434f82f0884f1dc4213444b88e2112c89344718402465c0cd913a88db57e43fb87b302c9117e409831681af167c06b4457856e2f44b11435386a62b92226d63f125e18021a0c3410835063e0da818e884f1ebc21387e288974a440cf9238888f1364c0040d38a56034a1ddc0a5077510ae04e8446883f006c215440f8d46103a115c6430455095612a841e80e71a9c039434581360d12224c781287d111e24494b8851b1dfc146443b8e0e16fa1e0c09b07810f6e0d48b5c829305241024297852e19e41ed4439887206a40d09132887345dc969819f27910d8e8b48363275510de19a9604885b4da49ad82b722b110ae2a2815182a2162217ac81505e910865dd8ee32f82209465c418d83da063220dd5332ac60e921fac3f526e5106623880b0870701141c14415af061046c2998471b6d103e2db94d8881b15c409a43418f120d0217ac45b05ea1bea205c47108da1bea1fad68d2252069c8cc4389881638e41c48e9307ea3a92205c4751c7a38e2204c07d07b5101e23895b8880b069cbaf44038342264a200c19f2cbe57721fdc79723b20adc8eb41678f2e4c6c15b93248207016c1b681c502ce040a1fcc1a9033e47120fec5a5033e15720eec1a708ee1f144ac81fd03b9000e0ae89930006539a1fbc5050d8e12f42f143f3859e0dcc017912e82ef05dc3a6410d83da04321f8c1fb12d90f8626283e087db1a2c33395b687c3525412743dbb00a1be21ebc4c5079f00fcab6849e879712a457243bda81a561497e43bba14a067c87243b5833e42921d7c2bb21890ea61d490c4875718bc89743a9856e431a1cfc1710ef10de63ca868a86e70db40e2960486c706a49ab4359afca518a1a6c2b726cd0d263f988c0867715242ca4337836a0f7c0c7433580365912115c69d045509d6282856b2fb609d2072c30105fa0392198c63f064b07343a443238f0212e2190d4990df10c6e24588c511de1b52185c1a92ebd0bee30685990f2a0e3a178c56d2e150bae3e48b2285ab188c4d9429d844e05644484011808e069c158835b00220ac41ad84aa82bb01ac0ae4275aeca0996b498a372b0109460d9950c849f238ca744243856a0ac49b7417982f23d0a11fc109090908f629385b70d46059211cd54f074908662cf815a84071dfc3c084b083cb149cb088ade83bb0ac41ad87c50831074ebaf9364839f0274abc401f803e305a0e0c01f13fd06b600f89128293007c0a44185803e5dc20a8c01f02a1060e00f8aa282d7007c3d54169803e56f20b2c01f09e9058e557824f10a1058616795f682bb25aca7640138026134c44c8242827b0ae43e48252826f1e1c37b41278332244208bc1a924c1043e5a88926821b06c4b7f40d7abae03da063c34b069a20c205ec777077e0bea05cc1e10a2a067ca9640b7807e1282059c68f0e0a0c8a058c01f17c6605c3fd40af8c5e177404fc5492cdd024e0ef82f0806b00e43e5403380624c5c15c932280630afc4bf402d90a22d02013c78906c5007e058802701720b54013803117fa350c013801f0ed20f243c1802d09d6138c076833b165e06b41f887b5013e56cc10b8275088d00c63c580ae803f007c013803510e1007e01380930062120c00f403185aa2e7401684eb092e12540188a350432085c108968500662f3450e8a55031a29dc2e8811924661e540c1813c806b009c16a816b015d007e016821709d600c4108818d07ca007c10c81330dfa00d42758031031a136c2f18b9d14aa2cfc5e68a7716b22c82049c027035900ce00f8031159d009e057864d005a13ac24b8033003e125427187830eca009c1e480931a8603b419d86810cf602cc3ea81e5042e121c0c2860b06c2118c077821905b2098c0e780950616043492440b3804e350c33d8681005a0cec08b87650c9a136c00f80cf2cf608f421a842f017a043c04a81628127138c3d4860702d21f7a013c7650c9a138c01387a903ba59a43ef4027818e074c06380d702ba1e0c32684db092e007c24a802701da1a0433d87d5022e02cc2a485910b1609440498111016e2dac5f28a21155204dc27482390662))) (q (q (ReplayFast.packedGroup 6 0x18e638d9743017e1024615812d0c721474388859f22b21a5e2628721049d18e6ba1871b0e22147401f80bf2cb2137426f84092312131446097ff1092238c0bd849d02aa15242ca802914c6047c0c9815d226916ee15c8638828700fcb318855109a2144477942d0576019404d8511046e55949cf82e305c2050c01f8489018e23bc15d84c529e60494737961304061a5c14594c08907072cc1b415d898a144401f80fd2c7e07840ae885f2ede562a0dfc4c50a2200fc2448065013656540df85490f76127447588e311da184ca1688ef018e213ca2183d9273e583417083030aee1adc14686ba852b03bc593412d809e432402790d1009e0a543998483025a0aec2dd9097185643cc2a884ed21f504b602782950e72120c399804f185604b23a4d743212104b60529743025a121638883213021120e399804f090a423c6158482890b1ccc02784848e735d0c86c4485814a1224ba1909121ba30ac86d812d09091cd627e83fc8e671c6c397c04f20b9079e388853881f703ec0f345bb89a20c9c42844858aa25494af0859f09090c9e38883218a3a5d7426e84df00d61444a1688ef2aca50d40ec82df06410a56aae90c92aba43442dd98212aba0a54ba1908f064e1cbc16088cd21991cbe85c872f21790c9e31783268e5f154409145bb8b761c6e27e96588b77557482e44ed8e1213b2241d0cf09a2215ca2c8851091243340d285512a4a120c4c74295852a02fc204429f89fa03bcb33429586020a7a11fc0ef01ea41b20c2c1050362028c07c871b058e016c2dd823f02120a540c2472da86a4f5a141d3cb00de0a0c9ff466d84ce19b2394d0f3215a5154832437b8f820dea393d2ed2f724fba390c5110916026c462868d29291c7e28e84f713751c4e4858ae48d832144477885309be1b04a8385ec8da359b427797fe8a13137c01f86d12312127c28888e311ca23bc360950707b10c9e19386650e221424a20868288131c44b2c84df081116c601f81c506da1d2c21b854902aa16c2204c51d0cca1024152470facaa539a351c4892919194605185b302c90b3e16795708b9b501c8cb84d127bd1386a0382bb232d102e3fa84df09ba138428e81ad081630ea2dec0a32a291596476885b09a245721a4c6a30691118601e803b222908f68768f0f1e2213dc02e823d094e159464343438a36173219fc70104a5061619f834308c206122ddc5bb0b7a1944acc470d91c659ca385c2e526bd19ce15b86728dfb0adcbe44699a6ca095c93442c983920b245c7447b8d32010484a4451afa21f24c15441f85ca1a3c382898d0d6e5adc18b847b11ba1142060d35d29064d6a023c047018104de09b841e8383146c0e044798a2e11e209dc393027519b6081967c8087010cbde452b80963e52034c3010a5500a6014806882770e2c09d423f836208fa1a2c517068910e62e084388927122c249859d0cd9151e5bd8ae48953151c25446f7a59a5ee49da46f380d6019484b46f194fa1fdc3d985e28ddf080405343378b7a0cda375c043127a1baa2a2c48900861a3c16086370a89004e4208b68800f001c00946ebaf7a4d92374c93d22bd1b9638085308db7436c87e8f091e0e14da36acae529264232360c85f11e259aa35fd80f29451ace11d90ca8d5f603c4cf46a9a1b243dc7828f030a6d1a6686b8eff1e0214dc87644bdacc621644288963285a145c4c6847901961fa434c84bc8d431c1c4c8469fa47e492c7bb8f730a6d1a7685c90c11dee3bd429b469b807a0194144950080630abca7e80308d330764b5746898e3a5caa32ac06b0caa50d20e0c32d03822d52147c705051d03c607895448cfb0b948a9467388ee1c1c18b45f9a94621944b184710bf22632336c7050d1e0b94035899f0cab5a5c43087e911e6590c305464d8bd229f4768464ba30e192c8b34643807e528c42f88e50c8611c2325c47722e9190e2ce95528c47145c42f895d019a4c9c0ec87e91609187e96297cb00ae430230ec56122b916d63af85b48c331fac99b41bf8a0e06fa2abd3570aae4d920c3d31926ae061c9b241bf8b6606fa2b0c7eb22c50afe15f8551034e1582304d83526e5181e2378c3a8c0b16b456f87488bf758648b245eb856a0ae499541bf837e17a22f3c6b32bc6128225ecf0d21063c2c25e909a88f350b423c45e58f763ef22f0c5a52915174e0428c068ba31a6c32e45cd8b7205920ccc19920d116fe15990b689eb45e4158914888c716a48514149837e16cc038955a8267071ca3e856b02e25f5c02d889f026608744f3802f08c605220b7c0d1002e05ba0ccd05720c241640cc951a860b11dc27a42d1860a0c3c1688a828b6b16d4ada88c90dca1b8c3d1861f29c516d63be877f0dcd16ae104821305f70bec3074413aa8e4c9a0ccc41320b2066482b45a78a42304cb8245938b5a148456f8bfe853f0bf414f4591839a54fa27fc56709fe54ec2da864a8b1f58bc4a842db838a0b6a2bfc1f11dc1106e4a886ba8597170416596e285ff067c950418585fe0612010c52112c2160c609807d004207ecc17841a804314844b08583063a005c0108a792ad115ee0be9674822f0b0c08b429f853e1c4c10d45618f9218dcab3856111d61354773456191b2559a2aec6bb0d6e18bc26a8b1f171115663e4885910ae184ca2c979b045912f625e84b08aaf1f0c3e293b48a8f) (ReplayFast.packedGroup 6 0xaac30d40698e125ab2019c0692e3a01a4bb18711005a01541a4833b2e860b7403483672b0a079c3f38157230600cc898917f22ea0ec432581a12459055e016805500d209ac1fe84df2e860cec28e815722de4634c01914c82af00b4034836706921f9c13583fd09be015419d974305ba14740ab85fb2fe20c247238e5d098a1c248c843498e2201a40f2802d02e20f440e2836f00aa013cb10833b020e14741fe84df06960d248c18f2b22ce45148be9187095e0a2428887092aea0b7c37d86f90fe60f9a1a4c02d02e20f44034834b038a0cec1b38055007e0d248c49169228e46448c682b505121c243e094530c6e1aec4aa88952a310d26016817107a201a41a5803f07fa07141b7833b06ce015428e84c506420d2428488e30fbe12742a4863286970cec016806906ce013c02a906320d6417c82d906520ce41bc31b82b506421c243e0841a85ab09cc28888ef040650b41a594352aca0224b068459027e0edc16a4367838e15ac196433b805a016c034804f017e5d8cb8e81e718561c441fe89a503ca102c0c182f5048f091c083958528ee1f9c1b8840f0e990bd602d804f2e3a1c444d2818303ce0ff420584df03ca091cba181070a3a05c40e2836f020656ec3a682670fe61bfc17a81d10dea1bec2c583670e7901a6034802d00aa09248af4069805a01540349156866b06c408443078e7e0e943cc968f0b3109ae01680550e5d01a6016826b2e860154027871120ba1a9c05f82d9081245648a984c500d23914384916284d700b402a915704d600b4ba1804f00aa0c1a184c03f22d2450426297ff0c6e5cf2183c0bf081241748a9913f295e4562135c02d2e8605c41b980232b7615245ee804f00aa0a948ad905d007e454c135915922c613141bd426b807e462c2b294a884bb2474c1a424f8ad60972096c62f050a0f3a08cc4c522b103262449496807715d419d402d849200b201ad0f5132642b2016c03526f604b401d80350232447406497432e3a1c449319279064200b208cc735019100ee0968119019200d4ba1803b00ca5c74615824f10b2214430983272742408480e93d127b20aec27694b3298615342a986910d2625a447b893b098e53e431d424fabc2598c9d1415983b2278a08cc0c90e6a00d48ab40c9806a4954064803526f230ac9bb95e1034a215ca2c983526fd032601a81e701de455a01ac26b0a3a03240968711023230acb8e83fd251e4a1c26f84fd098a056436091252e8621244718ae52bba00d49359445070e0abc1189237050a5b64925411984d6032409687112f6a093ca7784c5090a1a2c0ac81190e190a762be824704ce0de43a6424f98565c748ca824f231909ae064925d025a032438d826b2e861c4405f965909be0a747f484c5060e10249fa4307abc22144a168fe9098a167ca81959305be1854a0993fc853b0324615938884d71c4428e80c9025a02fc8cd8c2b232a167cba184090d2e4632113c4c50a2a00fc03288eb11c623b4494942d11de213cb819443273e58342fa85fd06120c1c41641598a4e131436840c982b20f84096803f00ca30acb8e9743044e09ac064928524ca3e1c7c496630576216442888551a62184ca16884d15a64a2c58884cf2965032611387112e860ff461585270a220c9c24286c111c62d04b3992670b960322135c4c524ad089e293803f2e3a0ff438884fd1e42447c262832706921a2c471815528ae127488a8549048e09520efc7150e450566388812d02b20f8429385ef007e1224032809b18565c740f383fd03ca137426f840b2e86089c9c085512bc254940d280152b5a2164428885510ae18bc31a8631116221aca2c829d057613b481e903b268218e4bf886ad066a4bc407e9455106a077c0ed826b04d90cd60ff81b52e660ee413383351a990a76a1681e52e3a149c24482fd26324d943e085dd099a1354a2195fb05be161437c826707d909b601f95ad175e0484318829c844f5d0c6158143049e0f2a0ffc1ff2df905661f087112f6a04b40ab824f2e3a1c44bda915882af0ff4b8e8c2b0e22149c01f91891e62131419383490d1614244718155048e12742a48254808f1314a7488e311de4e7c2ba8511040623b442788e910da00fc032809b0912031ca15942d0aa217bcb369565286a05ecb0681572bf616740ef81db04da056407e819b0d22011c44882272911093e2628327049d055eab294352a56055cb06468b8a4e13140bd86d110910f861f0925b025a0f8434587210a2a00fcba1859f0e221474b2c84df0192598c15d885104b65ffc16f941324ad032628e87112cb2137c244809b017e3dfc7c0840924ca1314bff896f0192214447188c915ca1aac1c3472187c230ac92c468b87c230ac09692590e66167c388851d007e02fc0f380ef2cb2446426f8409223e131439088c11092238c4cd87e92c1a127c142862f0d1644a43c587090f8218544144733a862445a31cc5df0bba186c2d185a112690f8609683e10c7202fc39997431fd213142a8873909da10249fc44ed857613b239cc40927591cce09683e10c7230ac05f97432766050c20493ec87c318e4615812d270e5d0c388851d017e079c077965909be10241f0918a8c7304b461585150c7252fcba187110a3a14c426f83cb0576050c12d82df28264e021e5c51d0e2214c426f80bf08124eacbff88510795)) (q (ReplayFast.packedGroup 6 0x27e09b8183046e145c0018041009e3c3c87684f7047a5d0c10190df034a0b94af0885910a2215c4b1942d28b2267ca2680cb21ee018c010976906be440c38086570b3e1b9c2fb85d90cde027a11bc041009e5d0c11e8237040508f627c80030082044405f90d1097a1a3cba1847b2e26017c2b38201214e1a74b3782c10c5e50dc4ba90dd0e025d7211bc111000611ec0d280410c9e1a7416080ad10b2214430988b112c652ec11b87c926ca11e420f4237a97657f49b242238f82442a102c13721a5080e36d813721fd07d61d2958f03ea16142cc85950446183c3ca85730e865242001d7430006013c8624003809e000c0208111017e080c35396630576216442884bd0c2622c44b186db08f25f4420f420380060b94027851703ca081427d976921aa1c0422b90c70406576c42c885112c650b4a21806306be258432b843b219d0816001804f0d660794001804f21960ea40ef8203834a08041ae90cc83cb013c86841dfaf32267a0e8d74321c1061e10085490a45000e24c80030307013c869417783521e72057c28905665ab436b831280bb02bc02e855c826f1c7c00141298c2a4e5a083d25d271e50a495f40af820e216442b861328b202bc35d411f8e7e0834af94107ab5e1b5204bd57d099e096a001c0bf000601a60ef840880674374853840121b5000e3888002805b01ac28880450912026c15d96632c2620dc11b88510ebe18c417088ef018e080cb2085ed0a7a24fc1468947155e23143cf894e80131f047bd94c28007092401980a5005a02fc28e8c2b00060ff40f389a509ba102c0b88723009e5614004834f06a20e2c1cb873b0e8a060c3ef805b055a1894034848705ba0e249b7900d04be404a034c171038a110c09a821115d1002600183fd00660294027872303ce102c4d281e5185600b403487e7048e0b748088009040a214419393bf27aa4e849ec98410e123972004c06900061c8c01980bf005a029428e8c2b03ca0ff426e84df03ce102c0d78247202256140278171020e025cb11885910a222c4a16800903a21fcc09b874d0cbe1be416f811f26de4ebc87b93fd267a11dc1448312823f4044b1188590c26029416e812906c6047a09bc7370ae20952094c3e502521f9c3128685146a54e4317838926e6530c9e4411fa022588c42b945910b2184c05282dd0fce4d942ab92c92756061c31e8827245900260f2810703b2002416f86f90df604dc32f87f302ed025e615848504be4b62034c51d00060ff426e81af006602940169585009e1c8c0b881e709be269461580bf05ea0714034823d10b22144458942d064e439c99693d527424f6408f8709012e52f4b56423d814a00b41029485094608f2102c02d15ca0c2411e4069817e0bd4ac2872300d20814b41811f275d08163919585017e0bd40348171038a0dbc28e83fd09ba06bc052804f03ce137c0f281071856588c42c8851112e50b404b81d1043e1fcc26d874d0fbe09f4333862d0c5e242416b854917864eac1b893ee823f0aec1609318812f05c40ec821100120b7c37d8137023e1e641e6836880130314b0f80090e5101a60228c2b090a0c84428962306f2598c16082ff2635000eb2c84dd005a000c0d880970409000eb2c84df009e01a4ba18c2b0a3a00cc13592d905264e9c9f193d525c608c40014293a6de029402295db10a20dec9d792ed27ea14bc387426b80d25d0c019802d0a762dec61587e7009e05c4052962310b2214442b861328b2097c1a4826b2fe210e426585dd05264fe438494c309363b4a149d76b12b24bc2135d3c927da12ac974425f96f6588c42a88e710a223bca168c2b0fce596426f851d014a144403597ff286a0eec16f86f905b2195c25c85750b32165433c86710a92586cab3812f04be42da102d65909be13740b8851d066a5d04135976680d330ac28e8033005a02fc0b881c52cb20dbc26e84df00d20e641ca874505fa5ebc04b8205006e087c3fd87df08ea1bec14982df055e02a442c8851116250b418b8fed286a1c2481d4069805a05c439f804f2e8630ac019829705560c1c03493a727c64f7497184bf266501a6a42830910b22144458942d00d24b749e9976b27a101a601681c5017e55940ec97e9043e11d4864937f00d24c1a184d5af15ca42ea183c0a506fe00b41b98023020607148648ae510a250b41849374852f596426f802d02e21cfc02797431856147401982ab052e0114183837910a250b419d837ba85a5ffcab290b103c2440a1bcc045014a1bdcb1196b3183657749564307838a040c1b98023060e2144a168309067743dc976963f27e90c1e393806b271e4e2405c92be852f00b401997430556596426f81c5009e05c4615851d017e0a5c19d830710b22144309889706920aec1b883792ed64fe4aab933a86f30aec953834b21590dc615d933921e60d2ead6896f051221ea1a4d3ab25925dac9d6430789a2583c183433b805a05c4019851100d60c1c4288855285a23bcbff88e7286a0b7c37c8657097215d42ca85492ace42da183c04509a256bc950931b01724c7214bc0452cb2137c4d28171038a30ac28e805b06da56ec1b98549005e0544183885511ce12843178297086d0c26ab2943503b20b7c10f8ee909b50c1e26895db0952588a155d65909be13740b8851d020a5cd419a978f04d70c1c531845a82af) (q (ReplayFast.packedGroup 6 0x50acba8831d2f864b3a061c01500de5d7426e851b2b62126400f81370006019405280c3280e17340a1885127e250b4a159751063a08040ac92f481870054037975d09ba146cad8813700060194af085511fd22144262942d018603140ec831d27f613b49ff40c38aa2000c06595e110a250aca168fe9098a01940d2851b002a01bcad881370186278c9c2975125fa13b498040cb80063fa426281a5002a01bcbae84dd026e50740ec831d2709025e00e96492945005628d95b32e860054ba1801f012e00749da4097ae86000c03295e110a250b4a269360802b145c244851b0bde000c0328041013630343478097034a57842a89525002a011cbe9941d10a221542a286310c6a50b446295fb1506168c2d0858305d20b9c7ff8271120620d444580fa812f000c0208065181a007c9ae406f803e04dc001806f2e86025a037c49906025d8c0378003026e007c04b82e105c604dc7f88489003e000c0328041014a026c0659407208a17340a1885110aa4fc4a16942b10d65d44b4f820125ea19d407e8bc903b6594441a854904d9032e02081a52bc215447f48855098a21ac06584ed2731032e9fd97512d3e160c97e867501fa52b42cc4097a76e15447f484c527625d44bb192cf277a4d942d287c1006901be0768701003e04dc0018041014a01bc18280cb280e13842e693cf0286025c12d885910a24fc4317863715c222c4a1697512d3e25849a383172c3e080433a8677002e00947fb881f089e3682065c51b026e000c02081a52bc215447f4885110aa13b4262942d10d64fecb0f97512d3e160c0ec92fd0cc203f4a5682fa80df146c00f813700060104a059411034a578402385511fd20aec42a93ff2d2221acba880852a624c02014c01f0006145c541885f10a6578400e93a2803f04dc0018065014a02fcba1806f0052007c28d972b0b5a2b7c38080192ec64dec389885110a650b407586230e59030618886c3043d0066b9580ed09f2146c2b38c872e6e00640b584fe803f5d0c00f84f9026e000c06097130ace017cb1c8201004e18bc06593bb208e4d3415982892f92216444b800506b60cc49b640cb8182159c01396392e86007c27c85c10222007417e97110c7e4ee4192869926d903060379743003e170409b93a5003a4f92037c5c100de03040c8801d3046032a0c8c0c109f25da4084806f2e86007cc1193b8821303b42c940c180de5d0c00f8003018204249d79763275904260a3935e818301bc00f85c1026e000c00e80cb0182051c9c840c1826e5d8c9fb406f89f2170409b8003008200a4084972b0e02051c060801d05760a0c0e68b550f7601bc5574147898a520a060c1092e8600a42e08003018213149ad4109ae86007c9af8029003e170409b8003003a050c9fb402989f2007cba1851918265da407680290b8200745ff809f826e4e42014cbff26bd007e01481472e261d4400f8029828e5e9c2e0801d013d007e27c8147036e16cc2f781370006007c262903310be23c4b81939f0bfa17d4326401f828e000c00f974326b5007eba184f92b2e157c2b485b3036e04247c797a7014617bc05285190b7a608cbfa8c13003e05ac31481ef0c4e12ec2c580290d0e51e413381d9012a0d4a0a3c147000650a461741478b8200740c8409f8bde13e409b8003008216cc7c781b72b2e5c4c3dd81090a9215a42af814701960d743e887f703ae068c04f8851285a5c0c0ec95ed005234920ebc4f920364f149b995110b7a4f2c11394a8828f13e4acb85b3036e04247c785ef026e000c25882bb10a250b4b8181d91dc257b4a7287af005234946e581a308524dc2014c0230abe13e43c4965d0052051c328862906bd06460019429026e4b020c1c4f90a365cac2d6973702ca1c042f240cb826e4e5200ec00300ca0104606944d10be214c472801d0196060c57281cd09f20c0402082af05660644aed82012f4e16cc7c795972ef204242a484a10c5e4c3c2d997271fde099a0c8c191014a0dfa0c8c4f900065c4c2b3805f0b224d2ca1492ac8307032c0018065289a217c429804106ba1bba065c00300ca513442f8853013e23940208c0d26de032c0b381832bb60d320c1c2af09f201040ca82011d463e3cacb87d70a92157c1a684a10c5e3f6c27c87172a1d059e03281d72899032e04f86532e260804be482b326090076001801d00ca513442f8853040211a200ec041000601946069389019606d400182e50a2e059cc1193772702131400e416789f656cc38b86472e1a139427394e10d8e006c85440cb80060194a26885f10a6027c1728041181a145c1808111014a4dbc06593c10ca64c940b382892f925a9c38383f48197007426298232791027e0d186fc803b010454183ef10be214c472976d2bb5000e02782050006007404f87190ca6032c85b90c5133e217c42983c5218d032e04f801d0196060cc1190e28197027c38c80cb21b1060e17290d50e0e0c12065d823013d000e00190c8803b000c864809f003a5c2a01ac1a5065d007604f8719003a02fc09b865301960be4020970d0c8e56ccbb187173046006c272844729c21f4c53e82af085210cc21e8191040202b4428942d006a5594a1a81d904f6087c239856d0cc6563a00ec65301960a8cb8686472b661c5c00e86832f7e111c3cc87d3055a0e5c2b640cb8f0e0e4c1d182ad0545) (ReplayFast.packedGroup 6 0x17c1a6816682b30004b1f885f10a600e4001802f2e8602e408396f1026600ccbdb817f017e5c44132926e80674d5c0198159247e5f7c98b415980be4d62099c03902665edc9ae4133a7825f7c9394107ac7e217c429854710ca258c47280392de201942448ae52bb652340ca819d0d1a4dbc9b584fb26ae1e5c1578003017e041c07683470876195c09986cf0fae056411592531fb616bc1b0415984ea4902099c62f0d7a577c250410789f61b2c31784a10a925194298402f8002000c0178851285a58fc92d9773000202e40178851285a58fca51935e805f5d0c00080392f72000c08392590172000401c97b9020e056442f88e52fbe4ddc0b8800115ca04cc15795bb06e6152401783ab016d0566a51963f276504ce000827f15c9041e0bf813300be5ddc0ac81332eee0004096810682b3000401c80650172000c3478c0d24d21a8c9314133800202e40528133279a3082099c039000603ec09696b30d3d04b60e6833c81f7000c9284033857a0674be440018002432c019982321a100ce001908f219e02e434786a70066011400080fb2e865aac35487bb1f061c0455e90c481f71a3c35380450a2e026cba1820301925bc442d962309a256bc8528b7b073e42e2019c03301f6000405c80031dde3bc484a909709ee1464bfe80f9212214dc4ad8037296d03ee000800300664274c11909680675f7c8644001800600cc07d800121da5f7c84e400181f604b4bef90eb01721a3c035848b000243a40dd948d21550006bef8eff1e021a3c24585170136167cb8b88c91156217c4ae80012e86435a096c0b90d1e03ec035848b0a2e000c04d8eef1de2426c84a812d2132167cb8b88c91156217c4ae80010e9104b60019713291a422a07dc03321a202e4022974300d630348624033825a04cc42f885311ca03ecba1962300664f341d44033abb6588c0ca82af02e2011438b95b109ca5384122862f0c9212842a48135084e5d9c2df803281f703ec8644133a19e02e44cf812d00d65d0cad984e52aca53b40ec949b214d04b6001908e81f702e400197df0ca6423438c86af212102e609b80b9271604dc9c88205026e03ec0dd812d02660d4c0f092c0826704cc15b936282674d8c9b882bb279a4e52096c0bf023f03e409940b9826e000c92f813701724b041028137019602e404f811f025a00e40ac817103ae576c0d482272e8656bcb319320844f4d449b796b307a24ef20ebc1b102e2122442c88511162225ca16898f2e060764a4d872b043e137423a81d7277a4d44a7996ad27f61c04bb441d783621cac0b893111f7e064615d834a82b3081409b80cb0172027c08f812d073e056457295db046206a40b4d74326ad056608281b102e258141b5839f2e822144a16970303b21cac243821e825b00e42cf93e725ca05c4096933500b60e7ca4793c50a9206a4296412d836205c43e6885910a222c4a16970303b2507c395821f09ca13749d484750dca5ab208fd823040a027c28a80b9026e000c08f92ef08ba06c4096933f2e8656cc9d884e50566507c0ec8352825b05c4ba081b106e64f2c0d4941d03b2507c1f196fe823f0814032809f0a2a02e42e080cb026e3fc408f8159098a05a47dc953d02e2065420b83f3025a0b3a0b4c4c51fe23fd4a9e839f03524dc20acc0bf205640a49728185073e4ea407593c5056e096a08fd37d023e4abca798143ae864b3a08fd311299a5c0c0ec81b1058a507a05cc205026e00e403280b92721044601c97b910aa2134428942d000614440bd8b111071032e09b80ca81f7000c92f40cb80065f7c92f40978b42168c47f408180820694a75405d89ee5d7200cc51b0b5a2b7c00c401f8efe0c8a00ec6910d2656a200ac70301ed000e02e8097003a007c09b80032b66142c00a8a8310be214caf0938a802b00540408096802b025c02e87172b66007400a8137034a578442b94592722032c22387bb12b24e62065c62f0c8e54949be405d812e007409b805d2729020609b801f09c50176001805d012e145415d825b003e04dc271805d0006025c5a0885728b2007409b81a5306a4e6202ec137012e007400a940d000604dc04b801d002a007ca0195e110ae516442c8613034a01749f2855109da503a02ec1370c9e503c15d80810e1252cc3e0805c812f5d0c04b813726c5025e04b97430006145caf0885728b20694a0e81d9002a04dc9af942925664d9420286150fd64d5c0da83370fee3692062c60926d9030e27d95b30e2e1924a6f4097803e01beba1935c802b146cad98014803b025c0014015803a0054c0f80f900de007c0018065014a193c04a97c910a250b4a26936526ba4d840219302805313dcbae80ed0042607c08f851b014657a42dc83430afa16143a387b109ee54ecaa89796803b005427b975d303e03e4037851b032a069410081a3074e007405181f10b724d5c1ef83dd02d2184200ad74300de005409b80bf01d600a2037c015026e4df428d95b309ee5d743808003003e01bc06195e110ae516442c8613034a04dc040864f018a4d549a887c105760174a5940c58c9e000c00f806f0186578427b975d0e02215ca2c88590c26069409b808105664e649ca87c104d2017626a805c818704dc9c5406f826e5d0c9b140158a36007c09b8003002a01bcbae87232b62137406193b7277a578402388512762))))) (q (q (q (ReplayFast.packedGroup 6 0xf04463883b0c265cfc11994ba81735d8c00086e88157000c19580010c9e44fa014c1f1005100ce28b8413019900be03282e52d2d000e0178137000213ec02784fd23064614831868f00ca5d0c8b382e50e0a000cb4b85a50fd244c40f88c3a805f000409b832b230a5d8c8c1868f009e418c032851b0a665d7407c870122ce0b9400196970b3a16943f4861103e244c2016c1b32bde0942001c0010166103432b969f22f90006001804f2ec60002001c033005e000c02780010b5a0d840ca8bb30f7602ac161824f16f613e428d802d0da66064b95833926e6054c0b2816b212502ae02780010a3600b434780ab10b2184c35b87012cd1000e05c800324a2013c0008689005d02e6017802d0a2e013c00080bf06020b9401982bb04b602e400c84bd008a11ea05cc033005a013c000802f0b5a0aec1b08bb3032a1eec021c0ab284e57f2019c02f009e0004001803306ce4272019c033017200ba019c02f009e00040018f8d003249fc0a38593250d00be07d8033008601140179743005a013c00082bb181a08ec03189610d5103ee0279743218a00ce0218045005e5d0c0168065181a4d7407d802d005e1a3c02185172fa65d0c0228065181a3f54244804f0002026c2d395851f3600cc7cc84c512de056414d88e511925d4caed40fbae8600b40218045005e019460680fa808700bcba1802d009e000400181072fbe017432780ed00421bcc0218039181a1a7c37592668087426485080432119041e02790c9005a00bcba18065007230349ac402f820e04cc7f693892e86013c01790df008a5d0c016804f000256142d383b503be1aa2017c04f00024e240169585005e528ca1688512bba4afa017d7432006401c9c4804f000256142d392cd02224eba016c1371fe2013c00085ef0006026c016909f1e263c54bef83672b0a43bc87f90b3091201141da85a52e864384bdc885110ae50b447794592ec6169c88390f90446144403594352aca177446282e103b6152c2a786930d220074282402d805e00b4001925f3046013c000969f0b0605c42cc86712f9a15242d3867920965ea4ad68fcc81970aec3e481770bba152c24d854f0d72530c3498691126a186a016d7430006497c02780012ec602e40658ff1009e00042f79585022e00b4a0383bd209a044208bcff1276e402c08892ce805b131401682bb092d032e05c8ff1009e000481c93f127624fecac28b4105764bbc42c885710a616940cf861328b24ffca6194b30f82133c2ee849b02b102e60278367000100ce9d597d3259100be065937c80035d0c019802f256600cc0b0817f000200cc054d74326bd00060b080a90066000405c97430b3e06149ab81170c2a4d920c2c1712fbe4d640e2859f0d1e145c04d84890192135c433891b176e076410f936508ea1fac38187c10c2a20b2054c0a90066059eba1936082c35d0c0b0413380064972054c033000602a4bef871924a102a6019871926be02a438c813302c206ec019816726b905fe0dd935c82cf04cc0b081712e8200cc00080b90da6059c9ab8faf0ffe608c9b2935b0c2a1fac0b9c4c51da1059e01981a92bb6215ca2c81d282c300cc07d415980720194001884b10be5f82099c033005e1c6495940a9805e4adc0198001007202e428b8003026602a44288857285a51645db81d902b249540dd816126ae4e949d1830b26c905860d8872a826700cc00080390172145c3698003017e04cc0538851285a2a0c0ac80eb24aa02e436980bf2f123f747ef818482b34d64bb99254826704cc01981672ee64d62099d78900660bf4001925503762e9c09981a926ed04ce01980b90da602fc0c29356806700bc00080b92946217c4298033026605640b097df15ca5acc0b8834d020a0dcc9834161806605840b3c00324a9058605c8001005e00cc09981592946217c42997130d7e194c0018f791eea491c17886d50c8e0abc5b441598006056491786530d7e489a0acd7df256d04ce0328039181a041e001925d2fbe4dea019c0010172528c42f885300ca00e46068301014a2b9415b810702b200cc9b7839f012900ce05c80010066041c0ac81bb0146528c42f885315ca0b9405f808d0266058427d96b306021b4c17c93092616146423693130fd6185473c4161873e0c0405298230859056600080b92946217c4298ae5056e00bc95a80b9000200bc0328039181a4afc05c8001005e00cca51885f10a62b9415795db032a0b9418086d3017e0be4a3a92c30fd61c1c38b8e808267528c42f88532d662b94244886111e621944b188e500ca00e460682e50a2e026c0994107820e528c42f885315ca0adc0019252826713149cf8577070e59cc16885b4820f528c42f885315ca5acc430884d00ca00e460682e50da6000c05f925d055e0c0417c923d020e0a14187830d0e2e19240b081731cd9041e41c982324ad00ce00080b92946217c429802f000600cc9b6925b257a5acc1cf930c80670adcbe49623035200cc91a928d2e2649f2019d7df25c206ec9ed402f800200e405c802f00664db408394a3285e5eda083c02f00664db40ce9743000202e428b800324d25f7c9d295db10a250b43858a8280675d0c0178001007202e4001963f10be214c2a3810700664dbcbdb926b2fbe4e9a019c0b9000200bcba181072c7e217c42980392de2000c099803302b2) (ReplayFast.packedGroup 6 0x2394458884d1e6a44dc799822d26da024c89185511fc218d431888ff1202252c4ca865d2cfe0e1413996a70632021c3f888330d62204c08985de803b060409b8001003e007432b808b20da419482f85170d1e1c1417286e312ca219c4cf408b803e007432b8181026e022c000918f016645a2045c01f003a195c28883d911e223d44338097011650d204bc181026e000404d9171000608648b6408b85ca05da00fc0012c4206040a68137230a459c347944d10be254c8c3890b296500760e7801d000258840c0803f003e212447180970c5e1a1414280c7098a022a063c8e3012e04dc000918f232245a4381819c803f122409b800103be458200ec489000258840c08137003a18bc063801f012e23ac4718613285a076c0ef9171234a530c1819434812f00fc0008096818f060409b8001018d007638080012c42060409b80d7050a007400f80c7837603ec4a8401f8302000401f801f11c6025e05581b922d1007e0009621026e50b41eb81da803b0a1424480012c42060409b809b0c6a18c40e7803f03a650b447780c703b61444262801f07b2077c8b8960d286a212c17088e50cb612744a5854b012e007446241dfa85a0604000809b0d1e528c4cc800322d9076e000918f294645a20e9c1370002074c262918f22d206748c841d3909200fcb06419d8d1e238c45582e5033a00bc4068318839f000482e40fb800204dc83697d520bd035e3808489000258840c0813701361a1c3c580fb01ae23ac47188ed0c2650b442781cf03a641b4347899903af000c83441d391de50b42448001013600fca5180c71e76463c28884c5273e0f640bd94352c1a05044b383b705c60b84a6e41cf830204dc00081bb2946463c8d284c5286a530c1818e1a837741b4b9f906e81af03ec2448001030204dc04d80d7037241b4837868f2e7e000c4a8899920d106e609b8001007e02ac8c791912946285cb9f40fb8912060407d8137000245c49b285430d1e000c8b687eb0c2a263c4cd882881af05dc28b84890002060404d868f05ca0674837800301ae41a20cec00108e200fc2cf819d093a1314001918a833b528c432892910be254c238859f007e000424d85c90b861404a6d830d105e467c8c8851b0925060607d800122bd05fe2cf85190a2e1fac21d86150cae241c2ff414d81f600048af814d02ef000409b9160829b000c0bb8519184a05342cf84f7000205fc82f834502d641ba0bfc14d02fe06020c2c67d2d2d060634784f701f604dc000809b26ca150c3f5861502d605844cc417f8d1e00043828561005d05de00091592e860004b10814d0b3e026c0ad885f02ee0004a26905e82ef026c0ad885f0002528c8a9416b923a2544b9f8987151905865e98a7d179505360009069029a0566ba1916c829b000449e864f2295051eaa594a281f704dcbb180fb00024572090c001230e418c3f5802e81f703ec09082e500021c5c8b185ef0fd61854383981482435d0c02781210bde03ec00080bf20be4d943f586152b661394226912d0cfa07bc17c87fd1cf10486090800122c504ce000906f22a2295c26298232321048607d8119009e0484000915482431c1c30a87eb0b3e145c00087c52d7226744cd891f285a24142ed84050bae528c30085ff032a415c2a490590aea05c4281859682335d0c08841178e0e3b0a088c00122a5041e38b8649088e56ca07dc00122c1005634780148173167c244868f2a9a579a055c4c5093d024e08281b9054208e2023c52118265aea001c32b0a36000c00080ab007e5d0c02385172ec6024c8b7868f017245a426280fb225a5614af491190aea53a4a67939e81f71224000809b0b4a073c21588fd11e24464473964102e200ec24e40b9800245bc347800305fa145c244809b2ea2169c89682cb223216942a888c5123a150c2ee4093800600fc00094a310be21a443e80b90b065d44b4f86570cc202cc79b91390b4e44942a880fd0336024c0a640b980020464a51886111e6213442f88e512a600fc03280010a02295c24f849d29d20224142862f0a9205542ca8575273e46348a3911f2fa216c48bb4047826e000402397632341011e0559743000204dc8b88f3d1e72000c01f80650a361704023918f0b06169cba8969f0982449c225913b0cc2154405c95670942453c31780cd03f660bcb5d40cdad3e19844b08025002e160c18e860f09ba0e3cbb487950cee59443bb8262817303f447188e9285a50ac4368bc9012704840ec815505f5011e09b80011e763fc4001803f091214442628047224e561489d80b911e223d447281cf109e219c24f849d0d261a440bd960d176e18d42a5813f050e0a2c04940b9800204dc0018047224e561489d85a502e21314a578511007e0194244809b273e0f642ba85950a92469424e87c111c623a4476942d28b2213c5db85dd05aa0602055d743000204dc027906d0a2e000c244809b20be0b94bb1906b0e0a02acba8969f20b2195c2f040ab800241b4b109065081a000483687050d1e0b9428d859d0b4a41640f884d90c21000e09b80010006602c02e981f065603b407c80212c4200a40559065047e416482f848b0b4a513443383c12ec641aa055c137000600a419580013016017407680212c42607c07c80ab22c25d8c01e97df0002026c28b80b9223245a4896916f26ca03f424585a50d1e)) (q (ReplayFast.packedGroup 6 0x18740174097802604dc0018001232e1a3c8b58705009e419cbc9802e8063122428a809b29a212742f896bc803f035c00f8483012e007c09b80f1247e49b4a24803124c5025e00f813701ee03bc2419631012e493207bc0f700ca007c009868f05ca1c14b4b87eb0906004c49e924e81ef007c07792c5090658c48468097855e025a018c0ef0026141cb9792650a724d9438080310d1e18dc35a852b12a21314176909103d648aa06bc001222d025e04b8013026e03dc027829f2892035c84f40f7812e141c28a801301361a3c382893d289203dc84a81cb09125fe414740f7a58a025a063c7010a71025e00981370002013c8939057127a00f6ba19118803f000c92c4013803e024c009401f80064e24009829f03ca4e0c00f80c726c1007e0099449003e03dc28d803d012e295a01ec01f0512144401e8013289204dc9f3940d098a39040ec81e101de052497e40f7802613f40b640c781e2004e000915f0e3213ec009803b039a1f742f484e501731c5cb34403b800600048ad40138222013c09b801f045e000c0008013232e13d483382892d4e1c1c8cc40138222013c09b801f045e000405f827500265d8cb88982300760b940cc8a570172171415884c522ed02e6027801f05125c44b538707003e08bc0008133230d00ee000917b20da449c89d81272339004e27d95970abe007c1178f8f0fa25c4cbd3813700021c5cb3484e700763cf416980128077000402798232c42044400f82e5289a2194458803b20c21a84837403b8002013cc1196210222513443288b105ca007c11782890d36055439f8013055e0c5418987070266192a00fc0b9003e51bc01d40c58a32304a01dc03b00064e2201dc483003f000400f803b2e8645ba01dc01f0002468c000801f026e46841728003232a017c8c184f90e0e0314027906b007e00ec8cd851b0b5a591c084918d098a140432a82850d1a054c0d6403b800204dc8d094a310c624ac43088f3109a21944b1885f11ca00fc38382e50fd610ec07b865709aa1a34063918d098a05ec9cf849d02aa00ea063c001026e468428b8003232a13e428c84bb0b7a15d489c81e10c050316000813723421c1c1728003232a13e47c1918d2eba466c3f5866b098a013c835401f809e1c5c00080c7017e04dc06282f901f6417c172906f0e0e5d8c083906914fa007a07dc1370002031c027906c818f04dc0009161020e02fc09b80010a2e019432980c50cfa0be4bb187173046030c53e82af2886219443088b111e6031c8c39191098a0f6436c8e70818f031c3838e8108be39d2063d16722da45a43f584c51ce5031616380c28173000405c80c52ec64532062c32b0173000405c914d2296000c0009149017e5d0c8a080c5279a09d2062c001009e416c2309115026e453c28a800322923c9479194a310c223ccb888717304604b48a29147228613141ec81270a02195c89582850d0a06dc32240b980065d0c049931f268a4d2c09b944926a24ccc17280ef053e187c99e84c518ce4d4cb679698812f13149bd408b875a182c00ec5b70f620592001c003009e022c8678097003a03bcbf990d0812f025c28a801d053e03bc02a8003026e026c29c98490e0202e4869859f0a2a026c172868f018a43ec3e087eb0c2a03dc0b095d6818b167c00e809b02b6217c4ae961d002a07640f09373216a0b340e480708173167c05c909f092a425a05cc2b90f92167c0d3825321a6167ca9780b90916439a04bd7430006437404b80c521bd022e045809702ce5d0c001935f018b5d0c09b801d01de13f4299850b00aa000c9b193650c2a167c7df87c1003a13f404d87eb02c2263cac3816b24a215449ac408b803a03bc04597f3018a0b94180801d01de000c09b80bf05f231ac094938e818b04dc9ca8097803a024e07797f28117007414f80ef000604dc27e85c10d4e022c04981c3017607240d985eb05d6007402a932b018e0312049c01d053e015400181370126025c06280fb2796031ca5794b100b24df207dc0ef02564e14a57937c818f4f2c93b97e325b5031600e80ef27ee4db4a57812b26f9025e04982af003a0a7c0778055000604dc3e480c701f6069c15f809725f64f9429c85a5067d025e09b8097018903ee09b9297012e48e2063c7c9051203bc02a94b10366016406380d7a51252bc94040c7834e0d6c6138c0f03563052062d23903ba4c0204bc1370342100c093891d2ebe4a72049c01d00aa000c09b80930f924e4404b80572962497c09392c0812f0fac00e80ef00aa04dc2e0924d024e069c29c92af019e06cc6134093803a4c441aa937081170074001809b0a2e02cca51868f0e0a24f442f886510ce247c4a988b112c65f4404582af0f9e051c35b841f050e1f1c2cf80c9081a1742045c0ef09fa02ec0ca81c90189007e3f58e80803b013cba1801d0002007c82f81d7000205348318489030204dc836868f0a2e026c2cf84d7118e24ac4b1817f20dd007e0a6800122ae01940c080010136007c0bb85170d1e02cc001808a80f70e441ce807b068101f603e866906bd007e00e8181026e00048b086572d3e0194000809b0a2e1a3c00f808ba2da0324433867d2d29007e347865706be01f400b85192c0e5a7c3bf803f0912019460984ad0002026ca5182e50e0a11c4017885f10ca21842ce85a50b3e16842d1891f12a6) (q (ReplayFast.packedGroup 6 0x47af426580023d8212fc00123a5096e000908484ab000484341e9800207a2128c001242d093e000920c848f00048ff4245800247ea11fc00120f108f60008f58847700048de4239800246e211bc001236d08ce00091a6845b00048d6422b800246ba113c0012431087e0009206843300048e242058002471a101c001238107d600091d083df00048e141eb800241ca0f2c0012391078600091be83bf00048e641dd8002479a0edc00123d1075e00091b283ab000483f41d38002484a0e8c0011eb5073e00090808387000483d41bf80023bb20ddc00123b506e600091d4836f00048ec41ad800241d20d5c0012351069e00091ce833b00048864199800246c20c2c0012375060e000922083030004900417f800248920bbc00123e505ae000920482c30004901415d800248420adc001241d054e000907c829f00048fb414d800247aa0a4c0012355051e0009214826f00048fe4133800247ba098c001210504a6000920a824f000490f41218002488a08cc00123f1044e00092088223000490d4109800241c2083c00123e903fe000907681f700048f040f78002478a079c00123b903a6000908881c700048ef40e180023baa06cc0011ed902fe0008f62816700047aa409f80023d2204dc0011ed1025e0008f4e81170aecb7486ba80d731141868c5e80cb008c00b813080870aec02140538002443c9b7920304621a3cb6f403b800247c2019c4e709ca091415783f6805f00048f24013809e000400990db2102006e074954480274334009800300360144369806d01c60384048401b800247b403686d30a3e038c070801b01b24c2c382868f22b65acc42c861318fe4dda00dc053290e13dcb9680908027000c86680f32711000e8f680018006000402790cd000204dc001938b00d600cc000801b0026000c49e802f06564d0a017c02f0066000400d80030c9e0cac9ed402f80660a7c01780330002006c001832b27d900be009868f00d61c1401784710f4600fc24494a310c223cc426885f11ca02cc3bf80650036000c04d817b273e131432c853f028215e424e849f122e18d42ad80ff2b3e240a019c03b000301ac0098137000200cc04b808b013e013c27c80f7017e41b48c7803f098a5c844a8884911c6583424e91a5050a15240a981830b22572a07bc09f02123e0a05fc06b05ca004c382868f013e16b428d8adf009e025c045803300025884b4b944d017e1fa442f8f2f20ca5abc305895311ca00fc059893d029e606432b9147041207ec19685e704ce162c80040bf80660004027806b0026027c28d80970116124c262905c813f006c000803322b9025e019806b0036004c09b8001138600648ce906900be24f48a5408b800200cc00d91810a3613e42d6806b002604dc8c287050d1e3cac79686a7009e06bc83180b3127a00bc32b91450fd25abc30581fb04ce60648c3820902a60cb40e086050b16190434340338656006c09b93910116141c035801b0026145c34787052892025c9b681d515e254d485f90eb056a00ca04bd4490116006c04b804f21d5025e0358013057201ac00987050d1e145c045850700364b140e58483006642fa045c06b012e0b94009801b01164db438294a310ca22c42dd893d09064d3a04bc01b013d022e00d813727222bc4035801b002624f4986406b803601ac9af80f1023101c6045816480d70cac08c401f8af607ec0fa401b8036015404b401b80e2025c09b80ef2546006c9be809701de14e403580bf012e01c4241801b002604dc14f933f003e1c04ba19321037e057495740bf80e2025c0779631055e072c00980bf0e0218dc5a6984928ca1294b9d40bf812e00c60778538803701c404b80ef2c620abc0e584fd0a2a004c347801b0062031c019c0130c6e122404d80fb2b4900c6019806b0136025c03881cb0026145400d8489053e1a3c03280ef2c620abcbe58037090613f42f781372e8614e49b293190e0261243f584c52b4a19342a480308067006c04b829f00261a3c03580710396120c27e8705127a190c01784c50fd64d0200dc0130d1e01ac04b8071090603bc951801b0e0a24f430c802e80375d0c04b80bf00d6019407780712f96006c0e592a32c6217bc00981370d4e4d943f58703169a6124a32973b0ad2296cac897e901d600ca035c071012e03bcb1882af0396120c96292a300d603dc86481072e8642e2083c0130d1e18dc5a6853928ca1c0407dc5490d6a51b4ab340f7a58a04dc0e8406b812e01c4962829f01de58c415797cb0036072c24192a3002604dc3538b4d0a726124a3287012e7615242b487bb14b6564486985150026026c172806b09120a3c2318f5080d7004c87890ab21ce1fac0f0806b0065035ea6d946d093901c6ba1800326ba01c406b80f7012e13f400f801300061a3c38282e5127a00bc3f5934900ae5a8ca5893732c024bda038c097053e013c07b9743002604dc00190ff2202436c87987eb0e060b940359849006607640f090af036601c4a5840f781de025a06bc13700064e2a04bc0d72e8605dc0009153000219f40098515009e5884a21886512c6005443088f3012e00048c880130e0a1a3c000906f127a454402f81210bf24e7a06bd743026e00048b0804f012e3e0c380801300021a3c06b905f26ca01943f5818481af000482e80130d1e3e0c38085ef0002) (ReplayFast.packedGroup 6 0x5d0c04d81811682215ca2c88590c260aec27b801900ba1c0406387c102fd008601b8029004101869b99551031d008601c801901325d0c04d804700ba0084380806103de04642d283d32f710186347803905762d04557885910ae1f043099459287618bcb37854904be044402c9588806f602c04d80fe8033026c001809b003200ae195819c8033606407c801902c616b4052809b006e0b640e6973b0056041a01bc09b031203e414180190a3616b401b820d042618342c696be806f2b1428d84f90a6203e42f789f90c2e24cc4988873110a00dc3f288b915662aac229807114ba084403083b3156d01c609f81e880c3028c4fe8209158228a40a0820102bd00de05185ad0bde5abc0fd820904225cecbf68ac515b62acc55b881302ad006661584f90a3616b456f853101da2ffc00c401d85062aba00cc51b09f214c407685ad00e2059400c8741003a03940b6401989f2146c2d6807102c606bc00c83670a6203b4c0c80f50256059456f80a50d4a18a431380372d5e03940f881fb04220cb40e083e90b161a1c13380bd087d00de0b186a50c56189c39b80a50b5a026caa887f90afe0e6c1c68465029601fc278803700c205d4b9d832d0b1a03020bac0a5032a073405382d90fc20ddc42a817507122134142816b02c220e40e1418982c6026c01d416d8b5a146c56f816c8307013c12d416d865a150413041638a3602e209ec2bb05de2aba095c0f90e3a5c02072d6af0412606204dc0e501ce06240fc809b0c0e591a04dc09b03f214a423f824a823b00fc2628329096e230c24e849f04de0a9a04dc09b09ba1c4417b40cd80722b9442c88551162213418b8b7f0111026e0fc80e712fa14e204bc48101ce5dea03dc6152d6101d615d885312a602b4afe81952b19014e1d0807506b1011e076809701ce14e200fc07d0096304cad9807b0136036400f805303065964388866509be0c7c066827b008e038a066c2670435014e02595b301360364027801f02622d0442c8613057652ec0904047809e04c45a088590c260a640348182803f012cad9809b01b2304c18080a50b82169cb8e969f0b060084330857b003e011c2d581fb0c1e1834232846b09ba0e3c29894230f2a1c04066965105ae13a41ed8445043e5fc402940d98132049c2d389612ea2160c010823900c6069c2bd824f034a5784a92855101fa011c244885110aa18bc0fd886b019a08d407d409b809656cc01d8615095a013c04c97430576036404d80e9168221644288613023a59640bf95fd127250ec3de87c70912123c006848d0c5e253c0ae8bf311f203dc26394f8823b185404c84f702ba122449c840902fd044eba1802e803f61240f385a700fa160c00f831c8097012c28f810681e3013c0a9823f2fbe0aeca49810881af013c12a405985761c14347809900720162063c5dd130e1aea058c4c51fd101660b18b4080af1a3c3e08703013252ec54989510b8e55ba025c51b0c2a147c099403181ce147cb1980d52ae60882009c46f01610046ad587ff08de0352007c01321fd001e003800f00b252c2007d74309fa03bc00381b301760abca588057005a0154018804f002208b408482a1033208dc144811d0c6e1224289859f001d00460ed802f00621544a588057051e06e2003c03109fa1a3c0038203013a169400880ef00aa012c3e481a12e8608b40a784890aa25d242858532809705a4164802e802300c410180ef009604ac02c96a5032a03bc2d298090021012e01887c90d1e03bca3382af0096031c35b404b806206843e480590b4a255ca2c85dd0a92321a008d467055e031c12940078e0a00c402580d7022604f415a80070f92004407885a50342094c02a819881e3015411940118062012c06b81130e0a04f400397d112aa225443584fd009e03c410281eb00b20a240084007856a1c1402781c302c20a2402c84a70c5e001c14d40f18062066c2d2809d056a1c143e497d112a255bc12980f0827b07840dd81b70342169409e411381ae012c01881130aa20a3c0f081b703420aaa089c04b009e0a847ec8055053e042426281d681af035c077812b03b5035e02582030062169404e848909fa03bc0e480bb0a660abc2858f4d1ea21f0407b404b86aa193c0ee83010062170415c97d112ae516402a827300620a7c19582a30912077cc1a81068063000c0e5804b01ae00c41578c9500ae06e206bd4490096120c0dd403181ae1c0401840d78906044c01f804b01de0a7c5a6984901e65194b9d84c50a921eec06b4113809e03fa078c29f0225012e02580032892076a025c0f103a613f40b6804f09ca012c11f95cf0a920a3a025c5190a36012c34782450232131407797090a720abc3808b6e848b12243478705051e3f6463f8549098a2544aca81472c5e07920e9c0f1002609147ec84c5053e074a0efc137028e4db40ef850f2a3d0aae2d284508547044c0b08205029e122c28795fe854301540d5429b8d1e06dc15a94b1065650ec10c858f26d90a5e76a831b11c5003e007956a85271c2430a8ecc851b04dcc1a936484ff03e407a828304fe03fa141c2bb005d09fe13d8ae510b2225c07c819f034a06a40ca802f029207741018171073e06440dc427d834a05c40cc427b89ee076a000c00107f109d600083fa82f300040bc427380022fb2138c0011e8509b60008f6484d7)))) (q (q (ReplayFast.packedGroup 6 0x2d0442c889705762a44a7c8969001500a60b581d704ae0442005c8f7098d000601d95b32e86003c0bb801b033a00ec014859f0bde00c428c84e7005a1c5c27d85130072026400094e10d9a18bc324800b04ea1f4c3fb8043020e1fac02581190156131414b404b8e0e3b6a021c14f056606ea005c71700025384317851900722b9442a88e70096076a000c59f0086152428c84e5005a1c5c1578ae510ae516400584470f7651742ed863d032a06a402e80012e9a08aa02ec42902925d9c101400b90ae516442a88e710b2225c458885b10a20abc2a4859f007218bc324800b28ba176c31e81950352017413e8199040a058409a84232ecd017642a88e7009702ac0a6400b855e144c01c80990eb6076c244808d015603242a581bd03a203cc08c86950e620a24057800b108a570c002404389ce00b438b84fb00721c6402182af15ca215442b88e728b2175c3dd86c70c5e12840ed404389ce00e4a7086cd0c5e19243dd85d71242249c473885b094206eca7a814e806300b438b819d001e191cb8585492b66111ca7087bb055e043c2eb402d809656ca014c03b2ec604ca00dc177000e024c01d400f81fe006c018800f1dfa008628f80e701025ec40f681b102de034a007c043001200a41da90cf214a003c30a90d4801f0084868801b218a00248678043006200a4016800f21aa1f0438489890e4a18bc5cb90c880875fec866403180424344bfd90cd211e00a40168009034a524c42b9459219e60d486a401f83da134a00cc0e7012e034a007c00f2ff603fa007c01920ba010c007801f0062432427b96a90ade026a00fc031219213dc010801f2d52096a00fc0610086003c04c8031219213dc02e85490012006cb548047026203c42cf885110ae55bca2c81d5003e1762030c0430062432427b96a904a900c6021800f00ba15240048021003200c4883910520da011415d8061015a215ca2c82232e1d018612a80e7003241b4007801b034a0ed4040909e80630084868802900621524021800f0012018486740318086003c004801b003200c403f906902620ed4073808080630654021800f0036006404d809d20ae066c0189058813b003c04d819500360ed4018c1ed0061026e00c819d034a042203fc5130086003c2cf805d0e0a15241478489003201fc0df80e1033a06b404c80450576532c1da956b0386041431781032e6a19b203fc07f0051020628f810d066607b4233407f8086003c1da94c509ba5aa2030c59f0a261a3c04c8489008a032449c974910b6238c05686b10941017600d90c4808700a42a4802b01d2010c61581ce8087008412d801b047e0aec0048131151a249c42d962301e100b600d8021075e4342015c0e703cd006e00d80fe8053006482e40218e2e13ec17b80fe803303fc27e96a880135d8c004809b0225002604d800900560674ac297a5004200642f78029049e08e406c818301620942015c4fd01de00b2014c01900125614010809b014a0aec014819929262164309807e80530aec2dc851b03e2184456f95e92b0a5e9400c809b005200ac25a871107e21fcc021823b0f821c24abd862f0c6e06ac0ff829c80870aec00c809b0aa20df427680e9098a5d44088402b830a05fc2a884ec8053011415d80190da61a3c38294cb0b72146c0f886112b0a006404d955100c20ee4134822a8013026c00481a70052013c0f5402981360084102803f003209c42f78029033a0aec5a0885910aa184c42688e7005607d4b8e825f03ca1f0401bd4c3296652a40bd805d0c621a4c0a084488057026c00c8029033a2d0415d88590c2652ec12f402981365ed4003871103e9002600c809b005201540ce819f005600dc5a08851285605e404d802900aa06740158b4110b2184c03f809b005201540ce802b1682215ca2c885511ce21643098039057600640cf85a50bde011c2d380430a920e0ca5480090221010e0b88055033a2d0442c88970b2a15d402181c52b76064407980f70f820172021cb4110ae516442c861300721704bf887e7008601740b581d10222089c06587090e223b4a02ecb4110aa239c426885111de00e403384c5015620e425984b70c5e0a14b3086570e021a1201bc09b013a00642d28029005601540ce819f0576008401b8045015a214402780e110ae516442c86130b82169c0ea956f01ae1c4407487c10e12002476984eb1b1500de02781528057026c0148055033a008400c85ef049e00ac0c1826d098a00da015c09b0042093c00c802900aa06740cf802b0a92060caed885110aa23bc42688e700ba08bc0b8809b0042093c136801900aa06742d382510b2a019c2ba811c80bb026c010824f04da01540ce80fb29e6169c128402b849e015446f819c8053026c015809b005217bc00c8021049e08e40c1826d016200de06c8250805300642d2809b0bde00a401b80fd065606745a082bb10fe25cc42c885508aa184c435805d00ff026c0ce82bb004200640ae94bb02b601c613d965880bb1544ac9808109da01c4446861a806f026c0148021033200642d285c1065606740cf8b410576216442b861328b208ec3e08709297600240c287111da6362cbe78e448053026c014804f021100a600c8021009e43242a8804f0032026c195819d09da03a2010c09b00565d8c38f809b007600dc00c809b004200a40fa85a5033e) (ReplayFast.packedGroup 6 0x152404e816901e61b24212409d82e20714bbd8135085e18ca03cc8e928b260d4212404b80e203da006c04b001a03e400480a6801b01c4025800d01ae0202006c425001a03f4262804b01f2027403880e32fe6079c26e80b3013e1a3c12b87eb00f205a2049d62b2d9e01a203cc0710bde03f4649807929ca58ac0c7809280f3065c1769810801b03f4262804b09fa01242f78043001a512c21280132d32027a025c0fd0012012c03c80b101fe0562025c04b01ff13f4071404b80e203f402584c501fe3232025c59f01fa012cac980ff8c2a109207ec03b0ea1008603897f280375d0c00d400180025d0c010401f803e000207dd7430a4a000200cc019000103e6bfd800081ef5d0cb914005800a054207ac18d0001034e069800081e75d0c5bd40f196360002077d74306fd0256ba1809481db5d0c2c040eb82160002074c2790001039eba1984481cb0ccc00040e3ad520002070d6330001037e71f800081bb5eec00040dbac9a000206cc4c30001035eaf8800081ab036c00040d1ab8e0002065d68b000103264af8000818f0bcc00040c393160002060d743078d02fe5448000817b518c000407780ee000205cd743259102ceba193b4815f5d0c9d740a7ae864eca051d7431fad0286ba18f9c813f5d0c9db409dae8645aa04dd74324d1025eba1926c81275d0c965408dae86121a043d74305b10206ba193aa80ff5d0c9d84079ae864eb203ad74324c901b6036800080e7037c000407181ce0002034c0d500010186068800080bf5084000405d83da000202cc1f30001014e0fb8000809f5d0c8a9404bae8645a2024c0dd0001010e28f8000808301e4000403b800213dcb54403580025d0c01a403780025d0c131953704520d6201ad00f17460d62019c0012e86014a018c00100ee09dca104013800a000420c801301a900beba1936525624d549a4915126a64d0402c81fc805b5d0c16b402ba7e213149ef40299832174c607401180020044a7287b30325007625b83290271006e43b807322bd0036bfb8000801700ac000400581420002001c2bb031500060278003000209240018001000a5d0c03881070f8200340ce800f007200240f3965904fe01a4aed885910aa215c309884d11ce5164c1a828d028e09ac15d8036800b0014bef824f000600040078107001a067400481712e86049c123800b0c2a01a40e28251098a53cc6c480fb033e1de40d3400d80aa0012005c247000608c49b786c90012049a001c00b000a01540ce804f001e00e400180092d561eec0e3811f18565d6c0bb87010d1e0072005c003000a15ac0e394652b6600ea002c0090016076c0028007809e003a002c0050266167c006819d0036001c014802d0aa202c401a824904a21f04088402d83ae131407c822d0a3a1c44ad98239052608ea014c1e7000d006eba18409000d003638d8006800b0014001400b8e3e001e002804f0002000a002cc2b02ee001400384f9008e51242b3819d004e58e4005970b0c7e0944192802880173ff4003400582ee143c2459743000e002402f94490ace5c4c0ce9639013218bc0028237045a06ac11982b32e1616a4ab58238800b159cb1c862f138651240ce8099001e00e4b8984f90402001434780a710b22144309956f0b3a2c542f181cd0f762dec35c4005a8920674b8982011386159cb1c800f00be002c002970b048d002eb8580fa800b18bc03380390a1e13e415982890992216442888551162225c477884d000a021c1ad8155023616542cd85750972002c18a86dd0de219fc70e400b8e021c1cb349465039a4dca003d743001606640a78007033a0034127801b0482003c0968161056e5f24615815b025a05840a78859116203ac339815c803708040d1835d02c100360058199001204a4003819d1856056c289814f0e0a010427c800d01ea61240ae80750fd625740759326801b056c382868f05760104059823d09f2003c5a08aaf10b21eec3098f8f287608143ac8bbf202e0a440f187a1091e123439888d502ba095c1ea40078126093c003829502b5002e00d800b048e00340ce8007052a0602006c00b001a30ac0c0400d8036002c123822d0092002409b802d091213e4347829103de565c7c785490f76013c0078aaf2c261c0426297690231002e00d802d005e00ec615804f008a026400484f9001e05dc5a0868f0e0a21644288aaf0c261eec14c8031046e00340198147098a55bc2ce800a806702fc13284f90242095c9b681cd064a5cec2778380806313e402287050d1e2abc3dd8f8f1682214404c84890a2658bc46282330b3a5cec0e6821904ae097a017c01b033a00ec003829502ed00b6157802d2e120672016c02d057600ea016c2af048e5c24141819c803700bc120800f0292024c0ce804501321a9c244801b00ce1314a79802d15ca0494bc896131cde214414381150aaa1884418402d8292024c0ce82af005a030c13a402d89f2272c3ee97ab06ba061c154401b82920024c118093033a051c38b80b92fe630ac019812d02ee29f4088816b0e0e1fac0d184771b6a085c08b400b8d1e04f2000c0010015003600480e280170024099400182ee0004347801b033a003c01c80990b3e144c0898b4105761c14557885910a2216c3e387bd0c26258cab7899901921ad436f848f001a1234317800b2e3602cc5f9809e8017)) (q (ReplayFast.packedGroup 6 0x161c06e80e5001a008416f828109e61c0401a958f002208940ca95db10aa21ac0388225032a0024021802b0cee19d40498549011e10841ab812f25365b0497f401188ea1204048936e8003002c003800300e20024021801501aa039402e800d0042008c0088001003a006c0b88078803b001c0018071001202c4af093f510a2167c619890527fa15d4037401b8006001c00a80d5001a0084000804300ba002403880e5004600449439295098a60cc94d4001a09e4fec00080b12531005600d8007000601c401080e325fa4fec27e84c5002a003200dc007000601c400480430042038c27e8093001a006c26293fd00f64fd200dc009002a4be4c1992fe802b001c7f48c8d0b4a067caee88df183254a442888550a92173ca1588ef109a324400d87e7086a5dec943400381fe003400a801d0016000a00ec00700962d0442c861310a20aec04c8009091224e401e4003802a000c00e800701fe00340258b4110ae516401780270066152424d95bb00e2020406797f1192100ce038800700962d0442a88e710ae51640228009295203ec9fb8a8d27fd00be003804b0aa213b4058807101f64ffa013c07100124a5c94e8a8d0c2a126c646401d800e03fc006804b1682216430982bb045e01c409185390e0255ecaf585cf18ae329412c8c7506ea19ec654400d803a001a001c0030066001a001c015001a000c013863701ca01b45a0885728b22144021807100ba01a416f806300460aec04c80090912002c04098490e0203d404b8195036a126c2ac803726d9009e072806d1682215447388590c26010415d8045002a2334a6184a10156152401380012515000e00a800d0576011403880430006076403080c300d201b416f8b4110b2215430988b111ce00bc46684a1015614e438086bb062a17541448051248900be31b8015001a010c038800303b201840368b4110ae516403482df00c6030c15d8045014a1a9c004800b01021c0404b849b098a00bc546933a8007005400682bb008a026400484890092000c056885910a2215c3099459009a005400682bb0092000ca6a854900e214e4380808b0f76173c49b8c35194a081cc134003802a0034052819f034a001c913863729e6000c91880cb0895012600a800d00e200240278195033e016c31b92ab0016292c957951d00924ac202dc015057601c409185d50a721c04abd404f802a003415d8045015a21544738007009e02dc028c5490576029435380710a721c0404587bb0b9e24dc16d8c56809f011400a800d057602b442b945910b2184c428809900121224026c637001600dc9a6803da9764e4a01bc939306a4d52006c071001a001a00ac007002a00ce07f801c802b001c025807100122d0415d885910a222c44778015006e02040058c8d0e02319cb6783171926204c9c9940b006617cc19493f2806f001c02582bb002a584c2a48b4110aa213401f807100860b7c02f806900c601dc04481550057011c013859b0f3202fa00ac00700e200240238043098a036400a82df01a2017c0348017004a01dc02980bf2b1e1e640024015800e13140258b4110b2258c45886130576002400a939300164fb438480df28060c5c32b95fd0d1e201c3704015807600cc9f9800b002a00aa019c071007900760048033003a01c424480210102002c06b8701009a00dc8cb919523121a3c02080d101be039416f86572c1644d2026c071234a46448d1868f0082034406f80e505be195cb05913c80931f0430a859f0912144cc1987eb0d1e2f3c3ed403780661854005804300e2024c00e96b100e2002c01e918e80670074038803d23150076005916100e2035c00e915b0042131403880430126003c8af84890066254449c861d170d00cea5d9162803b00848c9919b2726007401b94ba803b131401f895112aa23bc4738329093a53a42ba8549224605c42ca401b8096019c0bd88c302aa0404145859502be15d400e886e801f003c15784fd0092013c07880bb009a003400d81c92c51006e0078049055e013c026800d09fa02ec078930f0392090a007c00b00e200dc04a801b007603bc02880f92712011c7f7800f00860abc01980fb270602c492e8171038a5decab8803109b5014602382bb0146012c007403781f200ec0778043012a00240388f271e52456c8ae800f22c6002c01e861522c2024c30e817322b1003e021806d00e601d4028800f00c100d606886ed01bd006602d8019006a093401b4075808601b403980bc80df144c30a9758801f01bc0a28075001d01be037800e809b0134007405180a2003a039c073001d01b6036800e812f0334006409183521432047c38d02750206038853880ff010c29a407580da023a037c06d0121013e0249424809701c4006c00d007b010415280fa8033016c01a826306da021a006c01900aa003200cc019009d00360068019007a13f407e8075098a01c402184252896606c04b809b00265a6200cc425001a0064025800b012d012e00680190012026c07e8075098a01c402186d30fd6024c6494019801202a4010804b01fa0264038848902e201e400c80b9010202bc0cf81e700fe109449c825c803305c403c801900dd01e602e84908033059c2cf80a500860bf403c819501ce067c52580a108fa109400c80eb0c2a050c03b868f0e061fac064407981fa131401f80792952) (q (ReplayFast.packedGroup 4 0xb7c29c870102fa000407e80071b0a0044011400b802a002402180270016024a00ac0f90002001c00d80470076010c0748017004a1204219841d01fe00541b28033082a1e0c075803101c2083c014403380121e140194025802e006c02180e9011a00bc06083c900ba004c05a80f9000200ec20880ff06c9004e0048043002613ec27e8086802f010c0748009003610c41058215011a030c03083c9000b005c01280048067034c049402f81f21b143f384fb00fd00aeb64840700d1009e0138c8b191220146424027804e32ec40f8cac804f201c4098caa804703e40008009008e00ec796918101a61fac8c2401d81f20ffc8bf9131034245d200dc0f9008e00ec0218009000203f400d8c630f0a298c0498013018e034c27d95b918c2610c2408441189e0efc1e1881900d5006e07c8001001200ec62b880f003631749ed87110fd64f7a00dc0f90002002401d880f1016185462e8c5f0042038c38886810cea001c9bd84fd18a24f9461e80df2302020c02b93d2802b0174c2540118072517a006c03b26fd000e07c800180420004003800300e200240238043280241040058081280e024ca0487eb192613149f7804101be01f406e86772b1e31240428c0a8003001c025803f000601c4023804300020104062829f0186034406f80db0a72) (ReplayFast.packedGroup 3 0x6003403880012fe6003a000c01b001600140008433005d001602380430026120401940018016006c02180e901da001c0b880550012011c00081c50902087409a806500b2158c02f84f301be16242cc878301a6020401086810cf60064016400181f2002c02180e9000e05c403c80550002002401d808d003a0f2420a820b01860014030400b800e006cbbd800a800f006c00a8007001700bc0098026800f03e400a80010012006c01d804301fe007c1b2800b005610f40038c291026307a003c0f9008e0894110805311b61e0cac7807700be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34262 : (runProg 6 (evenMask 217) (s34262,get4 s34262 0) p34262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5902 := (m.poolC false [20] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [58] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6287 := (m.poolC false [12, 54] [58] 0 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 33] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6443 := (m.poolC false [20, 54] [58] 0 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h52 h80 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34262 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3265,Z6469,(R u1 Z3 1)⟩,⟨Z765,Z4072,Z7116,Z765⟩,⟨Z1511,Z4728,Z7834,Z1511⟩,⟨Z2406,Z5305,Z2406,Z2406⟩⟩,⟨⟨Z141,Z3454,Z6742,Z141⟩,⟨(R u91 Z980 91),Z4258,Z7255,(R u91 Z980 91)⟩,⟨(R u80 Z1644 80),(R Z4846 u8 8),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2691 116),Z5583,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3665,(R Z6873 u128 128),(R u1 Z417 1)⟩,⟨Z1201,Z4422,(R Z7397 u128 128),Z1201⟩,⟨(R u101 Z1937 101),Z4999,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2859,Z5991,Z2859,Z2859⟩⟩,⟨⟨Z619,Z3863,Z6996,Z619⟩,⟨(R u27 Z1365 27),(R Z4580 u100 100),(R (R Z7599 u21 21) u85 85),(R u27 Z1365 27)⟩,⟨(R u108 Z2200 108),(R Z5141 u112 112),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6187,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3281,Z6535,(R u65 Z24 65)⟩,⟨(R (R u80 Z827 80) u112 112),Z4120,Z7165,(R (R u80 Z827 80) u112 112)⟩,⟨Z1530,(R Z4762 u8 8),Z1530,Z1530⟩,⟨(R u57 Z2497 57),(R Z5398 u112 112),(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3514,(R Z6763 u128 128),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 Z1030 116),Z4304,Z7308,(R u116 Z1030 116)⟩,⟨(R Z1737 u38 38),(R Z4881 u8 8),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u101 Z2738 101),Z5650,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z481,Z3745,Z6911,Z481⟩,⟨Z1232,Z4464,Z7510,Z1232⟩,⟨(R u101 Z1995 101),Z5060,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2916 57),Z6034,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z681,Z3891,Z7034,Z681⟩,⟨(R u91 Z1390 91),Z4620,Z7643,(R u91 Z1390 91)⟩,⟨(R u37 Z2281 37),(R Z5175 u112 112),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3112 57),Z6251,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3335,Z6664,(R u1 Z40 1)⟩,⟨Z905,Z4156,Z7204,Z905⟩,⟨Z1548,(R Z4791 u8 8),Z1548,Z1548⟩,⟨(R u116 Z2571 116),Z5452,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z317,Z3572,Z6803,Z317⟩,⟨Z1114,Z4338,(R (R Z7330 u21 21) u85 85),Z1114⟩,⟨(R Z1815 u100 100),Z4915,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2794,Z5741,Z2794,Z2794⟩⟩,⟨⟨(R u27 Z522 27),Z3780,Z6947,(R u27 Z522 27)⟩,⟨Z1251,Z4510,(R Z7538 u128 128),Z1251⟩,⟨(R u121 Z2093 121),Z5086,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2939 121),Z6101,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z707,(R Z4004 u8 8),(R (R Z7055 u21 21) u85 85),Z707⟩,⟨(R u91 Z1423 91),(R Z4660 u112 112),Z7691,(R u91 Z1423 91)⟩,⟨Z2329,Z5203,Z2329,Z2329⟩,⟨Z3172,(R (R Z6350 u21 21) u85 85),Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z87,Z3385,Z6720,Z87⟩,⟨Z932,Z4202,Z7227,Z932⟩,⟨(R u91 Z1584 91),(R Z4811 u8 8),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2623 116),Z5507,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z385,Z3620,Z6827,Z385⟩,⟨Z1154,Z4378,Z7357,Z1154⟩,⟨(R u101 Z1893 101),Z4967,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2828,Z5882,Z2828,Z2828⟩⟩,⟨⟨(R Z589 u44 44),Z3823,(R (R Z6969 u21 21) u85 85),(R Z589 u44 44)⟩,⟨Z1330,Z4542,(R (R Z7575 u21 21) u85 85),Z1330⟩,⟨(R u108 Z2145 108),Z5112,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2955 57),Z6150,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z739,(R Z4036 u8 8),Z7092,Z739⟩,⟨(R Z1494 u85 85),Z4688,(R Z7758 u128 128),(R Z1494 u85 85)⟩,⟨Z2374,Z5245,Z2374,Z2374⟩,⟨(R Z3206 u128 128),(R (R Z6413 u21 21) u85 85),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3269,Z6486,(R u1 Z9 1)⟩,⟨(R u80 Z805 80),Z4080,Z7128,(R u80 Z805 80)⟩,⟨Z1516,(R Z4736 u8 8),(R Z7841 u128 128),Z1516⟩,⟨Z2427,Z5329,Z2427,Z2427⟩⟩,⟨⟨(R Z163 u8 8),Z3463,(R Z6747 u128 128),(R Z163 u8 8)⟩,⟨Z1001,Z4270,Z7263,Z1001⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z4857 u8 8),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 (R Z2698 u100 100) 116),Z5592,(R u116 (R Z2698 u100 100) 116),(R u116 (R Z2698 u100 100) 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3707,(R Z6882 u128 128),(R u65 Z443 65)⟩,⟨Z1208,(R Z4432 u100 100),(R (R Z7492 u21 21) u85 85),Z1208⟩,⟨(R u101 Z1941 101),Z5034,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2874,Z6007,Z2874,Z2874⟩⟩,⟨⟨Z643,Z3873,Z7003,Z643⟩,⟨(R u27 Z1377 27),(R Z4586 u100 100),(R (R Z7620 u21 21) u85 85),(R u27 Z1377 27)⟩,⟨Z2222,(R (R Z5150 u100 100) u112 112),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6199,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3285,Z6562,(R u65 Z28 65)⟩,⟨(R u65 Z859 65),Z4130,(R (R Z7175 u21 21) u85 85),(R u65 Z859 65)⟩,⟨Z1535,(R Z4767 u8 8),Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z5406,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3540,Z6768,(R (R Z270 u8 8) u38 38)⟩,⟨(R u116 Z1034 116),Z4312,Z7314,(R u116 Z1034 116)⟩,⟨(R Z1762 u100 100),(R (R Z4886 u8 8) u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2758,(R Z5667 u100 100),Z2758,Z2758⟩⟩,⟨⟨Z498,Z3750,(R Z6916 u128 128),Z498⟩,⟨Z1237,Z4472,Z7519,Z1237⟩,⟨(R u101 Z1999 101),Z5067,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2924 57),(R (R Z6052 u21 21) u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z691,(R Z3978 u8 8),Z7039,Z691⟩,⟨(R u27 Z1395 27),Z4634,Z7650,(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),Z5179,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3132 121),Z6260,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R Z6688 u128 128),(R u1 Z44 1)⟩,⟨Z909,Z4172,Z7210,Z909⟩,⟨Z1553,(R Z4798 u8 8),Z1553,Z1553⟩,⟨(R u116 Z2580 116),(R Z5474 u112 112),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3578,(R (R Z6808 u21 21) u85 85),(R Z323 u8 8)⟩,⟨Z1135,Z4346,Z7334,Z1135⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z4922,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨Z2801,(R (R Z5754 u100 100) u112 112),Z2801,Z2801⟩⟩,⟨⟨(R u91 Z550 91),Z3787,Z6953,(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4518,(R Z7556 u128 128),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R Z5095 u112 112),Z2117,Z2117⟩,⟨(R u121 Z2943 121),Z6113,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4012 u8 8) u100 100),Z7059,(R u80 Z711 80)⟩,⟨(R u91 Z1427 91),(R Z4666 u112 112),Z7699,(R u91 Z1427 91)⟩,⟨Z2335,Z5210,Z2335,Z2335⟩,⟨Z3178,Z6366,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3413,Z6726,(R u1 Z99 1)⟩,⟨Z936,Z4224,Z7233,Z936⟩,⟨(R u91 Z1591 91),(R Z4818 u8 8),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 Z2630 116),Z5529,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u104 Z389 104),Z3637,Z6842,(R u104 Z389 104)⟩,⟨Z1168,Z4386,Z7364,Z1168⟩,⟨(R u101 Z1897 101),Z4979,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2834,Z5930,Z2834,Z2834⟩⟩,⟨⟨(R u80 Z596 80),Z3833,Z6973,(R u80 Z596 80)⟩,⟨Z1345,Z4550,(R (R Z7579 u21 21) u85 85),Z1345⟩,⟨(R u108 Z2155 108),Z5119,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2975 121),(R Z6165 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4044 u8 8),(R (R Z7097 u21 21) u85 85),(R Z749 u16 16)⟩,⟨(R Z1499 u85 85),Z4698,(R Z7767 u128 128),(R Z1499 u85 85)⟩,⟨(R Z2379 u112 112),Z5253,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨Z3211,(R (R Z6429 u21 21) u85 85),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3273,Z6497,(R u1 Z15 1)⟩,⟨(R u80 Z811 80),Z4100,(R Z7136 u128 128),(R u80 Z811 80)⟩,⟨Z1520,(R Z4753 u8 8),(R Z7852 u128 128),Z1520⟩,⟨(R Z2432 u112 112),Z5347,(R Z2432 u112 112),(R Z2432 u112 112)⟩⟩,⟨⟨(R Z190 u100 100),Z3483,Z6752,(R Z190 u100 100)⟩,⟨(R Z1013 u52 52),Z4278,Z7281,(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z4866 u8 8) u100 100),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2706 37),(R Z5601 u112 112),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z459,Z3718,(R Z6900 u128 128),Z459⟩,⟨Z1216,Z4446,(R (R Z7499 u21 21) u85 85),Z1216⟩,⟨(R u37 Z1971 37),Z5042,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z6020,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨Z669,Z3880,(R Z7008 u128 128),Z669⟩,⟨(R u91 Z1381 91),(R Z4596 u112 112),(R (R Z7625 u21 21) u85 85),(R u91 Z1381 91)⟩,⟨(R u108 Z2265 108),Z5159,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z6230 u128 128),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3317,Z6577,(R u65 Z32 65)⟩,⟨Z885,Z4138,Z7179,Z885⟩,⟨Z1540,(R Z4772 u8 8),Z1540,Z1540⟩,⟨Z2547,(R Z5424 u112 112),Z2547,Z2547⟩⟩,⟨⟨Z287,Z3550,Z6776,Z287⟩,⟨Z1106,Z4320,(R Z7319 u128 128),Z1106⟩,⟨Z1786,(R Z4891 u8 8),Z1786,Z1786⟩,⟨Z2771,(R Z5691 u112 112),Z2771,Z2771⟩⟩,⟨⟨Z506,Z3758,Z6922,Z506⟩,⟨Z1242,(R Z4488 u112 112),Z7526,Z1242⟩,⟨(R (R u104 (R Z2058 u100 100) 104) u112 112),Z5072,(R (R u104 (R Z2058 u100 100) 104) u112 112),(R (R u104 (R Z2058 u100 100) 104) u112 112)⟩,⟨(R u57 Z2929 57),Z6078,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u80 Z698 80),(R Z3988 u8 8),Z7043,(R u80 Z698 80)⟩,⟨(R u27 Z1399 27),Z4644,Z7658,(R u27 Z1399 27)⟩,⟨(R u101 Z2310 101),Z5184,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),Z6276,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3372,(R Z6706 u128 128),(R u65 Z64 65)⟩,⟨Z920,Z4180,(R (R Z7215 u21 21) u85 85),Z920⟩,⟨(R u27 Z1560 27),(R (R Z4803 u8 8) u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2585,(R Z5490 u112 112),Z2585,Z2585⟩⟩,⟨⟨Z348,Z3593,(R (R Z6815 u21 21) u85 85),Z348⟩,⟨Z1140,Z4356,Z7343,Z1140⟩,⟨(R u37 Z1881 37),Z4934,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2805,(R (R Z5773 u100 100) u112 112),Z2805,Z2805⟩⟩,⟨⟨(R u91 Z558 91),Z3810,(R Z6958 u128 128),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4526 u112 112),Z7564,(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2135,Z5100,Z2135,Z2135⟩,⟨(R u57 Z2947 57),Z6125,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z715,(R Z4020 u8 8),Z7066,Z715⟩,⟨Z1447,(R Z4670 u112 112),Z7735,Z1447⟩,⟨Z2342,Z5217,Z2342,Z2342⟩,⟨Z3192,(R Z6400 u128 128),Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3433,Z6731,(R u65 Z117 65)⟩,⟨(R u27 Z947 27),Z4242,Z7239,(R u27 Z947 27)⟩,⟨(R u91 Z1598 91),(R Z4825 u8 8),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2675 116),(R Z5547 u100 100),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨(R u104 Z395 104),Z3644,(R Z6847 u128 128),(R u104 Z395 104)⟩,⟨Z1193,Z4398,(R Z7369 u128 128),Z1193⟩,⟨(R u101 Z1902 101),Z4986,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2841,Z5963,Z2841,Z2841⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3840,Z6980,(R u108 (R u80 Z604 80) 108)⟩,⟨Z1353,(R (R Z4564 u100 100) u112 112),(R (R Z7586 u21 21) u85 85),Z1353⟩,⟨(R u108 Z2159 108),(R Z5128 u100 100),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2979 121),Z6171,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u80 Z754 80),Z4052,(R (R Z7104 u21 21) u85 85),(R u80 Z754 80)⟩,⟨Z1503,Z4712,Z7785,Z1503⟩,⟨Z2383,(R Z5285 u112 112),Z2383,Z2383⟩,⟨Z3234,(R (R Z6441 u21 21) u85 85),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3277,Z6526,(R u65 Z20 65)⟩,⟨(R u80 Z820 80),Z4112,Z7143,(R u80 Z820 80)⟩,⟨Z1526,(R (R Z4758 u8 8) u100 100),Z1526,Z1526⟩,⟨(R (R Z2458 u16 16) u44 44),Z5360,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3496,Z6758,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1021,Z4292,Z7290,Z1021⟩,⟨Z1712,(R Z4873 u8 8),Z1712,Z1712⟩,⟨(R Z2722 u21 21),(R Z5636 u112 112),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z472,Z3724,Z6905,Z472⟩,⟨(R Z1226 u8 8),Z4456,Z7503,(R Z1226 u8 8)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z5049,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u116 Z2898 116),(R Z6026 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z677,Z3886,(R Z7026 u128 128),Z677⟩,⟨(R u91 Z1385 91),Z4612,(R (R (R Z7632 u21 21) u85 85) u128 128),(R u91 Z1385 91)⟩,⟨(R (R u108 (R Z2274 u100 100) 108) u112 112),Z5171,(R (R u108 (R Z2274 u100 100) 108) u112 112),(R (R u108 (R Z2274 u100 100) 108) u112 112)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6245,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3323,Z6595,(R u1 Z36 1)⟩,⟨Z896,Z4148,Z7186,Z896⟩,⟨Z1544,(R Z4782 u8 8),Z1544,Z1544⟩,⟨(R Z2563 u52 52),Z5432,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z296,Z3566,Z6794,Z296⟩,⟨Z1110,Z4328,(R (R Z7323 u21 21) u85 85),Z1110⟩,⟨Z1791,(R Z4902 u8 8),Z1791,Z1791⟩,⟨(R Z2778 u38 38),Z5699,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z510,Z3764,Z6929,Z510⟩,⟨Z1246,Z4502,Z7533,Z1246⟩,⟨(R (R u104 (R Z2062 u100 100) 104) u112 112),(R Z5081 u112 112),(R (R u104 (R Z2062 u100 100) 104) u112 112),(R (R u104 (R Z2062 u100 100) 104) u112 112)⟩,⟨(R u121 Z2933 121),Z6094,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z703,(R Z3996 u8 8),Z7050,Z703⟩,⟨(R u27 Z1403 27),(R Z4652 u112 112),Z7679,(R u27 Z1403 27)⟩,⟨(R u101 Z2317 101),Z5191,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3155,Z6287,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3378,Z6715,(R u65 Z68 65)⟩,⟨Z927,Z4188,(R (R Z7221 u21 21) u85 85),Z927⟩,⟨(R u27 Z1570 27),(R Z4807 u8 8),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2606,Z5500,Z2606,Z2606⟩⟩,⟨⟨Z380,Z3604,Z6820,Z380⟩,⟨(R Z1145 u85 85),Z4364,Z7350,(R Z1145 u85 85)⟩,⟨(R u101 Z1889 101),(R Z4945 u112 112),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2811,(R Z5844 u112 112),Z2811,Z2811⟩⟩,⟨⟨Z579,Z3816,(R (R Z6962 u21 21) u85 85),Z579⟩,⟨Z1319,Z4534,(R (R Z7568 u21 21) u85 85),Z1319⟩,⟨(R Z2139 u44 44),Z5107,(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u57 Z2951 57),Z6131,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z724,(R Z4028 u8 8),Z7084,Z724⟩,⟨(R Z1472 u21 21),Z4678,(R Z7740 u128 128),(R Z1472 u21 21)⟩,⟨(R Z2351 u38 38),(R Z5240 u112 112),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3202,(R (R Z6405 u21 21) u85 85),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3439,Z6736,(R u65 Z127 65)⟩,⟨(R u91 Z971 91),Z4250,Z7248,(R u91 Z971 91)⟩,⟨(R Z1627 u16 16),(R Z4841 u8 8),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u116 Z2682 116),(R Z5571 u112 112),(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3653,Z6854,(R u104 (R u80 Z399 80) 104)⟩,⟨(R Z1197 u85 85),Z4414,Z7389,(R Z1197 u85 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z4994,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2855,(R (R Z5977 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨(R u80 Z608 80),Z3859,Z6986,(R u80 Z608 80)⟩,⟨Z1357,(R Z4572 u100 100),(R (R Z7592 u21 21) u85 85),Z1357⟩,⟨(R Z2193 u44 44),Z5133,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z2998,Z6180,Z2998,Z2998⟩⟩,⟨⟨(R u80 Z759 80),Z4062,Z7109,(R u80 Z759 80)⟩,⟨Z1507,Z4720,(R Z7790 u128 128),Z1507⟩,⟨Z2394,(R Z5296 u112 112),Z2394,Z2394⟩,⟨(R Z3259 u128 128),(R (R (R Z6446 u21 21) u85 85) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3266,Z6481,(R u1 Z5 1)⟩,⟨Z770,Z4074,Z7118,Z770⟩,⟨Z1512,Z4730,Z7835,Z1512⟩,⟨Z2408,Z5310,Z2408,Z2408⟩⟩,⟨⟨Z157,Z3456,Z6743,Z157⟩,⟨Z985,Z4262,(R Z7256 u128 128),Z985⟩,⟨(R u80 Z1646 80),(R Z4847 u8 8),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z5587,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3666,Z6875,(R u65 Z434 65)⟩,⟨Z1202,Z4424,(R (R Z7489 u21 21) u85 85),Z1202⟩,⟨(R u101 Z1938 101),Z5000,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2861,Z5993,Z2861,Z2861⟩⟩,⟨⟨Z621,Z3864,Z6998,Z621⟩,⟨(R u27 Z1368 27),(R Z4582 u100 100),(R (R Z7602 u21 21) u85 85),(R u27 Z1368 27)⟩,⟨(R u108 Z2201 108),Z5145,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6189,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3282,Z6548,(R u65 Z25 65)⟩,⟨(R (R u80 Z828 80) u112 112),Z4122,(R Z7166 u128 128),(R (R u80 Z828 80) u112 112)⟩,⟨Z1531,(R Z4763 u8 8),Z1531,Z1531⟩,⟨(R u57 Z2503 57),(R Z5400 u112 112),(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3515,Z6765,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1031 116),Z4306,Z7309,(R u116 Z1031 116)⟩,⟨(R Z1759 u100 100),(R Z4882 u8 8),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u101 Z2740 101),(R Z5656 u112 112),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z484,Z3746,Z6912,Z484⟩,⟨Z1234,Z4466,Z7512,Z1234⟩,⟨(R u101 Z1996 101),Z5061,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2917 57),Z6046,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z688,Z3892,(R Z7035 u128 128),Z688⟩,⟨(R u91 Z1391 91),(R Z4622 u112 112),Z7646,(R u91 Z1391 91)⟩,⟨(R u37 Z2284 37),(R Z5176 u112 112),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3117 57),Z6253,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3337,Z6666,(R u1 Z41 1)⟩,⟨Z906,(R Z4162 u112 112),Z7205,Z906⟩,⟨Z1549,(R (R Z4792 u8 8) u112 112),Z1549,Z1549⟩,⟨Z2574,Z5462,Z2574,Z2574⟩⟩,⟨⟨Z320,Z3574,(R Z6805 u128 128),Z320⟩,⟨Z1115,Z4340,(R (R (R Z7331 u21 21) u85 85) u128 128),Z1115⟩,⟨Z1817,Z4916,Z1817,Z1817⟩,⟨Z2795,Z5749,Z2795,Z2795⟩⟩,⟨⟨(R u27 Z531 27),Z3783,Z6948,(R u27 Z531 27)⟩,⟨Z1253,Z4512,Z7552,Z1253⟩,⟨(R u121 Z2100 121),Z5088,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2940 121),Z6105,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4006 u8 8),Z7056,(R u80 Z708 80)⟩,⟨(R u91 Z1424 91),(R Z4662 u112 112),Z7694,(R u91 Z1424 91)⟩,⟨Z2330,Z5205,Z2330,Z2330⟩,⟨Z3173,Z6354,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z88,Z3386,Z6721,Z88⟩,⟨Z933,Z4210,Z7228,Z933⟩,⟨(R u91 Z1585 91),(R Z4812 u8 8),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2624 116),Z5516,(R u116 Z2624 116),(R u116 Z2624 116)⟩⟩,⟨⟨(R u104 Z386 104),Z3632,Z6830,(R u104 Z386 104)⟩,⟨Z1156,Z4380,Z7359,Z1156⟩,⟨(R u101 Z1894 101),Z4968,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2829,Z5890,Z2829,Z2829⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3824,(R (R (R Z6970 u21 21) u85 85) u128 128),(R (R Z590 u16 16) u44 44)⟩,⟨Z1331,Z4544,(R (R Z7576 u21 21) u85 85),Z1331⟩,⟨(R u108 Z2147 108),Z5113,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2956 57),Z6152,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z740,(R Z4038 u8 8),(R Z7094 u128 128),Z740⟩,⟨(R Z1495 u85 85),Z4690,Z7760,(R Z1495 u85 85)⟩,⟨(R Z2376 u112 112),(R Z5248 u100 100),(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R Z3207 u128 128),(R (R Z6414 u21 21) u85 85),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3270,Z6487,(R u1 Z10 1)⟩,⟨(R u80 Z806 80),(R Z4084 u100 100),Z7132,(R u80 Z806 80)⟩,⟨Z1517,(R Z4750 u8 8),(R Z7842 u128 128),Z1517⟩,⟨(R Z2429 u112 112),(R Z5333 u112 112),(R Z2429 u112 112),(R Z2429 u112 112)⟩⟩,⟨⟨(R Z164 u8 8),Z3465,Z6748,(R Z164 u8 8)⟩,⟨Z1006,Z4272,(R Z7264 u128 128),Z1006⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z4858 u8 8),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 (R Z2699 u100 100) 116),Z5593,(R u116 (R Z2699 u100 100) 116),(R u116 (R Z2699 u100 100) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3708,(R Z6883 u128 128),(R u65 Z447 65)⟩,⟨Z1210,Z4436,(R (R Z7495 u21 21) u85 85),Z1210⟩,⟨Z1958,(R Z5036 u112 112),Z1958,Z1958⟩,⟨(R u116 Z2886 116),Z6009,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z665,Z3874,Z7004,Z665⟩,⟨(R u91 Z1378 91),(R Z4588 u100 100),(R (R Z7621 u21 21) u85 85),(R u91 Z1378 91)⟩,⟨(R u108 Z2252 108),(R Z5153 u100 100),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3052,Z6213,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3286,Z6564,(R u65 Z29 65)⟩,⟨(R u65 Z866 65),Z4132,Z7176,(R u65 Z866 65)⟩,⟨Z1537,(R Z4768 u8 8),Z1537,Z1537⟩,⟨(R u121 Z2532 121),Z5407,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3545,Z6769,(R (R Z271 u8 8) u38 38)⟩,⟨(R u116 Z1035 116),Z4314,Z7315,(R u116 Z1035 116)⟩,⟨Z1763,(R (R Z4887 u8 8) u112 112),Z1763,Z1763⟩,⟨Z2760,(R Z5669 u100 100),Z2760,Z2760⟩⟩,⟨⟨Z499,Z3754,Z6918,Z499⟩,⟨Z1238,(R Z4476 u100 100),Z7520,Z1238⟩,⟨(R u101 Z2000 101),Z5068,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2925 57),Z6062,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R Z694 u16 16),(R Z3980 u8 8),(R (R Z7040 u21 21) u85 85),(R Z694 u16 16)⟩,⟨(R u27 Z1396 27),Z4638,Z7654,(R u27 Z1396 27)⟩,⟨Z2299,Z5180,Z2299,Z2299⟩,⟨(R u121 Z3136 121),Z6270,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,Z6702,(R u1 Z45 1)⟩,⟨Z910,Z4174,Z7212,Z910⟩,⟨(R u27 Z1554 27),(R Z4799 u8 8),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2581 116),Z5479,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3579,(R (R Z6809 u21 21) u85 85),(R Z324 u8 8)⟩,⟨Z1136,Z4348,Z7337,Z1136⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),Z4925,(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨Z2802,(R Z5759 u100 100),Z2802,Z2802⟩⟩,⟨⟨(R u91 Z554 91),Z3789,Z6954,(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4520,Z7558,(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2122,Z5096,Z2122,Z2122⟩,⟨(R u121 Z2944 121),Z6114,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u80 Z712 80),(R Z4014 u8 8),Z7062,(R u80 Z712 80)⟩,⟨(R u91 Z1428 91),(R Z4667 u112 112),Z7703,(R u91 Z1428 91)⟩,⟨Z2336,Z5214,Z2336,Z2336⟩,⟨Z3180,Z6390,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3415,Z6728,(R u1 Z101 1)⟩,⟨(R u27 Z938 27),(R Z4226 u112 112),Z7235,(R u27 Z938 27)⟩,⟨(R u91 Z1592 91),(R (R Z4819 u8 8) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2639,(R Z5532 u100 100),Z2639,Z2639⟩⟩,⟨⟨(R u80 Z390 80),Z3639,Z6843,(R u80 Z390 80)⟩,⟨(R Z1170 u21 21),Z4390,Z7365,(R Z1170 u21 21)⟩,⟨(R u101 Z1898 101),Z4983,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2837,Z5958,Z2837,Z2837⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3835,Z6976,(R u108 (R u80 Z598 80) 108)⟩,⟨Z1347,Z4552,(R (R Z7582 u21 21) u85 85),Z1347⟩,⟨(R u108 Z2156 108),(R Z5120 u112 112),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2976 121),(R Z6166 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u80 Z751 80),(R Z4046 u8 8),(R (R Z7098 u21 21) u85 85),(R u80 Z751 80)⟩,⟨Z1500,Z4704,(R Z7768 u128 128),Z1500⟩,⟨Z2380,Z5255,Z2380,Z2380⟩,⟨Z3219,(R (R Z6430 u21 21) u85 85),Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3274,Z6498,(R u1 Z17 1)⟩,⟨(R u80 Z814 80),Z4106,Z7139,(R u80 Z814 80)⟩,⟨Z1523,(R Z4754 u8 8),Z1523,Z1523⟩,⟨(R Z2433 u112 112),Z5349,(R Z2433 u112 112),(R Z2433 u112 112)⟩⟩,⟨⟨(R Z191 u100 100),Z3488,Z6753,(R Z191 u100 100)⟩,⟨(R Z1014 u52 52),(R Z4286 u112 112),(R Z7282 u128 128),(R Z1014 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z4867 u8 8) u100 100),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2708 37),Z5606,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z460,Z3719,Z6901,Z460⟩,⟨(R Z1222 u8 8),Z4448,(R (R (R Z7500 u21 21) u85 85) u128 128),(R Z1222 u8 8)⟩,⟨(R u37 Z1972 37),Z5044,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u116 Z2892 116),Z6022,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z670,Z3881,Z7022,Z670⟩,⟨(R u91 Z1382 91),Z4600,(R (R (R Z7626 u21 21) u85 85) u128 128),(R u91 Z1382 91)⟩,⟨(R (R u108 (R Z2270 u100 100) 108) u112 112),Z5162,(R (R u108 (R Z2270 u100 100) 108) u112 112),(R (R u108 (R Z2270 u100 100) 108) u112 112)⟩,⟨(R (R Z3077 u44 44) u52 52),(R Z6232 u128 128),(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3319,Z6580,(R u65 Z33 65)⟩,⟨Z890,Z4140,Z7182,Z890⟩,⟨Z1541,(R Z4776 u8 8),Z1541,Z1541⟩,⟨Z2548,Z5428,Z2548,Z2548⟩⟩,⟨⟨Z289,Z3551,Z6777,Z289⟩,⟨Z1107,Z4322,(R (R Z7320 u21 21) u85 85),Z1107⟩,⟨Z1787,(R Z4892 u8 8),Z1787,Z1787⟩,⟨(R Z2774 u38 38),Z5693,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z507,Z3760,Z6923,Z507⟩,⟨Z1243,Z4492,Z7528,Z1243⟩,⟨(R (R u104 (R Z2059 u100 100) 104) u112 112),Z5073,(R (R u104 (R Z2059 u100 100) 104) u112 112),(R (R u104 (R Z2059 u100 100) 104) u112 112)⟩,⟨(R u121 Z2930 121),Z6081,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u80 Z699 80),(R Z3990 u8 8),Z7044,(R u80 Z699 80)⟩,⟨(R u27 Z1400 27),Z4646,Z7673,(R u27 Z1400 27)⟩,⟨(R u101 Z2311 101),Z5185,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),Z6282,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z6708 u128 128),(R u65 Z65 65)⟩,⟨Z921,Z4182,(R (R Z7216 u21 21) u85 85),Z921⟩,⟨(R u27 Z1564 27),(R Z4804 u8 8),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2586,(R Z5491 u112 112),Z2586,Z2586⟩⟩,⟨⟨Z349,Z3595,(R (R Z6816 u21 21) u85 85),Z349⟩,⟨(R Z1142 u85 85),Z4358,Z7344,(R Z1142 u85 85)⟩,⟨(R u37 Z1883 37),Z4935,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,(R Z5784 u100 100),Z2806,Z2806⟩⟩,⟨⟨Z560,Z3811,(R (R Z6959 u21 21) u85 85),Z560⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4528 u112 112),(R Z7565 u128 128),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2136,Z5101,Z2136,Z2136⟩,⟨(R u57 Z2948 57),Z6126,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z716,(R (R Z4022 u8 8) u112 112),(R Z7067 u128 128),Z716⟩,⟨(R Z1468 u21 21),(R Z4671 u112 112),Z7736,(R Z1468 u21 21)⟩,⟨Z2345,Z5221,Z2345,Z2345⟩,⟨Z3193,(R (R Z6401 u21 21) u85 85),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3434,Z6732,(R u65 Z118 65)⟩,⟨(R u27 Z951 27),Z4244,Z7242,(R u27 Z951 27)⟩,⟨Z1603,(R Z4826 u8 8),Z1603,Z1603⟩,⟨(R u116 Z2677 116),(R Z5550 u100 100),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R u80 Z396 80),Z3645,Z6850,(R u80 Z396 80)⟩,⟨Z1194,Z4402,Z7385,Z1194⟩,⟨(R u101 Z1903 101),Z4989,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2850,Z5965,Z2850,Z2850⟩⟩,⟨⟨Z605,Z3841,(R Z6981 u128 128),Z605⟩,⟨Z1354,(R Z4566 u100 100),(R (R (R Z7587 u21 21) u85 85) u128 128),Z1354⟩,⟨Z2168,Z5129,Z2168,Z2168⟩,⟨(R u121 Z2980 121),Z6177,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z755 80),Z4054,(R (R Z7105 u21 21) u85 85),(R u80 Z755 80)⟩,⟨Z1504,Z4714,(R Z7786 u128 128),Z1504⟩,⟨Z2388,(R Z5292 u112 112),Z2388,Z2388⟩,⟨Z3251,(R (R Z6442 u21 21) u85 85),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3278,Z6528,(R u65 Z21 65)⟩,⟨(R u80 Z824 80),Z4114,(R Z7144 u128 128),(R u80 Z824 80)⟩,⟨Z1527,(R Z4759 u8 8),Z1527,Z1527⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),(R Z5376 u100 100),(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3508,Z6759,(R u37 (R u1 Z207 1) 37)⟩,⟨(R u116 Z1022 116),Z4298,(R Z7291 u128 128),(R u116 Z1022 116)⟩,⟨Z1726,(R Z4874 u8 8),Z1726,Z1726⟩,⟨(R u101 Z2729 101),Z5641,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z475,Z3739,Z6906,Z475⟩,⟨(R Z1227 u8 8),Z4458,Z7506,(R Z1227 u8 8)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z5054,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u104 Z2901 104),(R Z6027 u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z678,Z3887,Z7028,Z678⟩,⟨(R u91 Z1387 91),Z4614,Z7633,(R u91 Z1387 91)⟩,⟨(R (R u108 (R Z2275 u100 100) 108) u112 112),(R Z5172 u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112),(R (R u108 (R Z2275 u100 100) 108) u112 112)⟩,⟨Z3105,Z6247,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3327,(R Z6598 u128 128),(R u1 Z37 1)⟩,⟨Z898,(R Z4150 u100 100),(R Z7187 u128 128),Z898⟩,⟨Z1545,(R Z4783 u8 8),Z1545,Z1545⟩,⟨(R Z2565 u52 52),Z5440,(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z297,Z3568,Z6796,Z297⟩,⟨Z1111,(R Z4332 u100 100),(R (R Z7326 u21 21) u85 85),Z1111⟩,⟨(R Z1812 u100 100),(R Z4903 u8 8),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2779 u38 38),Z5700,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z511,Z3775,Z6930,Z511⟩,⟨Z1247,Z4504,Z7534,Z1247⟩,⟨(R (R u104 (R Z2063 u100 100) 104) u112 112),Z5082,(R (R u104 (R Z2063 u100 100) 104) u112 112),(R (R u104 (R Z2063 u100 100) 104) u112 112)⟩,⟨(R u121 Z2934 121),Z6095,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z704,(R Z3998 u8 8),Z7051,Z704⟩,⟨(R u27 Z1404 27),(R Z4654 u112 112),Z7680,(R u27 Z1404 27)⟩,⟨(R u101 Z2320 101),Z5192,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3158,Z6288,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3380,Z6717,(R u65 Z69 65)⟩,⟨Z929,Z4190,(R (R Z7222 u21 21) u85 85),Z929⟩,⟨(R u27 Z1571 27),(R Z4808 u8 8),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2616 u52 52),Z5503,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R u80 Z381 80),Z3613,Z6823,(R u80 Z381 80)⟩,⟨(R Z1146 u85 85),Z4366,Z7351,(R Z1146 u85 85)⟩,⟨(R u101 Z1890 101),Z4947,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2815,(R Z5849 u112 112),Z2815,Z2815⟩⟩,⟨⟨(R Z586 u16 16),Z3817,(R (R Z6965 u21 21) u85 85),(R Z586 u16 16)⟩,⟨Z1324,Z4536,(R (R Z7569 u21 21) u85 85),Z1324⟩,⟨(R Z2140 u44 44),(R Z5108 u112 112),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2952 57),Z6135,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z735,(R Z4030 u8 8),Z7085,Z735⟩,⟨(R Z1473 u21 21),Z4680,Z7754,(R Z1473 u21 21)⟩,⟨(R Z2353 u38 38),Z5241,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3203,(R (R Z6408 u21 21) u85 85),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3441,Z6737,(R u65 Z129 65)⟩,⟨(R u91 Z973 91),Z4252,Z7251,(R u91 Z973 91)⟩,⟨(R Z1629 u16 16),(R (R Z4842 u8 8) u112 112),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u116 Z2684 116),Z5572,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u1 Z408 1),Z3658,(R Z6855 u128 128),(R u1 Z408 1)⟩,⟨(R Z1198 u85 85),Z4416,Z7390,(R Z1198 u85 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),(R Z4995 u112 112),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2856,(R (R Z5978 u21 21) u85 85),Z2856,Z2856⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3860,Z6990,(R u108 (R u80 Z609 80) 108)⟩,⟨Z1358,(R Z4574 u100 100),(R (R Z7594 u21 21) u85 85),Z1358⟩,⟨(R Z2195 u44 44),Z5135,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z6181 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u80 Z760 80),Z4064,Z7112,(R u80 Z760 80)⟩,⟨Z1508,Z4722,Z7794,Z1508⟩,⟨Z2398,Z5298,Z2398,Z2398⟩,⟨(R Z3260 u128 128),Z6454,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3267,Z6482,(R u1 Z6 1)⟩,⟨Z776,Z4076,Z7119,Z776⟩,⟨Z1513,Z4732,(R Z7836 u128 128),Z1513⟩,⟨Z2420,Z5327,Z2420,Z2420⟩⟩,⟨⟨Z161,Z3460,Z6745,Z161⟩,⟨Z989,Z4264,Z7259,Z989⟩,⟨(R u80 Z1649 80),(R (R Z4852 u8 8) u112 112),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 (R Z2696 u100 100) 116),(R Z5588 u100 100),(R u116 (R Z2696 u100 100) 116),(R u116 (R Z2696 u100 100) 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3668,Z6876,(R u65 Z437 65)⟩,⟨Z1205,Z4426,(R (R Z7490 u21 21) u85 85),Z1205⟩,⟨(R u101 Z1939 101),Z5027,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2863,Z5995,Z2863,Z2863⟩⟩,⟨⟨Z639,Z3866,Z6999,Z639⟩,⟨(R u27 Z1371 27),(R Z4584 u100 100),(R (R Z7603 u21 21) u85 85),(R u27 Z1371 27)⟩,⟨(R u108 Z2203 108),Z5147,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6194,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3283,Z6558,(R u65 Z26 65)⟩,⟨(R (R u80 Z829 80) u112 112),Z4124,(R Z7172 u128 128),(R (R u80 Z829 80) u112 112)⟩,⟨Z1532,(R Z4765 u8 8),Z1532,Z1532⟩,⟨(R u121 Z2516 121),Z5403,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z247,Z3536,(R (R Z6766 u21 21) u85 85),Z247⟩,⟨Z1032,Z4308,Z7310,Z1032⟩,⟨(R Z1760 u100 100),(R (R Z4883 u8 8) u112 112),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2748 u85 85),Z5661,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z485,Z3747,Z6914,Z485⟩,⟨Z1235,Z4468,Z7516,Z1235⟩,⟨(R u101 Z1997 101),Z5065,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2918 57),Z6048,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z689,(R Z3974 u8 8),(R Z7036 u128 128),Z689⟩,⟨(R u91 Z1393 91),(R Z4624 u112 112),Z7647,(R u91 Z1393 91)⟩,⟨(R u37 Z2285 37),(R Z5177 u112 112),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3118 57),Z6255,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3339,Z6667,(R u1 Z42 1)⟩,⟨Z907,(R Z4164 u112 112),Z7206,Z907⟩,⟨Z1550,(R Z4796 u8 8),Z1550,Z1550⟩,⟨(R u116 Z2578 116),(R Z5469 u100 100),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨(R Z321 u8 8),Z3575,(R (R Z6806 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1132,(R Z4342 u112 112),Z7332,Z1132⟩,⟨Z1822,Z4918,Z1822,Z1822⟩,⟨Z2797,Z5750,Z2797,Z2797⟩⟩,⟨⟨(R u91 Z544 91),Z3784,Z6949,(R u91 Z544 91)⟩,⟨Z1254,(R Z4514 u100 100),Z7554,Z1254⟩,⟨(R u121 Z2106 121),Z5090,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2941 121),Z6106,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4008 u8 8),Z7057,(R u80 Z709 80)⟩,⟨(R u91 Z1425 91),(R Z4664 u112 112),Z7695,(R u91 Z1425 91)⟩,⟨Z2332,Z5208,Z2332,Z2332⟩,⟨Z3174,Z6362,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3388,Z6722,(R u1 Z89 1)⟩,⟨Z934,Z4212,Z7229,Z934⟩,⟨(R u91 Z1586 91),(R Z4814 u8 8),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2626 116),Z5519,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u80 Z387 80),Z3633,Z6833,(R u80 Z387 80)⟩,⟨Z1158,(R Z4382 u100 100),Z7360,Z1158⟩,⟨(R u101 Z1895 101),(R Z4972 u112 112),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2830,Z5891,Z2830,Z2830⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z3825,Z6971,(R (R Z591 u16 16) u44 44)⟩,⟨Z1332,Z4546,(R (R (R Z7577 u21 21) u85 85) u128 128),Z1332⟩,⟨Z2152,Z5114,Z2152,Z2152⟩,⟨(R u121 Z2973 121),Z6158,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4040 u8 8),(R (R Z7095 u21 21) u85 85),(R Z745 u16 16)⟩,⟨Z1496,Z4692,Z7761,Z1496⟩,⟨(R Z2377 u112 112),(R Z5251 u112 112),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R Z3208 u128 128),(R (R Z6425 u21 21) u85 85),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3271,Z6494,(R u1 Z11 1)⟩,⟨(R u80 Z808 80),(R Z4094 u112 112),Z7134,(R u80 Z808 80)⟩,⟨Z1518,(R Z4751 u8 8),Z7846,Z1518⟩,⟨(R Z2430 u112 112),Z5339,(R Z2430 u112 112),(R Z2430 u112 112)⟩⟩,⟨⟨Z188,Z3467,Z6750,Z188⟩,⟨(R Z1011 u52 52),(R Z4274 u100 100),Z7278,(R Z1011 u52 52)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z4861 u8 8) u100 100) u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2700,Z5595,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z450 65),Z3712,(R (R Z6888 u21 21) u85 85),(R u65 Z450 65)⟩,⟨Z1212,(R Z4442 u112 112),(R (R Z7496 u21 21) u85 85),Z1212⟩,⟨(R u37 Z1969 37),(R Z5039 u112 112),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u104 Z2888 104),Z6011,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z666,Z3875,Z7006,Z666⟩,⟨(R u91 Z1379 91),Z4590,(R (R (R Z7622 u21 21) u85 85) u128 128),(R u91 Z1379 91)⟩,⟨(R u108 Z2253 108),(R Z5155 u100 100),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6222,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3288,(R Z6566 u128 128),(R u65 Z30 65)⟩,⟨(R Z878 u85 85),Z4134,Z7177,(R Z878 u85 85)⟩,⟨Z1538,(R Z4769 u8 8),Z1538,Z1538⟩,⟨Z2537,Z5409,Z2537,Z2537⟩⟩,⟨⟨(R Z272 u38 38),Z3546,Z6770,(R Z272 u38 38)⟩,⟨Z1036,Z4316,Z7317,Z1036⟩,⟨Z1765,(R (R Z4888 u8 8) u112 112),Z1765,Z1765⟩,⟨Z2764,(R Z5688 u112 112),Z2764,Z2764⟩⟩,⟨⟨Z501,Z3756,Z6920,Z501⟩,⟨Z1240,Z4480,Z7522,Z1240⟩,⟨(R u104 Z2047 104),Z5070,(R u104 Z2047 104),(R u104 Z2047 104)⟩,⟨(R u57 Z2926 57),Z6064,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z695 u16 16),(R Z3984 u8 8),Z7041,(R Z695 u16 16)⟩,⟨(R u27 Z1397 27),Z4640,Z7655,(R u27 Z1397 27)⟩,⟨(R u101 Z2304 101),Z5181,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),Z6272,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,Z6703,(R u65 Z62 65)⟩,⟨Z914,Z4176,Z7213,Z914⟩,⟨(R u27 Z1558 27),(R Z4801 u8 8),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2582 116),(R Z5481 u112 112),(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z326,Z3589,(R (R Z6812 u21 21) u85 85),Z326⟩,⟨Z1138,Z4352,Z7340,Z1138⟩,⟨(R u37 Z1879 37),(R Z4930 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2803,(R (R Z5770 u100 100) u112 112),Z2803,Z2803⟩⟩,⟨⟨(R u91 Z555 91),Z3792,Z6956,(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4522,Z7559,(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2124,Z5098,Z2124,Z2124⟩,⟨(R u121 Z2945 121),(R (R Z6117 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u80 Z713 80),(R Z4016 u8 8),Z7063,(R u80 Z713 80)⟩,⟨(R u91 Z1429 91),(R Z4668 u112 112),Z7720,(R u91 Z1429 91)⟩,⟨Z2339,(R Z5215 u112 112),Z2339,Z2339⟩,⟨Z3181,Z6394,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3417,Z6729,(R u65 Z115 65)⟩,⟨(R u27 Z941 27),(R Z4228 u112 112),Z7236,(R u27 Z941 27)⟩,⟨(R u91 Z1596 91),(R Z4820 u8 8),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z5538,Z2646,Z2646⟩⟩,⟨⟨(R u104 Z392 104),Z3641,Z6845,(R u104 Z392 104)⟩,⟨Z1180,(R Z4394 u112 112),Z7367,Z1180⟩,⟨(R u101 Z1899 101),(R Z4984 u112 112),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2839,Z5960,Z2839,Z2839⟩⟩,⟨⟨(R u80 Z602 80),Z3837,Z6977,(R u80 Z602 80)⟩,⟨Z1350,(R Z4556 u100 100),(R (R Z7583 u21 21) u85 85),Z1350⟩,⟨(R u108 Z2157 108),Z5121,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2977 121),(R Z6167 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u80 Z752 80),(R Z4048 u8 8),(R (R Z7101 u21 21) u85 85),(R u80 Z752 80)⟩,⟨Z1501,Z4706,Z7782,Z1501⟩,⟨(R Z2381 u112 112),Z5256,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3221,(R (R Z6438 u21 21) u85 85),Z3221,Z3221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3275,Z6513,(R u1 Z18 1)⟩,⟨(R u80 Z815 80),Z4108,Z7140,(R u80 Z815 80)⟩,⟨Z1524,(R Z4755 u8 8),Z1524,Z1524⟩,⟨Z2438,Z5357,Z2438,Z2438⟩⟩,⟨⟨(R Z192 u100 100),Z3491,Z6754,(R Z192 u100 100)⟩,⟨Z1016,(R Z4288 u112 112),Z7284,Z1016⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z4869 u8 8) u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),(R Z5618 u112 112),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z463,Z3721,Z6903,Z463⟩,⟨(R Z1224 u8 8),Z4450,Z7501,(R Z1224 u8 8)⟩,⟨(R u37 Z1973 37),Z5045,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u104 Z2895 104),Z6023,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z671,Z3883,Z7024,Z671⟩,⟨(R u91 Z1383 91),Z4602,(R (R Z7630 u21 21) u85 85),(R u91 Z1383 91)⟩,⟨(R (R u108 (R Z2271 u100 100) 108) u112 112),Z5163,(R (R u108 (R Z2271 u100 100) 108) u112 112),(R (R u108 (R Z2271 u100 100) 108) u112 112)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z6241 u21 21) u85 85),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3321,Z6590,(R u65 Z34 65)⟩,⟨Z892,Z4142,Z7183,Z892⟩,⟨Z1542,(R (R Z4777 u8 8) u112 112),Z1542,Z1542⟩,⟨Z2558,Z5430,Z2558,Z2558⟩⟩,⟨⟨Z294,Z3563,(R Z6778 u128 128),Z294⟩,⟨Z1108,Z4324,(R (R Z7321 u21 21) u85 85),Z1108⟩,⟨Z1788,(R Z4893 u8 8),Z1788,Z1788⟩,⟨(R Z2776 u38 38),Z5695,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z508,Z3762,Z6926,Z508⟩,⟨Z1244,Z4498,Z7529,Z1244⟩,⟨(R u104 (R Z2060 u100 100) 104),Z5075,(R u104 (R Z2060 u100 100) 104),(R u104 (R Z2060 u100 100) 104)⟩,⟨(R u121 Z2931 121),Z6082,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z700 80),(R Z3992 u8 8),Z7047,(R u80 Z700 80)⟩,⟨(R u27 Z1401 27),Z4648,Z7675,(R u27 Z1401 27)⟩,⟨(R u101 Z2313 101),Z5189,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),Z6285,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R Z6710 u128 128),(R u65 Z66 65)⟩,⟨Z922,Z4184,(R (R Z7217 u21 21) u85 85),Z922⟩,⟨(R u27 Z1565 27),(R Z4805 u8 8),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2592,(R Z5492 u112 112),Z2592,Z2592⟩⟩,⟨⟨Z350,Z3596,(R (R (R Z6817 u21 21) u85 85) u128 128),Z350⟩,⟨(R Z1143 u85 85),Z4360,Z7347,(R Z1143 u85 85)⟩,⟨(R u37 Z1885 37),Z4939,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2807,(R Z5785 u100 100),Z2807,Z2807⟩⟩,⟨⟨Z565,Z3813,(R (R Z6960 u21 21) u85 85),Z565⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4530,(R Z7566 u128 128),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2137,Z5103,Z2137,Z2137⟩,⟨(R u57 Z2949 57),Z6129,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z717,(R (R Z4024 u8 8) u112 112),(R (R Z7082 u21 21) u85 85),Z717⟩,⟨(R Z1469 u21 21),(R Z4672 u112 112),Z7738,(R Z1469 u21 21)⟩,⟨Z2348,(R Z5228 u112 112),Z2348,Z2348⟩,⟨Z3194,(R (R Z6402 u21 21) u85 85),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3436,Z6734,(R u65 Z125 65)⟩,⟨(R u27 Z954 27),Z4246,Z7243,(R u27 Z954 27)⟩,⟨Z1606,(R (R Z4831 u8 8) u112 112),Z1606,Z1606⟩,⟨(R u116 Z2678 116),(R Z5568 u112 112),(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3651,Z6851,(R u104 (R u80 Z397 80) 104)⟩,⟨(R Z1195 u85 85),Z4410,Z7386,(R Z1195 u85 85)⟩,⟨(R u101 Z1904 101),(R Z4992 u100 100),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2853,Z5973,Z2853,Z2853⟩⟩,⟨⟨(R u108 Z606 108),Z3854,Z6982,(R u108 Z606 108)⟩,⟨Z1355,(R Z4568 u100 100),(R (R Z7588 u21 21) u85 85),Z1355⟩,⟨Z2170,(R Z5131 u112 112),Z2170,Z2170⟩,⟨(R u121 Z2981 121),Z6178,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z757 80),Z4056,(R (R (R Z7106 u21 21) u85 85) u128 128),(R u80 Z757 80)⟩,⟨Z1505,Z4716,Z7788,Z1505⟩,⟨Z2389,(R Z5293 u112 112),Z2389,Z2389⟩,⟨Z3257,(R (R Z6443 u21 21) u85 85),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3279,Z6533,(R u65 Z22 65)⟩,⟨(R (R u80 Z825 80) u112 112),Z4116,(R Z7162 u128 128),(R (R u80 Z825 80) u112 112)⟩,⟨Z1528,(R Z4760 u8 8),Z1528,Z1528⟩,⟨Z2488,Z5389,Z2488,Z2488⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3509,Z6761,(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1025 116),Z4300,(R Z7292 u128 128),(R u116 Z1025 116)⟩,⟨(R Z1734 u38 38),(R (R Z4876 u8 8) u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u101 Z2732 101),Z5644,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z478,Z3742,Z6907,Z478⟩,⟨Z1228,Z4460,Z7507,Z1228⟩,⟨(R u104 (R u101 Z1987 101) 104),Z5057,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u116 (R u104 Z2904 104) 116),(R Z6028 u128 128),(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨Z679,Z3888,Z7029,Z679⟩,⟨(R u91 Z1388 91),Z4616,Z7640,(R u91 Z1388 91)⟩,⟨Z2276,(R Z5173 u112 112),Z2276,Z2276⟩,⟨(R u57 Z3106 57),Z6248,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3331,(R Z6599 u128 128),(R u1 Z38 1)⟩,⟨Z901,(R Z4152 u100 100),(R (R Z7202 u21 21) u85 85),Z901⟩,⟨Z1546,(R Z4784 u8 8),Z1546,Z1546⟩,⟨(R u116 Z2568 116),Z5441,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨Z298,Z3569,Z6800,Z298⟩,⟨Z1112,Z4334,(R (R Z7327 u21 21) u85 85),Z1112⟩,⟨(R Z1813 u100 100),Z4909,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2790,Z5705,Z2790,Z2790⟩⟩,⟨⟨Z512,Z3776,(R Z6931 u128 128),Z512⟩,⟨Z1248,Z4506,Z7536,Z1248⟩,⟨(R u57 Z2067 57),Z5083,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2935 121),Z6096,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z705,(R Z4000 u8 8),(R Z7052 u128 128),Z705⟩,⟨(R u91 Z1421 91),(R Z4656 u112 112),Z7685,(R u91 Z1421 91)⟩,⟨(R u101 Z2322 101),Z5195,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3166,(R Z6289 u128 128),Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3382,(R (R Z6718 u21 21) u85 85),(R u65 Z70 65)⟩,⟨Z930,Z4194,(R (R Z7224 u21 21) u85 85),Z930⟩,⟨(R u27 Z1572 27),(R Z4809 u8 8),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2618 u52 52),Z5504,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u104 Z383 104),Z3614,Z6824,(R u104 Z383 104)⟩,⟨Z1147,Z4368,Z7353,Z1147⟩,⟨(R u101 Z1891 101),Z4949,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2824,Z5854,Z2824,Z2824⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z3820,(R (R Z6966 u21 21) u85 85),(R (R Z587 u16 16) u44 44)⟩,⟨Z1328,Z4538,(R (R Z7572 u21 21) u85 85),Z1328⟩,⟨(R Z2143 u44 44),Z5109,(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u57 Z2953 57),Z6146,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z737,(R Z4032 u8 8),Z7086,Z737⟩,⟨Z1476,Z4682,Z7756,Z1476⟩,⟨(R Z2354 u38 38),Z5242,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3204,(R (R Z6410 u21 21) u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3443,Z6738,(R u65 Z130 65)⟩,⟨(R u91 Z977 91),Z4254,Z7252,(R u91 Z977 91)⟩,⟨(R u80 Z1635 80),(R Z4843 u8 8),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2686 116),Z5578,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨(R u1 Z411 1),Z3661,Z6871,(R u1 Z411 1)⟩,⟨Z1199,Z4418,Z7395,Z1199⟩,⟨(R u104 (R u101 Z1935 101) 104),Z4996,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2857,(R (R Z5980 u21 21) u85 85),Z2857,Z2857⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3861,Z6992,(R u108 (R u80 Z610 80) 108)⟩,⟨(R u27 Z1362 27),(R Z4576 u100 100),(R (R Z7595 u21 21) u85 85),(R u27 Z1362 27)⟩,⟨(R u108 Z2197 108),Z5136,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z6182 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z761,Z4066,Z7113,Z761⟩,⟨Z1509,Z4724,(R Z7795 u128 128),Z1509⟩,⟨Z2401,Z5300,Z2401,Z2401⟩,⟨(R Z3262 u128 128),Z6457,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3268,Z6483,(R u1 Z7 1)⟩,⟨(R u80 Z804 80),Z4078,Z7126,(R u80 Z804 80)⟩,⟨Z1515,(R Z4733 u8 8),Z7840,Z1515⟩,⟨Z2425,Z5328,Z2425,Z2425⟩⟩,⟨⟨(R Z162 u8 8),Z3462,Z6746,(R Z162 u8 8)⟩,⟨Z995,Z4266,Z7262,Z995⟩,⟨(R Z1654 u128 128),(R Z4856 u8 8),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R Z5591 u112 112),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3670,Z6881,(R u65 Z441 65)⟩,⟨Z1206,Z4428,(R (R Z7491 u21 21) u85 85),Z1206⟩,⟨(R u101 Z1940 101),(R Z5029 u112 112),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2868,Z6005,Z2868,Z2868⟩⟩,⟨⟨Z640,Z3868,(R Z7000 u128 128),Z640⟩,⟨(R u27 Z1374 27),(R Z4585 u100 100),(R (R Z7618 u21 21) u85 85),(R u27 Z1374 27)⟩,⟨(R u108 Z2205 108),(R Z5148 u100 100),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6197,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3284,Z6560,(R u65 Z27 65)⟩,⟨(R Z852 u21 21),Z4126,Z7174,(R Z852 u21 21)⟩,⟨Z1533,(R Z4766 u8 8),Z1533,Z1533⟩,⟨(R u121 Z2519 121),Z5405,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3539,Z6767,(R (R Z269 u8 8) u38 38)⟩,⟨(R u116 Z1033 116),Z4310,Z7311,(R u116 Z1033 116)⟩,⟨(R Z1761 u100 100),(R (R Z4884 u8 8) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2753,(R Z5666 u100 100),Z2753,Z2753⟩⟩,⟨⟨Z497,Z3749,Z6915,Z497⟩,⟨Z1236,Z4470,Z7517,Z1236⟩,⟨(R u101 Z1998 101),(R Z5066 u112 112),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2923 57),(R (R Z6050 u21 21) u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z690,(R Z3976 u8 8),Z7037,Z690⟩,⟨Z1394,Z4626,Z7649,Z1394⟩,⟨(R u37 Z2290 37),Z5178,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z3123 57),Z6256,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3341,Z6682,(R u1 Z43 1)⟩,⟨Z908,Z4168,Z7209,Z908⟩,⟨Z1551,(R Z4797 u8 8),Z1551,Z1551⟩,⟨(R u116 Z2579 116),(R Z5471 u100 100),(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R Z322 u8 8),Z3577,(R (R Z6807 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1134,(R Z4344 u112 112),Z7333,Z1134⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z4921,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2800,Z5752,Z2800,Z2800⟩⟩,⟨⟨(R u91 Z548 91),Z3786,Z6950,(R u91 Z548 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4516 u100 100),Z7555,(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,Z5093,Z2112,Z2112⟩,⟨(R u121 Z2942 121),Z6108,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4010 u8 8) u100 100),Z7058,(R u80 Z710 80)⟩,⟨(R u91 Z1426 91),(R Z4665 u112 112),(R Z7696 u128 128),(R u91 Z1426 91)⟩,⟨Z2333,Z5209,Z2333,Z2333⟩,⟨Z3175,Z6364,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3390,Z6725,(R u1 Z92 1)⟩,⟨Z935,Z4220,Z7232,Z935⟩,⟨(R u91 Z1590 91),(R (R Z4816 u8 8) u100 100),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2627 116),Z5526,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3635,Z6839,(R u104 (R u80 Z388 80) 104)⟩,⟨Z1167,(R Z4384 u100 100),(R Z7361 u128 128),Z1167⟩,⟨(R u101 Z1896 101),Z4978,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2831,(R (R Z5902 u21 21) u85 85),Z2831,Z2831⟩⟩,⟨⟨(R u80 Z592 80),Z3830,Z6972,(R u80 Z592 80)⟩,⟨Z1344,Z4548,(R (R Z7578 u21 21) u85 85),Z1344⟩,⟨(R u108 Z2154 108),Z5115,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2974 121),Z6162,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4042 u8 8),(R (R Z7096 u21 21) u85 85),(R Z747 u16 16)⟩,⟨(R Z1498 u85 85),Z4696,Z7766,(R Z1498 u85 85)⟩,⟨(R Z2378 u112 112),Z5252,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R Z3210 u128 128),(R (R Z6426 u21 21) u85 85),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3272,Z6496,(R u1 Z13 1)⟩,⟨(R u80 Z809 80),(R Z4096 u112 112),Z7135,(R u80 Z809 80)⟩,⟨Z1519,(R Z4752 u8 8),(R Z7848 u128 128),Z1519⟩,⟨(R Z2431 u112 112),Z5340,(R Z2431 u112 112),(R Z2431 u112 112)⟩⟩,⟨⟨(R Z189 u100 100),Z3477,(R (R Z6751 u21 21) u85 85),(R Z189 u100 100)⟩,⟨(R Z1012 u52 52),(R Z4276 u100 100),Z7280,(R Z1012 u52 52)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z4862 u8 8) u100 100),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2703 37),Z5596,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z455,Z3713,Z6890,Z455⟩,⟨Z1214,(R Z4444 u112 112),(R (R Z7498 u21 21) u85 85),Z1214⟩,⟨(R u37 Z1970 37),(R Z5040 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2889,Z6018,Z2889,Z2889⟩⟩,⟨⟨Z668,Z3876,Z7007,Z668⟩,⟨(R u91 Z1380 91),(R Z4594 u112 112),(R (R Z7624 u21 21) u85 85),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),(R Z5158 u112 112),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3074 u52 52),(R Z6229 u128 128),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3290,(R Z6568 u128 128),(R u65 Z31 65)⟩,⟨Z883,Z4136,Z7178,Z883⟩,⟨Z1539,(R Z4770 u8 8),Z1539,Z1539⟩,⟨Z2541,Z5418,Z2541,Z2541⟩⟩,⟨⟨Z285,Z3548,Z6773,Z285⟩,⟨Z1095,Z4318,Z7318,Z1095⟩,⟨Z1773,(R Z4889 u8 8),Z1773,Z1773⟩,⟨Z2766,(R Z5690 u112 112),Z2766,Z2766⟩⟩,⟨⟨Z504,Z3757,Z6921,Z504⟩,⟨Z1241,(R Z4486 u112 112),Z7525,Z1241⟩,⟨(R u104 Z2053 104),Z5071,(R u104 Z2053 104),(R u104 Z2053 104)⟩,⟨(R u57 Z2927 57),Z6066,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z697 u16 16),(R Z3986 u8 8),Z7042,(R Z697 u16 16)⟩,⟨(R u27 Z1398 27),Z4642,Z7657,(R u27 Z1398 27)⟩,⟨(R u101 Z2307 101),Z5182,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),Z6273,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3359,Z6704,(R u65 Z63 65)⟩,⟨Z918,Z4178,(R Z7214 u128 128),Z918⟩,⟨(R u27 Z1559 27),(R Z4802 u8 8),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2583 116),Z5487,(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨Z334,Z3591,(R (R Z6813 u21 21) u85 85),Z334⟩,⟨Z1139,Z4354,Z7341,Z1139⟩,⟨(R u37 Z1880 37),Z4931,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2804,(R (R Z5772 u100 100) u112 112),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z557 91),Z3803,Z6957,(R u91 Z557 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4524,(R Z7560 u128 128),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2134,Z5099,Z2134,Z2134⟩,⟨Z2946,(R (R Z6118 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z714,(R Z4018 u8 8),Z7065,Z714⟩,⟨Z1446,(R Z4669 u112 112),Z7721,Z1446⟩,⟨Z2341,Z5216,Z2341,Z2341⟩,⟨Z3183,(R Z6398 u128 128),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3432,(R Z6730 u128 128),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z4240,Z7238,(R u27 Z945 27)⟩,⟨(R u91 Z1597 91),(R Z4821 u8 8),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2674 116),(R (R Z5544 u100 100) u112 112),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3642,Z6846,(R u104 (R u80 Z394 80) 104)⟩,⟨Z1182,(R Z4396 u112 112),Z7368,Z1182⟩,⟨(R u101 Z1901 101),Z4985,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2840,Z5961,Z2840,Z2840⟩⟩,⟨⟨(R u80 Z603 80),Z3839,Z6979,(R u80 Z603 80)⟩,⟨Z1352,(R (R Z4562 u100 100) u112 112),(R (R Z7585 u21 21) u85 85),Z1352⟩,⟨(R u108 Z2158 108),Z5122,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2978 121),(R Z6168 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u80 Z753 80),Z4050,(R (R Z7102 u21 21) u85 85),(R u80 Z753 80)⟩,⟨Z1502,Z4710,Z7784,Z1502⟩,⟨Z2382,(R Z5278 u112 112),Z2382,Z2382⟩,⟨Z3233,(R (R Z6440 u21 21) u85 85),Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3276,Z6525,(R u65 Z19 65)⟩,⟨(R u80 Z817 80),Z4110,Z7142,(R u80 Z817 80)⟩,⟨Z1525,(R Z4756 u8 8),Z1525,Z1525⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5358,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩⟩,⟨⟨(R Z193 u100 100),Z3495,Z6755,(R Z193 u100 100)⟩,⟨(R u116 Z1019 116),Z4290,Z7285,(R u116 Z1019 116)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z4870 u8 8),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),Z5630,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z471,Z3722,(R (R Z6904 u21 21) u85 85),Z471⟩,⟨(R Z1225 u8 8),Z4454,Z7502,(R Z1225 u8 8)⟩,⟨(R u37 Z1974 37),Z5048,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u116 (R u104 Z2897 104) 116),(R Z6025 u128 128),(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨Z676,Z3884,Z7025,Z676⟩,⟨(R u91 Z1384 91),Z4610,(R (R (R Z7631 u21 21) u85 85) u128 128),(R u91 Z1384 91)⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z5165 u112 112),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨(R u108 Z3094 108),(R (R Z6242 u21 21) u85 85),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨Z35,Z3322,Z6594,Z35⟩,⟨Z894,Z4146,Z7185,Z894⟩,⟨Z1543,(R Z4781 u8 8),Z1543,Z1543⟩,⟨Z2560,Z5431,Z2560,Z2560⟩⟩,⟨⟨Z295,Z3564,(R (R Z6793 u21 21) u85 85),Z295⟩,⟨Z1109,Z4326,(R (R Z7322 u21 21) u85 85),Z1109⟩,⟨Z1789,(R Z4901 u8 8),Z1789,Z1789⟩,⟨(R Z2777 u38 38),Z5696,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z509,Z3763,Z6927,Z509⟩,⟨Z1245,Z4500,(R Z7530 u128 128),Z1245⟩,⟨(R (R u104 Z2061 104) u112 112),Z5076,(R (R u104 Z2061 104) u112 112),(R (R u104 Z2061 104) u112 112)⟩,⟨(R u121 Z2932 121),Z6090,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z3994 u8 8),Z7048,(R u80 Z701 80)⟩,⟨(R u27 Z1402 27),(R Z4650 u112 112),Z7676,(R u27 Z1402 27)⟩,⟨(R u101 Z2316 101),Z5190,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),Z6286,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3376,Z6714,(R u65 Z67 65)⟩,⟨Z924,Z4186,(R (R Z7218 u21 21) u85 85),Z924⟩,⟨(R u27 Z1566 27),(R (R Z4806 u8 8) u112 112),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2594,(R Z5493 u112 112),Z2594,Z2594⟩⟩,⟨⟨Z352,Z3603,Z6819,Z352⟩,⟨(R Z1144 u85 85),Z4362,Z7348,(R Z1144 u85 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z4940,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2810,(R Z5800 u112 112),Z2810,Z2810⟩⟩,⟨⟨Z567,Z3814,(R (R Z6961 u21 21) u85 85),Z567⟩,⟨Z1307,Z4532,(R (R Z7567 u21 21) u85 85),Z1307⟩,⟨(R Z2138 u44 44),Z5106,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2950 57),Z6130,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z722,(R Z4026 u8 8),Z7083,Z722⟩,⟨Z1470,Z4674,Z7739,Z1470⟩,⟨(R Z2350 u38 38),Z5235,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3201,(R (R Z6404 u21 21) u85 85),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3437,(R (R Z6735 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u91 Z967 91),Z4248,Z7246,(R u91 Z967 91)⟩,⟨Z1621,(R Z4832 u8 8),Z1621,Z1621⟩,⟨(R u116 Z2680 116),(R Z5569 u112 112),(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R u104 Z398 104),Z3652,Z6853,(R u104 Z398 104)⟩,⟨(R Z1196 u85 85),Z4412,(R Z7387 u128 128),(R Z1196 u85 85)⟩,⟨(R u104 (R u101 Z1932 101) 104),Z4993,(R u104 (R u101 Z1932 101) 104),(R u104 (R u101 Z1932 101) 104)⟩,⟨Z2854,Z5975,Z2854,Z2854⟩⟩,⟨⟨(R u108 Z607 108),Z3858,Z6983,(R u108 Z607 108)⟩,⟨Z1356,(R Z4570 u100 100),(R (R Z7591 u21 21) u85 85),Z1356⟩,⟨Z2181,Z5132,Z2181,Z2181⟩,⟨(R u121 Z2982 121),Z6179,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z758 80),Z4058,Z7108,(R u80 Z758 80)⟩,⟨Z1506,Z4718,Z7789,Z1506⟩,⟨Z2392,(R Z5295 u112 112),Z2392,Z2392⟩,⟨(R Z3258 u128 128),(R (R (R Z6445 u21 21) u85 85) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3280,Z6534,(R u65 Z23 65)⟩,⟨(R (R u80 Z826 80) u112 112),Z4118,Z7164,(R (R u80 Z826 80) u112 112)⟩,⟨Z1529,(R (R Z4761 u8 8) u112 112),Z1529,Z1529⟩,⟨(R u57 Z2490 57),(R Z5397 u112 112),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3512,Z6762,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1028 116),Z4302,(R (R Z7307 u21 21) u85 85),(R u116 Z1028 116)⟩,⟨(R Z1735 u38 38),(R Z4880 u8 8),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u101 Z2734 101),Z5645,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z480,Z3743,Z6908,Z480⟩,⟨Z1231,Z4462,Z7509,Z1231⟩,⟨(R u104 (R u101 Z1988 101) 104),Z5059,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2915 57),Z6030,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z680,Z3890,(R Z7030 u128 128),Z680⟩,⟨(R u91 Z1389 91),Z4618,Z7641,(R u91 Z1389 91)⟩,⟨(R u37 Z2278 37),(R Z5174 u112 112),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3111 57),Z6249,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3333,(R Z6600 u128 128),(R u1 Z39 1)⟩,⟨Z904,Z4154,Z7203,Z904⟩,⟨Z1547,(R Z4787 u8 8),Z1547,Z1547⟩,⟨(R u116 Z2570 116),Z5443,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z300,Z3570,Z6801,Z300⟩,⟨Z1113,Z4336,(R (R Z7329 u21 21) u85 85),Z1113⟩,⟨(R Z1814 u100 100),(R Z4914 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2792,(R Z5736 u112 112),Z2792,Z2792⟩⟩,⟨⟨(R u27 Z518 27),Z3778,(R (R Z6946 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1250,Z4508,Z7537,Z1250⟩,⟨(R u57 Z2076 57),Z5085,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2936 121),(R Z6098 u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z706,(R Z4002 u8 8),Z7054,Z706⟩,⟨(R u91 Z1422 91),(R Z4658 u112 112),Z7688,(R u91 Z1422 91)⟩,⟨Z2325,Z5196,Z2325,Z2325⟩,⟨Z3169,(R (R Z6349 u21 21) u85 85),Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3384,Z6719,(R u65 Z71 65)⟩,⟨Z931,Z4196,(R (R Z7225 u21 21) u85 85),Z931⟩,⟨(R u91 Z1580 91),(R Z4810 u8 8),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2621 116),Z5505,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u80 Z384 80),Z3616,Z6826,(R u80 Z384 80)⟩,⟨Z1148,Z4370,Z7356,Z1148⟩,⟨(R u101 Z1892 101),Z4953,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2827,Z5866,Z2827,Z2827⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3822,(R (R Z6968 u21 21) u85 85),(R (R Z588 u16 16) u44 44)⟩,⟨Z1329,Z4540,(R (R Z7573 u21 21) u85 85),Z1329⟩,⟨(R u108 Z2144 108),Z5110,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2954 57),Z6149,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z738,(R Z4034 u8 8),Z7090,Z738⟩,⟨Z1483,Z4684,Z7757,Z1483⟩,⟨(R Z2355 u38 38),Z5244,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3205 u128 128),(R (R Z6412 u21 21) u85 85),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3446,Z6739,Z139⟩,⟨(R u91 Z979 91),Z4256,Z7254,(R u91 Z979 91)⟩,⟨(R u80 Z1640 80),(R Z4845 u8 8),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u116 Z2688 116),Z5579,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u1 Z415 1),Z3663,Z6872,(R u1 Z415 1)⟩,⟨(R Z1200 u85 85),Z4420,(R Z7396 u128 128),(R Z1200 u85 85)⟩,⟨(R u101 Z1936 101),Z4997,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2858,Z5989,Z2858,Z2858⟩⟩,⟨⟨Z618,Z3862,Z6995,Z618⟩,⟨(R u27 Z1363 27),(R Z4578 u100 100),(R (R (R Z7596 u21 21) u85 85) u128 128),(R u27 Z1363 27)⟩,⟨(R u108 Z2198 108),Z5137,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6185,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z763,Z4070,Z7115,Z763⟩,⟨Z1510,Z4726,(R Z7796 u128 128),Z1510⟩,⟨Z2403,Z5304,Z2403,Z2403⟩,⟨Z3263,Z6459,Z3263,Z3263⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34262 ok34262)
