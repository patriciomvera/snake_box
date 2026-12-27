import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s40849 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70926621089889) (lf 8191147079233580695564) (lf 57349)) (node (lf 12953313437) (lf 107212853477404) (lf 122060555403356) (lf 12953313437)) (node (lf 68723839311925) (lf 6641539521041959993372) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 9395658764) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 110511187370119) (lf 3490077) (lf 8781532962685419290638) (lf 110511187370119)) (node (lf 31339370061861) (lf 1080971124630487086) (lf 31339370061861) (lf 31339370061861)) (node (lf 11953940565910645915652) (lf 1144000075715575836) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 139104396091627) (lf 1112518862144634928) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10134659219) (lf 3391829) (lf 9445804903823055896596) (lf 10134659219)) (node (lf 16040583343) (lf 136352529055840) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 9371756729744811786280) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 6493884492663606050824) (lf 2023651) (lf 2023651))) (node (node (lf 32437673631771) (lf 3539325) (lf 129753378816036) (lf 32437673631771)) (node (lf 1098977826827436180) (lf 954865385248292922) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16846135515) (lf 1080966172667281466) (lf 16846135515) (lf 16846135515)) (node (lf 16846250171) (lf 990866690986704904) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597575) (lf 141303956250817) (lf 8781541968785162420236) (lf 1597575)) (node (lf 11208532131) (lf 107212987695134) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 756690505747988508) (lf 8523358271) (lf 8523358271)) (node (lf 130307497435301) (lf 1112496870032703508) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1206988890263601156) (lf 3211569) (lf 6493947549655459119124) (lf 1206988890263601156)) (node (lf 828759099802157192) (lf 878307492936286266) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 98531217821732469624815622) (lf 8486258965512056012830) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129856897071) (lf 999906881429028932) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339658901) (lf 3375457) (lf 1062934181703024666) (lf 99516339658901)) (node (lf 91882494649641645491191848) (lf 1144050657881211000) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510330785989) (lf 1116985074618466344) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 7305550239107557474312) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286173) (lf 107212585435160) (lf 120958090969136) (lf 1286173)) (node (lf 1564823) (lf 1135032460087623780) (lf 1564823) (lf 1564823)) (node (lf 68725718556701) (lf 1117024657037197408) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224768237) (lf 120955406614536) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 9463472261) (lf 3178761) (lf 7231790287708884205582) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 92365419733032) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 7895990175650529263644) (lf 17114325151) (lf 17114325151)) (node (lf 1108016365720846502) (lf 999883785980239898) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9961593105864873598986) (lf 3440955) (lf 8781388850795878055956) (lf 9961593105864873598986)) (node (lf 59927477755949) (lf 1035935129564659776) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512009) (lf 8486340030305348829214) (lf 13490512009) (lf 13490512009)) (node (lf 1080995317913796782) (lf 1112511168515915868) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2080563207) (lf 3244397) (lf 140747824168986) (lf 2080563207)) (node (lf 106114751766673) (lf 756691608480841758) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134471) (lf 8412580083304722071596) (lf 14430134471) (lf 14430134471)) (node (lf 991351) (lf 8707529810309797806088) (lf 991351) (lf 991351))) (node (node (lf 121506572230805) (lf 136352529252472) (lf 1071965570347876412) (lf 121506572230805)) (node (lf 8120639513) (lf 8412426949922274918424) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034775) (lf 666607515064238088) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634747966) (lf 8117206980551277395980) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 4764852231) (lf 3326223) (lf 7231862345302922264590) (lf 4764852231)) (node (lf 3154452519) (lf 107213927219244) (lf 3154452519) (lf 3154452519)) (node (lf 1153027620231119024) (lf 8855274910680699322396) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1958123) (lf 12013830180) (lf 1958123) (lf 1958123))) (node (node (lf 1187983) (lf 3227973) (lf 107762072190996) (lf 1187983)) (node (lf 1062946280693858444) (lf 1026937276360065108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 774711501327269928) (lf 7449731143) (lf 7449731143)) (node (lf 16175177905) (lf 15972810803) (lf 16175177905) (lf 16175177905))) (node (node (lf 1261038683667218452) (lf 3473779) (lf 1071946878650122276) (lf 1261038683667218452)) (node (lf 1482931) (lf 900814493138354220) (lf 1482931) (lf 1482931)) (node (lf 117661972889752) (lf 900815589428756526) (lf 117661972889752) (lf 117661972889752)) (node (lf 1153058410315284664) (lf 7231862342004387381256) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10551960982613777367054) (lf 1026927927625547800) (lf 9445732872617296904260) (lf 10551960982613777367054)) (node (lf 11585104750433446281242) (lf 837753100017549336) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139652943790238) (lf 1112511162878771208) (lf 139652943790238) (lf 139652943790238)) (node (lf 70927023841401) (lf 8117261023746805940236) (lf 70927023841401) (lf 70927023841401))))) (node (node (node (node (lf 286727) (lf 116061638510497148659695712) (lf 891789696731414540) (lf 286727)) (node (lf 10537345169) (lf 1116999920441557020) (lf 130856648556636) (lf 10537345169)) (node (lf 68723570810925) (lf 8412426952121298173980) (lf 68723570810925) (lf 68723570810925)) (node (lf 64328745918533) (lf 738668407637180430) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 110512261243017) (lf 3522847) (lf 9445624756539425865742) (lf 110512261243017)) (node (lf 10920724715757726105608) (lf 878304193998700596) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1026937276696404162) (lf 9371972895929856196636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139104396091621) (lf 108856349261875) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 14161240211) (lf 3424599) (lf 8781388854094412939290) (lf 14161240211)) (node (lf 8781505959783715618958) (lf 1080989267981631588) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 51132995625029) (lf 8486340035802906968104) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056403) (lf 8117197971152999383048) (lf 2056403) (lf 2056403))) (node (node (lf 85232590957989897477251082) (lf 3441023) (lf 9445795905419894161444) (lf 85232590957989897477251082)) (node (lf 516135) (lf 105562780729408) (lf 516135) (lf 516135)) (node (lf 14967070875) (lf 9150620990736868098106) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 8117450172732132589576) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 873787397950718084) (lf 1157564759124345024) (lf 9445723834631716569100) (lf 873787397950718084)) (node (lf 1859747) (lf 1116999920575774750) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 9150341751067296202780) (lf 4228243487) (lf 4228243487)) (node (lf 1062975421309026468) (lf 16577101844) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 95118293082253) (lf 3391797) (lf 8191048004439824875540) (lf 95118293082253)) (node (lf 12550774947) (lf 107214866743354) (lf 12550774947) (lf 12550774947)) (node (lf 963880284776317062) (lf 7895981169550786134046) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 69826438291503) (lf 13154312260) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117110136348821) (lf 3539297) (lf 8191237158922709663770) (lf 117110136348821)) (node (lf 106114751783085) (lf 711654512695427100) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832803989) (lf 9150611973642008690728) (lf 14832803989) (lf 14832803989)) (node (lf 7852433461) (lf 8707502788712033533960) (lf 7852433461) (lf 7852433461))) (node (node (lf 33537051025421) (lf 107213659177000) (lf 8707863098672456384560) (lf 33537051025421)) (node (lf 2023575) (lf 1144050654458658936) (lf 2023575) (lf 2023575)) (node (lf 12839492372788973043740) (lf 1144050653250650208) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304224719069) (lf 122054918258696) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 10000375941) (lf 3326217) (lf 81373390077966) (lf 10000375941)) (node (lf 125905692598437) (lf 1080971124227833896) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738222010417) (lf 9150368772665060474908) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925227) (lf 1071941381091909658) (lf 1925227) (lf 1925227))) (node (node (lf 86871083442310) (lf 3277117) (lf 8191147083631627206676) (lf 86871083442310)) (node (lf 59926403915789) (lf 1144021520621748288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1646729) (lf 1026907583170740254) (lf 1646729) (lf 1646729)) (node (lf 70926084202605) (lf 16577691740) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10268893319) (lf 3162479) (lf 792723698397610020) (lf 10268893319)) (node (lf 132504104607913) (lf 1134993977180651550) (lf 132504104607913) (lf 132504104607913)) (node (lf 9076798001593970114710) (lf 1135001672419639340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040055) (lf 6493947543058389352456) (lf 2040055) (lf 2040055))) (node (node (lf 14832345229) (lf 878287699444989976) (lf 14898937916) (lf 14832345229)) (node (lf 16711622837) (lf 6641584554839210524696) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701903) (lf 98415417982984) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304358985951) (lf 6493920523659648335884) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 13355786375) (lf 3227925) (lf 7305703364793423233038) (lf 13355786375)) (node (lf 11745435815) (lf 1116999921515298860) (lf 11745435815) (lf 11745435815)) (node (lf 680003) (lf 954848889352650780) (lf 680003) (lf 680003)) (node (lf 62129722712165) (lf 1071955128611618852) (lf 62129722712165) (lf 62129722712165))) (node (node (lf 9731940489) (lf 3162439) (lf 8781541973183208931348) (lf 9731940489)) (node (lf 61026184060943) (lf 1135023667417153620) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449731087) (lf 9371720700947792756776) (lf 7449731087) (lf 7449731087)) (node (lf 958563) (lf 17180917811) (lf 958563) (lf 958563))) (node (node (lf 1253527) (lf 3408249) (lf 107763145932836) (lf 1253527)) (node (lf 1482805) (lf 1035922481959714860) (lf 1482805) (lf 1482805)) (node (lf 136353670561944) (lf 7379535397975390371892) (lf 136353670561944) (lf 136353670561944)) (node (lf 8389615707) (lf 8707601867903835865096) (lf 8389615707) (lf 8389615707))) (node (node (lf 14966579355) (lf 1135014318682636312) (lf 8781713136357328388164) (lf 14966579355)) (node (lf 1126004372998078618) (lf 9297996766251510611992) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1585337444088922204) (lf 16577003528) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70927023808625) (lf 6493992581253686394892) (lf 70927023808625) (lf 70927023808625))))) (node (node (node (node (lf 548883) (lf 141304359002353) (lf 7305793435686459179020) (lf 548883)) (node (lf 864778000343957648) (lf 878296495940796446) (lf 129757271130206) (lf 864778000343957648)) (node (lf 95509714830349899919687708) (lf 9297870667660967264284) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 13134568224772871192612) (lf 9530433550) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 7379454317793297612932) (lf 3195173) (lf 122055320911886) (lf 7379454317793297612932)) (node (lf 101716705222821) (lf 963877534721294388) (lf 101716705222821) (lf 101716705222821)) (node (lf 1026937276495052932) (lf 9150666010240467468316) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135039063399416036) (lf 135804450734140) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 46730922074131) (lf 3178845) (lf 8191147086930162090010) (lf 46730922074131)) (node (lf 62125695688749) (lf 1080990367493259366) (lf 62125695688749) (lf 62125695688749)) (node (lf 51132995510293) (lf 864783493874843688) (lf 51132995510293) (lf 51132995510293)) (node (lf 1728691) (lf 8781280757807751200776) (lf 1728691) (lf 1728691))) (node (node (lf 120409073885339) (lf 3211649) (lf 7305793455477668479024) (lf 120409073885339)) (node (lf 1564857) (lf 1135023663994601556) (lf 1564857) (lf 1564857)) (node (lf 1810525) (lf 1116998268757999680) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 8781532959386884407304) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 9445732841830971326476) (lf 2483101701)) (node (lf 55528894275619) (lf 878297596123529256) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 7822194192156302082076) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 738675004706947098) (lf 1892455) (lf 1892455))) (node (node (lf 94567664820356) (lf 3522869) (lf 9445426601454356086804) (lf 94567664820356)) (node (lf 128655344124076) (lf 1116999922454822970) (lf 128655344124076) (lf 128655344124076)) (node (lf 40136939708425) (lf 9150368773764572102686) (lf 40136939708425) (lf 40136939708425)) (node (lf 110621361578709332567638062) (lf 1112519962998456388) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7822230218758660702340) (lf 3539301) (lf 108861986488346) (lf 7822230218758660702340)) (node (lf 97318524493969) (lf 810733704497758236) (lf 97318524493969) (lf 97318524493969)) (node (lf 134705007206597) (lf 9298239969427482083368) (lf 134705007206597) (lf 134705007206597)) (node (lf 16712114357) (lf 6051198663690790535176) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237020685) (lf 107214867136570) (lf 8781713125362212110384) (lf 51129237020685)) (node (lf 3825639465) (lf 7895909108658213191704) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 9298276037806919712880) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 129751499767816) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221666949) (lf 3260685) (lf 6051225688587089690638) (lf 13221666949)) (node (lf 6641602578041397330052) (lf 1144021519011135528) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11806492703664705601584) (lf 8486313007608072929308) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7449960547) (lf 1153057304628690970) (lf 7449960547) (lf 7449960547))) (node (node (lf 79724190736521) (lf 3375425) (lf 882786895388966932) (lf 79724190736521)) (node (lf 15906250925) (lf 1026930679290298440) (lf 15906250925) (lf 15906250925)) (node (lf 876611) (lf 8486529181489698734110) (lf 876611) (lf 876611)) (node (lf 1657395039200723052) (lf 14898937907) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10671546503) (lf 3408241) (lf 96768029491236) (lf 10671546503)) (node (lf 8855301943827497320592) (lf 864783497096069160) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16711868617) (lf 9298185928430976794668) (lf 16711868617) (lf 16711868617)) (node (lf 2039929) (lf 8117261021547782684680) (lf 2039929) (lf 2039929))) (node (node (lf 17044242358287) (lf 878297595049787416) (lf 108864805060676) (lf 17044242358287)) (node (lf 12416524441) (lf 9150341748868272947224) (lf 12416524441) (lf 12416524441)) (node (lf 69825364418591) (lf 882780301741817864) (lf 69825364418591) (lf 69825364418591)) (node (lf 140204578824415) (lf 8191020978444014092300) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13355901063) (lf 3424537) (lf 882783596854083598) (lf 13355901063)) (node (lf 11745419399) (lf 878304193596047406) (lf 11745419399) (lf 11745419399)) (node (lf 1728707) (lf 963856088607408156) (lf 1728707) (lf 1728707)) (node (lf 68727060930605) (lf 990888681219186736) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11879456905) (lf 3375433) (lf 8781641052375011262484) (lf 11879456905)) (node (lf 11879702671) (lf 1035945575126450262) (lf 11879702671) (lf 11879702671)) (node (lf 16107765904) (lf 9150368779262130241576) (lf 16107765904) (lf 16107765904)) (node (lf 811091) (lf 1071986465699643500) (lf 811091) (lf 811091))) (node (node (lf 1253525) (lf 3506553) (lf 108862657576996) (lf 1253525)) (node (lf 93091568025198314593337364) (lf 1144008873016803372) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8255152219) (lf 9297996781644673400884) (lf 8255152219) (lf 8255152219)) (node (lf 8255266875) (lf 7305703361494888349704) (lf 8255266875) (lf 8255266875))) (node (node (lf 14966579343) (lf 878296495806578716) (lf 120959567364166) (lf 14966579343)) (node (lf 68723839311931) (lf 1134990677303361560) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181475939) (lf 1112518859460280328) (lf 7181475939) (lf 7181475939)) (node (lf 70927023743041) (lf 8191093036038052151308) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335429) (lf 141304358904001) (lf 8707745985290935238668) (lf 1335429)) (node (lf 105563720712336) (lf 878307491057238046) (lf 130857722298476) (lf 105563720712336)) (node (lf 1564735) (lf 6641584557038233780252) (lf 1564735) (lf 1564735)) (node (lf 130307497681061) (lf 792714901700608020) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 122891) (lf 3408169) (lf 8781713106670514438158) (lf 122891)) (node (lf 828759099802173604) (lf 1080971125033140276) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 56629748359175) (lf 9372080982320913285148) (lf 56629748359175) (lf 56629748359175)) (node (lf 1135039063399366828) (lf 974908) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 46732801187861) (lf 3293533) (lf 882790193923850266) (lf 46732801187861)) (node (lf 35737416605737) (lf 1117024662070427760) (lf 35737416605737) (lf 35737416605737)) (node (lf 12544308438262509879316) (lf 954855486422417448) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131109) (lf 6051171642093026263048) (lf 8121131109) (lf 8121131109))) (node (node (lf 981871590655615122) (lf 107214463729675) (lf 8707746005082144538672) (lf 981871590655615122)) (node (lf 1564851) (lf 131951059927136) (lf 1564851) (lf 1564851)) (node (lf 51133398294557) (lf 1135017065582428232) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658288700) (lf 108860778528776) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 8781713105571002810380) (lf 4630618117)) (node (lf 55528894341157) (lf 900812289283219496) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325087) (lf 9297933718055750565916) (lf 12819325087) (lf 12819325087)) (node (lf 13208400238163494748198) (lf 1112496870435356698) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 25840603750407) (lf 3473719) (lf 8117306064141126238228) (lf 25840603750407)) (node (lf 33538393350181) (lf 954870336271843392) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 8486313008707584557086) (lf 13490512069) (lf 13490512069)) (node (lf 132507192058031) (lf 13289021510) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 3457383) (lf 9445723842328297963546) (lf 2080579607)) (node (lf 132503030849681) (lf 1026906486611935260) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232641470535) (lf 810742497369554988) (lf 52232641470535) (lf 52232641470535)) (node (lf 16443547861) (lf 7305577260705321746440) (lf 16443547861) (lf 16443547861))) (node (node (lf 10537361557) (lf 13087408224) (lf 1071964470836232252) (lf 10537361557)) (node (lf 4362543129) (lf 9297861658262689251352) (lf 4362543129) (lf 4362543129)) (node (lf 138553297944732) (lf 806221308240166920) (lf 138553297944732) (lf 138553297944732)) (node (lf 1153060609204256988) (lf 9445795890026731372552) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 1006706695) (lf 3211535) (lf 84671925010446) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 878307491996762156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17248559295) (lf 7822257242551085383708) (lf 17248559295) (lf 17248559295)) (node (lf 16846266603) (lf 1112496871106445348) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956873) (lf 3522881) (lf 1062930883168141332) (lf 9731956873)) (node (lf 97318390243469) (lf 1135017070347386952) (lf 97318390243469) (lf 97318390243469)) (node (lf 1925315) (lf 9298194927933650157598) (lf 1925315) (lf 1925315)) (node (lf 17248952559) (lf 15838576691) (lf 17248952559) (lf 17248952559))) (node (node (lf 1253401) (lf 3506545) (lf 891802890870947876) (lf 1253401)) (node (lf 434227) (lf 1144006673993547816) (lf 434227) (lf 434227)) (node (lf 14295834777) (lf 8486313017503677579310) (lf 14295834777) (lf 14295834777)) (node (lf 1693423836756623416) (lf 8781343808202534502408) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 52228882882575) (lf 900827138058944536) (lf 9445723865418042146884) (lf 52228882882575)) (node (lf 67624059232283) (lf 8412526029114077249560) (lf 67624059232283) (lf 67624059232283)) (node (lf 140202699612319) (lf 990866692798906376) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445881521099733975230) (lf 9445399575458545303564) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926082057) (lf 3195163) (lf 1071934784022216718) (lf 40134926082057)) (node (lf 1384489) (lf 963877534318641198) (lf 1384489) (lf 1384489)) (node (lf 55530236715013) (lf 1035913683048071196) (lf 55530236715013) (lf 55530236715013)) (node (lf 13429788193594314407980) (lf 11812134960) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1204243) (lf 3244363) (lf 129752305074196) (lf 1204243)) (node (lf 131403519221903) (lf 1144031966183538774) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933395) (lf 8486313014205142695976) (lf 5704933395) (lf 5704933395)) (node (lf 2007267) (lf 1153057310265835630) (lf 2007267) (lf 2007267))) (node (node (lf 1253513) (lf 3375485) (lf 8781641061171104284708) (lf 1253513)) (node (lf 828761849185206420) (lf 864790094165835828) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107586587) (lf 9298239976024551850036) (lf 6107586587) (lf 6107586587)) (node (lf 16980598971) (lf 8707655911099364409352) (lf 16980598971) (lf 16980598971))) (node (node (lf 122608365592719) (lf 878307490923020316) (lf 130855172161606) (lf 122608365592719)) (node (lf 68723570860077) (lf 9298275989428408090648) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772459235) (lf 98415686418444) (lf 15772459235) (lf 15772459235)) (node (lf 70926889590849) (lf 792710504258076684) (lf 70926889590849) (lf 70926889590849)))))) (node (node (node (node (node (lf 155653) (lf 70926621089857) (lf 96766418878476) (lf 155653)) (node (lf 10671562897) (lf 1026927927893983260) (lf 8707863122861712195676) (lf 10671562897)) (node (lf 35738221912093) (lf 6862900449926877265948) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876069) (lf 12013633548) (lf 1876069) (lf 1876069))) (node (node (lf 110510650499205) (lf 3359007) (lf 9445615749340171108366) (lf 110510650499205)) (node (lf 26940786647049) (lf 1116999921649516590) (lf 26940786647049) (lf 26940786647049)) (node (lf 125908377215173) (lf 8486529180390187106332) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507057873069) (lf 1071953476324278320) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10403094675) (lf 3490133) (lf 6493992588950267789338) (lf 10403094675)) (node (lf 16040452239) (lf 138551552344160) (lf 16040452239) (lf 16040452239)) (node (lf 14698569875) (lf 7084387486198430908456) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 630578718649188360) (lf 2023635) (lf 2023635))) (node (node (lf 50029859676187) (lf 3359103) (lf 130852890460196) (lf 50029859676187)) (node (lf 516153) (lf 102264245846074) (lf 516153) (lf 516153)) (node (lf 14832853147) (lf 8486529196882861523002) (lf 14832853147) (lf 14832853147)) (node (lf 16846119099) (lf 9127297032) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1335443) (lf 1157564759124410608) (lf 8191345237617185357836) (lf 1335443)) (node (lf 1351843) (lf 1026927928028200990) (lf 1351843) (lf 1351843)) (node (lf 4228341807) (lf 8412471988117571960860) (lf 4228341807) (lf 4228341807)) (node (lf 134705543946405) (lf 9932529684) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1206988891270258698) (lf 3260721) (lf 693635710502256660) (lf 1206988891270258698)) (node (lf 11745468579) (lf 900827140340645946) (lf 11745468579) (lf 11745468579)) (node (lf 98531217821735768159698950) (lf 8855193846986918133790) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826572574767) (lf 1112511166905303108) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 117108525703317) (lf 3440993) (lf 1071941381091983386) (lf 117108525703317)) (node (lf 11216124826914795126824) (lf 1144052856904466556) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 121510330785941) (lf 1134999473396383784) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 8117206978352254140424) (lf 8389566517) (lf 8389566517))) (node (node (lf 15944730714125) (lf 85771571191836) (lf 8707854091473201627184) (lf 15944730714125)) (node (lf 2023615) (lf 1117024658647875696) (lf 2023615) (lf 2023615)) (node (lf 12839492374438441861204) (lf 1135039055815114848) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 141304224768221) (lf 8707854069482969071624) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 10000343173) (lf 3211529) (lf 7305577264003856629774) (lf 10000343173)) (node (lf 88255274414894044227608580) (lf 107213658783784) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1581121) (lf 783712103512260636) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 10335182874) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 81605370723245044522893318) (lf 3506491) (lf 7231916391796985692180) (lf 81605370723245044522893318)) (node (lf 59926672416781) (lf 1080971125838446656) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646789) (lf 9150422816960100646942) (lf 1646789) (lf 1646789)) (node (lf 1144046262788374702) (lf 14764703795) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 5838725143) (lf 3260781) (lf 8781713113267584204826) (lf 5838725143)) (node (lf 132504104607917) (lf 963857191340261406) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967038151) (lf 963864884700430380) (lf 14967038151) (lf 14967038151)) (node (lf 1040503) (lf 8781316786604770230280) (lf 1040503) (lf 1040503))) (node (node (lf 121506572230797) (lf 138548129792067) (lf 14764703804) (lf 121506572230797)) (node (lf 12953526453) (lf 9150296712871999160344) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 806225706286743560) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457138711704186634616894) (lf 78074720927756) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9597689991) (lf 3358995) (lf 8191093037137563779086) (lf 9597689991)) (node (lf 6912548903) (lf 1026927928967725100) (lf 6912548903) (lf 6912548903)) (node (lf 1597507) (lf 9150422815860589019164) (lf 1597507) (lf 1597507)) (node (lf 1925347) (lf 11006828580) (lf 1925347) (lf 1925347))) (node (node (lf 11879456911) (lf 3260741) (lf 8781532965983954173972) (lf 11879456911)) (node (lf 1433647) (lf 1035944475614822484) (lf 1433647) (lf 1433647)) (node (lf 5302181903) (lf 8412490009113151242280) (lf 5302181903) (lf 5302181903)) (node (lf 17248952497) (lf 15973376110) (lf 17248952497) (lf 17248952497))) (node (node (lf 10330428896601853558792) (lf 3506547) (lf 7305793448880598712356) (lf 10330428896601853558792)) (node (lf 1532083) (lf 963864887921655852) (lf 1532083) (lf 1532083)) (node (lf 136353804877976) (lf 8486529190285791756334) (lf 136353804877976) (lf 136353804877976)) (node (lf 2056315) (lf 8117306057544056471560) (lf 2056315) (lf 2056315))) (node (node (lf 10671579287) (lf 1035935126880305176) (lf 129755526299716) (lf 10671579287)) (node (lf 11585104751532957909018) (lf 8412553050711841521688) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 139652943757470) (lf 9127223304) (lf 139652943757470) (lf 139652943757470)) (node (lf 70927023841393) (lf 84671790792716) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 548871) (lf 116061638510497148659695680) (lf 990868890009960460) (lf 548871)) (node (lf 12953297049) (lf 1135014318951071772) (lf 140752253354076) (lf 12953297049)) (node (lf 68723570810909) (lf 8486213928416270598172) (lf 68723570810909) (lf 68723570810909)) (node (lf 59930162274341) (lf 882783596854009870) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6198790635083801870468) (lf 3359011) (lf 8191345238716696985614) (lf 6198790635083801870468)) (node (lf 10920724719606218145800) (lf 878307492533633076) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 954873085387358340) (lf 8855473069064303984668) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132507057823917) (lf 135802974158908) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7748434236364146507923) (lf 3473751) (lf 7231916395095520575514) (lf 7748434236364146507923)) (node (lf 1450033) (lf 1117018065000661092) (lf 1450033) (lf 1450033)) (node (lf 51132995624981) (lf 8855274917277769089064) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056371) (lf 8190984947447971807240) (lf 2056371) (lf 2056371))) (node (node (lf 85232590957988797898440714) (lf 3506559) (lf 882802288551755824) (lf 85232590957988797898440714)) (node (lf 319511) (lf 1135012668878323776) (lf 319511) (lf 319511)) (node (lf 14698569883) (lf 9298194943326812946490) (lf 14698569883) (lf 14698569883)) (node (lf 70926889492573) (lf 8191237149027105013768) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 1089541) (lf 1157564758855909568) (lf 122055186694156) (lf 1089541)) (node (lf 1351717) (lf 1135014319085289502) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9297915703657241051164) (lf 8523341871) (lf 8523341871)) (node (lf 1099004218327990436) (lf 1062947928283119636) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293049477) (lf 3424565) (lf 84672327663636) (lf 95118293049477)) (node (lf 15772115117) (lf 1026927929907249210) (lf 15772115117) (lf 15772115117)) (node (lf 1035937878814244998) (lf 774706003769131038) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808201775) (lf 16577495108) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 6641530511650192507012) (lf 3375461) (lf 107762474844186) (lf 6641530511650192507012)) (node (lf 97318524526737) (lf 756690508969213980) (lf 97318524526737) (lf 97318524526737)) (node (lf 16443416773) (lf 9298185926231953539112) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 8781289765007005958152) (lf 16980582645) (lf 16980582645))) (node (node (lf 51129237069837) (lf 107213927612460) (lf 129754184122416) (lf 51129237069837)) (node (lf 9076653869361316282518) (lf 1144052853481914492) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441811996) (lf 1144052852273938528) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224653533) (lf 8707863076682223829000) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 11074117765) (lf 3178765) (lf 8707529813608332689422) (lf 11074117765)) (node (lf 125906229469349) (lf 1116999921246863400) (lf 125906229469349) (lf 125906229469349)) (node (lf 70922862567473) (lf 9297942725255005323292) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449976939) (lf 1153006175592538138) (lf 7449976939) (lf 7449976939))) (node (node (lf 95667176464518) (lf 3309885) (lf 96766955749396) (lf 95667176464518)) (node (lf 59927477723149) (lf 954873085252239432) (lf 59927477723149) (lf 59927477723149)) (node (lf 745551) (lf 1035914782559698974) (lf 745551) (lf 745551)) (node (lf 62129856946225) (lf 1112518865097424988) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 14429659287) (lf 3211631) (lf 7231916400593078714404) (lf 14429659287)) (node (lf 132503030800529) (lf 1144001176435408926) (lf 132503030800529) (lf 132503030800529)) (node (lf 14430150857) (lf 1144008871808598060) (lf 14430150857) (lf 14430150857)) (node (lf 2089207) (lf 693629113432489992) (lf 2089207) (lf 2089207))) (node (node (lf 121506572181645) (lf 878288798956634136) (lf 15838576700) (lf 121506572181645)) (node (lf 12953526441) (lf 6862945483724127797272) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701855) (lf 135798813327368) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358887647) (lf 666609714691473420) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 10134610055) (lf 3277077) (lf 96766553096206) (lf 10134610055)) (node (lf 15503532199) (lf 1135014320024813612) (lf 15503532199) (lf 15503532199)) (node (lf 811075) (lf 8412670146501176623132) (lf 811075) (lf 811075)) (node (lf 68726792478821) (lf 1071946879254511652) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 11879456909) (lf 3211591) (lf 8191345242015231868948) (lf 11879456909)) (node (lf 61026049777679) (lf 1144030866671910996) (lf 61026049777679) (lf 61026049777679)) (node (lf 16174882961) (lf 6641611585233067819048) (lf 16174882961) (lf 16174882961)) (node (lf 958547) (lf 17181335680) (lf 958547) (lf 958547))) (node (node (lf 10268893321) (lf 3424633) (lf 8707745998485074772004) (lf 10268893321)) (node (lf 33538930286613) (lf 1080958478233501740) (lf 33538930286613) (lf 33538930286613)) (node (lf 1794139) (lf 8412553066105004310580) (lf 1794139) (lf 1794139)) (node (lf 8389615675) (lf 8781388844198808289288) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671546511) (lf 1144021517937393688) (lf 9445795923012080205892) (lf 10671546511)) (node (lf 35738222026805) (lf 7896161310237346398232) (lf 35738222026805) (lf 35738222026805)) (node (lf 193522637217886) (lf 1062924286098300936) (lf 193522637217886) (lf 193522637217886)) (node (lf 70927023808609) (lf 738667308729532428) (lf 70927023808609) (lf 70927023808609))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141304359002305) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 86871888822416) (lf 878297595452440606) (lf 130856782774366) (lf 86871888822416)) (node (lf 95509714830349899919622172) (lf 9371657643955939688476) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 13134604253569890156580) (lf 16577052686) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7379454317793767399558) (lf 3309861) (lf 129751902421006) (lf 7379454317793767399558)) (node (lf 97318121808009) (lf 107214464090164) (lf 97318121808009) (lf 97318121808009)) (node (lf 1630279) (lf 9372026939125384740892) (lf 1630279) (lf 1630279)) (node (lf 1080994218402152620) (lf 122052099407923) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004497941) (lf 3195229) (lf 96767358402586) (lf 29139004497941)) (node (lf 35737416622121) (lf 1117019164512288870) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045589) (lf 9150449844055423057960) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056518695862450) (lf 9445363544462503018504) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 120409073901723) (lf 3277185) (lf 8117450194722365145136) (lf 120409073901723)) (node (lf 1515687) (lf 117657408634966) (lf 1515687) (lf 1515687)) (node (lf 53332555817045) (lf 1135012667535917120) (lf 53332555817045) (lf 53332555817045)) (node (lf 68726792364093) (lf 9445615746041636225032) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 4630585349) (lf 3227907) (lf 129751768203276) (lf 4630585349)) (node (lf 29140078370853) (lf 878300894658461736) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575583) (lf 774704904257503260) (lf 12953575583) (lf 12953575583)) (node (lf 61029808365639) (lf 792718200235491354) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 94568470151309) (lf 3359031) (lf 6493992585651732906004) (lf 94568470151309)) (node (lf 128655344107682) (lf 1135014320964337722) (lf 128655344107682) (lf 128655344107682)) (node (lf 180324806475844) (lf 6862999530218191224862) (lf 180324806475844) (lf 180324806475844)) (node (lf 110621361578709332299202606) (lf 990900775847247923) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7822230220957683957892) (lf 3359079) (lf 120956614574106) (lf 7822230220957683957892)) (node (lf 132503030849705) (lf 837755302262030364) (lf 132503030849705) (lf 132503030849705)) (node (lf 121510330671253) (lf 9298275998224501112872) (lf 121510330671253) (lf 121510330671253)) (node (lf 16980549861) (lf 6493920521460625080328) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569877) (lf 107215269789760) (lf 990899676335603772) (lf 51131384569877)) (node (lf 3825639449) (lf 8486204919017992585240) (lf 3825639449) (lf 3825639449)) (node (lf 139103053717661) (lf 135800021213210) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609606975708) (lf 130851011411976) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221798021) (lf 3293453) (lf 6493947546356924235790) (lf 13221798021)) (node (lf 8412526040113757855906) (lf 878297596391964716) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11806492703664705568816) (lf 8855247889082935050268) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8255299691) (lf 90163980427300) (lf 8255299691) (lf 8255299691))) (node (node (lf 9731956877) (lf 3408193) (lf 891794094777925652) (lf 9731956877)) (node (lf 11611185293) (lf 1035937878545055816) (lf 11611185293) (lf 11611185293)) (node (lf 876635) (lf 9150611968144450551838) (lf 876635) (lf 876635)) (node (lf 1657395039200722992) (lf 14899634270) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 14429708439) (lf 3441009) (lf 8707655926492527198244) (lf 14429708439)) (node (lf 8855301943827497287824) (lf 92368641196072) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14430052505) (lf 9371972904725949218860) (lf 14430052505) (lf 14430052505)) (node (lf 1693423836756623476) (lf 8191047997842755108872) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 52228882915351) (lf 878300893584719896) (lf 8191345268403510935620) (lf 52228882915351)) (node (lf 16711622825) (lf 6862972505321892069400) (lf 16711622825) (lf 16711622825)) (node (lf 105785658228184424664186958) (lf 891787497708085256) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 140203773386943) (lf 81373255860236) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 13356032135) (lf 3490073) (lf 891790796243042318) (lf 13356032135)) (node (lf 15503581351) (lf 878307492130979886) (lf 15503581351) (lf 15503581351)) (node (lf 1859779) (lf 9150548916650155622428) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 999895880608145456) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1187977) (lf 3539273) (lf 9445723839029763080212) (lf 1187977)) (node (lf 16040468655) (lf 1080981571400237142) (lf 16040468655) (lf 16040468655)) (node (lf 1966224) (lf 6862999535715749363752) (lf 1966224) (lf 1966224)) (node (lf 111830139851395718072385586) (lf 1071986461673111660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268876937) (lf 3539321) (lf 8707755005684329529380) (lf 10268876937)) (node (lf 93091568007182266614972436) (lf 954858788178526254) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6241869851) (lf 9298185932829023305780) (lf 6241869851) (lf 6241869851)) (node (lf 17114833147) (lf 8117360100739585015816) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966841503) (lf 878297595318222876) (lf 9445723866517553774662) (lf 14966841503)) (node (lf 33539064504365) (lf 8486529178191163850776) (lf 33539064504365) (lf 33539064504365)) (node (lf 6778806307) (lf 1112519958971924488) (lf 6778806307) (lf 6778806307)) (node (lf 70927023611969) (lf 90169349013516) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1597573) (lf 141304224751857) (lf 9445615748240659480588) (lf 1597573)) (node (lf 105563586494608) (lf 900827138461597726) (lf 140753327095916) (lf 105563586494608)) (node (lf 4362592315) (lf 6862945485923151052828) (lf 4362592315) (lf 4362592315)) (node (lf 125909316706469) (lf 806241100255068180) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 3424553) (lf 9445795893325266255886) (lf 221195)) (node (lf 792726454291169416) (lf 1116999922052169780) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 98531217821735768226848834) (lf 6641584558137745408030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1957999) (lf 130849266171955) (lf 1957999) (lf 1957999))) (node (node (lf 83417800140907063963435012) (lf 3342685) (lf 891797393312808986) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 1135039060579942512) (lf 62125695672361) (lf 62125695672361)) (node (lf 14832804051) (lf 9298113868637915480104) (lf 14832804051) (lf 14832804051)) (node (lf 8121131093) (lf 6493893499862860808200) (lf 8121131093) (lf 8121131093))) (node (node (lf 981886983952629915) (lf 107214866432011) (lf 8781532981377116962864) (lf 981886983952629915)) (node (lf 1466535) (lf 136349106503776) (lf 1466535) (lf 1466535)) (node (lf 68725987057749) (lf 1080980466318442580) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 8707754990291166740488) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 5682263785514463297550) (lf 2483200005)) (node (lf 88253503491431971867082756) (lf 900827139132686376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 9371720694350722990108) (lf 17114325179) (lf 17114325179)) (node (lf 131407143526599) (lf 891797393312735258) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 9961448981879698046982) (lf 3506487) (lf 8191093040436098662420) (lf 9961448981879698046982)) (node (lf 26941055082509) (lf 963877535526600768) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 9150395795362336374814) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735727) (lf 13288529990) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1677910023) (lf 3539303) (lf 122056126218266) (lf 1677910023)) (node (lf 106114751766697) (lf 1116978479159509020) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 8412526040109193527340) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547829) (lf 8117233999950018412552) (lf 16443547829) (lf 16443547829))) (node (node (lf 10537361549) (lf 125357412974692) (lf 1153029265336860732) (lf 10537361549)) (node (lf 8120705081) (lf 6198817661073102192664) (lf 8120705081) (lf 8120705081)) (node (lf 1135028616763703452) (lf 1112466082901360648) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2089087) (lf 9445804897225986129928) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3244303) (lf 9445426598155821203470) (lf 4764803079)) (node (lf 8412526040113757855876) (lf 900827139401121836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953526449) (lf 837755299040804892) (lf 12953526449) (lf 12953526449)) (node (lf 1941739) (lf 990882084149420068) (lf 1941739) (lf 1941739))) (node (node (lf 97316511015049) (lf 3547567) (lf 1071938082557100052) (lf 97316511015049)) (node (lf 130304007577765) (lf 1144024269602144328) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925339) (lf 9298275992726942973982) (lf 1925339) (lf 1925339)) (node (lf 141303419363505) (lf 15839158380) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 13745439023113) (lf 3359091) (lf 990882084149493796) (lf 13745439023113)) (node (lf 483379) (lf 783720902826508332) (lf 483379) (lf 483379)) (node (lf 16711852185) (lf 9371756733043346669614) (lf 16711852185) (lf 16711852185)) (node (lf 17249018101) (lf 9445426594857286320136) (lf 17249018101) (lf 17249018101))) (node (node (lf 10551816850382935736334) (lf 954870333587488792) (lf 122058944790596) (lf 10551816850382935736334)) (node (lf 67624193450011) (lf 8486313005409049673752) (lf 67624193450011) (lf 67624193450011)) (node (lf 140202699579551) (lf 1112510063367127048) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881518900173848766) (lf 6493947545257412608012) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 9740061028098481635332) (lf 3244315) (lf 7305793436785970806798) (lf 9740061028098481635332)) (node (lf 26940786663461) (lf 107214061436974) (lf 26940786663461) (lf 26940786663461)) (node (lf 11953940565910847266882) (lf 1080949679992864796) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13429788191944845590572) (lf 16577331248) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1812111379) (lf 3260747) (lf 130851816718356) (lf 1812111379)) (node (lf 11745419407) (lf 125357412614240) (lf 11745419407) (lf 11745419407)) (node (lf 14430150867) (lf 8855247895680004816936) (lf 14430150867) (lf 14430150867)) (node (lf 2007251) (lf 5239505895649074839560) (lf 2007251) (lf 2007251))) (node (node (lf 1515673) (lf 3391869) (lf 9445723847825856102436) (lf 1515673)) (node (lf 1098979476296319140) (lf 98965710962740) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8255135771) (lf 9150485882748046737466) (lf 8255135771) (lf 8255135771)) (node (lf 17114816747) (lf 8781442887394336833544) (lf 17114816747) (lf 17114816747))) (node (node (lf 8191210140077751713934) (lf 900827138327379996) (lf 140750776959046) (lf 8191210140077751713934)) (node (lf 68723570860061) (lf 6198817663272125448220) (lf 68723570860061) (lf 68723570860061)) (node (lf 15369789603) (lf 882803942651101196) (lf 15369789603) (lf 15369789603)) (node (lf 70926889525345) (lf 7231916387398939181068) (lf 70926889525345) (lf 70926889525345)))))) (node (node (node (node (node (lf 286725) (lf 70926620958785) (lf 8707655913298387664908) (lf 286725)) (node (lf 12953313433) (lf 1035935127148740636) (lf 8781650099156684619868) (lf 12953313433)) (node (lf 68723839311917) (lf 7895918118056491204636) (lf 68723839311917) (lf 68723839311917)) (node (lf 59930162520133) (lf 16577036300) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 92919001391241) (lf 3440927) (lf 108861181181966) (lf 92919001391241)) (node (lf 31339370061833) (lf 1135014320159031342) (lf 31339370061833) (lf 31339370061833)) (node (lf 125907571875973) (lf 9150611967044938924060) (lf 125907571875973) (lf 125907571875973)) (node (lf 139104127639781) (lf 107764152565820) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 14161191059) (lf 3359063) (lf 738675005310926874) (lf 14161191059)) (node (lf 131403384938639) (lf 139651063988320) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 7822257249148155150376) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023603) (lf 7231754255613330292744) (lf 2023603) (lf 2023603))) (node (node (lf 85231410240267290920763402) (lf 3383707) (lf 140748495257636) (lf 85231410240267290920763402)) (node (lf 466983) (lf 1116994971833925690) (lf 466983) (lf 466983)) (node (lf 14967070931) (lf 9150611983537613340730) (lf 14967070931) (lf 14967070931)) (node (lf 9372081034554964132026) (lf 1071931485487333384) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1597587) (lf 9482770506747171700928) (lf 120955675049996) (lf 1597587)) (node (lf 15235063971) (lf 1035935127282958366) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 8486258964412544385052) (lf 4228341791) (lf 4228341791)) (node (lf 1099008066820260036) (lf 12013699092) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 9887652997285959254020) (lf 3309873) (lf 7231817312605183361044) (lf 9887652997285959254020)) (node (lf 12550791341) (lf 954870335869190202) (lf 12550791341) (lf 12550791341)) (node (lf 127008023060679) (lf 9150341752166807830558) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833839) (lf 13153894451) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516071190661) (lf 3490145) (lf 7305793443383040573466) (lf 99516071190661)) (node (lf 11216124835161333678124) (lf 83572548173848) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14832804037) (lf 1144006672785342504) (lf 14832804037) (lf 14832804037)) (node (lf 7852564565) (lf 8190993954647226564616) (lf 7852564565) (lf 7852564565))) (node (node (lf 33537051025429) (lf 107212853870620) (lf 8781641067768174051376) (lf 33537051025429)) (node (lf 1368215) (lf 1144046256412147824) (lf 1368215) (lf 1368215)) (node (lf 12839366271999406669852) (lf 1144046255204073568) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 139105067180253) (lf 8781641045777941495816) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 11074084997) (lf 3227913) (lf 8117234003248553295886) (lf 11074084997)) (node (lf 99517145063587) (lf 1026913080728420363) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356260913) (lf 8412499009715336232988) (lf 35738356260913) (lf 35738356260913)) (node (lf 1108016365720617126) (lf 12013748250) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 96217938927759) (lf 3522875) (lf 7305703368091958116372) (lf 96217938927759)) (node (lf 33538124849165) (lf 1116999922857476160) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490495625) (lf 9297996769550045495326) (lf 13490495625) (lf 13490495625)) (node (lf 1144045712696983726) (lf 14765416540) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10268893331) (lf 3309933) (lf 9445795899922336022554) (lf 10268893331)) (node (lf 132503030833297) (lf 86871083057182) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967038103) (lf 9371909854331165917228) (lf 14967038103) (lf 14967038103)) (node (lf 974951) (lf 9445399573259522048008) (lf 974951) (lf 974951))) (node (node (lf 10537312397) (lf 138551552508028) (lf 1062970465587003452) (lf 10537312397)) (node (lf 12416622761) (lf 9297870665461944008728) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701911) (lf 666607519627640840) (lf 69825498701911) (lf 69825498701911)) (node (lf 115457138711701987074490430) (lf 5682263784414951669772) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 10134560903) (lf 3178773) (lf 90169483231246) (lf 10134560903)) (node (lf 3154436131) (lf 1035935128222482476) (lf 3154436131) (lf 3154436131)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 2056427) (lf 16577232932) (lf 2056427) (lf 2056427))) (node (node (lf 9731940489) (lf 3293509) (lf 9445615752638705991700) (lf 9731940489)) (node (lf 26941189316623) (lf 1080980471888609364) (lf 26941189316623) (lf 26941189316623)) (node (lf 7449862223) (lf 9150359772062875484200) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 15972884590) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1261038683667218440) (lf 3252619) (lf 8117450188125295378468) (lf 1261038683667218440)) (node (lf 1466531) (lf 94567664451628) (lf 1466531) (lf 1466531)) (node (lf 1117010369560772760) (lf 9150620984139798331438) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523849851) (lf 8191093033839028895752) (lf 8523849851) (lf 8523849851))) (node (node (lf 10671579279) (lf 1080971123154092056) (lf 130855037943876) (lf 10671579279)) (node (lf 12819325083) (lf 8486340027006813945880) (lf 12819325083) (lf 12819325083)) (node (lf 1144036915530088606) (lf 12013600776) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841377) (lf 8781343810401557757964) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 286731) (lf 116061638510497148122693696) (lf 9395732492) (lf 286731)) (node (lf 12953297041) (lf 1144021518205829148) (lf 8781713149551467921500) (lf 12953297041)) (node (lf 68723570745373) (lf 8855148809891132719132) (lf 68723570745373) (lf 68723570745373)) (node (lf 13134604257418382426180) (lf 9529876494) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7379382255801213173892) (lf 3391779) (lf 120955809267726) (lf 7379382255801213173892)) (node (lf 97318121824421) (lf 900827139937992756) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 9150620974244193681436) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139104396091565) (lf 120952453562419) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1220629) (lf 3490135) (lf 7305703371390492999706) (lf 1220629)) (node (lf 26941189365801) (lf 1135032463510175844) (lf 26941189365801) (lf 26941189365801)) (node (lf 46734814781461) (lf 9150422822457658785832) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 76974940848136) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 3539327) (lf 11811651632) (lf 85232590957989897410068490)) (node (lf 93696104730989123072213014) (lf 1144019868133081152) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16846119067) (lf 9298276008120105762874) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492541) (lf 107761266884616) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 872488965) (lf 1157563659344281792) (lf 8707863078881247084556) (lf 872488965)) (node (lf 29139809902627) (lf 1144021518340046878) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523341855) (lf 6420241642551826022428) (lf 8523341855) (lf 8523341855)) (node (lf 9003074083391570215076) (lf 1071955127537877012) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 774704907479523460) (lf 3473717) (lf 8707556838504631844884) (lf 774704907479523460)) (node (lf 102266259734690) (lf 1035935129162006586) (lf 102266259734690) (lf 102266259734690)) (node (lf 1035945575395639430) (lf 9371720695450234617886) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110621361578709332567834702) (lf 1062957276212330564) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 7822122132367603810436) (lf 3391845) (lf 8781532969282489057306) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 774704907478728732) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295802005) (lf 9371972902526925963304) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 9445372551661757775880) (lf 16712114405) (lf 16712114405))) (node (node (lf 51131384569883) (lf 107214061830190) (lf 130853695766576) (lf 51131384569883)) (node (lf 1515577) (lf 6198808653873847435288) (lf 1515577) (lf 1515577)) (node (lf 139103053766869) (lf 9150621013826612281444) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 8781650052977196253192) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221601413) (lf 3195149) (lf 8781316789903305113614) (lf 13221601413)) (node (lf 125906229502117) (lf 1135014319756378152) (lf 125906229502117) (lf 125906229502117)) (node (lf 96718788228421268288241712) (lf 9371729701549977747484) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315742819) (lf 1153019921233346586) (lf 7315742819) (lf 7315742819))) (node (node (lf 95668115996815) (lf 3326269) (lf 8707655917696434176020) (lf 95668115996815)) (node (lf 11879686309) (lf 963880284506996808) (lf 11879686309) (lf 11879686309)) (node (lf 876623) (lf 1080950779504492574) (lf 876623) (lf 876623)) (node (lf 70926084202545) (lf 1071977669606621276) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10671546515) (lf 3285391) (lf 7305703376888051138596) (lf 10671546515)) (node (lf 132504104607889) (lf 810740301567524904) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711868629) (lf 8486529189186280128556) (lf 16711868629) (lf 16711868629)) (node (lf 2023655) (lf 7231817306008113594376) (lf 2023655) (lf 2023655))) (node (node (lf 990878240020267148) (lf 878294296514854936) (lf 15972810812) (lf 990878240020267148)) (node (lf 12953526425) (lf 756688306724732952) (lf 12953526425) (lf 12953526425)) (node (lf 69825364451415) (lf 882780298319126536) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304358887615) (lf 7231790286609372577804) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208351879) (lf 3375385) (lf 8707655914397899292686) (lf 11208351879)) (node (lf 11745419427) (lf 1144021519279570988) (lf 11745419427) (lf 11745419427)) (node (lf 1614019) (lf 9150539909450900865052) (lf 1614019) (lf 1614019)) (node (lf 68727060930661) (lf 96761050193968) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1187981) (lf 3227975) (lf 120956211920916) (lf 1187981)) (node (lf 11879702695) (lf 117660831187030) (lf 11879702695) (lf 11879702695)) (node (lf 1966280) (lf 6862972514117985091624) (lf 1966280) (lf 1966280)) (node (lf 1007715) (lf 17180917879) (lf 1007715) (lf 1007715))) (node (node (lf 10268876937) (lf 3449251) (lf 8781532974780047196196) (lf 10268876937)) (node (lf 33538661720085) (lf 1116987275252531244) (lf 33538661720085) (lf 33538661720085)) (node (lf 6376104027) (lf 8486340042399976734772) (lf 6376104027) (lf 6376104027)) (node (lf 8523833435) (lf 9445471630853560107016) (lf 8523833435) (lf 8523833435))) (node (node (lf 14966579351) (lf 878288799225069596) (lf 9445804930211334963268) (lf 14966579351)) (node (lf 35738222026797) (lf 963853889584152600) (lf 35738222026797) (lf 35738222026797)) (node (lf 193522637217884) (lf 1062947927477813256) (lf 193522637217884) (lf 193522637217884)) (node (lf 70927023808577) (lf 7231862344203410636812) (lf 70927023808577) (lf 70927023808577))))) (node (node (node (node (lf 1106053) (lf 141304358969585) (lf 8191237151226128269324) (lf 1106053)) (node (lf 105563720745112) (lf 878300893987373086) (lf 140752387571806) (lf 105563720745112)) (node (lf 95509714816837451367415836) (lf 6346436651858344083484) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13134604257418382180388) (lf 1071955127135223822) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 7379454317793767399556) (lf 3326245) (lf 130851414065166) (lf 7379454317793767399556)) (node (lf 101716168319113) (lf 1026927929504596020) (lf 101716168319113) (lf 101716168319113)) (node (lf 56630151028807) (lf 9298275991627431346204) (lf 56630151028807) (lf 56630151028807)) (node (lf 1135039063399415980) (lf 491571) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 46731190542357) (lf 3244381) (lf 8707655920994969059354) (lf 46731190542357)) (node (lf 62125695688745) (lf 1135033563021803622) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327135043605) (lf 9298023796645367906344) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 5460875831733246869512) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868947) (lf 3309953) (lf 8191237171017337569328) (lf 120409073868947)) (node (lf 1515671) (lf 1144031962760986710) (lf 1515671) (lf 1515671)) (node (lf 68725987057755) (lf 1144019866924875840) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419804) (lf 8117459179931387346952) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 130851279847436) (lf 1409392645)) (node (lf 55528357437477) (lf 878304193193394216) (lf 55528357437477) (lf 55528357437477)) (node (lf 17114341567) (lf 8412490002516081475612) (lf 17114341567) (lf 17114341567)) (node (lf 61029808136231) (lf 84666422288410) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 94568470126724) (lf 3408183) (lf 738671706776043540) (lf 94568470126724)) (node (lf 128655344124066) (lf 1144021520219095098) (lf 128655344124066) (lf 128655344124066)) (node (lf 1477220814650114056) (lf 810734800788160542) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 140203907735787) (lf 1112511167039520838) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7822230220957885309060) (lf 3408231) (lf 8707854079378573721626) (lf 7822230220957885309060)) (node (lf 106114751783057) (lf 954848892573876252) (lf 106114751783057) (lf 106114751783057)) (node (lf 9003002017000365523092) (lf 9372080988917983051816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980549845) (lf 666607515668217864) (lf 16980549845) (lf 16980549845))) (node (node (lf 51131384569869) (lf 116561319952468) (lf 13153894460) (lf 51131384569869)) (node (lf 8120639541) (lf 8855139800492854706200) (lf 8120639541) (lf 8120639541)) (node (lf 138553297944788) (lf 16576380979) (lf 138553297944788) (lf 138553297944788)) (node (lf 1153060609606910172) (lf 140746616209416) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 7231862348606289805445) (lf 3326221) (lf 693632411967373326) (lf 7231862348606289805445)) (node (lf 8412490009117514285188) (lf 878300894926897196) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806492703664571351088) (lf 9150395794262824747036) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 16040960235) (lf 98417297031204) (lf 16040960235) (lf 16040960235))) (node (node (lf 97316511015053) (lf 3440961) (lf 990873288056471572) (lf 97316511015053)) (node (lf 15906218149) (lf 1080973874818842696) (lf 15906218149) (lf 15906218149)) (node (lf 12175328519692063621130) (lf 8855473070163815612446) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363565) (lf 14899142750) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429642887) (lf 3457393) (lf 8781442902787499622436) (lf 14429642887)) (node (lf 8855301943827363070096) (lf 1026913083681701928) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711868569) (lf 7896017207143898185774) (lf 16711868569) (lf 16711868569)) (node (lf 13872528070710259515448) (lf 84671522357256) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 34636696870927) (lf 878304192119652376) (lf 120959433146436) (lf 34636696870927)) (node (lf 9150449853405299277976) (lf 6862999526919656341528) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664121374) (lf 891787500996575240) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445881521099734106334) (lf 8707529812508821061644) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7305658333200028598407) (lf 3522841) (lf 990869989521588238) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 900827139535339566) (lf 15503515783) (lf 15503515783)) (node (lf 1613893) (lf 9371909845535072895004) (lf 1613893) (lf 1613893)) (node (lf 13429788193594314408036) (lf 11811577904) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11879456905) (lf 3162443) (lf 122055723565076) (lf 11879456905)) (node (lf 97318524477583) (lf 1117010368419266646) (lf 97318524477583) (lf 97318524477583)) (node (lf 16107765904) (lf 7084360464600666636328) (lf 16107765904) (lf 16107765904)) (node (lf 2023669) (lf 1112519965682810988) (lf 2023669) (lf 2023669))) (node (node (lf 12416393365) (lf 3187075) (lf 120957285662756) (lf 12416393365)) (node (lf 101716973625493) (lf 1135002773273673774) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255168603) (lf 9150620987438333214772) (lf 8255168603) (lf 8255168603)) (node (lf 16980599019) (lf 8191147077034557440008) (lf 16980599019) (lf 16980599019))) (node (node (lf 122606218076303) (lf 878300893853155356) (lf 122059079008326) (lf 122606218076303)) (node (lf 33539064504349) (lf 9150620972045170425880) (lf 33539064504349) (lf 33539064504349)) (node (lf 7181492323) (lf 1153057303420731400) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590897) (lf 8707601870102859120652) (lf 70926889590897) (lf 70926889590897))))) (node (node (node (node (lf 1204359) (lf 141304224751809) (lf 108861046964236) (lf 1204359)) (node (lf 1335331) (lf 954870333990141982) (lf 140753461313646) (lf 1335331)) (node (lf 4362592303) (lf 7084306414808068325404) (lf 4362592303) (lf 4362592303)) (node (lf 134706081079493) (lf 81367887405076) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 1155085) (lf 3457321) (lf 9445804900524521013262) (lf 1155085)) (node (lf 828755251310133384) (lf 1135014320561684532) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98530627489893313900199942) (lf 6862945487022662680606) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129856929839) (lf 135805658841148) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 83418980732527781374738436) (lf 3162463) (lf 990876586591354906) (lf 83418980732527781374738436)) (node (lf 62126769446953) (lf 1144046259834699888) (lf 62126769446953) (lf 62126769446953)) (node (lf 14295916741) (lf 1026913080728879144) (lf 14295916741) (lf 14295916741)) (node (lf 8121131061) (lf 639585917903945736) (lf 8121131061) (lf 8121131061))) (node (node (lf 981886983818403986) (lf 107215269134347) (lf 108863462883376) (lf 981886983818403986)) (node (lf 1466519) (lf 138548129792096) (lf 1466519) (lf 1466519)) (node (lf 53332555767837) (lf 9150621006130030886998) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 9445624753240890982408) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 6051198666989325418510) (lf 4630683653)) (node (lf 88255274414894044227608610) (lf 954870334661230632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12819226783) (lf 6862972507520915324956) (lf 12819226783) (lf 12819226783)) (node (lf 131407143297191) (lf 990876586591281178) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593097067773902854) (lf 3522871) (lf 90169885884436) (lf 9961593097067773902854)) (node (lf 59926672416805) (lf 107215269396544) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646791) (lf 9297969747952281223198) (lf 1646791) (lf 1646791)) (node (lf 140203773452463) (lf 16577511494) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5838675991) (lf 3178861) (lf 129752707727386) (lf 5838675991)) (node (lf 97318390276241) (lf 1134992877669023772) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856248672278) (lf 9150395803058917769260) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443416757) (lf 8191020976244990836744) (lf 16443416757) (lf 16443416757))) (node (node (lf 14832345243) (lf 126456924602470) (lf 990900775847247932) (lf 14832345243)) (node (lf 3825541145) (lf 6862900447727854010392) (lf 3825541145) (lf 3825541145)) (node (lf 138553297895580) (lf 806222407751811080) (lf 138553297895580) (lf 138553297895580)) (node (lf 70927023726687) (lf 639588116927201292) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 1543626759) (lf 3260687) (lf 6493992582353198022670) (lf 1543626759)) (node (lf 1368103) (lf 954870334929666092) (lf 1368103) (lf 1368103)) (node (lf 17248559289) (lf 8412553052910864777244) (lf 17248559289) (lf 17248559289)) (node (lf 16040943843) (lf 990882085961695268) (lf 16040943843) (lf 16040943843))) (node (node (lf 9731956873) (lf 3178821) (lf 8117450179329202356244) (lf 9731956873)) (node (lf 130304007577741) (lf 963886881576763476) (lf 130304007577741) (lf 130304007577741)) (node (lf 15705260226) (lf 6641602578033813061672) (lf 15705260226) (lf 15705260226)) (node (lf 16175194289) (lf 15838666860) (lf 16175194289) (lf 16175194289))) (node (node (lf 31337759285257) (lf 3391859) (lf 11006345252) (lf 31337759285257)) (node (lf 417827) (lf 810742500590780460) (lf 417827) (lf 417827)) (node (lf 16711753881) (lf 8412553062806469427246) (lf 16711753881) (lf 16711753881)) (node (lf 16712114361) (lf 6493992579054663139336) (lf 16712114361) (lf 16712114361))) (node (node (lf 10551960982613777399830) (lf 963877532842246168) (lf 8707863109667572662340) (lf 10551960982613777399830)) (node (lf 11585104751533025091634) (lf 9150395792063801491480) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 139652943790294) (lf 999873890375589896) (lf 139652943790294) (lf 139652943790294)) (node (lf 9408965512754617893054) (lf 693631312455745548) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9740205143286557491204) (lf 3277083) (lf 107761669537806) (lf 9740205143286557491204)) (node (lf 22542605918217) (lf 1026927929101942830) (lf 22542605918217) (lf 22542605918217)) (node (lf 11953868501719538221060) (lf 1116978477548699676) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13429788193594314358828) (lf 1062946276330856496) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1812127763) (lf 3293515) (lf 140747421515796) (lf 1812127763)) (node (lf 16040452263) (lf 126456924258400) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 9150395800859894513704) (lf 14698586323) (lf 14698586323)) (node (lf 2007219) (lf 5460866824533992112136) (lf 2007219) (lf 2007219))) (node (node (lf 12416393353) (lf 3416479) (lf 122056797306916) (lf 12416393353)) (node (lf 1098979476296319124) (lf 1135006071808557108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967087323) (lf 9150539925943575281722) (lf 14967087323) (lf 14967087323)) (node (lf 17114816731) (lf 882780298319200264) (lf 17114816731) (lf 17114816731))) (node (node (lf 10671595673) (lf 954870333855924252) (lf 8781713137456840015942) (lf 10671595673)) (node (lf 35738221977645) (lf 6346391615862070296604) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772475619) (lf 1112510063635562508) (lf 15772475619) (lf 15772475619)) (node (lf 70926889525313) (lf 7305703363693911605260) (lf 70926889525313) (lf 70926889525313)))))) (node (node (node (node (node (lf 155655) (lf 70926084087873) (lf 882782497342455820) (lf 155655)) (node (lf 12953313425) (lf 1080971123422527516) (lf 129757136912476) (lf 12953313425)) (node (lf 68723839311901) (lf 711654509474201628) (lf 68723839311901) (lf 68723839311901)) (node (lf 55531981545509) (lf 1153057303689166860) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 110512261177481) (lf 3490079) (lf 8707754993589701623822) (lf 110512261177481)) (node (lf 10920724719606218145828) (lf 1144021519413788718) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 125908377182341) (lf 9298185919634883772444) (lf 125908377182341) (lf 125908377182341)) (node (lf 139104127639725) (lf 135802839924796) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10403111059) (lf 3408215) (lf 90170288537626) (lf 10403111059)) (node (lf 131404458745999) (lf 1035953271707844708) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 8412553059507934543912) (lf 1744981) (lf 1744981)) (node (lf 2056419) (lf 7305541231908302716936) (lf 2056419) (lf 2056419))) (node (node (lf 85232590831888008332066826) (lf 3408255) (lf 8781713118765142343716) (lf 85232590831888008332066826)) (node (lf 417831) (lf 1135009370343440442) (lf 417831) (lf 417831)) (node (lf 16846151899) (lf 9298185936127558189114) (lf 16846151899) (lf 16846151899)) (node (lf 2072701) (lf 7305793433487435923464) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597603) (lf 1157564759124410560) (lf 8707854071681992327180) (lf 1597603)) (node (lf 1368227) (lf 1080971123556745246) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 8855193845887406506012) (lf 8523341883) (lf 8523341883)) (node (lf 1099008066820260004) (lf 9933086740) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 95117487743109) (lf 3375413) (lf 8117261028144852451348) (lf 95117487743109)) (node (lf 15772016813) (lf 963877535123947578) (lf 15772016813) (lf 15772016813)) (node (lf 1035945575462789314) (lf 9297915704756752678942) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 69826438324271) (lf 13154803780) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 117110136316053) (lf 3514795) (lf 8117450182627737239578) (lf 117110136316053)) (node (lf 11216124835161333661736) (lf 1134990678645768216) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16443482325) (lf 8486529186987256873000) (lf 16443482325) (lf 16443482325)) (node (lf 7852564533) (lf 78074452492296) (lf 7852564533) (lf 7852564533))) (node (node (lf 51129237069845) (lf 107212988088350) (lf 122057602613296) (lf 51129237069845)) (node (lf 2023591) (lf 1135043455203901560) (lf 2023591) (lf 2023591)) (node (lf 12839492374438441861148) (lf 1135043453861691488) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224719085) (lf 9445723832432693313544) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221568645) (lf 3293449) (lf 8191020979543525720078) (lf 13221568645)) (node (lf 99517413531813) (lf 1026927928699289640) (lf 99517413531813) (lf 99517413531813)) (node (lf 70922862583857) (lf 8486285986010308657180) (lf 70922862583857) (lf 70922862583857)) (node (lf 9076870067985174806694) (lf 1112518860668239898) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 783713206245908614) (lf 3178813) (lf 8117360107336654782484) (lf 783713206245908614)) (node (lf 59927477723173) (lf 1135014321366990912) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490495625) (lf 9150539910550412492830) (lf 13490495625) (lf 13490495625)) (node (lf 1974385) (lf 14764925020) (lf 1974385) (lf 1974385))) (node (node (lf 10671562903) (lf 3342701) (lf 9445804907121590779930) (lf 10671562903)) (node (lf 106114751733905) (lf 1116979578671136798) (lf 106114751733905) (lf 106114751733905)) (node (lf 14430036119) (lf 1026915279752134700) (lf 14430036119) (lf 14430036119)) (node (lf 974935) (lf 6051225685288554807304) (lf 974935) (lf 974935))) (node (node (lf 14832345237) (lf 139651064135806) (lf 1071977664975962172) (lf 14832345237)) (node (lf 12416622745) (lf 6346436649659320827928) (lf 12416622745) (lf 12416622745)) (node (lf 53332690001951) (lf 74770817638408) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985967) (lf 6051198665889813790732) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208302727) (lf 3195157) (lf 7231916388498450808846) (lf 11208302727)) (node (lf 6912598055) (lf 1080971124496269356) (lf 6912598055) (lf 6912598055)) (node (lf 581699) (lf 9371783744745506291740) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 1062947929356861476) (lf 1941613) (lf 1941613))) (node (node (lf 97316510998665) (lf 3342661) (lf 108861583835156) (lf 97316510998665)) (node (lf 34637904994319) (lf 1117009268907638868) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 9297933724652820332584) (lf 6375989263) (lf 6375989263)) (node (lf 1007733) (lf 16577839214) (lf 1007733) (lf 1007733))) (node (node (lf 10268893333) (lf 3375481) (lf 8191237164420267802660) (lf 10268893333)) (node (lf 1466515) (lf 1026915282704957484) (lf 1466515) (lf 1466515)) (node (lf 136353804779672) (lf 9298194936729743179822) (lf 136353804779672) (lf 136353804779672)) (node (lf 8389615723) (lf 90169080578056) (lf 8389615723) (lf 8389615723))) (node (node (lf 12819095707) (lf 1116999920173121560) (lf 140750642741316) (lf 12819095707)) (node (lf 16845856923) (lf 9150422813661565763608) (lf 16845856923) (lf 16845856923)) (node (lf 70925010329693) (lf 9127780360) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 9445426597056309575692) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 286739) (lf 141304359002361) (lf 1071933684510588940) (lf 286739)) (node (lf 12953264273) (lf 878294296917508126) (lf 9445795936206219739228) (lf 12953264273)) (node (lf 95507501207548606221221916) (lf 9150296715071022415900) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 13134604257418382426148) (lf 12013649934) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7379454313395251101828) (lf 3457315) (lf 9445723835731228196878) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 954870335466537012) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 9298194926834138529820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139104127590573) (lf 120958292295740) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29138736029715) (lf 3539287) (lf 8117360110635189665818) (lf 29138736029715)) (node (lf 35737416622125) (lf 1144039662764933220) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327672045637) (lf 9297996775047603634216) (lf 64327672045637) (lf 64327672045637)) (node (lf 1859763) (lf 8707493781512778776584) (lf 1859763) (lf 1859763))) (node (node (lf 102815008792731) (lf 3178881) (lf 1062946276330930224) (lf 102815008792731)) (node (lf 1515699) (lf 116557897007188) (lf 1515699) (lf 1515699)) (node (lf 9224371956933029675162) (lf 1080969471202164800) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889361469) (lf 8707745983091911983112) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 1409359877) (lf 3162371) (lf 8781650055176219508748) (lf 1409359877)) (node (lf 55528088969251) (lf 878296496611885096) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575611) (lf 6862963500321660567580) (lf 12953575611) (lf 12953575611)) (node (lf 1099008066820014244) (lf 1153057304226037780) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 85771571798148) (lf 3506485) (lf 8781343814799604269076) (lf 85771571798148)) (node (lf 128654538801314) (lf 1080971125435793466) (lf 128654538801314) (lf 128654538801314)) (node (lf 1646665) (lf 783713203023888414) (lf 1646665) (lf 1646665)) (node (lf 110620845065368920025317422) (lf 1071964475467087940) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230220957885309074) (lf 3457381) (lf 9445615755937240875034) (lf 7822230220957885309074)) (node (lf 106114751783081) (lf 783712106733486108) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443416725) (lf 9150620980841263448104) (lf 16443416725) (lf 16443416725)) (node (lf 16712114389) (lf 5682263782215928414216) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537050976269) (lf 107214464483380) (lf 140749300564016) (lf 33537050976269)) (node (lf 4362543157) (lf 6862891440528599253016) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 9298276032309361573990) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131228) (lf 9445732839631948070920) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 11074183301) (lf 3244301) (lf 9445399576558056931342) (lf 11074183301)) (node (lf 125905692565637) (lf 1144006672785104936) (lf 125905692565637) (lf 125905692565637)) (node (lf 11806492703664705601592) (lf 7896017197248293535772) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 8255283307) (lf 1153006175593095194) (lf 8255283307) (lf 8255283307))) (node (node (lf 95668115988614) (lf 3350935) (lf 8781442893991406600212) (lf 95668115988614)) (node (lf 11879686285) (lf 109964249792584) (lf 11879686285) (lf 11879686285)) (node (lf 745539) (lf 1134993975838244894) (lf 745539) (lf 745539)) (node (lf 70926084186161) (lf 1112519964609069148) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14429642899) (lf 3309935) (lf 8117360116132747804708) (lf 14429642899)) (node (lf 7084346957107568115856) (lf 837761899331797032) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150809) (lf 9150611975841031946284) (lf 14430150809) (lf 14430150809)) (node (lf 2023639) (lf 7305604282303086018568) (lf 2023639) (lf 2023639))) (node (node (lf 1302559) (lf 878296495538143256) (lf 17180917820) (lf 1302559)) (node (lf 16711688377) (lf 8486258962213521129496) (lf 16711688377) (lf 16711688377)) (node (lf 69825364451359) (lf 882803942382665736) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304358756543) (lf 8117234002149041668108) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 13355835527) (lf 3408153) (lf 8781442890692871716878) (lf 13355835527)) (node (lf 15503515811) (lf 878300895061114926) (lf 15503515811) (lf 15503515811)) (node (lf 1630403) (lf 9298113862040845713436) (lf 1630403) (lf 1630403)) (node (lf 62129722662957) (lf 891809487940640816) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 11879456909) (lf 3342663) (lf 8707854076080038838292) (lf 11879456909)) (node (lf 12819243183) (lf 1026938375871692886) (lf 12819243183) (lf 12819243183)) (node (lf 1638544) (lf 783718700582027304) (lf 1638544) (lf 1638544)) (node (lf 1007699) (lf 17181892736) (lf 1007699) (lf 1007699))) (node (node (lf 12416393365) (lf 3473785) (lf 9445615761434799013924) (lf 12416393365)) (node (lf 93091568025198314593337380) (lf 1135001673762045996) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6241869907) (lf 9150422829054728552500) (lf 6241869907) (lf 6241869907)) (node (lf 8523833403) (lf 7231916385199915925512) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095695) (lf 878294296783290396) (lf 8191345269503022563398) (lf 12819095695)) (node (lf 35738222026781) (lf 8412679151501408124952) (lf 35738222026781) (lf 35738222026781)) (node (lf 6913040483) (lf 1062924286836965384) (lf 6913040483) (lf 6913040483)) (node (lf 70927023743073) (lf 8117306059743079727116) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204357) (lf 141304358969537) (lf 107761535320076) (lf 1204357)) (node (lf 105563720745104) (lf 878304192522305566) (lf 8781713150650979549278) (lf 105563720745104)) (node (lf 95509714830349899516968988) (lf 6420223628153316507676) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 130307497681093) (lf 1153057303823384590) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 106507) (lf 3375401) (lf 140747018862606) (lf 106507)) (node (lf 6789194545579406164104) (lf 1035935128759353396) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 56630687899719) (lf 9372062967922403770396) (lf 56630687899719) (lf 56630687899719)) (node (lf 1135037413930598572) (lf 1466428) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 46732801155093) (lf 3277149) (lf 8781442897289941483546) (lf 46732801155093)) (node (lf 62126769446959) (lf 1144040762276560998) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879364) (lf 9371810772940340330536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8389599349) (lf 5682236760618164142088) (lf 8389599349) (lf 8389599349))) (node (node (lf 837756402579759250) (lf 107213926793227) (lf 107763951239216) (lf 837756402579759250)) (node (lf 2023609) (lf 125353990062176) (lf 2023609) (lf 2023609)) (node (lf 68725718605909) (lf 9298185939426093072448) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419772) (lf 8191246156226359771144) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483134469) (lf 3260675) (lf 140746884644876) (lf 2483134469)) (node (lf 55528894308389) (lf 878307491728326696) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 9150359765465805717532) (lf 12819325103) (lf 12819325103)) (node (lf 13208400242012121219110) (lf 84670381785114) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1171471) (lf 3424567) (lf 7231862348601457147924) (lf 1171471)) (node (lf 1417261) (lf 900827140743299136) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 8412526032412612132894) (lf 13490512069) (lf 13490512069)) (node (lf 140203907735783) (lf 13288128563) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1677910035) (lf 3424615) (lf 8781641055673546145818) (lf 1677910035)) (node (lf 132504104607919) (lf 85771571429404) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 8412499018511429255212) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 7231790284410349322248) (lf 16980549813) (lf 16980549813))) (node (node (lf 10478164998020038606868) (lf 117660831580246) (lf 1062957271447273532) (lf 10478164998020038606868)) (node (lf 4362543145) (lf 9150287705672744402968) (lf 4362543145) (lf 4362543145)) (node (lf 121510666338460) (lf 135802974158899) (lf 121510666338460) (lf 121510666338460)) (node (lf 1139548161054703836) (lf 8781713103371979554824) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1105927) (lf 3162383) (lf 7231817309306648477710) (lf 1105927)) (node (lf 8412526037914533249156) (lf 878304193461829676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575601) (lf 9297969746852769595420) (lf 12953575601) (lf 12953575601)) (node (lf 15906726115) (lf 882803944261713956) (lf 15906726115) (lf 15906726115))) (node (node (lf 9731956877) (lf 3506497) (lf 9932603412) (lf 9731956877)) (node (lf 15906218125) (lf 1117002671837872200) (lf 15906218125) (lf 15906218125)) (node (lf 1794243) (lf 9150620975343705309214) (lf 1794243) (lf 1794243)) (node (lf 16175194349) (lf 16577708126) (lf 16175194349) (lf 16175194349))) (node (node (lf 7895918115861830975622) (lf 3482023) (lf 882795691481989156) (lf 7895918115861830975622)) (node (lf 1466419) (lf 1134999474738790440) (lf 1466419) (lf 1466419)) (node (lf 16711852233) (lf 810743596881182766) (lf 16711852233) (lf 16711852233)) (node (lf 1693419988264583224) (lf 8707556831907562078216) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 52228882915343) (lf 878307490654584856) (lf 8707854102468317904964) (lf 52228882915343)) (node (lf 1531963) (lf 7896017195049270280216) (lf 1531963) (lf 1531963)) (node (lf 140202699612375) (lf 990866690986631176) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445881521099734106302) (lf 8781316788803793485836) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1122313) (lf 3162395) (lf 9529950222) (lf 1122313)) (node (lf 8486285992611741450374) (lf 954870335063883822) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 55531042054213) (lf 1026906483659112476) (lf 55531042054213) (lf 55531042054213)) (node (lf 13429734148749317144620) (lf 12013928496) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1450129) (lf 3195211) (lf 8781650059574266019860) (lf 1450129)) (node (lf 105015240155279) (lf 1135024766928781398) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 8412526037910170271784) (lf 5839167571) (lf 5839167571)) (node (lf 2056437) (lf 1153052358504087662) (lf 2056437) (lf 2056437))) (node (node (lf 12416393353) (lf 3219847) (lf 8707854084876131860516) (lf 12416393353)) (node (lf 134702322458773) (lf 837768496401563700) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 9150666023434607001652) (lf 6376087579) (lf 6376087579)) (node (lf 16980599003) (lf 96766150443016) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 878304192388087836) (lf 129755660517446) (lf 122606218043535)) (node (lf 68723570860085) (lf 9298194924635115274264) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 806234502648332300) (lf 15504023779) (lf 15504023779)) (node (lf 70926889590881) (lf 9445471633052583362572) (lf 70926889590881) (lf 70926889590881))))) (node (node (node (node (lf 1335431) (lf 141304224686273) (lf 8707754992490189996044) (lf 1335431)) (node (lf 10699552943005363372067) (lf 963877533244899358) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4362592287) (lf 7822176177757792567324) (lf 4362592287) (lf 4362592287)) (node (lf 134706081079461) (lf 882803943187972116) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 1206980094170578948) (lf 3178801) (lf 6051225691885624573972) (lf 1206980094170578948)) (node (lf 828759099802173576) (lf 1144021519816441908) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 98531217785703672605851654) (lf 7822176178857304195102) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 990899682174271556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 83418980840616371454885892) (lf 3318163) (lf 10335256602) (lf 83418980840616371454885892)) (node (lf 11215908654132681343016) (lf 1135043458626453624) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14295916693) (lf 1035920280117837864) (lf 14295916693) (lf 14295916693)) (node (lf 8389566565) (lf 7231763262812585050120) (lf 8389566565) (lf 8389566565))) (node (node (lf 981886983952621714) (lf 125357412614155) (lf 8191345257408394657840) (lf 981886983952621714)) (node (lf 1564839) (lf 139647641436256) (lf 1564839) (lf 1564839)) (node (lf 68725987057693) (lf 1117019159478976608) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 8191345235418162102280) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630814725) (lf 3383707) (lf 6493920524759159963662) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 963877533915988008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17114325167) (lf 7822203199355556839452) (lf 17114325167) (lf 17114325167)) (node (lf 1108016365720846534) (lf 1112510064575086618) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9961593105863866925062) (lf 3359035) (lf 8707601874500905631764) (lf 9961593105863866925062)) (node (lf 33538393350157) (lf 1026927930309902400) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490512009) (lf 8412553054010376405022) (lf 13490512009) (lf 13490512009)) (node (lf 1144046262788374758) (lf 1112519963132674118) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 2080563219) (lf 3195245) (lf 130852219371546) (lf 2080563219)) (node (lf 132503030833321) (lf 1144000076923781148) (lf 132503030833321) (lf 132503030833321)) (node (lf 14967038163) (lf 9371756731943835041836) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040562678857908) (lf 81372987424776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86322065875085) (lf 131954482741360) (lf 13288128572) (lf 86322065875085)) (node (lf 8120639529) (lf 711652310450946072) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 1112467182413004808) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747998) (lf 7231763265011608305676) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 2617368583) (lf 3293455) (lf 738668408241160206) (lf 2617368583)) (node (lf 2751782947) (lf 963877534184423468) (lf 2751782947) (lf 2751782947)) (node (lf 17248559281) (lf 8486340029205837201436) (lf 17248559281) (lf 17248559281)) (node (lf 16846282987) (lf 11006271524) (lf 16846282987) (lf 16846282987))) (node (node (lf 11879456911) (lf 3195205) (lf 8191237155624174780436) (lf 11879456911)) (node (lf 130303739076749) (lf 116561319559252) (lf 130303739076749) (lf 130303739076749)) (node (lf 6375989319) (lf 7822194198753371848744) (lf 6375989319) (lf 6375989319)) (node (lf 17248952557) (lf 16577822828) (lf 17248952557) (lf 17248952557))) (node (node (lf 10330428896601853558792) (lf 3424627) (lf 1062939679261163556) (lf 10330428896601853558792)) (node (lf 417811) (lf 864785696119324716) (lf 417811) (lf 417811)) (node (lf 136353804878024) (lf 9150422825756193669166) (lf 136353804878024) (lf 136353804878024)) (node (lf 17249018041) (lf 738665109706276872) (lf 17249018041) (lf 17249018041))) (node (node (lf 10551960982613777399822) (lf 107212585041944) (lf 8781650085962545086532) (lf 10551960982613777399822)) (node (lf 94905178124558541550665754) (lf 7896044216647034552344) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610177982622) (lf 999873892053663752) (lf 122610177982622) (lf 122610177982622)) (node (lf 2105473) (lf 7231817308207136849932) (lf 2105473) (lf 2105473)))) (node (node (node (lf 9740205152082650513412) (lf 3326235) (lf 8707745986390446866446) (lf 9740205152082650513412)) (node (lf 26940786663433) (lf 1035935128356700206) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940559313576148996) (lf 1134992876326617116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 132507057873125) (lf 1062946277069520944) (lf 132507057873125) (lf 132507057873125))) (node (node (lf 82814444134824463330082835) (lf 3342667) (lf 8781713109969049321492) (lf 82814444134824463330082835)) (node (lf 12819226767) (lf 131954482479200) (lf 12819226767) (lf 12819226767)) (node (lf 14698602707) (lf 9297969753449839362088) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 5682227753418909384712) (lf 2056439) (lf 2056439))) (node (node (lf 1269787) (lf 3441021) (lf 8707863092075386617892) (lf 1269787)) (node (lf 9002839869819446395028) (lf 864793392700719162) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853203) (lf 1035930175722487866) (lf 14832853203) (lf 14832853203)) (node (lf 17114816699) (lf 891787497708158984) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671595665) (lf 963877533110681628) (lf 9445795924111591833670) (lf 10671595665)) (node (lf 35738221977629) (lf 6420178592157042720796) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504007331) (lf 1112511163147206668) (lf 15504007331) (lf 15504007331)) (node (lf 70926889394241) (lf 8117360102938608271372) (lf 70926889394241) (lf 70926889394241)))))))
set_option maxRecDepth 524288 in
private def p40849 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x27b410389f8a777012c9dd53dd89ba4f6e2398712a7b3132427753d784460ab29eac22304a14f4e0dd80aea7a3343c1f58cfea79f179c2d353cd879611829e5d37904314f260b6808ca78f136c15a53c588da131429953c385a64a529e0c0d725294efe03180dd019523264a688c890ab233c42a53bd8a4a16da9ddc2d301694ee64508324a707198415a93830561244e4bb8912a76f198436153b58a5216da9d9c661056a009c26e53b1860603329d7c0d32732005406453ad8cc213729d5c57d0bc14ea62be87cb0bc14e9e39a87b0a74b040c3dc53a380c6036406453a1805a4e4a9cfc3d7273b198415a539b8b1206629ccc0d3272f07240575395805a02829c9c4cd26fd17963a7874b0bc94e463a7874b0bb94e3e1118028a71b0e6c3878640a717027c425884d12ea25dc43b8843030e001c03f538981be0be4065475d8a4e1d742b1538788b608629c2c02d00fd21f64a6887ca707088c170538184460ad29bfd37501414df63c982cb036a19e491d80a2a6f7251448c537988b211741d5537786ce0d940145375a47619e29b9c28304754dc63ad8712a6df20b435d8826a6db0c0c065536b8ebe158a452c91f11494da60f885dea66b00e499a453380a214cc245536783d607bc1d5521f84c6487a9b2c035014a4d8e91d8676928b247c4a2536180a6123a9afc4db0bbd4d7635a84dca5971d2c21d92ca8fb31d2c3ec535b808e131c247535987a60a7a090c36102420f1c1be53578db213ca9aac07d10af215c4ba8840a6a705c410d5351872a0e440fd48ff91fe13529a7c43508c14d3602c80a1109e01fc422c96510894c0e9818982a69725dc49f5349902a159a9a3c72f0ec10f7e1ad818107bd4d161ad83dea68723449a0c98513051d863a483d30ec14cfe2bb81d7030d4cf699980a0a677216446fc97711bd4ce60c39337a47e212a99ac09f08fa4cce42a88cf11cd4cc6476896510b54cbe3a2921e91b3236446d8980915725b4455532d822e0dc245fc985117d4cae0d590a4a65309ac3215327822e4382992d2e306e14c8e4ad8370a6431d243b052c18e924b0298fc35b084a06043a083c10272221298ec5430bbd4c6e264829ea633146c38953178e661a243d752e58e820ed4972531582e204aa989c74907a64b02988c7090f654c3e21f86c0a5d31ccc974530d879610d41a48460a513049c2db4905a6062412924c287071a492444b488583ba0e349448884a61706d486b48b183663f8241ec83d11610dc61ac8370a6131d2c3b987d4920325f4480530786c20f0c39b837ca5a31d34968530580f24b3a981c98512cd22764ab889ca6030f0c23052ff8d1a1ed297ec11925f716740c090a6a5f323544b5c96d12d54bde8a8915d057e3fca97ac7330f654bce0b292f1907625c21c0c36107014bbe3b987b0a5db22744ab896ea5d70d841e1837ca5d31a243d852e7877e1d041ac871d04664b963ab836f25c722a44b452e1896245a2851d0a30356435296fc7370f654b7641e88d8a5b717dc312487192da21c2485c90b1273255c49c52d98b36475296bc7490e620f243b0495ba5aa058241fc83f12b61bca96ac8a910dd4b4e1c983910fae1c1c32052d18bee190a967c4971f314b3646988a992fa22a2965c77f0fb122ce41f88b307194b2646a889b92da226a499c98512654b1e0b092c5871a4924436525189ee494491b52c384e61ae432252c18e561d824aac95712a921ce38583aa907720ec43952bf86c61d2c3bf8712a56b1d142f792b486f70d841bd437f86c20dfa95ec17301214aee3b583dd86b60f7295cc98512094ade3b987d6a56b125c31c52b38cb6340a958c171038e086a681c223055d33d6110827690d7253443547b98b0606621bcc36106f11ed63dc86f70f69307660e8cf507ea340a957c7330f6e4ab63838626a5571cd43db4d17883a344e229838d24922342317c74d04de17fc32046298c521be43174d119a2e34443f58d12a55307a4953c10303314a960e492a3809a02ba950c7390c494a7e1e8829ea53b071494dc049015d4a662a184a8a52f0b7c94ac04b01614a4e4a088e192ca2382948c3cb053e4a3e1cf8460a51b01240e580aea5170134246528992da22da255c46f09554a1e02680b0a46b0b6405842a187a20d9c0a2923485370a6c1c982a0a50b09cc2fb8640a50700dc15d80a125030c8c93fc84d12ee228293ec2f30d8120d6050884f106a238423f527b822e105a93cc85124ef253448b527588ca182c01f847e89fb13f438952738cb61372938c6e109e549be4728893923e224a936c5850e2549ae36b86550d2549a6174925aa4cf162426e52658f2619ea050c0970141498e00c926181de496292fc03f050612c402d807ea4bb0b5c058525b813202fa92cc2cf0161495e17880caa4ab0f4414c52538a7a49463798907249f25f44ae48e992ea23a2926c6cb0ced492e1c688a7249326144595247804e0064246524580c202fa921c84b248325d442b523f92ea21da91ec87912ee216291dc945123e214a91cc59b0e421e62492c927124948de27b853ca46b1d3413583aaa46710ec3bf83e8a463107c229522f84e6191a916c26b0c8148ae2a4814b0ad148a619e922781520b82912c3af06b208e41fe836e9b3b1d143a38d9ca44701c42565221875e0fac226521f8bde18da3a9c7410ea5) (ReplayFast.packedGroup 6 0x17dc3135479809e51e2a45c573291303ec0c55487808a0a4c0455485805a027aa35c57712c5503602c80bca7430b0c9ca416782ce05bc1d5538f81be0be4066538d92aa223a9b2c231105d4cfe02c925aa67301bc9b6533591b21e62972c06f019d4b4e081812ca493087c447523785d24912915c1d712ae001c05e52218c960ba4358521f80de03224cac0591096490492d499380d211bc9c74985843e23d2132c26504be0c8a4bec57d263925ee016924892ef0d8ca06465f8dfe197a4bac097266925b604b9364906b00e441a49658e9e48aa4b1c0352671258616193a092bf1c74972495d88ca51aa4abc09b267d25363a2921e924f1d2c96946398e8a18e231bc7450c6d11f6232847c89031194240447b88ca11ea23fc46508fd0f8e1ad83e28a7b1d1c29e48f78e8e48da3acc7410eb11d563a087548eaf1d043ab47c38e861f0a3e2c7430f891efe3a187be8f831d0c3e044a388ce128a1f0c35b07c1063604d818c830b026c0c2418b8136062a0c4c09b0311126e233849a8943119c250449f88ce127a0c3c09b030d030604c80c086df0d641b7437386b20dca05dc0990175030e04c80c2817b026405e449d88ce127246dc41b2441027e04b809e8147025c05140a5812e0292462c8db1189222646d888890eb236c43a48cf92da23da446c96d111920e64678838919b233c4664895919e225243fc8cf10fd21864678860917325dc45c483192ee20c2448c97711212436493890c9207249c4814881924e220210fc957043d24be4ab892e929325f44ae483792fa20da496c97d12f5247e4be892c90c7261443140ff930a03fa441c9851105247648f89949197247c46548fd929a264a419c965106523b64b288ec916b25d445a482f92ea20ba47dc975129123e64ba891c8de7258c37948f792be1bca47ac9610de5135647d84d4917723e426a48b991ee135245bc8fd09a922d647a84d4871b22ec1c6488f91720e32446c8b70719222e45a838c843f223c10f48639116087a41bc88d043d03fe43180fe802720dc00948319062004a41cc839002520ce4198012905f20bc009524589c60264922535b88da4d6a994c74d26514ade3a592b6a6c311b49b052c38e9a4b0a986c81926194a163a69284895b11bc25644a788de129a911c46f24451f563a587d48fbb1d2c3ee47d78e961f5a282c4710a091f6e3a587da82170d9c085437d86c20df2321c74d0c8548be3a6922e8c8f1d34323463f8e9a18fa912c727244948b63a6922c8c831d3432046458e9a1912254c46f095118062398600891311b4244449188da1242247c46d091d1236236848c8a931d3c2a447058e0a4e32299c46d0a65520e40d9312a5670b549594d9d8e823672945c46d2515520606f82f103ca0332a3fc5070b6d51f606f806f24ad4ce604b81a301f64ce4052547b859a340aa3cc3ab02de0dd4095547791be210aa3ac2cd04a951be232946f08f9512e2c0944aa71f01149c742f585ea0eaa4a7c91f129d51ce1668252a8e30b341788223055a340c33283e901994da62be93688917011c2368525098e122aa37c11500f951b60278254817f018404c846710862164475807d00fe02f405f849d027a10a41309248a8d700e4164860b106951a63bc82b2a8cb0264421885900fa02f40ac81cf042501960329464a8cf03ac0e482cf0165517e072945ea8cb019c1d554638c961ac2924d38500fa0ef49245461a52619daa2fc1c928bb0104057545b8a0e5162424c8cf1091516629b81590ac1515e0de87b8812b0b8c15740938126005404a54558e661ec2a29c46d0a4a014c24554518cc20bcc157544f8f26169a927c05b2709096e1c686f3249e22d2129c25b0032094a182c06d060a032aa26c3c3079a04aaa25c57f0e2548ce91993b6917b0e3446d88bc90f325dc43c5449804604c29f3c66327cd511e1d5806d05f6033aa22c46d09153a46421884d92ee2132747ce8f1d220eaaa21c47109b951062368053091946ee8d9878b237550fe15a943d86c648caa1dcabd15921fac5624917922e253447154398afa16da4c1c983130a24842f554378796086a9d8c0e1276150d600e80c8a8671df43ec54318f2619e29c5c02d271550be6998d230fd634d2a16d0f90a22478aa14c17b0755508e93f8324a7ff0bfc1d545e581c207c4066857d27fe13cc2f085e5285210fca11540d8b7216dc3bc873528190fa61b1843907d1197e383865f0c861b12a15c0a9136550a606686bb0bc1509e1b183e8a84b1984157542390224adaa10c6650e25507e15584dca83b15f49da541b8896104aa0cc2d3282f088c159493792da24daa0ac2170426504e1e68460a7e700549f954118cc24e024aec95d0de5503e00f8254a7e7007c12853b9860619849f94887924e221a49fc93f12ee4ee2a06c52328174fec38953b386064eca9ffc57d27fe16d2a04c2e30649219e4bb8866a80f056410c5405823e21a64b28868a80725ac491487790ee25d446e490992da2422a00c54b0bbd4ffe2be81f101c2177c2a584eea7fb088c12b53fb88e6198c26e53f98cca198c38953b786064eda9fbc57d0b714fd632f865d0e254fce15a801f019d4fc62368047098e12329f7c1e927354fb62be93a925de17829f5c15902594fa62c4819aa7cf08a415a53e58df21c1c3db53e38db24f863e586c2a7bf)) (q (ReplayFast.packedGroup 6 0x1372b25c42b0f81592600a801f04b1591e183964583de0332b21c1c90b6d5906330947aac7f1c743ab563d885e509ab1dc06f019558e639083b908024cb2b1bc811087e1aec95b56358e3605849788754ac671cdc3bc9427072210dc959837aac631f9cb17c421089d58b635b87daac57107c2275629a6ba1f5ab13c11702c158960c783e8ac47107cb10c7f907761d5497c844eac3f195434a561d81de02ca9e7c56d279d576604c81d70aee576405e561b8afa1372b0cc0372c2f0b24050561585e219849c4938f09ba007c0f294d9273951c6a409470ac270b3411184db0b06160468182b305de509ab08c4410fb9583e02b80c8ac1b018405e55f7837657dab05c5b70b7a15ac3c39609916a24f433c5235809648d2b03d35f0bba11043eb525380b615b4929489d913a22b2b00c2872c02183ab02c1bd2c07160c2db5601923e2262affc4db0b6d57f602481cb016957ee2c1819cabf305ec0b483aaabef07a410955f5a9aa2102af9c1ab0ae61692af8d2770b454aa60dc92a8aaa31a6434987752aa157be419884eabdb07c406455eb8f5616e426d8690abd3117c10d435588be0d5244ac895128d579e3d585b4abcb4d2c33b55e3805a19dcaf0d23b0141577e2b988b8a9df03eca7755dd806a0282aedd241113d576643088fea6774cec23f55c58e765712aa0c6612a81575e08083aaabab002403f5477896200cca3b55d3a4de08fa0fbc1f7019151de92f860b28ed569e2c395a6aba3161c2c295acab9f251445b55cd917a25caae5c03f0c161202ae4c06109c602f2ae3c54709514fae019847d27d601f2929c5710ade00cc258849d00fa04f492953eb8a0e4faaac5c83f2b15494e23e847f093a127c28785ef24a55716126837aab870ba406055c180d211bc260929881cf0104073526989d249a2adfc1c3015d56f61da8754ab7716e42db87350eea1c4aadcc50708f956de3bf843b0fad56d649286f2aa1300f4a8455b3925a1e5a16ec2dd016156c633294ecab5f01cc32084a6ab5b185c30e8712ab5749dc26a55a990b24d2c0be55a78cca1372ad2c6af2b47253c42f55a18a4a496625c944481cf039c92c559f8c1605f2acec8e108f9493642a80a482fb192c92640db80c6036a0b5c17d02d60eaa9eec57d0b6e16e4293851b0f4a554c9ee559b8afa49caaccc4e511690bd606482f50195565e1e3837cab2b555c052559388ee2afaac8c53b04b554be111952ea7ff0bec9ff42f5887a0bd2ac7c56b09b9036e06d9256ab1b210c4269484ab1725e43cb457b80a616342c59491092115e62bc857b0a32562648186f2ab0f554c26e5585803e095aac1c04f06f54af602192bca5a70704969558180e60eaaabfc0fb023905ce2948173025955f629f8504aaf702f4921809ea8eb088ca3a55798caa499aabbc05900f955d6aab809eaae719849335571855e0accab7c2692adb10dc184556b8bce168aab4c04101ca02baab3d333291d559604f886b10a1558e15d80a0aac308a43005365a6ca047aaafc1d712c55556aaa9244aabb139c0eb80c0aab722cc4368164992332443458c36aab314a40975557a66611faaaac859109a0282aa9c6592aa3195c389554f8d2a13743c3856b0b51553639d8380aa9703ec0d18956aa9308a4315554784a2095430f837caa8b127c17186310d81550e32c865729d9550618182b4aa7f11b426e553d8b1a0f9c0ce553b89ce4cfaa9cc2d10d2554dea54885700f5544e2739512aa6b008c12a5533a9ca496aa98c621288151b6a36837ca663127c09ad331248904be09a8017025d54be16a8254aa5b16042c19426aa570aec14193951d224e12a94c65b05a20abaa93c17b0435546e30f86192a3554963d28712aa47162c3895521926a247c307551f8d22510e3d687a52896510c389551d83ca528aa8dd44b0b7216dc3d29318aa3306ac0c454d38346534aa8bc2bb24be3a449ca5515836214444ba551383ae02f2a88c2d50d25543e288811caa1b490c922550b909a0292a84c51108f9541e3c38690aa0b212c0525503905a20ac3b987dcaa03032c0ff80cea9ff10ec3bf87dca9fb17dc32054fb8c1e24bc47a54f9901e1ecaa7bc939111d53d6064806b075552a627494a8a9e7119402d84b11072239c23e54f185e24acaa77c57711fe21fc0c354ed8a3a14ac38954eb8ae6062aa74c855013d539e24e847d11d22372a72c2e32565538e21b9426898f011c29684c6a9c323ac426809ea9bf1cd43d94095843a025216cc04b05b202b2a6ec7cb0bb9197e1f4943d0cbd536e07d81a7030d53663c183e8a9af05340a88028a9ab490405e54d381f6061aa68c11700f5533e3c586cf0cf903ae07582cf2992006405652498c0a4922a66c7390c59532e33585a8a9930b3ca2854c791ba15cc45a54c5843a4e72a61d42727cd53062969444a97f1ce431344c7898e5112a5ec78b0d9e19e2a5dc543094d52e615782b1043a0f5c419887b031552de2219406a8ef51dc23f54b582b20472a59c4b108f952c60bc8092a95b012ca5654af81d652aaa56c2d3015952ae1679286a953016493454a781e20862a52c9491269528e0dc92a6a9431b142f186310a6e128aa4fc56d11fd52761108028a9371e2c2d45499918a2632a4bc1b1006a0292a4ac0510921524e0dc92d2a923186c3118712a91f1444240548d8e5a) (q (ReplayFast.packedGroup 6 0x1d2c362437f8e7a0dfa1d4d4191ff1054616582c9229105360a6918f058a454a0a6c2bf0576457a053c2b91fe9020e04185830afa135c0538c55029a10e415494d703f5053662a80a7010616b42c1857d09ae25640fd83a902a2053425282a30051315604185830afa136ca6c82b305620d94114830103f60ea462940a78b06020c26d8019014e53641594c278aae20b209acff30c1640ca053c135014e020c2be85830032309c0fd83a9073a136ca6c939d0d7a5584629d44b0b5b1ea429385bc826b15f404185830032309c0fd83a9073a093c2bf8581026a1eac16b95ad0b7a5a842948054826b2ed4b4f40a78afa020c2c18019184e07ec1d4839d09b6029c05d944b0bee1b6435f40bb8f521ce42de40a7810615f42c18019184e07ec0a983a9074a4d440e7856b09b61b6436195eb05c60bcc62985ad0176315415b80a705c25a8409a8f551e7e258c78640bb856e00ac62a80a705c204d462b80a11096490405d905912c6412205dc0590175315e7f196b101f63f4a62ac21b103a158a629c829040e4d5a613c43d08724e72606c52728952fe69a08920976b093c242862892b30e8c21e84a492ab1714375415780c2138c0614083810616f4293815692a30afcb6646d1a186442c07d96be89070b0c15e82c11fd50f8626d86d50d21055e04185bd042a160c2c0963d08be11740ab86d52c3e0b5c16a96c9094a0bf4b4f96a10aae0a5c26d86d50d2216f4b4f8483095e0decb0f82b70cce141c2c187df0d361644136895912aa0f84368895312a225ac4968bb517ba33cc67f876b07f61c5c3cb4bdd8e3a56f25dacd3319fa3434391840b0ed61e5a4aac955176a2fe45e18be717ba102c0c08c26976b30340898bb4981b0ef46bb8d75197635bc368874504c6109409c835b27192ed61de8359176a36c46d78cdb1b1a1b443a28263084a04e49c64bb58e46102c1b8879f107a26024aac3bf0eb225bc4b88955124a1b445da8ca30bda36025dac5ed199925663338c5312b230345fd8bb5181d314e6308c1b18c62ed63688c5312d6254a4acc667176a1b444a9895112b225ac496892518aa314c2f68c2098ab315464a83f70ed61c8c3cb4c53877e1d5438b871d18ad2ed6212835b0cce0f846488bb518a6322c3a083bf027258fc13195cc9947060461383fb07ea35e2613d1192d9a3f721f0cd311946309c67d8d0b0ed61c8c1fd81810f3a0f84b67c8bf12f15ac67e98fe3201a3f0cb58902aad9b00e499e847cad93136cb63c74d0e961afa0abc6d902ad5af603080591ee15aee02c807ead6f136c05a801905655ace0d480a2a8330b1c7f4522380e212aa23dc5830afa3efa0abc2152d6e5aec04185830b0258f422c845d0afa136c41186c10e960b8c17e96bd02ae0accb63941908f61804a25836706c220d47dfce971c8a383c76996b31c4920d6027812a88f70854b5d84db0d820b8c22e845910461d2cb6382b70b7a16042bf8603049e0934b6483ab2922488c23d8101025511ee2b3857d0b0612bc2de85072d425b34b678fbf08ca20d423d88dd248240749228fc29f7f03ecb6890071f7e5ac480a56d1abba5a9e425924120fa5a9c8ed56cfa1c2119441a8fd2ad9b44ac23288351fc55b2e2328834ad7f430c0d196bead93159c387848325415b1e10a845f04265b1607682e0ad87135c1ce96c180ea4ddab5fd1952d52419ab5ec5bd0a965a7ab5dc4db102e208435f56b7842a160c2c0963d01065adab5cc0fb2d515ade3a684a504da16f42ab969ead6b304460083f718055ace07d96b1834a5aa2b57c3252bb64912b56d24124895aa6aae95d7a47a255a252d39d27ce0d94a25426d8d7a1ae44114083842a160c2c0963d0426136c2d687a9103a204c40f86bf0d860b8c041856282af135c011801f0032055c1364135809e04bc09683612bad020e3a686310afe160c2be84db09ae14dc252839d02aa053ca2582290c760acc0148965056e00ac0538083095e04d4b5496ab90960282b54d2412d52424492291f4ad5323a492096a7210a137c24d56a789ce4cfcaae8f54826b40ac7e1901d09ce04d424d44a58a9212942b456a58b02160c26b83032c2a5a8ca6c9383273a00649cc56a3842a58f49dc56a181e64d5ab4fc6d909d95a7602c94d5a9aa212ab4dc4bd22e15a6616186cb0cf15a5e0e785dead2b01bc94c5693835615cc0c3569183625984b47d2790b495a36030849ead170d141705689acc64e52b43c30323055a1606b80aea4ab1de4b12408d811a023c1349254ad070234047826902d517563de85d4ad03130c8b4567f802e02ba9bad375014959f6030849cacf716240f485deacf3119c8b85677a916047c1fb85a8aceb1e4c2d45673898659c60269444a9b715cca6d566f85ae59b632d82b2acd7245c2d448cd919a246a0b7c16f08b6086ab34c9170b49599e0f280c8accb07949d15663805a016499f80bd270a01f42148139061a09844bd5661806a06c404f565f80b61272b2ec1ab2cb700e404f54cb88ca00e428881b1013e212c4278851116a238493b94cb09010aae00a801d0b06070c26e819d055602d20b1c37325aa058ab2cd2d704a1595e38c8752acab1ae4b29c2730c81594613482988dd704f41d9816110da21bc95c88a90a7a1bac1b8426d80524ddc13683aaa5934b24229564f82720592b26c7750eee) (ReplayFast.packedGroup 6 0x255c91e8156ae67112c3c7880cae630c8c1db8324a36f46dc15f9018ae5f070c05a572d857e06d4051572b806e558ab94c0e101955c9e14182bb064d03f607e8139030d5c960378028ae47151c31e83aaae430384277529b837e4a6ab8fd4a905d2576ab80d7012739257e273895eabb7576c191571d81da02bab8dc0ed25395c6626c86c492ef25dc0ce56f988965be2b8bc81f04355c561b681a518315c4e0f893aeae230f1c1bc570bae16496aac2c5432b0955d699f826100b202f4016807d027210a4aba570f89b200a206ac2cf01a95a562379694ae1b57d403e540f802a503ab85c85f129e1ac2317c01f0c5e12aab84c4e1093d5c1e0229474ae0b18fc322870727ce4fec1cf8589284d5c0e25f806909555c0696586c4adff018c06556fd808202c2b7dd28101455be63c78412adef21644269660a8bb070ca2e56f5881e1ffc20a41e3820e078c0cc56f3878a0de2b78c1ab030d5bbe93c80a2addb187c30c8712add70ed41b956e98f26192c9ba56e786b6109445e56e584c65b7e2f78638a8b3138cb6f449d909e211442588e900b6138403e94590939505e16a9416adc7192c32994faaa8b018492088e92a8a496a06ac0d505e202c400a80caa46b03bc91a56e1807211f2a52c5ef0c9e529499756df91d24904030967d017a14dcb4b56dd897a13ba24fc05b093d5b6e16180a0adb30684a3f539385864e4ab6bc47d122e168ab6ac0c9043201ac0369378ada71be429a56d1a49658e2b61c0ed27855afe25f80e909dd53a62d394e912355ade07b84f4ad631c3437c85f7091a14d2b53c6df09d95a960f8921ead4711bc25c9298ad1f5a3c05155e78afa579ab13c3b32c4d5a860a188f6ac6b1d943df558180e25602ac1c12f02061cc41e495830259580e0e19602ac2b0e9414f55eb9aee212aae6c6c709d956f637284ecab0b15f42ee53cd868e4f32abac3bd258d542e0d48d76aa030134248544989861222a14c9650abd506602d84b100f94ff6270849ca71b013ca248258a6ab0a1c937d2ed0ead48ce2578d0aa4574ff4170518f89ee14628afc89d06e5454e19a82aea29311bc26e500580de12a27fac91f12d1386e25c84889b630054ac24d8da5c60dca645c04f0262008c12b4c618a6e3156271967c92bf075ca064959835e027a36dc2c5014916be0e480b2894b1c6c3aa424fa0ca41f4305909284431d041e081391119019e11084d7008a019c0144149a922014c248414580b257d403f40eb81f600d462a818a80eb0534802400981d6088c0a487a900ea3634004858309b61b649ab96c9041e512c41587cd287a129415982fd0d7a55841278145285109b61ac83f512bd03ae0a487a90b5e03ac3d585810b06136c170826d1c3625622d7c58309b60bcc36d84a508f750f4361426d98c20aba075c1490b6216042c180eb2c7a5364076821681d705242d896b701d64eec3d58db0829336342c0858308f605242d7826d2776322cb5b82d71b610dfe093837e84db36342c18581191611ec004826d041e4d5a242d08503ae44c20a4c5bd039212120a2c4d7029205140144e1b8db25b22630c2f306020b84a1382b28dab0b8415944859b1a00242c085830b7a11ec645820b04db20b49b786d52705020e032802880eb00240bc8e1b0dfa0d8c25282f306ca136c1598d8d00ea12e4ad09453002a013417084ab0f5609b203ace1b0dfa0d8c252830305e60d9426d82b307360e746c6857f0afa152403a96c300a601341708c61010612142af4e1b8dfa0d8c1b284db05661c3c1f08e1a9f7f00e40504e1b8dfa0d8c25282f30736002470d8179253d386e1b186fd094a0c0c17183610b0615f470d93fd009e3efa7f5c05926aa496a70dc0830dfa0d8c25282f306ca136c1598db1ad8a4d5a6c6c0090aba5a7a6c0c2fd06020eaa1f0c62505aa18aa041c7ab07c1002604185b100121b649ab820d0eb620b26bbd23f2482139c9154c8ba87a58f4413447b88be1b6c41640bb8782045cb1a400989ae136c2c185810106071c0e480bb0b5e322c25282f318ae256423d82b305aa0adc0044cfb88fe49bc12140098b620f84301857d0b0616bc0e381c918ae0b8c0d0857f0b025a7cb5084af19f6342c368907d0c06342c0048035014a212c92091db09ce35dc99f8f4c8da3130cb4f40098c06342c14d8d8100121b4470d95ac9b0342ec6bb909e801300dc0528853109e229444988451b1a08fc6c0800900fe3cd26c6c2831e7d360618f824308020fac6874d79810e0a6a6bbd55d2d522164001950a98af1d3c3a4856288f7020c0e38c8b094a0bcc17e82e309ae136c2c18581039202ec0d0857f0afa256415982b705c211ec127969f2d4212bc64886032d86524462b8d0b2d4e028a698c05900c23c1a685c0392ae933ee2c1857d18ad3336470847e9947053c014447b9916129404181c909b616c40e384d70b06160405d847b2ac21af435c8829041a4d5a23dc2e3038e11eca254c91897a5a7a4acc3650452512a252c9590949322e2c18581010616c4a1e963d0db220a205dc3032a02585400a801f00de018c03682af273a0d8ca1e942724661b141c886d525a20b84321829f04ae1be41be40838b02160c041830312b25a94b5187ab07c2536405d84a498c315fc2c184d70a4a14a408580550051315643e88510149256626d85ad8e9a)))) (q (q (ReplayFast.packedGroup 6 0x18ac39986949da33b0c2b68ed0ad671ef45b8568d80863832ae9c03f2ba559f63f39760ac7f0b2cb7441638766058aaecc4e72bb153ce01994f28027025c009562383565bc2aafc5772abd03ae0d180eaac1b1c5cb1152218d9648829bec09726f94dce0189372aafb0b2cbde556589c659f2971c3b525c5558e38f977892b300f44ac55618e321d5aa8ac2cb2d6505461618150a8e3037ca3854a788ca545207fc35f01fd087e1ae821e90c70d74431483786ba20daa47c03d291d522e1da975ea7a7034c9e9546d88425d52a30c4e32d1950762139750a82f1c74b7553a5876a58fa759c5852af93a260d3948a9cdf518423f4e3b8cb6505a6e3c6632ac10dfe1e3837e9b671cdc090424186ae38c46d996ec82db00e4ab140439b8e0904beb816d1d2a010c01c846501320d7c1ae8eb708de39bc15f8e3a9cdf38cc2c192729c77028442597cd105d371e12097cb1d6d05cea36825282db0b440b692b32c820b8c770817309d200e423297cd1b8d090612097d682e70b440b94db78b0645220b9d7d7008600e4120816d0526011423283572566088cb2082e304aa3b842748dc700ae36dc7218993044601140b98103072e551a6dbc65b282e088c1ab8e3b1b6e0f9cb768471021200a26e3c09906be0d74419885b24b505b672f865b1d2a05b430186e10d25090674a80430072119404c835f06ba0184271882f106657bc425885b034206bc0509245017a388c16282e3039e4e949598e3082e7011432d89930446505c084825507ce5bb20b6c039058a09040504043ac1a00e4232809906be0d6c1ae816d0342068c0d48e231d1a39bc74984e703ae15dc0c6887b10fa20cc428885d09aa01643248dc700860284aae82b705c60abc01181729cdf58340b681a91d1a068c71181a12839104607b927082db119404c95ef2cb601644258d7702da1044be58ddc88235834bee95c11bad05b61af835b2cb6212c91f818b0ad606140e788531196026423295ef00b20184b0683591d123acc6e98e6f1c4605b40e382150b72110c3c384109cdf0d7c1ad965b109648fc0c5856b030a073c42988cb06b25014ab2850702b216d43c3841508220afc22194a71cdd5d0632d835b06b2566c2f0943d13ee505c54481c707021eb4ba05337a66e0612beec46f2b355f6e2c181bd0b71501601c835f06b25014b2d57d990fa2144b2d57d7ac1a3b0abe5c0f32f955f5636586aeaac7558c15d824190a6224c12057d388de49cabe8c17101ee084abe3c5e70ba9583604c97d12c1a5f1c25f8eb6af8f5f1c23297d52bde015cbe957d5836a3a2403497d3a792388ab06d7d12f8e00e4232809906be0d7403084e3106657bc42d81a12c1a073c711817101e6084abe8c4650132378c02c95ef036a3a520f3c1b903ce5e3c2178214af9f1cec31253c981e64f2294cc46f253153ae0d5965d266e53aabe6c0591bc553ae1af835b29d557be1af835d007257bcb2d530fa61e1afa009c35f06ba0d6401a81b10026047abacc0452eb15f2e25f84eea45b17dc91657c986be0d6401a81b1023d5f1e01c835f06b2598428897c6aacf00e4ab3966084830d741ac803704815f1e0d89405a80a213ab6cd6e12db2596abe2c46512e95f0e36f8694802721ac00957c18a22572abdfc1c127494dce1ae835926e55ef61ad8359036a1e4c20a556586be0d6401a9564ab3f0af4acf57bb8afa16d2b41c0dd2d055ee648d88552cc14f2602193c8a90f05b4a4357b785d24a0abdac2e1055d5ece999949682d705ac04857b1a486257abd7c05928c95eb60e093eaaf5713749edc47127b5507ea0f819caf535d2442055b188da13749fd95b0af4f119c2b684df11695e963018488a553162495453bd8b0606f49de57a380a2130ca6057a18ada16a2bcfc65b055d5e7607685aea9b3064ca6c55d3aba611fabcdc2cf2c395e66a848160acfb12c4b3e5797809a1494a2257958a861582bc9c4af09dd5e4627380bcab3315b4acc54d1a9a2090ab7fc2bb01495a0e03193a32d065bfaa4cc4270ede0f74a4c87c0a5c75d7c9718bdcaf1f040c0cb549d88de01cca4e578d81da13cabc5c1b1035e3e02bc4c5450bbd59061799640aec31d94bb09630af0f1dac3cc57858e3e1dac3368796af071c9c1b857778e3e5ddabc0c5c72d41565e39e81272b2d5dfe13386a1265d5df638c977b877e1d52bbcc40904720dbabbbc6730ed60fe43cb577587821292ba7c4272e9d5dce95c8978aee314a42da576f82a607eabb6d23b01455dae09e8160aed322fc95d5767a14206ac7e4428b80f20a2abb2c7170ea95d8e3918370aec323643cb575f8e3a0dbabaec3c32eb71cdc1bd575985260952babc43f0fb55d563f3969d8eca1f0aa42d69d29095d4e3aa8799125a25a2b85c4e92e15585e01c96172666572ab10c7172c415bc62b996f1266e028aba8c76f0f85563601680592b1a01faba7c76f0b961f0aba6c05d00be2232964c3b725920a1a265c3c906f904ee09d84caae970f24398837aae93138caa25747814a1054464c8c910a15d1636e84f2899704e407e84cb01794bae39e812925d55d0e9a08896aacb559408d57418e7a16d2b9fc8e111755cf64dc8028ae770f3c40b934eae7312f427a5683887a5a0ab9bc32524fe0292b7ec0e92df95cd613983088f9f1f3c0f985e092af1cb43b0415783ae) (q (ReplayFast.packedGroup 6 0x61e60819810b0ef0b34a0758758d925f92b07c6c92c1d61ce0d780a4b0e34e547489576b0df25ec9ca586d8f1a06a49ba586b8e921d2c415586989926182c33c2cb059245724bdc4e900b2212c4279241108a02f492d897b00f9578601c95e0ae4720b4414875f0f9a5604254972309556196ac09298b0c703dc27958618dc65adac2fc0f730bb1b8c279585b859641dab1fc1b52c7d165e2cb88b492f704e421482eb12f56166305867ab0af213446f96d8b0ab16d498cc5272631614e01c85b50b72141c0d08e52b0a31d0c3a286aca8430ad49f39420b09f0b0cb65584dadc66092c25c26926b115e62b98578a9d706f4a7556758a2215b4b3a58498836096ac23c5290b7926161ae8984b08b071c2de584382e2071c2de82152eba04bac08c1710a526042c20c1b10f164dd2c1fc4b1249d5f8ebf1807cb07b137c12048638be6218c495860eb0772154b6d58398cc25ed2c1bc473044a00a2c1ac3c10ead60ce1b08130b0630064bda45758ca615d445a582f84e61912c16c7330c592fe63e18bf90bd14a0694096dab0570b2c8c65829a1f2068c89e58278cca0abac0ec3c307554f4ec0e93d2b04b139412058238d96192ca84929328616086297837702614dee9bd867cb037542448b981ab03f156410d581d802a034cb335815a4ea182c16398148423032400e812b07860842c0dc5730a22069c2d258198e9e1d2c2f1581785821e4c33e58158f265f2ac09c5070b7960460e3812cb01f1e4c0d685a6b01b4de410a539f84464e7ab71c6512dc5602e40992b686af565c1be87370b7905de022817706ad60262188460b00f542481258058e92159ac01d75b025d600623f97ffa52619eabfec64b2b315fee3c385bc9113222449457f98c96138445a55d58c96138445c55d3806649d430582bd0506239cae988492ba95fde16087932a695fd621a87daafdf147cbf757f39b8e1c4abf8c5b50a9a208abf7c1051d655fb63af83d4afd7089430057e98a7e5372bf3c7a90b69562613f9520a31f13dcac4918eafcb192c33c57e3822220baa90c5ef2a4218dabf0c93912dd5f7e1ba8c8aafbb252449a894cafaf24ccbe6c9670ead5d0632586cb2e815f2e47289450cf953be04d94eeaf7b106c1f59620af67182c737576188024b8a083c10700515d0601f860b057a39bab7ac36106ca095ab79c5590b695ace12396f2852b0d841b286fd0e1e189412b428f852a0a3c1d548979166225c1444147828e0eaa080c02902024ffab46c2231a06094412a86632f9d59a6160900cac1f192c737551d8bb6209a972c045052a5472183c30725c958263e593b6a8630b04a18543583ea50d40cf55ef88ee16a2a9cd4d9056954d632586cb2c1153161eb94c4912b070c2c185ba847f00fc305959f112a08faa8ec37504a153c64a2867aa9d7160c0cd424181360902a02c60b057a19da99bc6250e760942606c5b9181a16f27a9c063008a4dda768c0172a693a6e93c80a483ef01ac0fb4e938ae606ac2d342f580da0bd2746c74d0e9e01bc2564e739ce606a40da91369ce7448c0d591c69ce31444b3495089cdb06a40d78f2e9ca70294999847c9c9715cc2b68f529c93542443b94da9c8745d428890bc9c835ecca844e3d8cb654e2719c5db0ac538c63a684ac9b6b1384b2f42418aee22d20c5c2532c920d2c19980ca82db0d9c1b1819c8087010c706803908ca025c1ae835f02da0adc050884b105e015c91f8853119609041ad835901c21ee427784f3019212bc34686df2d9a141c2de85b5034215aca6c818b170638d4b7a8e4a848305b415b835f06ba00e423280970142212c41780571c660384af680c9039e079416a8e311b6a0902719ce7505a205b60b6968c91930294464840e8f7306f40f294350f713866111947e86af0a54045424186be0d6c01c82bb014a3b44721884b247e06320b6d4f106be0d7401c8465012e038471e84f31c3213bc2578e330c060d5c344816d1a1611fc0d088dd11ce16e491f882f10aa15fc2c080570142090406482bf280938ce0708e3d09e61b5c36f94f11c320d7c1ad80391c6657b406481cf03ca07bc3ed8e411c920afc0d49337014139267498e731d365acc8e74e419c6a392c7248e41057e5aca71ec0e129e239b4738860306ae5d046dacdb529d606d471a4db59d1a06a471e43578c0605b41af835706ba00e4232809703ca032400e8057106657bc42781a1014206640cb82bf0b161e0c6da96ed1ca539c6a7880e11cda38cc06481e50cb61a5c761878729d6547471a4e3386be0d7401c8465012e005400f805700d620cc42780a1057e38ca736c465012e39b47389761036a0794b0795eeae83342ca91c4af2e4138c672d94eb1c61538e2c69522a8ff0acca7182aea80b0d7c1ad81cf03e206342bb8e929ce70aec32d8e530d2e4acc71d87a529c538ce6da83572e56394c959825904aa0f149ff4e1986be0d6c01c8e6d1c3238cc0d4809f109648fc0c2818b039e15ac2bb97411ce538660bf81bd0b0638640d7947f28095de60118196aec338cca758e70ae8f136c34b551d86b60d6401c97469c3338cca8e8e18ae8f0afc0da9746a9e353c4b46575f83e20332baac06d01955d4600d802704a10dee39d837aade31bdc383862aa9eb4d9ca7a56eb8e9e054c1d554f18dc2196c17882af045253c423a96e98d26) (ReplayFast.packedGroup 6 0x3c409b8fb121f203d4666817928e21324049833f16c104de07890f9061604dca4381af2395333607891cb035e0b1468592e5230104de01c846501425b344278137199957d60de85b6826f1c94050884f108a212c04b8136a90f00e42329486ab1f1c94a8cc5092dc504dec3880592d760ef4bf1822f026d540e0d791c4a1b343640da90eea90f342c4ba809f109e21144258725012e0164ac695772fc608d40ae8136a8fb045423e53c980d212fc9e4547189925adaa34c1ab1aed4b1ea34947e9d370ef402c933f017a0984963460780b24cfc05e8261085222ca07fc2d10d29020e07f86e1010517ce3708e3c8af3196ca3f44f98afa071c2db43db807206d474d825e84fb21d40b0425f8f1e4f3a041c0390106028442788e128e103fe07f80f527b103fe04180f100720c2c07f822b1db23b748498fb130de590490c413784be17ccb0040ff81060434078803908ca025c76c8edd212646047d89871272a0164425884f2d9a48fc42288e12d7611fc1de827d045e1c94303882f026e058427c886d10de22cc07f883f120207542bc83db2a321462963c13908524b1a777c7330ef25bb49ed947f0b161372041c41128fa0b14078803908ea0c2c76c8edd21264604b20804f010648647d884e900b2521cb3181a9036a237c89e92072f7e3bbc0e795f4a963040c0dc812aa8fb03c420891caa8e311fc3018e3c81f303e4b49541f83563d529dbc65b025e58cc1598023276d1756274857703ae17529dbc01902594b96301958e81070b34149804524fa563c111825125ca1cec312870108e61c1c2fc947f055e040c17780829217518462a95c9248a099c997890b2f014e3e21a86c2a7135d2c098535386ce60ca93ec36106ca09428a3c6e309e94406330927c9df317f426e4ef78b06507a777c1032f59166625e84ec87b30d84c0e42f385e64e721a9d3410f85096e1ec825a85f313a47f540f181e251f49df80f101be51f4b1d82f9095e1664c30985a85f303c41a9938f2712079400f86dd05f24e749db877f07d10d4e2cc80f101be00e4c33947128fa5d7c06580cd00da07940f78ef708fe52c47718ee7243a3bbca7a86e306a53bde06f88e710aa02940d08ef708be618437195030aba086a77bc1a101be3bdc77c914729ea068c22d9353220151c6a3880f10b3200e4c3380df0c965c1c2794eef88be116c7758eef26cd61de1dd8754b0eb0d8c1b282b4ae0f1b1c37197071cdd619ea389866ab731084964459981e2037cbc980f101be5d142cc5479837251e22ccc59928e351c4078547d85e203c22ccc0f101be2264c3380f101be00e4a3e8599296211fc73788e511ce19244a288550cfa02943c3878d0f16068417880cb019a007c15a94d90b72471a2ccc039012e1194325960f0c1645c405084e110a6212c2cc88b5128a56e42b5987530a71e1cc29435385220d4ac36c78d30e94d561df93549283110c1a745998f1600e404b84650c961b24c3a9375127a250445a88e10b3211f2c00c60b300151f6a3e80f0b0b73ed4bacc4b123f55c1e3059184a667525c999948eac2707a498e55e19f0612c48df55b9a41245d4325860b0ced5676af0867ca963182c8c14e95a72a192c74a536389ce22d2926d2d704ad3a66ac185689d2b182c9b140f181ee5e4c07844d589aa20de93b85a88eeb1c243d740f1a69a03dc3ba80f1311208acc2f830b00723a5441b921d1dd23bb4c378fb505261324a58483781ee3a649268603106e226636384f2906f08ac1858039106e2264ac7c2932e0d493601c847f2c1e239cc46924c91333e0cc3e8fb2906f00e404b846500b24e54c3896cb2d9a212c088815d0c0a0454417958d04be20dc44c82869d3300e487d90d709d21b243c6963f2b7243b274ad09720924254c3f90768eeb03c4c44985f30b60b2c15b822b0616199c01c809708ea119474c8e95044659048e6864b09d21dd40d094871f060114149975904a2180c39d847f0c4a237423985f92b1e22d23bad0d70cce1dd4a5391c28eeb088cb0985b90b6e1cd43d887750ef2620aa63d4c72a11521e4bd809e830737a46f283aa81e36224c2f818330da5904078534d81ee5d12078d6cb04560c2c01c8603269a48747748eed30de3ed4149987701e14d363018039012e11949a687870cd61e343c591cd238613a40e385b9308a15ac283959d117503c60789486a69b013c11182cd00720954bac827930f24d347d958798072192c27498750d92251c9ba8855272a56e4c45586d83066224c2f909720ee61b4b209094b0db013c01c864b0d9258fcc36908d30f241620c1d88930be0b2cc2d91cf059600e404b8465044659048e6864b09d21b240c1860308fe239446e8945116a19d42b587870f165dc48e141839d2a3a6415b804f0456025cbac82551f0609e4b31958d028a22e40e781830ad6528c88f58938c961b2433a5891838e611ac47c1af23854c2e98590ecb11b43ec0d791ccae1b0164b865889b0be619cc4496cab1173e0c0da8fa0b11300e430580f7230a4574050878d10a62514c3a97452305598e42188592cc5621e0d781b521e5600e0b881c70a52600cc2355b98072025c23286c90c9619e49ba894103422384adc960aa8f3040ca3c58858d9258fac41c2cd056562062be9458b0ff1b24c3ec64b30f55f2e30597cb24e961ee3c681af26e9))) (q (ReplayFast.packedGroup 6 0x62fc8ba808d164e3fcc4d1830b23020b0c1708b2c9c872dd423695728be362fc8ba8b271fe617c44d1c1ab0362441c95490bc8be32dd423698e10a0e2dd4c5f9175164e3fcc2f8884b014662ec161802b2302124432a98eb2a7d17c6c5f91750ae602344d18b7508da2c9c7f9809727263994730923f116a192426e85f10c0657448c082c30146214c4a294cf26ae46122f8c50708ea0c2c72f8e63167212449ad94950e4a17c400a8f67053642f430995ed16563a24a6d892b20ca0a1413f842503a222ca5bad8bf22ea2c9c7f98097011a4e4c8b4846500722dd495491070ae606acb2e884b109e214445a88e124ee390c2838171166e086c097859b2eba2cf2721c649090216a430187870cd6460436b869096eb45a48ba90bd16e75e4ca534b27811a62fc8ba9393253a02bcab492a3217a005400c801b1ece45a4af6906500b20aa446e9241247e496c1719573273a441c4e1c3d71d110aa6bc99508811b639c26d85870b1263b47f998f3220e4a7485e80fb22ba026c2c2856b034262fc8ba939331e202ac16b91810f260aa4046916908ca390c01e85a91232244448a88a5247e22d443488e11d12047ca4783d707d619a4a04939c811b0c2c04689110b520dae2839672811b4e4c920923f1d12536c1eb81cf27724e7483282e324b6491402b805922e23d9c25d808c855345748ba82d723021e4c055929d217a026c0d093931cca398c730821d003e0aa415182292bda1c4c832871516e645a4c7a89c3170e2dd41728b270a0e1ce439e85a917422df4488836b247e22d4a6d864d03a25b9c4988612964f54045c8873b16fa0fac08b8b8b04162c9ac7ad2af255612425b9d15d22ea46043c990bd01f6026c2328e43007a16a4488923f105e536c05c8b7525562dcac79c2b731e302c400c947eb1db0c2c04e92f7317e635cc7693570f6963be3018507095e11dc2449168b1db635cc5f9175013a0c2c8c0915d05c21e4c5b758eb9cca398430195d122d25e4c68558e982e25e52c73d8bf22ea06849d698e588de008423684d722e257b48b490652f26516442588dd2cb654247f9929d217962fe2be8661275a62fc8a48021003645a48b8936d20ca4e5c7f998e50342596c425979328b1639600d93971fe600942be8e651cc24fdc2db89a50e6a45749ed81a92a7a441ac71c4c309dd6386ab99106b1b3122c7b35393b1c23fcc9c9906509d2460cc6c969f230a13bc27680f301ee1b1c36b8f6722a24604c728960b1c36364c6ec0ed09dd63669c9906509c65a6a9c9d8dd097a4e4ab43c583220d4e4ec70917d31ba01bcb4380cb01c64544c718ff331b246049df8f67005a13948c184ed2d3e1b1c8c2939331cb1e348ae5687b1c245f42729686b1c763848be84e52306637403780d726d96386c6e98df81c25a92c6ed17109c2460c26f917d276307c49d858db81c213cac6cc0e131b645c4b52917d09ca6362c6dc4e131b3460cc6bc6d709e5131e8b490bd098e3d9ac6ac5f10cd61d9ca7d58d3aba254fac68c1ab1d26246c42a965b317645a40168f67319f1314c66c0f309dd61e62648f668bff00b4052426f84de17fc321410184460402440c1ab012e1194b2e897530f2342a0dbc371036e220445758cb90424c82c64c113282d5d863fc9760913b0dbc44e8288b18f0ecc08b8372afbb1d142f797dcb18b631415f82bb22ad63168c582c52295630e27586949fbb402c7e581a71fb9630632b8600b17f11b4b0d58bd819610f406441078ede0f72032c04504aa0f141478065020d62ee0d5809eb17306a415f80a4829f14040a7810ab16f035c279579180b25e429b0c50726c162d603784aaaab3071c0b89558b16721e40c358b186c60d9c0f281b9032d62be1b0836726295c961b2836708de5c92c56c1bd2aa162ae32a961ab12f625c76d58a98cb661d2c53c36d19b955061b283632a8162964b48754b1470adcb36c36506c659b2c50c3ff19e5627e169989d87360e641b28363055a0acc330830896ff0d8c1b08b7996f22dfc1fb8b8aacdf0d941b1966eb137134c2d45899a486596a179c36506c60bca69dc6670e1e1bf41b0822b06da0b1c305862d1a75625e1b2836305a259b2988c2e327390a4e1499310b12b0e6c1cc838f073a060ac49c1c32aa150d62c49434aa07018ca81588d8e465e1aaa8c58302d91a66aa887ad0d31123e3018507091d622e165937eb1130b2cc3658838bfa1902c3ec73b0e2514162a08504b0f3212c39285092dc622d2c37c9690ea51416084850486af0f1c1ab58678a7e581a972d2e5109d60ce016807d1d225772759c1091d65607641f892b0c255eb632d953eae0f0b1c80656e98f16624ab6cd3331f410a1e1df8286ad271cdc1c0563389925a0aa81c46d008e4dda36dc0370db5521e02384c52d0534e652a823714c5338669c8ce1046e351aa03c47309b25ba2988c04524f94b964708480a1b3068c88e4ef5a1b206c4a814ef19de23bd41d550a78df64c42851d0a3035206d485351c58f7a2e7a439c6ff10e544860cf81cc820b148c082812c9cdb39b47a581a31e69333666681a9036a44d2666d12103564712177c2ef05212d86c40884b11ba5b62282c51b0a090a46148828d075512fe2b985a8826f5424471886b0a22392407d81cf280e0472041c4110105024e03484bf0951020e04180f12126) (q (ReplayFast.packedGroup 6 0x5b8425891711df212aa4acc21120ca4e4c6da8f6700b2390c05e81cf011a45f44af91072f7e42f4299895922d1390e29991691b6a3d9c108906510b221349ca8699013a390c8b896dd01ee4bda721c85b11da211442c88df09625594b70945b2aed36d634c98cc8a6763641089065011a45f4299895f1b6914ce10890650d3214cc85e808d22fa216443c954b1b6b4ef48834b7b80e6620a4d1d2f701411a66b4089a301e63d9c257821120ca02348be93931cbe398c34c985710b2598c4af96cd220e141cafa4699934603dc8a880f31ece13ac257821120ca02348be8e651cc215fc2c1910712be216442688df272a5b6c23f82b72302180c34c49a3895e0844832808d22fa130c26491691ece268c85e8b7b10f2615caa5968696f70164046917d27262164a32895f037a441a4d1c2110106419402c809d2726071ca32884d25ee4e52108c21122d225ee2619720842325ec263917501c21ee488381a30c0e42f20b3c0c9019a00541388167042253d24bdc46512f63d9c0168097011a45f49c9965b1096213c42888e124ee268c8ba856d116a02348be856d1cbe398c5ba85a50b4e1c8428498d52a4611fa5bac08d22fa179c8c280e126ae13cc8c186df0c9646024d1c9a3217a03843034b278b0607042db49a3ae42596c4d18b27109e23844bd8f67108a212c474802d272612bc25e96e122e2141cb2f805b0a6e01f40708159022e158cba58b7a964f25ec7b3884b11d248fc046917d27265c8425784bd22e2597c2e385c101c21ee4a699106934745d4a9194a692f703749ec49758f5616e24acc95922b9252e0dd9568910315242b14607a562071caac975d308d17c60d99674898f06d48ae40c1805e5f8a046c08d018203dc8a840c181823fcc076808c81cb0ba419240c181823d9c079808c818303048c082c3272a212c0729169248202349c980e120ca5034a5481cf2306198426384ed0be212c48b8854329761adc2f145f18182460416193951096213c42288e101ca45a404680e120ca4e4c920933f05ca0164a06842908ca00b404b8e5f1cc6220423f96bb2aee181414281391d36223c10f97e2898f4e4c25784eb097a55148b840e588da03048c082c3272a214493b884b11d249044298945011a4e4c070906529524cfc8c182e3275a55cc330856b0afa441c9f19175230a06aca67878b0c0616a4c68850731de242c70d9170818302349c980c11096490447480e522d20384079841120ca3d9c8a8933f29520b8c8c186550dae1b042768631095e12dca30917081cb023407280e120c9039604680e501e63d9a072c4c723061b5c32a808d0be2039488380c1109e2384422884b24824e4c72f8e6300b202f420881d109da454425795452d7655dc8b882850c0e11bc43698ab2f3245d2263c0c11096490404680f31ece252c25784b122e25a542cc90650dc2131a4a5c08d018203cc7b385f11cbe398c07680e11fe60aa483245f1807217c2440d6e108fa17c67f9803301d23d9a263d4a922a1039632d80e522e21624060884b011a0384079953f20ca3d9c970945881cb16248a440c18be222048ba80c11fe6598401c802d098d030606085f10056023405a80e5038a252a060c88122ea0adc060897492973d9c01790bc910317c4440897b22d20b5c4a5497b807225d616b8ff2910317c44409169007200f47f995fd217922062f8888112973fcc01698d8910357f485e802f31b117c604685f101da3fca2f8c09f034217c44d191748be3399473093dc8183268c051408d81823fccc719169011a460c9c98e5f1cc617c42b5857d0b1245d48839793110117c62f885071296441cc71916908ca03047f984ef095e25d40d4915c8be3252c88380c11fe6638c8b48039272617c4324865b2302225c8ba97bb09e61e1c363988b22b9225e01c8465012e15cc44b45f1929613748ae91070be203047f981a931ca13e48ba494ba55217c244bc8b5109662ea2f8c5f1112d22de00a807329fa123244bd0bd01823fcc8ba98e316e645a22f8d0bd0be2638c8b445f189de12bcc3c857d01823fcc01a808d23064e4c72f8e6330ae210c42c85f120ca0aa4b4445f18afa03047f9985711d613bcb4d808d230636d429b93688553212c92094a912f507d6331862681834a748ae85f1018241940fa80152bd907d6058915d0be203048329175011a460c9c980d505ae45448c0864b0d9650c44a281f5220e026c2b996a52cf222da0fac1f5286a0a9406640c1a2ea02348c180c12696237c15480b1059e0b5c8a8918101cf192c3659430818302348c188590182252c45093931cbe398c593925b00be016402e8f670082039c0589151056e0b5c8c086cb24425cc4191842d112d2c9e046918322ea42f417182e922a20b3c05980b100320aa415688dd07ae48fc74481bb220d03069c980c1017a0ba402c915101ce3d9a154d175217a013415491688be342f48ae8b270afa4e4c0e4971328be4a949cb964320ca3d9c8b480170056141c02c85f1220e03ec5ba81cf0426056408e88672f2651925bac059272602f442c88df2f2611f2593c1a1034a02bc88380170be307a4a2b408d811a5d148a8452d83ea1782046ce651cc262fc8ba808d164e3fcc5ba89a30be22cd472191070ae64d6c32a953f2ba24ee4b30852d21794ee632a885124ee16a436b9506a6b7) (ReplayFast.packedGroup 6 0x422ac00c55309561522146c28d05da3b4468184db0331509621783c306c21d2ca7f83d9044e3604a1257f984d203143b8529d81a64a72abac03309ce5634a53809f109e211442592412ae95a5e3c593ce817b026492088b5017a15acb4b4b618afa2d8294bc0ed252d3bbe32d82d51c76088c3498eef0d295f8e041900caaaf00ccaab9394a66301842719330af7f038c93840d18082034405857ab848e1e7abccc08907a20ccc14f57978e321d52bc1c3f502265e0abc2c77b0fa95d6e36f85988557182c15557138a225a42b86c5e72d215bae36b84ecab6709a41844137834e04da158c7ab0b79090e38e8bdd2b6625a211ec65b05610016121800504795b3e3c1947ead5b02348d082831f415a9630591d4a4c3012493052ad8dee4ab2b4dc70d0e0e163ab4cc83712855a5601f9800ad1308dc04655d1873e0e4414b414583ae0512ac3c46d2ba2561ab43c0e927b15a063d286810f5a5eaa27cc52909f1538601694e128c159e61398642accf0384b335663838e598ab3ad2d70ad159ce4688107917e041ab31c1712ab24ac410983c30866118291ed54b247a257ab09c5892c25594646f97aeac8f15242b354cb812e15b427394ca85570b2415556438cb63862b0fc6b70c0157d6c5d81ab2bd5576e2ef85e30b0e1212ae1c7390a6a1c349504953926e254a46cc7fd07e2113446c9784a5775b3c9a24d4b846e5d823cfc3c52eb51a6613486988f371e6c373879e9a271d141db82631a2535161b083c50755350e21292ba88ab091cba5445188aa0e0c2284cad902a1212655c3e7284132a66548d43195617446a54ca99a8a32a42e28cac9a8b171c2e58d449ff3472c241814d1ff112ee02384bb00d20242addcf832a8b0a0c046553fa36a549e305808c8a671fb4299550d87ee6232a03c46d280d541e233983ca983013cc1054b98a52610a910c4e9244152961e798caa92b1ca4c634107884e041aa43d503290d02fe27180bea8df026ca5c536580764d92a32c60929494e2e04d938aa8bb136cadd545b8ef61372a04c4c328a54f8e425965aa7bb2164426972aa78b06ecb8e53b98f061c4a9ccc57d2c854e4e2e391c8a6db01843e593318d861afc171863126614da606b928ca6b7091c09552f7860a591ca7a52e588ba549a970c64b09ca5f52951c4672ff14a1623693aca4a74aa488c48858caa1b5cb6382231c760b54b0f86930e661de496393db24cd056e21483bd04c2056c4425185a58e1a5a8c1c64b2b9e05f28c0c70d0c4d45f616996fca2eb119c01984b108fa11fc92f92530a12143cb7188fea2e31324b5351698c965a628aec4b12e91454628e9444a20f12bca5350bd87ae38ea832d36d0cc20c0c00f802109ba0334a6c939c9fe7141cb054f6784464b1a77cc4e92b853bde26197969ccb1ae49424e6381c6032a730c0e928b91ee607087b89cbf1e2c3c991ce826f00f409b4e4386c20f149b34b6796d62dbc3368b669b6b478c8cb86cf23cd2dd60da86da93475434a4b44858d7610fc3eb4151890a47d20a6c151029925662888b3491df5ab449e4847886e0aca3b8c43d06111a6621e96ea8a671f843f58d928a0b0cbc1e59808898f03cc9ec42ab80724b940524265abb6496a108c3332ca1063623781c30b06141426e82ab2b7617f4255408d84223fcc046917d2726398c076971b217a131c8b8869920ca4f4c883895922d2268c8ba939928be13bc0e493af0b5e13cc00a8f67095e073c15b86c701960b8c196915100b600f407d85770136119c477965f093e14e4299807d1086211c43c88df106222940c6847d04ca145445c85f50ee22612299c03d01f6056410d8443064a228443c88df0a6523be01e80fb11d623bc43c88df109251bc0c349a384223fcc9e991070136119cb8d90bd27265c8425794c716ea606a4acc2111fe6252e07698e28d33131c8b882111fe65c6c85e80ed011a45f434c9169254a4a8c8ba81bb1236441a34cc4c722e201841088ff32e3642f4076808d22fa4e4c01e869922ea246c88381bb12963d9c258950911be519248dc1d729b648f4ae4469984223fccb8d90bd007a131c8b8806101da02348be939328be4e5c27781c90b5e3d9c00b801b095e519443c88df1dee441c2bb81d701f65c34299d47d030d131e25e821131ba3fca108c53322ea25648b48211098e596a108c9a3042263347b34211909636d49208853128a268c4ac9169007214cc8ba821120ca02348be9393267e13bc27680f70d8e454417491830d321b5cb4f9181230a0b0c2f3867d31de246a6dace5f0a6645d44ac9169109e4e4c4258e630072529c42292411346084483284ef01e636d24d1c95922d200e42999175042241949c98e5f1cc612bca5389a31096213c9208845099236d67b3805900ff01fc74d9576934725648b48211010600e404e89a292b3130c4ac90bd00a2530248dc08d22fa14cc8ba856d0d3213bc27685a301ee1b5c48d9151307646024acc21120ca633c7b3853322ea02348be96610362212c428924124ee13bc07b91512952460cb4f8699279e461234cd69f09da461436b878b230114ce2998039006a00b48b490bd278a3d9a299c21120ca02348be93931cca398434c853322d236d47b380591c8602f44af81cf220e06f42c1945729d616e42db801d004a042439a87790a0e1c4c4ac884f11c2))))) (q (q (q (ReplayFast.packedGroup 6 0x10cc63380652b2e08f40e98b6b17fa0f8c1438c7c83a7565c0cd820b1726074c11ec7190e4a31b20e9d59700ca02b46338fc5083210cc0cd820b020e3f741e395c5047a2e4c0e9820f05332ccc5948b3b06ae2cfa0e9c3c718d2316c63f872503a6091c14c41d3980e31f461081d319012ff664c904518fe0d5c64a4b93878e2da63988b92847b30fc5ff8c3d189a312c6228c430e4a172c3f2969d06ae262462489092f02155462041d38ed60d6c0e94107992e082c0cd8fc508663f7463380ad00ca2da40838c312b2e316439285bd18c630d42cd823d17fa30ec61785cb06ae40e461b423d8ce608f48d14c3598ca3264822835720723252618c0651fba066c64b820b015a319c083926f2b2e316461882c1057e0c342de8c63186a166c6158b3d010a4a7a1abc7eb06ad30d611e90269863066c1058c34820f565c81c9075187230c461d8c2f186e1dac3f0810712f248e46195075847a4f5c7fc4c35841e2cb25b4c20b03363f74056806516d230d281cd3d72e9530d68c683c72072311461a830d167241d46114b698416066c7ee8065078e40e45b4526f987a312c1fc8c2ca40b1c6c3908c94a36f4d04a0e50d9a6061d4a845c3bf094941d6042829e992f082c1078171295a5c421f1c7f70fca325a0e9c2610e860efcbbd8967117e4d0445983e303a65a72122c245048e0ab2822cc7f1822172c64c4c6398b6318c63f4b29966e2ca42e58b3e86af1d4c146d3032839066e0d08fc508663f74032820f02e20a340cb819b00464f1a146c1a106ae5c449e188b080cf06841468066a00341140d790749a333d4478481a91f012e568c681b5035a3f6a5a5cd190b42348a5a2c3fb18dd2d0e5a28b95169617145a14b958b8e172c5ca4fc5878e3f127eec3c708623f161ec86f5172531ce218827107b1318e1fc8c328f3b1fac64c42ed98fa31fc143c7e11901049617682272e1e0ad2056c171041602b47e2830b00ca565c1e383612e220df4983822b0dea1c54398873b08ae083c102845f0aa657e4148825d024a0a1c7ee8c95181e31cc61b8c8518fa318c339876b2f020fe42cd97730f393f769aa8c1b1856305461083f918df1fdc8e7428798d231b460f8c6f0fee0652092c22b06160ca414340ad80ca0f1c1b081a11fba02b4800971106fa081437a873b08ae0a440925001815a06840329000815b3f740d0908b041e02b2845c17105b140e69eb837a9da33f8c80681ad20490b660d0835711610496bc781971da25c42056c2d9015a0494b884e3f836a06a471f502d89ae16da7eec341068613ca597c171116322c459790a303624362597c8b11fb90a1e5958b35165e2cec1308287077e1c6c9375015835206d48995001840a5e3a7e2cfc502e20cdc1a1806527ae5c427ead0d7201a06c48e14c59986231641fc8c6e9fa31744b504fcb826a405a7e2c20f09e93ef60d890e0972705c41be4b45973e2e4c2e88b449a4b0b349eb4cf5a25646d40d49016995332a48dd91ca99531e3c3c691d6990f11b43124c7588da31c6344862498cf1d2c21a83d89163319c4588fc5035a3f3a458c1a51161319e0d790a298271f846924c05835e43725b5cc5b18c61fac6334b69990e31741fc8c3496cf13645adc027056925662d0859f15bd019603281712e210be601698708543166c904428d8b42167c5c74195850e1c5c976875280cb05c4032417982f2065463885d1190106562e585c718e905e66038c050b8a304a063c06d019102063bc963c80cf2cf45c8859d173901961078205085e0f1c1be86f507b21bdc03282a504160b34a0a8247056e52b437c86fb2b2e0d840a48067018e33d4277805702b212bc04090e11f1a60cc80b4067ab2e0f1c1be86f70dea1bec1b08149085e083c1058065059a0a9416a8247056e52b4b1e83d90e621be41ab836902f210bc107820504165054221815900ce031e9ab96dd0c7d019e67a801d00ae01cc0cc85890a92157c9ab83d7095e019c01c80c721ae3904c198f80818f23240da81af21d9019e03380c712b2472a063cfd3204a40d4c11900c80cf400c8d08e4121950196107820b085e0f1c1be86f7295a1bd41ec963d0e761cc437d930706ae0814111959706c20a34033801d004a3b44150819500ca09a468192b30cc2052406382f916b64c347de85e109de60042578ca921924004720919e96b72cb45b48b6b16ce2d6c77a86a120713ef6102820f261a17842779801095e32a48e4921121ea4804c11921285f319841058357040a083c277855326be50942798ca90d8e478c8e490df1f16477c80a91d3005e58fa063c20f040a031c10582f91fa24d7c6cec55309dd15ee8cb84ada36e0b04161900685f316fcc00855f1b3a12bc7ea918d23960b0c8064067840a082c1e3837d0e7610bc37a83d90dee58f4146820f295a1cc437d930706ae088cacb815906c2066426d856b00ce16242bd86971a065094171826904e64ffc17e827104aa00acc00855f095a12bc17c8d9d1fa23f548c691cb0586402c80490071f7a3f2c807950901324a8c46e4fd5a05a25641608fff1f923fec3c981b30a2231ba4acd0271faa40640d98958a05b0afc1658ef5233241b47bc91a31cfa55d27e8d1c91fa20afc16591a89fa34004160902c85f332a48e482f9211606d40d98fd0a11730cc61c859b18610be69028f9f05f2) (q (ReplayFast.packedGroup 6 0xab2477cea700921b8447780ab00921b1c077803f07360e641c7839d1db6060c325860b1cde12c4b6e8eb891df0124388d23501190c862ca92a2838b03c470140ab85e63b8a024c8ef01c24f641c7839b00920a7c37e86df26420e6438582f30fae39dc1b18e3b2cda2e4c34684611dd63444a1787e70ff21ffc6d440499db623bc17981c505e63b8c47780491c06131c07098e30c96025c73b88ef0d8e0e6c1cc838f073a3ae40c18ea7005a4e84258884b2d9a4dfc95180ab0a0e1e1c2b585b51d8907163828c428157192c04b83631d724a8cbd385731da650d47224049873623bc73b8c45071e035c9e182970e1e1bf405580b1250e012431681c5064230dc72a8e850c16338a190ce7707360e3c14b81c50e1e1bf4316808d06420a0c6e18d3b1b9d0c861b08ce319ba182c1b68e1e838b0d846f68e67239638ac14198a6815723bc06b93c3015639dc4778c451d2e0e6c1c7829717260e641c7836306c230d460e8ba708c102ae1cd82f311de39dc622838f01ae4f0c14b86c70e160e64388839d01565c94625802100ae2d3c06682e3054e13745a8844308c24f4c0e488190b1e5c842f18b93095e14dc190889f11d23a5c5bf8ef1038a39a25bfd3fd1d712d46626839b11de39dc622838f052e035c5c78b7f186e2d425bfc8ef01ae2dfa5c7cc4d073623bc73b8c45071e0a5c74b8b93171d313638586fd0b621eda5a7c8ef1cee035c9e1839b188a0e3c14b820117262d445c9836306c22d3c5a683eb1d2d312e055839b188a0e3c14b80d726ee2e4c4d44c4581ae1c3c37e950300c60344020937705a618b44dd808d183e3b6a621c4bd31692fe60168c45014123be73b8bf911dd30c69ca923b02f92fe6179870491df0bcc363839b07320e3c1ce88ef1dc6383c0c182e909d252a402c826510b22e4c4269395313e380a477d70317f20e6c1cc82f306123b8c7078eb931520ba4046870f0dfa189c76d93f11d4e23bcacf4bf998620114621927d0d162fe244ec263113930c636382f304f20e3c1cd829f0e0a5c0c73b8ee31c1e30c475c4c4985d213a41324c459d2260fa621c0452de931062f78935123e184a61fc44b064930e601e8480986f39541418dc8838b199c38586fd06c207240e287b71d9a38b43c9836d19fd306e951884a974f0d8c1b08c35183a20845d38c1b07ee0fec60c4c1b86c60d84679840b183530d61b18361186a0fbcc504c3586c60d8460c83eb183530c603084e305d20992617c59f0f31170e2e185c92a692e9e3ef836306c2206440f8d351a1e33fc6998d2307ea2f74615896704024d04ba78ca6971f0d8c1b093d106c60d841f8840119e50bce5d3966f05e61b6473b8b8f01da2e9a60fc60b1d4d2ffea3b808c971f1bf438587b106160e3c1cc84611dd62e3c74b4ba7898e2e9a5fcd8cf05292e9e36c86d72a821b1c5d38bf91db52ff61328323099a57944504bf99c1e62541b283631c064e84429884b128a49045fc84cd26224cfa5fcc6791dd61e3474b4ba78dba39da5d0cd971ae60fac6c34b93aa8a62525c8c1a70b5124fe3c6844b127e19f25c3cb7d07d62e1a5c7c44b16fd2e164298b47128a141cbfd867c8bb7176c22081530fb21c242a44b83885204e44594b818c3a561a5b4cb9b173a1f845cf4b4b8fee1d625a4c46d08e618aa5a3c039267a12025a0c47108da16e429a41f58cfe07d259bc78527b52cd621a87d896671df49364b299fbe404c0d38fcc92ff475cb529164918b069c7ed451792de25a449789010c261bc428b42f58c1646aa16cc2f505b2167c2cd8c1e85eb346c691859d18550b665a58c20848b0cdca9441d3874e0bd20cdc59b2415041e08381ab034e3f62083d029034643ca056c4d90d2d01960328107015a09a40b882452e2102b60e983c716d2083c03288c505b22e1c1078065170a066c1078065015a2d3a1c1c7650b9610b45fc40ad841e01945c180ad078e041c1cf84610b421f7c594908a85b323141e380ad020e0e7c0cd84610fbe081410782d90b421c841fd876b166a25fc4bc896b117e0f7c1c18205041e2d1a1efc42507bd0e0e84584a507064d140c08b4085b3083c16c8b9c83bf16fc0ef42d9840a083c5a4819b118a0d6c107842516ae05c403280ad078e041c1cf820f040a082cacb85bd08c20974b88837d0e2a1cec59994ad05b12cce2ce87df032e005c00e80c9015e2e845d3977d0e8227ec1df8967116607648008fc0918b083cacb8b910416565c2de820f171e066c1e380ad020e0e7c23087df0416081403295970b3e2ccc6638d7d084a06041fd876b268a4474462978f13020df438a8b349667066c2cf83c7015a041c1cf84610fbe081403295970e2e2cdc5994b6b92d61d5259bc20f166d2cee2e5842d2d392cde3ef859f0e2e5dec4b4892d17022cd61fd97869667327c682842503020fec3b592bb2f0d066e105820f2b2e2cd41e380ad020e0e7c105819b0f0e2e4c23087df041e481459b8b3b0b361d4c594c971124a17b24fdc7530533500c2f4419b972602b40838065078e0e7c107820508c2082cacb8b3d10262cdc0cd82988833500c2f54287940600a211ec9fb0051041e08381d382e24c1a0cdcb350e362cea083d59700ca319c7e284330336082c1e381072b8a2e4c0e98c5d181232246358c8518ee172c902835683a72e4c105819b1f8a) (ReplayFast.packedGroup 6 0x333c1b888a7aed2229a5e0cbc118124ba460896b518dd2f061fa91cf0fee2ecc5e092e917892ece38e8113264a4e925a2ccbb196a32dc60092e9168a32f24adc94d126a24cc454896712b6558465d495b8e4e08dc1b783f5274a303a136c7d70d6e1f649f485bf090a21bc4ad8cd7194232e46058cd1046e09b24adcbb3184a33e45e78d2702265e0c09c895a97672f6c5d98dad17e6358c5f28c82976710941ad8bb31aca32345fa826107ea0604bc181391c6e492a5d9c237188e09b45d94c478e8210941ad813904da353c6234bdb9ab235d46288bdb17cb098498f486f998235b45f28d8918be34246bf81390e3a044c63481610fee21bc6c588a90ee64ba41b982371b05498e3bf92cb287a1f5c330939b0b12009426e4cc1944a33043bf92cb287a55cc3eb51d782261c8c20581b684e71d3413983aaa36f1afc13986c2a2bf188434950f3806e0b140505075ab4e502a137c26f0c8611cc01441c18382160c9da50458dbe1a4a42bd4a905d213a4ad246e990ae5aea313c6d70c4d18561248d028c2318443748614a07346dc4904047808e5112809c5e10a9140062b093470acd3f763a798049fb7020c7e2c6e1095e5ada0a3c269028d3f0601c96da9b431604b2685ba9b1f36846d187f91b1d3bc63ee88269dd7490432588b5001649a274ac0f731c53a463a7874d094d39a607891ca9b575b6c9219268834706c40d191329b53068c0d7911e9b2b36a46d587f91b29399e08c83709cab04642ce81b69c8b1fdc2cd950c9c5b0f441e98566820b4d4ca2581052a4a16ea2c5c58b2dd938ae21784312739387e1e183cb04ad37e626c8027085e10c415a4df78f421e9c9ed4dc98ada1e2cab54227844e0becbcf4dc38e6e0df26cbc283006232126c3c0fb0ae61444a8488dd11c648fc43592772ced35f6b2693a69ae70e7c1c8829e9aa7099c354932e9a9f09846a6c8bd12e64e9269fc14b3001230e212934503ba221c4614d3d883a588269dc44b05720c9269bc56d18d534ce0e1979a9a37005419680ca9a23141cbd24d0f858605f449e89472482215493480012db5341615e918c99ff0af41418c7e99d34b1c34a4ce5902e1f5a1efc76b07bd0a5e1e58269052d3386aeb895e993309a464c829e998f257c0eb857701f662cc42c48779d1221dca474ca78b0a1372651c4c32a61325e01c8c96993f139c17487bd0d6532661c883088c7b01cc31e84aa992f5d24b554c8985ae0342642c0592d76215c9344c818ada533c3c585e72be2250a63fc6cb2e3d31f6164939498ef498ca644c6d8f2653a2635c09926c5040602781008707166c3f2838298d3044c0b092f117b9319e2cf8903881604644814c658782318e38b9752920b1c6c7e889050ea931761e7932098b7167c99a9630828f10f40a34c598e4610041b74385870a0e243ff844e989b525496a96269897161c2ee4c4588421fcc0b087c3268221b228cc6e70dde146261bc13d02c9262e2e8842d1fa25a74486898a986b204c230415f80f2057a265c731099505560aa8ca2983f20742304c1d8e4a5254456c613125e22b25d3c1392c4d2e86393823722be0a22481c72106e222bc41e8903130214643778798971f005c0cc4b7f81ba13ca0c1c183038a3a9a5a8c4b101052d3e258849e932b03bc27941c5838a625c73b44f1897a12aa0e2ce77038a03bc1b2c04909e507160e28e7685e70d04416429d8c9613a447f4295ae92212a0c1c1831ced0a4e9219790831703dc0554183898603dc02484f08157130c27a405187360e3c14f82948093014473b8049056e59b405580491db60af404640ab845601240558edb0586380c02482c100a20adc1cd838f2dfa0a7c0c18e548157628c024405180921b8405580511c060b2476d40518dc2012415b836506c601440c58e6680a31b8402482b706ca0d8c028818b96a2060e38786fd06ca0d84128825300a61892028c0ab00a20122055d235011a02ac02482c71d2d014602882c905963952028cdf7058e37e2024c04900a202ae3708eda80a301240c582cd071e0e6c1ce83990092014406d818b0526060c701802d068a0cb4b1d8eb90dc63bac055829d132a3a9c258960e853b199c0c586fd0e1e189c0288049065a398c00a84c309190a4e16780488317199c024870f0dfa0d941b1818b0c4e18940298b7e83170e3c37e80490dc64c8402880db07360d840c5829d05e60a4c77542f39a9e3394b448d3c8527012402880db07360e3c1b0818b053a0e6438582f30dc61f5c1498d531a7e5a2467442938092014406d839b071e0d840c5829d0fd60d84670808c80a302ac02482f30e1e1c2c37e8399071e014437086e30e0a1f5c9908b4f0526189c9f88edb1dd626546a68d531a9e1aa43f68d37066e35025a7c0490dc23b6c02486fd0dc61b8438587b11d2e014402486e10dfa1c3c5a7862727e20d0c371836306c23bac046878d183e2e824cacc1f011923be4ca939480a30144477805300920d941b18b4f16ff49f45a8c33305592d3e166804891df01243708edb009223bc0e28ea680a3012437088ef01561b1c028839b07320e3c1ce8edb1d4e060c7018e950119014602486e10dc623bc05586c7169e00ac0288edb1c063894775864b30f63a5a5a7c46d0dfa1c3c313839b073a123425b96c091df23bc02482cf00920d941b192870672))) (q (ReplayFast.packedGroup 6 0x3b4425f410582e214a40e3810497773c34258859920391a163109017098e3c340198e051c06180c23f88dd24821a1481597ef2dda161cc6d85991f86516480e46858b32636c80e8fc300b6137ca994367a57e38ea084c36702125bb20d1cbc11776013c310860303461a1487691c3035e2f62342c1a317822eec02786210c061a14870930b24651a160d18bc10c42180c34291071d4e1a247774685836248cc75541a383461e845dd804f0096006c31086850f0e180c70190251c0a3f4c80b900d2dda14440d98bcb0ada162e653902a83472f042578bbb009e012c01586210f0e068c70190251c0a3f4c80b90370a221ddc5e2902a83472f042578bbb009e012c01580170c42180c5ed8bb117be06845ea91d521da3b2423f81a311ba162c0cc81e92482073c0f292012f2242325eac04f17762f525efcbc1095e1884025804f17762ec400d86850f0e180c68591d51d5643848f3966110a249dc26e964d279e5bb42c291da97b72f042578bbb009e011400d802b0c421a1434786890c063e847c68f3f08fe06c428888e324ee553a5ecc4af1a1647525ebcbd5311e43b25eac1b126152f4e2b68bc88eef15b42f396d68b171ddc2c54bd183464cac86e4bcfa36e4b4435f4bcdaf7216a25e5d66b291d2f262f394e8978b006c34284dd2c9a1614b764bc38b0e5bb25e0c68909d92efe3a4855e977b473c15f91ae97771a3c342801b003213742c192c6977341ac041907c976f41f48ed90e1247a44aa5d9c80f25820e4495b4bb19d8a389470194a71d4d1b9e37387c28c830e7c3e68640975f481c8ea959f24112d16b38928b0a0e180c9bd85a8926f1b2c1618c4905d200049404901860260e2467c68d10361ed20a3c3d1028d0e1e2f78937119e0e1c99747958ee61cac40787b08a3325a4496890112de24bc3ef86c70cda20b43ca83c30dda1464307810d168923160d188c51ffd2eb638b8765185d2e862d994de968b08ac1bc4b338ef21eda457c72d0c4914b640892b687171624296415f87661c9c11b8373174222bc1c5883b02bd256e21984310199254e09c841f116524ee1d981130e46102c9914297865e0a5a47ec81d18b9230ebb48966914f1cf42b448a387761d6244ec5b325550cee1e5833b08c11b4e350977f12a61b4a443c72d294921be3978c5c9017516cb14436f8ed60dba378c3c12ac106060c088c283b708dc03c889c828302e40a081da83bb06040ee46b5823204544e9463792d24e921c6c74504ce2e0a1b7c7f70b3e31920eec139118506de1a6843510324c040db877d0ef61dcc37b820d041e5cec0ee426d82725b9a0eec4dd004a006c0958b4109d615a20dbc34d086a2064980930d041a083c103926308c20eb4b9d84430fb212143eb85bf27d21adc0ee886f04da180c34592e927ee0dbc31b8d9f1aea32345fa8cd71b5e167c1c687230302044c0db46378c6e1ad41fd83f718a11ad68e791cb0f161fdc88e8ccb030231e231bcc8f19b2359c5f28bf6871b0fd41fb8c8e86df347c67c8d2f12b6229a0eec34d086a2064980930d041a083c1039263090a1f5c3ec8461075a5cec3a281dd06de4ba4275838d193a2f2c6868cf319da099c35a438d8e8a098c1c686371af635bc5f38d5f00f20d6409c84292ab518de13187450c6e35a45ea8d7100f204e438b92f30ead18de35a8be1175e18dc5f446b586b204e49d2842312ce044c5c18c3c88474e949788160871b32cc6618c03177a33142058bb286df1a6c1b7838d1966330c65f8c03177a253411b8935115263221c6c2630e8a1a6c1c68d851ade2f9c6af894d06b204e435a438d8d360e346b5894d0e325f5a1c6c69b06b20e3421146b5885253da211c2630e8a1a6c5f18bd313aa2534214935d1276175c45e814317bd0e361ac82630e8a4e944b38933170625346ae436f8e8a32745e58d0d19e633b438e835904ce2e0cbe641dd869a10d440c9301261a0834107820724c612143eb86b70d361f649f485bf08c20eb4b9d874b0f760124221842310160e3434581dd27b64d746e38b3283bb1f6493184850fae1a349fb869b08461ad49f482b500321a2c34682630d3616fc011802702564d742eb836f114607721c6c34d103210d410684850fae081c931838c8c6f1fdc20591ce83bb07745ec438d8d6a0ad49c180192e390776212835b0e8a04e445e838d1276243c443863703ba1bc40c0853d189d228e212835b0e8a228c09c88bd071a223449d8973110e230431b81dd0dda06041ee83f7274a3252451c42506b61d144518143117a0e34446893b110e230431b81dd0dda06041ee83f71771228e5f68bef17621ce497e8bea86df098c3a2894d12765b9c09c814317ae25344998967126a22a411b872706de0fd49d28bb6901710941ad87451146202c47e8c2919e22f44133813924965e0a47ec42506b61d1447e8bad182e04e41338d4c91fb0fd40c0911e914730645e48cfd168a33aa405c2b70d8e256c8e7918d064e228c5dd88fd185234845e8880b0302167c8eb4bbb914e30845e68cef168b099c98f495b87ea0fdc61592e91845229e15b86c7239e46343fb832711424d2c33e91cb0d1a1a2c695442388462fec6528c9b17760fd45d9442392b62d145df8bc31962334c607811308464ba41fa8cdb114e5d8a5dfc71d1782301c6648bbf195e0fd497481130846) (q (ReplayFast.packedGroup 6 0x9142369197033608446528ca1191a326a652c245098e0a6a650c5052565326e0cd8be995922b1c3f28abc84230914108846d23ca465c0cd8be9193632766468ac697d313640138be884231214108877f1c75326e236802119360ba4b94907c9937066c53987ff14f5323e122846d232e066c6418a37191b112c8da4c83848a31e66fc846098bf1fd452546478c62091423691970336317c8da844b0c8d31be56993291475319635b863e98bf11cc2378c5d8c8631661c9928e8c8f11cc2378647158131461e98c18989f1d2c3b993da988f0ebc62c4c3d8a0a4c34b8c4c39898e4a42612c117216d30862cd8a0085bb63148038ffb05723fb2122c0271842309461082dd0d121a2c0cd846d185209148da83f9185630bc52c87f914d530be239847118722acc56383fd0fda2a746178b22987311cc2388409080a1f845458aa1159230be39d92be985730ac5344c17982e2932615cb1f080a2b12122c027048930a6239846d004e006cb2c83398e5a18aa16ecc2108da009c8da82dd067254a216ecc2908da006c16e901705a251d404682c5135530a60138c25866654a2610c30b03060b44a038eef08da3aaa60cc4d925824c8439686908dfb0e3c37e93209823304458a4c17946e1fe45254c1196261fe45604c0f962a302e57b849723a130260cd92df2e961dcc5fb4c07949208dc54c4bf397e62c6c58c87f9158530066008b0116061fd457f4c0389ae00940fe91209803300458d8801163d30063fd87f716312fee54987f3153d2fde5fb87f110062c825fbcac90fd22b125fac07913d12fce5f98ac70fea2b125f9c8030ffa2c7a5f7c80316012fb60d5911897d700b47f54be9886a1f5c3bf82b497cf4ca43604647a65228da135c26b0c8d2f964de869f138d2f8e39b825697b32a2c1fb8aa0978b564c55c43f987f20fb41f88a6a87f329641fc8ac697832f0452c83f315152f061f683eb14a9061626c81848d0b1a1452b840915651a161f983f714d51276007823a8337131c7da8bc5235e2f040cd8039093a13bc2578685004e006c2388021004a11bc4da973d17b21a6cc6b8be51086216447591fb00b660fc03e82792a8a486c0ac82c32d96180c4858257212e4b5c06495ed03d622025ecc19b178a2f0424e84ef095e11bc5f1849d08de006c0128021004e5cf423880cb019257b40f59757242a15244e385c5136d2f165e08bc503352f56279804908e2008423780cb019257b40f582fb028e4d64440419b893a13cc342801b206e4e5c05892ff004e006c0108025136a5cf40cd89c4893b2f5407b80e117821a14263846f17b212742578fb517c747ec8d7921d012e135c2708eed1dd2425ca54885910b6218446f9857108a23b48ba920a893b131c7da846f23f611bc26386851782038407b8bd92eb200e490e849d177a3efa5ecc69b235e11bc5f18bd930b611bc5658acf17ca216447591fb2436425c485984e97cb00e426b884d30ae5b6cb2d859d241d2f6601c84d908de12bc2758fb517b2210c420884d2db647fc8ae909a97b300e45ec8859109a5b6c90d4be3a35e1b5cb7584af17c6210c42c8fb517b300e426c846f17b247ec84b9245061a325a5f1c039109a237c7df847f056e180c9354be1958e2a741f58ab297bf52a41618bdba4864e525ecd6bb249e42224a8c64b2a4e39ba342c68517aa25448e74bd581da40da4a8cbc10d0a13bc2578951206e5c6c87e49518d0a006c81b93c5272e482c8a08877834a21da342c50708da479c8e7895103421a125e2c0f724e203c490d4bc188da479a5ddc2cb0f26029493c85a892a325442638fb492a311bcbac97c490ef00f46c346db8e661892342c4d708da009423781af035206d436d868510ee06640e7895123b247cc03084e312ee46bc0788411241d25de01c82bf29aa02824a8c02509ae06bc0d481b510ee06740b6801b0b721de42db873527b6604471748778036009489c981121611b6e0da81a909ae11b401080e12cce44bc72891391c9a16e427784f3095e5a042db91450a0e03c44a891ae8d0b135c012908f209e385c4bb905a8c3f27e455083fb158d162e3e3882a8af306bc36d45318a4a386a290c57d08da14c42909074830b009c1594105820a3f4c31090170c060614812858b1fc615e41f38e3a8b1742f443b45799c0a380cb76861f27b6180c0828fd30c42405c0c29025201a18641f0865b0b16523c4719277036614442b6825f179640dc3c397c2830b3814701818506cf06f4a8d41859c0a186430f8e03289640340828fd30c42180c7f180fb034a42f42bc87090f4a2eec46e923f030a073c1b386849777405c7e98c390a0e16d2342d23f291215dc9d5902a8af3186430f862104460f842bc467f85b61b8434a44bf8dbe636a082c685020a1b7c81b4105898e3c340b8861f0c32381402781050d0a188480b80330c061f7c25f8507177611fc33f841120052eee3458f0d0c42405c25784b10dae40742b4862f12ae596233fc61f0c3238140278105204a05c43018621202e131c3428f0d0cfe12fc28394931da2403470188dd11c6490493b825f20565fbcb7686d70b0e40d4a548fc303e2038426e8021019112fe786803309022374471924124ee12fc25797210dc21b5c7e18777a00652a481a46858c42405c2638bbb0d0912fe812900d0f1e1ddc81592a91fc6) (ReplayFast.packedGroup 6 0x22c2d98abd1572022c55f822b004e006c6418ac526264932641c725011602b40cd87eb15921dcc3d887371516319628b93a498bb02b4239846d0db6022c60bc0ad03362b1c2368bf7a3c61e348da416382c6022c5fb8c2f158d058e5fb8c2f02c6305c0cd4c59a66e0952612c73b0c59303e054968a82c72f8c6178c0b2e96302c54e81630ec211b400d80250e5e2ba460789e927124c9a607c47308da11bc2ae85552652303c56c4163953a02b460e8b0d0e4e11b4526823722ca058c0cd84d708da2c0c2aa85e722ce07f42ef416388da11c44f48c250a9a1cbc29a8af7021a04f42ab8bf502c530964f4846d00360094574938918493076239846d18b1302e056847308da22bc115802700364b5c12b847308da11bc3b093290e5e2c5460e855d0aaa302c56c4c1d961a17bc5748a9d183a27a262cc72d0c5930be05687b4982311b48f14bf388e6321a5f1cbe3015a2fcc5f18bf7815a066c2368ca897e71ed45054be3811627e40cd8be3141220145004be3811627e45e880ad033628043f9879514192f4626b85b88847289c4f28b1915ca2a6409c83b5022e108a5dbc7eb16312ca626b872f1681268e013801b0e662f8a49fc4d908624e3a498c02728a122163368a628fc303b49cb457b941628243fb8a00811715ec04584ad868613640138337055d0f36239846f18c9022e056857b0fc211b48f186c7095a066c00d86e501160b8c35d9809079e0f0c1e691b5232e0b044d5893f0c0648aa1e6c19b00364e5c3da8646811702b42bd87e1003612b401084d90dca11cc2378c590c861b1421a8461079a022c23691e30336009c8da91971f1a1e344d489c52a8a1dcc9748e1e8fc311cc2379329187a0d24372457b895a066c056846d0fc215ec8f186c92e8a47923f0c4ad137d15ee25680ad08da36d44df44ad895a0d04056846d1b6a15ec1068a07004a135c103819901da33d22bdc47308de0d0462c8643033611b4013801b036e1b94b8c80ed187a10c4c0482e126020f3c12b864707c31ccc1f044ad815a135c236801b004a15ec8f1834d041a081cb8e8199110a12b43f08ffa910b11b467a89f08af713640139153015a11b400d8db5041a299c05a857a8fc30b2c8c54373949a2c34b448a9c848b2c243398b1a84232f4459440ad848a0dcc3f08931041e02b42368ea71906084426b801b004a602410680e101e603b410383c302563e3480b8199176e2214aa24931b1ae02b23f0c24506e602b426c847308de1b5c62e86c0815b0dcc6418211033611b48f286cd015a1f8483e82e9150226b4236820f09d603cc4e88c1114e91f860568c8f06e502b63f083731906084413c824508da006c01080ad1c766024aa283cd1f1a036404540ad8fc213640138021054a02b4b3392c6815b0a943f08373033613640108695015a221cb33943d0c8d1f861b98431048a316418446478c8e24c458287e1160524c63f587f71645191e58f8b210fca2c020eeca2114022aa40ee89de87631cd429a43738c8e0844641837314b20c6c5618279033613642368027003646d415c808d2cb209541598ac50d120f5c617437386e60ec416a974b0c8e066c495ccb3158d1846239846f0d7248ba1d8c3731906191c1088667033611cc237868f0d1a2afc56183150d9a2fdc539822b0c2224ac499894d2cf22b021b9c2d7056e320c323821104f2199c0cd84d909ae11cc2368027003611bc54583b117e61a3c3468abf04ae2b0c11b87270c220c543668e5722c639647f6893114e645b4a8f883d054a4ecc8b28373134641825f9c6471516084413c819b004e006c5638bf304ae1a2c604cac30ff62af25f9c64704222fccb448abe97e7066c239846d0d162fcc39683e097ef066c26c847306c25d2c5f98bf70d1e30243a5951e99070914236919698bf34e4119823515292fd65fa8ad898a3314459187f3160531463ff87e7160930a66578c17963e20145814c1180f23e32323c245033611b4306cc8d232d141640387f3149258dc52843c588824ada108c19b04220f14306864708860f3c1e5850518be2932323c19b17e631445248a370ffa2932306c3c50422191c122846d232e3a9c755819b09b211cc00d8025288646d422585050d9a479435f877325be537c6088a3715162ae41e8860d13ad3046236801b004a0f2c1e68a33147a2734306c131264d141652483cb15850f16122846d232e066c28283c50d1a1a248da8c9b089629621e2c5050c1a02b41e2863792ae30a21e2c19b048a11b48cb82110c6e305c1e28c111516320c52c4c1188da323231bc46d1939183628282110c8e199c0cd868b19420f4c1e28c11196a2c7c5868a9d0e3a17bc306891f0c6d32d6108850519420f4c0cd8caf19672b14658c7f7157932be3fc87ff1601329623691b49943066c51b8a4d0ffe290a282c21103360f3c1e58a4b0a0a29343f08a51194206dc4d44ca184220f2c2828a4d078628cc2368a2f190710248da45058d1a1a2464d8a2e8423191c122846d232e066c10891b50896320c3468689193628bc52c8a65187a141498691e514a61aa45364c9b88da3a9c75591b508e61364a218245232e009c00d82b9011a096471d877925bd320e0cd824508da465c8da844b2582320c60ccac3158a200455e42118336084460c8c8317e5323e01080cb040e033a108cc8f0dae)))) (q (q (ReplayFast.packedGroup 6 0x66c39386370a591c9e0cd852d0e4e2c8c1e68b150e8a4b5c54e8359075e0dcc56c855715d2254c3b085510aba1bdc57b89e9195a04f45429627083a099c9624953953a2c34013801b149a24ae12b968886e74b5c586808b004e006c23b8ae90e5e1d8412b83728e4f066c3ff85171256314429684850dee1d84393492b8a2e254c495495595b62c3c23b8aea92a7066c3ff808b08e611bc6288a7b0bb61074576874712a6255c96b876126522bec549872f15fa0d641d78adf04ce11dc567855d13be04f4b68495383361c9c296492b8a2e066c3ff852d14f62884495872792a62bec31bc7270c6d254e3018a43004e006c96b82572d122a4a495c41d03361ffc045847308de255c96b876126522bec549872f15fa0d641d78adf0e8a099c23b8acf0aba277cb1c813924951c9e34588ae8dfb288c23b8a1c8d6b0ee4239846f12a60e3413089bd265226a2306c47308de31ba28bcc290335141623b8afa823311b4238873d0a6902b635a8a8f0226276a045c19b01160464056816398a22fa2056c60d0232145c3a481630342022c056819b09b2135c013801b0e5630bc2db86fd0ab6153439393db0ef222b4a4188af04ae0ad44958c0917f61412495cac915422a2c4eb8abb07ea044c4aa48ad8fe22b243f78ac28e4f01243f887268ff31fe46d49007034a3f7a3fcd0d1214a06a47e646fd985e1bf4306851702c6068404584d708da16dc55e8a930ab60ffc4ef811321a11bf6306851702c6068400d80250266156c095411981161bf408c8c168dfb145c39585bb8dfa313a08cc51702c6068405684d708da1fe42ad85bb115a058c0d0801b0c1a009428b87f90ab604cc2368a9d02322ba23fcc7f902c606845e880ad08da22b68f18163080e11b48dd47f982c60684306801b004a04ac23689e9153a044c605460da5ae145a296cc8d1636201c581451783361834614860d02c614b428b819a8a5b18343fc88ad0a591fe6306819b0ff218340b1892b15660fbc652460d8116066c5628c0f01162b1464380ad03361c9c62787370c1922b60b181a1003600944568be2990f022c60ec7ed033524ae045819b12561fb208cc11918170ffc86847ed8fda50ea495c08b033611cc23892bf181630a44954c0f99622b1a605c163034202b426b87350b6e1ed2456c08b03360d8439b8c4f115a0d8439b8c4f0fd918360b181a1003600943068be3826614a45f14bf78e961dcc02493da97c7058c0d0801b004a04cc39a808b015a066c3d787730fda22b2306c0ad0a5a1ed40cd80ad0116058c393860d115b2b243f58abc8e4f11b40248ead15861b3c0c1460d8ee61d2c0d084d727b61cd42db452d833611cc2368471100a200c29687350a6a1fb457f874b0ee6012498c452d985e058c0d0902c8a2f068426b846d003600943f68b010e961dcc5fb804927b61cd439b85b702662b9c54d859d023243720b1c0ad08da066c605816308e618943998c0e82c7307429685170336009c00d825704b2058c401880508da2bfc19f860c82c7009c605851702c62f8c0cd84d90e4e16cc3f68b010ee62fdc2429605287d1c9e239846f0a5a006c60e802704ae4ca46058b13161617bc54d87270456145c58f88ad188d3196239846d2f9d30760cd8c0b015a145c64d8c28981714b405680270036302c92688af88e611b445747f1991e201c3f88b049817066c60e851704f2321c2968c8d181530760b184d729063072296c52d2e96319264dcc9b033531962968517015a066c6328c9b8e6e4bbc3f64c658336303e61485168a5b145c0cd8c0f1852303c28b819b0a5a2fbe5fb8bef15fd2fde4038805163114b628b8c0f17ee066c3f680ad08da478c0cd852d0dba54fc22591968a5b58dc26c80270a5a10ec15a47ed98ca2c143f68b0098cb20143f98b20981f145c056819b181e1cac63287950ec2290c3f98a50990f145c0cd9313190d323e58e87f315fd321e524880714853196607872b17ee145c056819b17f61c2c3d84bfb8e561d2423693db0f2a1de45fd823722ae0fac55487f31569303e5fb8603181e0dcc6328162981f145c0cd8c87191a066c056846d23c61e345fb867317c6323c52a8c0f135d323e236823722ad32363ff87fd15fd321e28b819b0ffe058c5218c6589ae30763b0872f0b692fde28b80ad033631946438c1d17ed321e2368629161a1fe45854c6588e611b4604982d18bb2bec4028b0a9813307457d87f30f2a2c3a5fbcb0d0ffe2bea28bc0ad08da2fdc3148bf702c616445f1808b015a066c239846f157e302462e8ac70b662af455c872518ca28dc994948315822b143f58ac92c6e29cc643826715164e944b38517126608e49978a590d360cfc29682e12d0e5742632c08b157e022c5f1816318ba2b1c2d98ab90e4a2af45fb8591190e2a2c11b8c8d18ca2b12646c46d17ee022c62e8ac717c62af46438a8b046e455c60480ad09b2009c39587b10ef22a845e082b5065a50ac1704c87811602b40cd87372e961ec456287730fd62b2262ec08b033631746594c83887e1aecad94c5d811602b42368c0923c619cc52c819b0f1a2fdc5f18c5d146e0cfc14d922927b1317623691572e9608dc5454c09811602b40cd8ac318ba2b1c0458c090335317655e87ef10022b243ca8ac497ef022c056819b08da31745fb8ac698bb31740b1859117c6) (q (ReplayFast.packedGroup 6 0x11bc994847110e62d9c2a483a526352d9e5788af915da29e450f86a90b96484a439c4d9004e0abc01080cb06f6135c00d802504025dbc05785b913fe5ed49ad88b08ee3136401380212b660a9406496672bda1dc221ccb5b0dbe0eb441086ef08b220641e586d906f6136426b8027004214dc2ee84392b660a9406496670ee307ac439947e8ddf11cc23687150e2e1c7c3128b0a88732d6c1d6881908e611bc994882108721bbc4f585c513bd1bbe3778b5b0fbe14f44b38971268224943b88afd160a29ec3b28cae8ee32d6c3ef85c50b8e17b4516859f04022832377cb210b8a2c0221cc02101962d6c1d6881910420f2c3ef847308de4ca4024837b138210e44f189eb0ee2277a21cc13d087214f61e087548873259c4b893412572249429e85eb0dde2bf45828caf14f50eb65ad86d908e601241bd84710042086c10c8439104e1d2c22083ad0b7e57b43e495b30e261c54b128b5b0fbe2f5461b89c10eaa25c449285eb13710eb61bd8b5b0db210e44138219194226dca7f83ad16cd30de1e083b915892f564eb89e713aa27441f88d3c875b2d6c36c82192c221bdca7f874b009209a459b93671c860eb43918bd513ae279c4e997bd13a91c8e391871715352f5609e8cad02c204342368471186e01dc5ea85350b222d6c3ef8cb3196a17b455e4cb5827a2d6c3ef846d08e232b461b816100ee043414d8bd5045614d42c88cb30bda2c04bb08a9299672d6c3ef8923124225ac45f8755195110e65ad804906f6136426b847308e21d2440a84390f0a4dc221cc219043610e40c7962507a613bc26b84c90aa20a7c2ee83a510e7008443981fb196309a406549cb886e38ea3dfc01b041602ba3b8c71716b61f7c86c876516b61f7c59d89cb195e27443b886990d3627742e287be995f1aa4b254cad96b61f7c4368875117e25ccbb28ca9958a2ac41eec76b08360fc41ee48c3938226c41dd875508360fc4461477184d21dc2653c3bb08a623544b587550e2e1c645864ca18a2e11c423781532a3a1522442cb0d157e2c2cbb08a948a2f145c5ad8ac682c72d6c0b18b228cdf1364239846d06721cb412486950c4909161228a6b110a299a122c2450ce219bc5864c9d96361364236869514ce18a4632822b1532102497148d9883623621bdc9c530ba2d6a119c22b046608d44d7837b1375326e50b83f71429323e2e38af8991b1a8458b4a7f8d3e29fa643c40107e22a22226c41b07e21132641ca33080228da637c79323a90ce6239846d0671317e20d92c8926315fc4984c5189b6581a375c2cb0dd530be0199418828310a40a047298e52399a60fc471194d305e21a8c34981f0f2460f4c0b87664cb2604c3c12ed5176e01a85da97f736a48514be9807211fa59dc7e516752f8e134979891fb0cc4bfc44c58e5623f2023c4c5008d2f4621a980a96b71e1c0924b378666320a547c01924b902fe01680be831b12f40c642a9805a0aa2517d86b2e45288e271936c92af192ca3249318e12619a375c03530f5191e01a98408bb70b2cc3f457589ca15d2282c4672ba908fe15e823e895b08d4046442f88e611bc99443df824a27121ccc4d9004e0d04157437398be291c5198239145d076e2828ade82bf11bc8de41258a2e066c26b81dd024a2af43fd8ac306e6076c2dc92d702bd076e0ee92d70a2e0774092819b157a1fec56183731516076c0af43738c6e2afc045855b157211dc2ae8ab682bf2a2c0cd87fb1586006c01289d702be2ae4098859b022e43b20afc637157e11b4238872f0aae14d43b08ab7021a28dc03c815e83b7145c09281dd03362af43fd8ac30c6e2afc38f816315920f3456084d70b6a06f42ad872f0aae50f44eb8761156e2a841d98a3707ee076a092c1dd02c6135c238846f024a0e841cc8435086610bc1b98b05156a28b42f087310a922a7c57c83f72725049609281dd079e1182194c1170dd507b623684710e5e14d2092c5db0336058c25683df08ae07741e7801b004200941948ce50fb607b4092887283db135c0f6978886531364498832916b6176e0cd8163095a0f7c01395b728a20d0427943df963a1fec582422189ae006c01281310b6a07320eec19b0bb61fdc28b8abd0336176c3fb84d7004e006c0108025127606843238c012e7a10d40db8207041e2984510819913be1034a1e8aa906b61dac21283df03ba23042df82212fea58b435d8afd04ce29ea49dc027003600840128a01041a5cf2487c68b049218a23f1c42f2601176e0b18517158a2c8421a85db0786118428b87e31589176e28b8ac50bb61f8e3f18c010335176e28b8ac502c62c8421a85db2826279a242c485055d176e0b18b2108de243c09c813d1452176c57a490f8a2e2b1454d89c1041a24ec504416383361eec0b186468fc70d344e04727825a22c21b9c4d909ae0e8c2178b3682c7066c0b183730fc61f9457f437396361fbc581416382c60dcc2ae855713d2154458192d715d22bdc54e85c5027a045c1d9827d91ee09f448743738c6e058c1b98ad882c718dc0cd87e515f6066c3f281630f76135c00d80250e4e15742ab89df0aa24b5c56f85b515da17745498131022e43d487685d112b228841008a008e4f066c3f281630e4e21bc56f472783361f940458477159d058e3dd81630335145e0cd84430a2e1eec0b1452d95d211dc58645178a2e) (ReplayFast.packedGroup 6 0x9ac04480270036008401289b50532565c1e18c171342271c1f98c0f08c227043ef83c12e7a0c6420c875887e70a6413589b52b2e0fcc21982128533044c00d802700420094b9e8299176e0e4463c4299804e009400d8021011209ac4da83f30e6a283cb9e8591135e1f7c40989c706320a643514bb7811209ac4da87350226066c230838f079e313c4e087eb138d283e236801b08e2009498a8534938b04ac29a411388be0c2c044808b038a271439a8c4f138e26e4507834906860c2c04581c50112271439a8c4f0336006c1f98473004e11c401287eb13821d2431b855b0a9a59643898c4b2eba0dcc09589a1063226bc4d2811321752eb65d687ef0fd22c025d6cbb715fd283e5d6819b141e26e25d6c30b0116071404489c50e6a313c4e34ba18e56313a548c123127d283e3f789be938b09ac4da493f8e6a10c21f9c3f3127d26f639a8c4e927f08041058089034209ac4da893b1342269c4df92eb0e6a10c409c89af021a0ecc0b0887512e61a8c3ef87ef17421dcc4e346a38112066c5ee881d13810fce1008089034209ac26b881f136a24ec4d38ba125d616cc3bc8773135e4bfc4d889c70bc226ac2e583f3239110c623684710b6614d21bdc7e910022c12197c47308de09bc31f426b84d602242398027003611c40108025065e066c1bd874b0ee610d45e8973d0d4626fc21888010e2622be39589c08d471a6c04487730e9611cc23880490d6e1c4c4de87330e561cdc4dd89c1135e2534bf093a48863022c206c38f038a0c2c230437b86f6271a1efc73318e10dee19789b9033602243f584c513810cbe044881f09e50c6665b8a9084d70224239846d004e006c010802513520c645e8826b138e0dec4df8be507be1f7c40e973d13821c6c3a9896712664d0419789bb0e663b8c7738df70c490cbe13589bd01122f444e380211aa64cbc4d68389065e10c4ad987c5196e03221efc08903361fa498989c086f702245e889c7103e520c0cd89c10fd626e218cc9a9011211cc23783192652207c61e4319935209bc49f8319079630d4044431989b211cc2378349065e2f9a0f6c1ed191a2c720f6c6a30d522c420caccbf0b96283a053c3a7073637da047c4c9011d02261ef837b032a13cc04480270036008401287df1352271466189ad014e205441088af2e7a271c4d989bb06320edc38f89ab175a10344c3892d11521d9462d81ed1349103659d8cc128d907b63cc92390b2226d40f6810d02525d8c4d740a7811226a40ca84f3138a330c4d6840d13660c644d582a513821c5c0534bad87e22f8a206c7df1382271438b808913520efc3aa8967268213cc013801b0042009440c89c72e7a2cec4d38cb7283a26c415289ab175a103410089a4975b1d9438b83bf0eaa25a449692e724722eb44d789b525d62692661c7df004e006c0108025062626cc40c8821138e5cf44e0842b077e1c5c3aa896726822cecb4e8cc1996e269a65fc5bf0b8a1dc451f4cbd8b7e17143b88af09977165445c4cb99f623e0c3c98fa086f713cc36f83de832b13cc044837b08e611bc4d489c516b61b7c36c863f137a098c65c8cbb045626cc5ad87df032a270440a95b9138d32ee2368629137646aca939196997302244d489bd04c627145ad87df09e60dec2368821138206548d591970456182c31489ba996f16fc2e28771136d32d6574866d15c9241e126890699670a1c5054cada69e058a64dc4d90d22571434a4c838cda0a1c1fd8aaa984b199c1214be3854a26c25f0c0392b291c7638e83ac97b3320c5264bd590e62f825b5cb0d152a100455f4b49949a19b45244a918b96269a137c4d900360084012846f236e09bc35f498b96b61f7c484867115324b8c58c490994aa4b8c5344287804e006c0108025050e19b4503490788e611b461248f788e611c41b0987c918729642008a5490e7321c5ec40a796b61f7c46189b280eb472c0a680a700e91efe3a4874b1049022604484f28ddf092c39d8b4884d711cc237826a88b32dac46a40898112271221cc3952c290eb61da8d8d17b902262778b5b0db21b7c1bd84d7075a0f442ae8be301121bbc6b9829b04565bcc2a9855902e210e441384d70036009422c81fd015e1efc4fc88b1033a59eca7f47bf93822d6c3ef83bb0eaa25c449287bf1a7a101c4d247bf96b61f7c53d8a7713e616842f6445989ae177ca7f87dd0dee0df4439845915762bd43df8a9090e728645098a29193634f222ccb5b0fbe050c43985c70bd611644918ae7157225acc3b4873957a2c0454987bf8802583222ccb5b0fbe23dc48389091152248c2f58abd188e2a4a21ccb5b0fbe135c0128819040a082c3df8199116228344fe89ed131627fa1d6c37b075a10e427783cb08b11dc6238846f02a6152222cc4d9004e0ad4134931a88732d6c36f83ad10421bbc22c8819079613bc36c87df08e611bc994804906f61364013801b08721dc44399427278a0abcbda8249048e2f545788af913ba2bd453c87650a7a4c0c6574bd588e611c43a787130a961cfa439c37b16b61b641d683cb08b21dc4024802708e21bfc37b8cab10e52d9e26b81e90bc121ce5ad86df075a2084377881909de1f7c26b801b004a21cc2df85dd0bc208042a580af0b7204b44588a01141227f42cd89fa90e72d6c1d6845906f61b641e587710872206427786df08e6))) (q (ReplayFast.packedGroup 6 0xcd63f9819b10362b64150840508020fc452d8a8d1546115451d8313054a29d2150c7f30336206c56c814b131a4b744c3892d0eca48e456596310772156c4ec414ba8da2cec2df85c514361dc45664065959e0224032814b066a10d4409820f06a62b54150838f08c10d4e0248c4f0e6a1cac2b4433580ca2b3c56d84ed103e066c3f584c515ad052e0a580888543204c627819b0e56200456b414b866a0e64044406580ca2b645ad881909d9019656c8b5b0fbe022426b8adb00ca28ec15085dd159a0d4c1df8ad70e2e1d4c4b39341095a052a1dfcad315b62b3c2e284d910422b5435f869f24250d4e1508ad916b6154c56d8acf159a171456c876516b61f7c56b8823077e18445a58a7512ce10ac1a942a195b22b6c3b28b5b0fbe2b3c1508ad30aa62b5c41183bf0c222d2c53a896708564d043e18b3b0b7e1dc450d455390420cba150cadb15b22d6c56784d909ae18c42a988210a9a2b54bf886bf15961a7c150455395b22b6c5ad87df159e022456b87170ea6259c9a08b3b0297081c50d406595b22b6c3b28b5b0fbe2b3c13c83cb2b9a2b5402488210c1a2b5c38b855300ca259c9a08caf167629d434c8a1a80cb2f7429e8a8d13b2052c032455395ae1c5c5ad87df159a171486c876516b61f7c0448caf095a58d453a8a1b0d3623f2256c42d0ba25a7222cca3b15a2009c00d8255095a296a218c68b120d0d96573835795ae11dc585428d93b211dc4f0411388e631d2057c3610e6e1c4a044c1131366009c00d8021004a5cf405780890e4e201445740af815e02241b285b3136a11cc238819b0f521e8c14689af075e0d5c1f589b106c6495495f8713134e271c3a78749136e24144e04357811202bc3d187a906ad0d96057808909ae26942db8735115a066c3d1828d135e0ffc1abc36515750c661fe8a56851b022405787a30f5211cc23883610e260e5c6e1828d0a52315a146c4d71b664a22119c7730e5653e20b6c5c515e502be044801b02da02c4057811309ae009c2388021004a11bc4d9973d09e61a3446792ff13821f7c4088741046626bc146835917ba1de492a82a512ce22744d385e1135a4ae44da97810d6a26dc4d0855312c908ce0b684f30112006c05780b125fe20444e381131366233c4e087df0d1a009c01280212e7a1cdc6d987c50f6e26844da87630b865dd20b6c08902da08cc39588ad0336206c2794233804e009400d80212e7a044c4d9830b01122704402819b046626bc1b08737189e1b8c4154233822626cc4e083bb100a02245ee897325ba48c446d89a7136249544d283ff08a105b627986a3033605b4044847308de206c408880704664ca41ab81130112135c2388021051a495410c85e1152234fc4e089c7134e26d44cc89b6851b009c00d8021004a5cf44e089c713620c644d7828d17b90d5e08980891b661e7c10c824b24aa0d5a1f6cab507da29b21eac42108362ad21abc02700360084012973d1382271c4d8831913761c641ab423388b202240b6811309b2009c1198db304324954159423388b20224239846d004e006c128823306e61ccc316423382da1a8c403845904660f54013801b04a2066c04488111036044c26c84710042073449f8b670dee1e9c218962504320abc3088d3f1352053403a8aeb1ff126a65348a6d14ba284452f89998776241249fc16d0d46116411983d503360224408881b039a2d9c21886df166510c60b681cd09ae0094601819f0ee2158a1eac45902da022426c802703724b1a119c19b0112206c089873508622a4408683d5046518b6344862c846727044d589af135208cc38e4459811211cc23683e1011205b434682e1100e1a8c0cd88111036009c00d84591346095c3db87630f8a27041dd89b9127e5e5c2e189c6927f2c3c5238ae10b86422a3e2c1290861170e210896726820c643e1445981121a34170822b100e1a8c0cd8811103611cc23793292f5611645808b0515f62a4c57e83bb2f2e4b8c4b383eb12662aa46a982a514f5116604497ab08e611bc994816d0d1a0b8411582b7100e1a8c0cd88111036044c22c87792c4a2ccc15292ab04321c544e0802108e2135c2f08d3f07761d544b39341136e271c1dd84210b8a170c3e28ae30d5229da2e1c5c5120a1f1451286a9142511662e183bb08b22a545558b0f07d658bc966948a8b872a6c5908ab1075e0facb39962e88b30eec38c85c3162e2a5c55683eb08b258ba2e1c71907761e1c2f7979712ce25bc4b48973268224bc45492dd0c1e170c5449417021a24fc6018aa5292a27522e1c4630836114c22783eb13322a7c3b7941d0b861f02575c2c11fd11a8e0898aeb13661a8c4dc4b2f97de3062575c0890e5622b639389b88fe322b43f88abc937f2a7c0948aea875b2afc54583ad045608e41708a5882db044c0b6821a900f044c4d94727822626cc04488070fe626fc5fb89c68d4720144e0416d8226022426b80270036008401286a302fe05b4a9e89b3134a5cf439389af075e0ffc55d87150e6a39544da4abb804e009400d80212e7a022426b847308e2313c38989c727220c648e44727804e009400d80212e7a022426b847308e2565c39b89b5189e1c4c2ce89c727220c6476046a3965e269220ccaa9154e171455a43f3957617145644195832a294214cc01b004a1c9c4fe426b80360094a2641138226) (q (ReplayFast.packedGroup 6 0x4860328049027e092c3a588f70efe1cec0c7826d02422ac420d834593ce30dc22788d1051722fc654426d8e9623dc3b180650092092c1dd87170eaa25a449687970cce31920c7c065009204fc125819b1022052c58f83bb0eb225a44b988a925ba09b41a2818f05162aca0c7c3bb033620443a5808908e611c43bf92bf11ee1c5439c8a9d15d21ca4605818f14150d16408830b0e96022426c834515661dfc47b8a9d07fa0ffc5358a0b0d160a940548a8505c20c4c30a8a4c868b0fac1fc8431153909b603280490496066c4088b1f07761d644b992dd12d222a44b3874b08e611c42378b0d08ee2ba41368a9d0e7a4afc3898ab30f920a2c1f79597141604a41be8335872a591a145c41b089d09b61dd819b10224894535826d089e107420d8a85054a2aca136c35907760224239846f07fe0fac5058ab30efe0a94b128a8514560c4c5269329162a0e340c7c20913d104fe0248065027e2b1c4de8353178904fe55e8065158a1d040a580890f0e1c5c3fb828b157e11dcb2b8ab912ce25a44b88973115224b441d813f15420cd4bbb873d06fe296430f8121025207fc4eb96b3143230dcb27826d04fe28da09fc933157e11dc55c87f70e2e2674363847308c611c4237877f257e10ec39e8a8b076a558c52c82a514e604fca4582370c1628dc19387970f364ca44508767158232ec13386ab265d04fe5398a8b157e11e423b871716b6102ca1389f9031e286436f8429011229644fc80a915160ed41ac874106161b1c239801b08de0eb4915827926520c9c56088a104ce0e3443388bd027e0472145cabd0fee1c5c3c3874b011211cc238875312d225c4454892d10760d943bf92bf11ee1ce45458ab9076a319c4fc962514322e9c10489d6829701243a584d708e611b4238814b157a2b1414583530a2e2b1c3ef87170ea625a4454892d06ca1dfc95f88f70e722a2c55c85b50b360d14a45879b0456199c31443458112102452c834523410d9656387170a2e1f7c550836506fe10c41fc437f8ed648e4bc38ab90b22167c08c812913f10d96550876b151621cc6128a8b154211cc23688731c8a522c55c822b29990a2e0a58065158a0124044847308e22afc23b8ab9137a145c56387df2d3e595c4b48971125a20ec145873d257e2a84bbb8a59068a463430f959703fe04a4b5989d7143228dc03c8c372c9d0a2e55e804908ee2ae44de85170fbe595c4b8892512d222a45638335051653fa19aca8b154221cc3b5948b0c16090a150c42b0df9092e6148c4f137a1ccc62e847715be2014573414b809201940a58b010776092c1508adf0e361d5c4b992dd066a30a41a9c733189d0cd60cd845108a6204420e841b160629ec5548405054a2982150cb01077611cc23889bd0e7230a458192bf0e2e2aa43aa92f90899092e58083bb00922bec23b871915be26f46148ca70eaa0e2420f841d12ce288453d89331942184457692b515f9052e024814b1852201462787350e660d920a5c19b1022052c1db83bb186e0ebc5258b1f13ce2a6c11e8ab10ed60fc422888d3125a48e4573837f048e092c5349777161508f63a5847308e21dfc95f88f70e7a0d920a5c19b1022052c228923108a6107420d823d150a284c53884070efe58944f9423d833620440a5845108a6107420d823d0eb225c4492923101124dbc14594ff142e32841018566851716fc2f5423d98562a0c1528ab0829701940cd881111aa25ac3ac8b1f11ae249444d83cd162602240a58a4b04c60a2c4f382090bda167c504414b811211bc1a5919d01e612c47bb4065959e019455b84ed066a052c56b88050776066c150881115b208f446a896b169508f6013801b00420094226845124622a8c2038a1b0efe589411e42a1956e2b3c0a58ad7100a066c4138adb08422b3c56b880503360eec024808908e611b422988d512d61294565873505420d4c3a78df7231a0d141a5862508b10d4e468934111aa25ac56b8acd0b8a1b9c3aa42a187320d4a0a5cab7077e2b6c3f984210542066c40d8ad902961014200898d14b62a3496e845514760edc22943bf8092100a19ac4ed0092019419a83bf080720545d08516877f01942768335156e2b3c56b88050776066c4088ad9077e100c5a5897325ba12b450d962b0802565c54644ad80ca13b419a84ad077d154e2cf85ec895b080c044440395ae2b6455b83bb159e2014565859b094a25c44928402885732842af4403959e11c423785e90b7e50a21dfc569156e2b3c56b88050336204456c847308e20efc20083f1151a2a8c39e92be877f2b3c56b8ab7100a066c4088ad90e2e276429e897325ba0eec044847308e2583469e844f143629d420d936f154623f495f82a50e72116219ac049156e2b3c239846d15b61fcc210819b066a2b5c41383bb077e100c4ec85690e6a113c46a8fdd12d637dc29e87190c4a2b42201cacf15b6135c2018acb0a9e177456685c52391100e1dd87f3094a25cc96e962e877f2b3c56d833515ae0eec3f9804909ae11c4237835307322b2c252896725720efc6d98a8d07d62a8c92a85e1143625947e88acc877f135c013801b0042009411e85b707fe100c1f78a8d14b62a8c39b868d16650e66013801b004200945489597047a0ffc546435388e6009c00d8471004200942b487351fba1c4c3bc8aa307d60fbc54687c50479) (ReplayFast.packedGroup 6 0x8de0cd823704732eb4590837b163908de04484d708e211bc1a682070bc215241ca83a108c108c6597882b0335077e0c78b05191e28b20c7c18f1442171450f418f8b961744576415f819e11c423794290112135c2f082030ad1052e14689da815f11cc23880ae82832c643388a68827f0da420488c2824f0944314412189ae08da067c0cf09d9043e39d847308da093431540cf81120124067843510320d345ad810f06a62c7c090930115390486044881900920d4c0db84d9004e04843bf8484824302240db881916b629ac342930d25ce2932087c0cf10322d6c044820f036e043c53589e9163e2c3437889691152048454e82393192048e1068a0a824302240db8819069a136401387e30565043e04480cf036e13640139637055d033e09f818f019e10041f8810f153608f4558410f80ca063c09f80cf08020fc4203810f080a052c22284490092092c0cd88110d8e11cc236846f0242321c52a828b0efe10eca1e9625054a259c0bf8a1514de24cc441831302822f649948a9704ce048c997890f16d5048e34d8c4903be1f72090c71700ca0124125819b0e9611cc238846f02461d544b392b902421cf409495970e260df43e4833482471d2c23688f70efe5bc41268a5682431c5c03280490496066c238846f03b60a843bf96250dfa048423b859b13f65e042df896515dd04860448a5d054a29dc1898a3d048e1b7c914410f8e9611cc23889f513ee1dfc95f88f70e7a057a067c18f00ca012409f824b033620440a586c702421c8c06781230776049c5008a93021e256411898a509ae22a44968c4706e21e5c305810d15f608de39c8b40846325641dd80490e9611cc23887630ed61c4c554873915f61d54bb0823912e6298496e844f054a107453d410f87762f744818969115224b40874127827e01940a5818f0242033c09183bb0092092c3ac8971124a049c2a989f4824f0194024813f0496052c0c78121019e048c1dd875912d222a426b819b10221c8c6238371021a049c2cf859b13fa2d0439c8a03244a182c4f882430ed627dc1528d3d13e5049e115875912d224b4391819b10220124363874b08e611b423887990f361d8c3b386670e260d5c28386290e7d048e26b80490496066c40885b90e461b1c2378b0114122a6c2cf83af024658ac2278a29083a32845418af50c222c4c24b91bc82470ebc46a88d3115624b4394810f988e1e643cd876706ad033e0c781210e460194024813f04961d2c044847308e211bc09380cf15360d641d7810f15621dfc95f87391616048c22788d511a222ac6239225046e29a452582a5265258945418b13041228a41c689e682471dfc09f841f2c4a28a2087c3af08361dac0878b0b02461e5c3058c471152234c2274123875e260496e844e821f106c024847308da11c439c87132de208ac62388a9107a234c4c083452f0e279c2c881230a69033e0c781210e460194024813f04960eec3aa8127031e04843918065009204fc125874b08e611b4238896912e622a449692dd019e1ce495f87130ec65bc43cc822b0b22311c29a8a890246106c1a289d2819f25cc96e8969125a25bc497813f0776049c283818f02421c8c03280490496066c408814b01120dfc1c480cf152a043c3cb86ed0ed6183c544836506e629541878a6f26de23f4b158a14821f182c339890906ca09b454440cf8b2a16444b4892d11520eec185808908da11c462383710456043429a86f7021e559ca4788dd019e199c15e922714c5033e4cf803f0336204404484d908e6118c23787970ece1dac45a8aab019e1a5c5318373061e4ca453e8b07166e125406b901e819f0adc067410f88da11c44b488a907760dc408685350dee311c01f892d03362044239846308de352c912860b04621e5c3b3876b0732033c4cd8a3526522ab41c28497092a126455388ff0a9e20e408789d4870b25cc96e896712660e14b6f43998462182c01f84d908e611bc34b8373265229948fb899708c6125c24a849914be22ec419854f021e273a067c089004211bc05482a52c4a033c80691bf20ee34f4aaa4389925a22a40d0808915f62a4c9128c4714c2182c05487970ed25a3c806437f925a22a439180490496066c40886c70f321e6cbc3876706ae22146238673151224241b2c2a51a7a29ba1abd5cb25265012145c8a31535049e04482090ad104860c78065009204fc1258121024e0a2c0ed835715ce0eec38b875512ce25cc45f92dd07ba0a843bf836486af01941ab871b07761d544b3896912e622fc49692dd07ba48e4150876306cb5894b1586fc85432a9423b8aaa85171d2c23984710e7a04a495f871302321d8c2c8828b0776318a145c12902321644585871f0f320a2c4bc41278242063c0328049027e092c0cd881109ae16e41508b01141208f455883571616167c20d8ae70e3e5e1c093898113ce4b741a2cc37089d0a860328049027e092c0cd88110242063c1dd87170eaa25cc96e82a1114e01243a5847308e24afc389876306890a861dd84d70b720194093962b0541057e4fe8477140504860c78065009204fc125819b10221d2c26b83cd11ee1d8c3e4877f024216e41a2815e824f049c08c4345868a09b455443458e2e0eec3ac8969125a1e642cf89f704db106cb10415f96022824558859f08360d145898471004234fc57a849702bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b40cc88b1053227b45008a0d0706282a05ac08900360094089808509d603d41b08737189e08c498380b5041e033e106812c816b0224089808509d603d439b8361189e08c4bae80cf0472006c01380b504aa0adc25785070a965b3426b85dd011203b410381df205502d607a808902260214275873706c2313c118816d04de033c26484d7003611bcbd58335068e4bac2a580b50bba0384103825081eb044c04284c902da022427580cf04ce0c3c07a8231065226f207ac735011211b400d8813068e0f2c14d834500a20e9c1bf80f4861f044c04282670e6a022427580cf0472009c00d8257011a0dcc1878c4f06b208c2133c113011202140b680cf04721324013801b04ce0cd412b808d06e60d661a080ed24550cd6409808909ae11c423783470872083c2b1820720250ca61c7839b038a0c2c14f430f8226021426480cf08de071475c8edb28ee3792133c089022602142758231019e05b411c84c908da006c07b8267189e0e3c1cd81c500a20a7c5c98a472a4e3b6a133c7a90e2a022427584c9046203b407b833501c208e43ef8027003611c423783590456268c12c842f04ce158c187854903fe16fc3e5842319320dc419481391452285450e81170e390dc64eb89e113c627441b2c3170da50d6614d808d05c20dca19ac23900360e7421c8c4f13460e12194cc3706522a4c6268ade865317ac491896b10e260d40b08ae7022e2a6a133c08909ae006c01280f7040608241708199026608aca1e88b1141227e44fa833525c505b6067816d0f6908e6239846d0db505b60898089010a13ac0cd8239019e11cc238816d06b24afa0b6c0890226021427580cf033608e43a58773015e2cbc21a80890f624f3439a89a3205a099c1c4808c822713141c6872b019e1e5408983290fbe206c2768bf30aae15442ae832f02da0d945648b1d156a2be458b89eb07aa0fac1f6835b027a2a7cbd58a51063a344a1b2c26f065e1d0c1b2837115522b7c57d8aed15fa109c3b784f70e4a1a7c1c389890f810dc626b85dd01120dc40ef84190b8a0fcc1f781ff13fd0dc6909869f155a40e42f543658e862bfc5578b0915ca27945798b1106b61dbc39285ef027a1714928416d89ae177413791cb231a47240b686cb23990d4e56183ef155d05b657f816d16390ca6067819b02261e541c680890fe2520c31b832901da009c00d84d924560aca194c0cf0f6a006c012981109950a3665e8afc832b155c276411381ee0222067c113051a06540cd81130ee61d2c057808909b2135c2398025019e13ac5978435081a26f4a2180ed01ee0834107820708c209ac0cc8423116228044008a08832b044c3b9874b015e11cc238881110261e9c0538df709da4afc0e284c900360c2c1c7829f1d2e0c6434796f5172628d451b83eb1465044e00d81130dbe1e8427680a706a61d2440e838d06ca02bc1c781c5061613242ab85510aba4d649a983712dea2e4c5218a35147e28dc5198a3d139a06541f5832886a7044c36f823109da12bc3d5808908da006c1a98df701da0834c578bb086a708c404484d70e9e4e4476b820703bd0d160438347053d044e044819b068a0df408943458336009c00d834509da1a34344948325ae59641214345811213ac26287f084a3077c128426786a6022426c802704ce0d121c6c3630ef20d921c4c22b06a65d741b94385a456090a1bfc08927b61e8c0cd837d89d608e21bdc397074611821b8c73308e611b4013801b0c4a18ac347954686cb1d2439593da86332f04550831915110d6639a808909ae066c3da8b2f041a16da1a9c47308da60b21a2c089003602a49154335866a27d41f78a88866b0ffc1f589f6861f11c42378563042a054c71985488543301c584428d8e56203c2dd428b89ae1f242ee426d96362b1c18e8a4c84cf0cac15a413f84ce2b1c09f8a8a84cf099c54e83fd14d5099e20288c282bf11b400d8471004a156c4e2408588e611b40af808507be044c0af80cf011211cc23696a7104e4a84107856884970ffc394416393de27e418e8a0681eb02241068a0e810b044c067882302c6044c0af847308da1ccc31280852cda37da042c46d08e6057c399862b0c4a058c0328027003600842378397010a551c95e824a810b0e9c1cb874f01ea022414f80850acd03d6089830b038a058c26c82670d2a37dc032808908de03d41254267819e057c089826702c6049e632812684cf0224239846d068e1b6c412412788da009c00d812682c7057c239846d07c2033c41181128283050458f4113819e066c11c815f019e058c399811282bf0224079815e84a347d49099211234e424481582c3047b0ba411bc0392aa9057e2768089019e057c0cd87ed046e083c2b3415f8112012411e806502be033c239846f04964c643d18827041a3032125cebd096237a211ec06502be033c044846f047a12c427686c71f42092c36c86df0dc63ecc7d88f770c965784a18937d127a3c3492080d7246e3c9a125cde900921364239802708e2058c39a871304961de434682b2847b11bc7cc806502be033c2768089047a0d343718c1c847b0224013801b04a21b7c0cd81630fda1cd4346820d187208f4507425188de46748f880890d8e00cc8fb824b0db247e432595e1286258fc49e901d2482035ca54908484971ed40b1424386e6023211ec2552eb9) (ReplayFast.packedGroup 6 0x29341368b151566098c62f41db812200e4685809f10a6212c4658725012e02d405d851709ae00840488065184e16d426c81190d22118c0ed8edd243248449038ed92a3256620edc72508e611bc31f80b50176145c26b80210122019461385b509b2046434880f10c0a076c07a8ec71d86463c57941db816a00845a480f10e4a025c05d84630a121e4cabe826d16362c54bee91a70cd256620cfc46f016a02ec28b84d7004202440328c270b6a136408c8691239647248e191bf201a47342b680970072306c04f415f816a02ec28b8021012201946138ae915722a94be283f12019052e05a80bb0a2e0084012801b271220b2048c021010b12bc2764021816a02ec28b8473003600842378085029605640af81db0aae1534032969f012218fc0ee819f15da290c9828afc83bb006c010809108de29345fa8af7259e2c520cfc0b5017602141df81db02be052c0ac851708e6006c010846f0aae1534032969f012218fc0cf822109960772110c46f14a22be49828b16833f076c042819f0442141c0af80bb077e0464013801b0252095c0ee8a51161e5a244df41dd804e057c00d811904ae11cc23780b50176145c04281db0aae5a7c31f84d7077e15342ee806503ba093451b968915150936013815f0036046412b95270e3e02d405d85170dc61b7c0a58089077259f4b62813e84430124042874903b61cbc9ed8763029602d405d83bf165227e4506854d021a0ee44ff813d0b8a31120cfc08503b602d426b846f0342167c2dc8557033e01920edc0b50176145c26b85b502be052c0ac81190112006c010846f09d61b7c03280910a5a076c0cf859b147a01e465c415f8296056405a80bb010a0efc04484d708de0d2c0af85b5024601940cf81250ac2022426b847108de131c0ff84392025067e8f884c709623e820afc0b50176145c04284d7077e15342ee85572d4e0194397847308de4ca408c8089033e2c8c5878b1715f2125c8fb91f52a4e19cc0ef81ff14da16e4123815e833f02d404280490e921cbc9ed87630a9a11cc23793290176145c3ef819f15822bf457884210b8a260c3e1419f816a02ec28b808509ae0efc2a685dd09b201243a4872f27b61e142ab969f00ca02241a5846f033e077c47e822123f21aa453c85c514f5088605d8085077e0224258849714f203cc110419f811211bc90991f50d5212c424b8fa914f20374ab7414b816a02ec28b8085077e022426b847308de13ac36c80650c7e052c2ad89df13d6278c2a685dd033e2772110c4d70bba11cc237863f1f663ea4354828d03bd052e239846f016a02ec28b86d90c7e02242758065010a0efc08c84d712aa052c0ed85550bba077423b8add033e2b8a0eec46f15de2c1c0cfc4970b8a47d20cecae5063a2ae20cac0bb016a2f5208cc0b50176145c08c8339105a046419c8085810a048e27580888233022409184eb023202d405d882d0a2d058e26c8695024d0466091855d016a02ec28b875b17e612bc08c84d70b6a180c04484d908e611c401284eb0cfe630c414866f05be093495f8163030308840ff819e82c7009400d81310176135c0ce8299116207740b18d0b1f91048e05a80bb0a2e11cc23680850eb65a9c312411988da11cc95080b50176145cb5386df184d02ee044812316b602ec41084eb010902ee044820d017613b42ac80b502462d6c0ca882309b211cc013801b08e2009408c873902424afc095826b2b8a0aca08cc4d7016a16e405d84ed0ab2152c0918b5b032a208c26c869103022d6c3ef91cb050e27fc50489c90e2e14f44b8883b065250f44fb83f7023227d2194c08909ae009419442878112135c01282870653081c0cc4287a3960fec04484d7287a2a9c55482070b3e177c50b85c72405060605d84ed0ab2152c05a812316b60654411808909ae00940cd8287040e0664a1e83290cda2bfc5798aaf144e04f43b583fb0b8e0602194c28715f62c245858aab19060dba187c20d011106562ab80ba824702ec05a8123163e065405a83cf01120d344108cac824702243a8808509d61d4404280bb016a022426b8c010ab227a41e08759024608342dc4123816a02ec3a880850ab227a42a58af712e220ec0918a9d023304640868c08824702d43a880850176152c57b855913d204f4600808902460f04634424393fa077605689c9022e27d20dbc0ad2b8a066c08a8cb515c1066e4f2866d13c105b623697510c52090a092c12515d2282c2ce8b02824b256461089fc82274684365920881eb468490486cb240d02ee044820d09ae009410381990036083c09680b50b6a044c07a8443024a094445882990af624ec9ef8a0b13922824902859b033604e4bba88190176281c28c8c6514050496044820d09ae00941038199287a006c107812d102e132c09281dc822703d405a81132e76136405a80f509ae02240b681b70d22083401282070332006c107812d0b6a110c600819b08ba571412888b127be099e4e4813901750946076808883bb135c01281990b6a2ba45058ab3160628ac97e8a9c82db022410684d7004a081c0cc801b041e04b42da84d90d2a1a5c40c943d110e066c0ee857b15d227a45598b031456045497d4113811213641a683410d2902ee50489c913fa02ec4fa40cf8112006c01280cf099503d605a84d70b6a022426b801b004a03b4107820d040e)) (q (ReplayFast.packedGroup 6 0x2ec26c8133021e1a42099c0bb06c20084045846d046a04ca05dc13302c602ec010808b0112076c0cf8df7041a61aa0b1c1dd011213ac05d80210112022c106882c8267050412640bb8176077400d802502661564095412189b21cd439c8690815b02b412140bb82820774010808b08da478c7538eab1bee048405d91d50ab20492090c14108da00848f18ea701163aac6fb81dd0112136427581210d2105060ee808909d608c433381410042135c239846d02c608e43148c65254208ac12485b514d631bc4c541638462199c11c823102c600840458089105a199c483820f0331048601084d708da006c01285b9025604840f641998112008404587df09ae11b400d802501da081c106819902561fe4090826713d908c631880210116022426c846d046209ac3638245048e46d4134882d0d96479436082a504a208ac125820d19050946185866704a20b82123c2470d8e0914044833d1af20772123c6c7048a091c04480210116135c236801b004a20b4187820f025603b410381990ff232ca135c02101161f7c0ed8b1916121c642f7826b0c26247cc37426b8462076c58d82450cce008404484d708da08ac135830b05c202a48da87930b724752135c23103b609a612280210116022423682f3232d092e010808b0fbe2c7c5868a4d0e3209aa118c02108da46d412582690cce18c40ee80210116022426c846d09d62c2411888130d7e4792118c5ef16321c6414c814114ce008404587df01122b0c11883bb0ee65e5c057896712de2a64499892f07fe25343098a07149208ac914424b83b609a433381410c62008404587df08da2c645848a670bde1c641258a491d4e5df44b7892f0c2608ac150975d0e6e313c118424b8e321a6c010808b0fbe022426c97ab15320ed45ee896f12d225cc49788a925ba184c1159229140e0a340cd987517a226f4561824b15c90a360ee8089010e008404587df052e0a9447e8353158658ac51342698cce008423686c704d21b2c34f86a1232e0224013801b06620cac1a0833d14fa2a1c1468a310ee602bc4958a6e866305040448a6d14a61d2c3b98331015e05b2134c6c70cce18c4010808b011213642368299033e479413787c70d821f2c4de80af04d20cc4195816c84d309a4194816c84d30774044847108de021c1348439253e2202194c01b04a248aa16fc32b232d0a6601084d908da5b1c758428d804261ac04542878582455a136c2c71a0909360108c108283050415b824d04b909aebbe85ef1fea184a12ec021011211b48f191b505820b2c8cb80ef202d0936010808b09b241120a0c1db049a08e415b802101161f7c044846d04ba1bbc8f18629028208ac4168c9d068e19c48cb8a9d05824b8a12ec24d056e049a126c2b70042022c26c846d03b61a5475382359d5637da110c021011611b47428e871bed07b609291d483bb13b40edc0210116022423686df0db21b8c26380e101da478c8f291971f1a41f45ef90168177135c2dc80bb205906de0108ca4833f00842368ea6833b1d3c5df419b83da2a040f68a7f150d057e34f91e4829709148e54119804211b48ed40b5804202d404540bb8042022c23684710e6a14d43d193da816b1f1c1374065833627a2010c0890042019405a808709d902d601084ed00ca008405a80bb0a2e022426c842f105a155c2a8815f032a067408c86c10b36052a08cc021023202d405d85170fbe2b1c58d8b0d162a0d94542419d8042046405a80bb0a2e1f7c5708ae515722b8c1b28a768297052c05a80bb0a2e0084416855709ae16d4904414b8112019401080b50176145c4168195085e155c2a8815f08e620a4238875b257e157426b85b502321f7c0ce81b70b36067c122819b02960cf41dc9359022617b412e8af301222abc4948747027a0d6c45e41b795ca2b8c3508a76833b008405a819d1635067e05a80bb0a2e0084416855709ae16d426c81190d22481a0cecb150d422a120cac3313095057e23980bb016a008428b882908e220b43ad92bf02321f7c57d8aff157a2c0c57e8adf15da2aa438f866d0e8a17bc27b835b0ed60fc4ac5414b8042046405d8ac30cda2afa048c47308e2108420d8b1d257e2aba032c14b016a02ec28b8021105a1d6c41484d70122019461385b50f7e06540af87c727b607147628e250a2206720cac0b50176145c26b80210122019461385b509b204643488a49149a290c5238a3d0cda166c903415f88e611bc31f80bb016a008428b882908e220b43ad92bf012201942ae811902be2c444f18ac1162a2c1c556831d077a23620afc14b0122019401080b50176145c416855d09ae309c2da84d902321a44044815f032a067c9038245015206dc26580ac836f008408c80b51965067e1318021023202ec05a8089024a144405489db15c22ba452e819d048a0ef42f7871f046a58020cac4d9023202d40108691011243e48768245015204920afc0bb016a008428b8829105a1d6c3df846d09ae02440328c270b6a052c5d893db0f9211cc23892bf0ebe157426c81190d22132c0ca816d12a6435c8e581b7033d052e23980bb016a008428b882908e220b43ad92bf012201942a8855d09ae309c2da84d902321a443df87df0112009c00d802508de0434096935303424f6c3b187c90f8e18fc0a5822b04aa02a40af819f03b640cc8128793158e) (q (ReplayFast.packedGroup 6 0x57221afc78b0a6e37242e8850710121d442b2435d836a4632143c2c9229d0946128821a84db09b4143435b84da0b047af4359908230ba1a9c65d26310d360d291ca869757e4b6a434786da02321a2c3810a561ceca80434187220de219ec0d320c90ce684680db1f410cd611181248663196c963432f859e0d520a5c06102950cae43b918c865321dc8e5432189f20c66a5c935130050c3e16b865b151e4612179c1bb27dd0b7e46e950885430af415c91ca85334eec046429785a60232146c58702d90a2e2b594a284df143cac4426b8b0606da134c6610331099e300944a84bb0adc4a0425187860de2126c1b7032a13f2125c7450e8e126a123c5071b910916b64939084870ae41b6878f082d08e604d95de846b073c17194a08463066c2c7401b80363682110c01b20e9083e00d880a840f006c6be41ed8036535a0aac01b02a9077e00d95788203006c08041dd80363d4a0edc01b2b3506de00d93ac833f006cab9419b803659320ccc01b2c35065600d95a6831f006c9334185803649ca0c0c01b26b905b600d84dc8053006c0144163a6fe0c84425415f803662aa0a5d5d72a2505066068c530f464c642db413f8cc2288a099d2ab0ad1049eb6782b2824b196c6744123834a331a090c44b064d04660da944e821f06e4bc740cf8cb60ad2062c35d06be20ba05dc1d709ce06acabd40b581265c0c9f88047245a153c25d40af80661202056c64b0d96215a054c01b2866516c3ec40a7806a36a405240918c0616a4045c5070911022600d84dd27f64e44a2e4087aef20ad2032c4b7095222dc25340278a4250e2012c4bd200900861578d032a91006e0ee8123004e1c54010846d0036199c5f98065065e09bc0128b09161e057c583402580ca0094010810f04de0cbc00d808908da4794043819b0d960b7a012c0270e2a077405d801b0cce2fcc2ab802480cb009c38a81dd0176006c3338bf30042022c40b880f184e00960138025161a1c945744025804e1c84054401b804e1c5405d874903ba0084045801b00ca029c40b85570aba1544048828b27b60d8401240918042006c03284d908da02448ee40a98e3e2b82053c01b00ca02ec0ee80210116022426b846d0aae15442da88290bba04cc8e9406581761d240ee80210116135c236880f0aa217747508df723b9006e05d80210116019400d880f04dd006e03280270e2a02ec3a4802109b211b400d86911d5a02d49ed406581761d24010808b09b211b403291e91d5e37dc048c01b0d210196044806501760084045810f101e11cc237863f03360cac0ee846d0aa2077c21e80c50612029c8f140658036008426c846d0121006e05d80a9004e1c540ee8bf300ca008404585570ebe326c00d40a981760084045881d015d021e01380bb03ba1c942ab8ae48037006c1878024804f02ec010808b08da009c043880f103a206c5648ac3065e09bc0af8ac0810f02ec0ee808900ca021c2ab80cf041a006a043c027158e02ec0ee802109ae11b42ab85b515724b6455e4065817615740ee4027804e0edc1dc83af010e02ec0ee80650aba2732032c0bb03ba008426c846d02461574337806501231a448f1408781760774087855d139a5eac4e94027804211b475380ad021e008404580bb071a1d240ee808909b2009c6fb85510122021c054409181760084045880f09ae177440d826f065e110c057808908da11bc75491d11d4a478c8f291db03360cac8cb83290d960242087c0bb071a0612057c0bb0e560e343a4802101162fcc3d082210d1e02bc18c40ad83b6043c056409186c202ec3a4873127b61d8c588809115e618d431985392b21043e1b080bb0e921cc49ed876308860774010808b09ae11cc236847108de155c2a885b510520a2c05a92bf0c7e043c3a391d11d4a47948ea91db09c2049429c853b0342046457e8aa90c6a18ccc24411988de008423691d103ba02242e384c901da03847c6901720fa016c016957a821f135c2da802108da2bdc56e92d915d902b622180bb03ba0084045808909d6155c2ae875b004902a60ca82b4804b11cc2388021011620a495f84d9004a1a5409f8bf30295009600d802509ae022405481808037009400d813109ae16d4010846d015902ee05d811903ba0084045808909d620b205dc119021e02ec11081211582049c1b08363152e0fac55641278176048457e810f0042022c3d384d708da37dc627874f27222c5c57885c51d4504860878021024e022a08cc10f0042022c08c8121024f1d3409341218042022c08c881301762c5c0878121024f067c6fb41218042022426b846d0e9e4e447518207031d046608c810f0042022c40c874b0112135c239846d08de3a9c093863f0f8e4f6c09085b523aa04ce1068124824f043c010808b0232206409380bb01122c5454b81b70816083450241278786326a08cc1dd0042022c04484eb1045043e0ee808909d6043a056c0ad024a4372087c10f0042022c239846d08de04cc093824d02323aac0b682450c7e0cbc3e380ae826711cc2379329023302ec087825d14c9043e0ee84c9021e0084044846d01da405a087c02108da11bc8e882b7021e11b40108f8c821f077405d84af0042022c26b846d00b64e5442588e9093e5c2425084df0a6e0464a6e91e481770084236814123c604cc0ee808909b2630c0ee808909d6) (ReplayFast.packedGroup 6 0x48f489a471d82f64f2a310c591118a5d9a1c6c6592a860e3212ac0532566188416a8223193209521d1c3a309711c6e02b80bc81ff196c07f46fd8f021bf238cc70729850abe11482ae8e2f538ca51471585a2196c02986212566457c1999474897312e4b5188b729750d7e1af85d287470e8c25c8e908e07412495490588b770b2c2dd43a3897218f42a194bb08a218ecafc83a32f290eb6311861b0a3a0eb237fc07108d91bf63c1816c8def1e4c30595cb0dea239426994f08deb59acae5443583ae10d21bec1b5057e028c4298851128a49dc1be448f8f26214c428894524ee626ca18437d836a605c247837c8de310b4147414f93260f940a746ef8f1a1e3c8d1463f859218fa376c2bf0586472a1e1c3812e960de41e186f71de108b61618b46817303ec04d811f030e08b405c88388dcf0b0c21680a08db74de4413442d90a610b442545358dea1c0c29a8c5684f7112c13d46d3857e508c05146bf857e00d40d797368d6b0f5c20146ab8872472a354c78d23191a8e0d8878b292e191c42884d3106d18fe305863e8d4336a4bec954a8d3f0f5c1dd469d8ada5c321d8c3b10e6a1dd234cd2b30d1f272cb9a46858ae603eca6d8e890b52047408f8d4307662304438964e886b06acb118003086911e6254862f08f119fe2338614846b138c11a4671afd24fd223dc66108f64e0a337c0372dfd19b67de8c052365197632e91b30352449a32ec1b517d9143e287952e8c7f2e147df4639af624e82216c8a5129e490421646379866172c61d428f858657720b5c28f02d5156e2bb81d70ab518d6a85884b2a290d5e32583568c5b2fe418a82368c3315a430c85668c5717c448b95088aab11942aa94a88c3f06cc217461989f6055230ac555246d184eb968f7c8b9f173c26e46118372084a307c84b10a231ac93b860d8cd65e822fac05905060a8462445cfa442173c77c45ed811a43b41b691c281a701bc02680d327a64a74943963b243e0a9c0f582a30217042c0b645e987260c222e1d5451e1915960da85648b7706d4b7781188b3f1bec8c0459583364aaa2c2c31d082d128601184a08af7144c41f4565b02e0df430193608abb039c8e4442d85861b2c32582e909d2343c49b9269244248dc77c97310d5e098cb72805d085a53da004c009036d156e77c855590c20a72248c7b72556188c24844478fbe111a2a8ce8d1d7d1406bc287d508e71df40b644479b4a5fd4984850108e50a06879927f1a7509ee15f855083b30ba436684e50f7a010c15d972b2f6e08dc429884b050209ec452894f24820c941d286b11df2111c3a285f50c720764a7b45538ef24bd22a8d4231f7d0a4e14993948a9f45b48dc853da1e649e41b7453b812e490445a869d267d14ce0da878f17a514b68ea98bb225514662a084a68a2f196c16a86948a1f4acc281c9cb2b6514063ed87d507221bdc99044998a0212645d187eb174914065cf8b9b0fd22e62201c2bf08050eee16083ba8857106421543dfaf160f7a136c30b04d90cd616a833489fb55147d940898afa022225dc709097512b604d84ac8943005c250449589b61252093c4db024d074e1cd81d2871f18641c744dd81323baa26cc0492d01135ec179704898300fc67d44bb8dfe32aa256c465298d12963a28956874b1b3464f429d81320a720e9c3a503a507ee0f681fa894314040aac1550a9105ae0348401098218f40b5449d8b0a2f0a24dc63d092f3a4424b4253a5ae1d841294107820e3f9c6d490b0893320043f78ba8892f5604ae383aa892b1e0c70c445588aa473a242cfd517ae3f4c0d9902488f3053c01444739b1e11cc6d388031b2511ce3fe87fb0fea3642238d42f18263482220c441015111be01c8e5285db0bb41f1c3e30f3a3252236c04f02065274a3c44639b2a14cc6d387e71b2110063a78e3087e32de45c383f108022dda12cc22305aa096222cced1202a447c0d591c2885346848019197085241aa22ad8871fb206cc814445383fe178a228c1f30fa6178a226c7ff07e2473a224d1b523aa06cc870443dabd662e221dc0592a5510e60d9825e886b001cabd4431857e0f6a217c511179510ae85982bf216910a688991a7084f06ac211d5eb2cb9108620c905f057e417220ec419229e0afc8ad441b8832453415f9158881b0db40d7840c88330b1415d918c881b127408f42438366112c3c793cf119a090a205c4df169d102601a9872880f6244aac81710a521eacb3a426faf8a5634685826f29c10e165fc82f9070a212a202c1e5021d100e0da96f887ff143428a8948822b0454b704117822e2f1a1fec7090dee14d21fdc10300510fe6ba482de87e756ec8c6410b8052140c08543efaa8a400a1f6c39f25a24c3a1f5c3d527290f8690b92a922850f7e79a81b51e750f5616582c323190f36c158f7887830afc7c043bf835e46321ddc78d28350ede0da91ca876b47540da91b4875f06d40d881ab2392494c86843ad832a1c4a1d1d4ed0fa2312a1cec573301d0e1e1c38fe287331a5c21b87ad061256cc1c98172851b1964146438f8cae5faa1c6d5ad09110c862948b2706410e263018be880431ccc0104387a5523f4a1c2d2411d350e0e07d814a86ff05ec0b4944686fb1e4cc4d937c86e715fc2da4371909659821b7c1b504bd0d9633093e086c30874067423580c24904474925b046a)))) (q (q (ReplayFast.packedGroup 6 0x3e6420084c71e7d10060b584c708023ea441b86611f421444315950911ba238cba492770db218fe6e491ce880305ac31f84c7106e00f413580ed03924e5c00484ef09e616bc9e18bb505361b1c15b952716722d5423f83f311ca06944a284010ce120de25798dc903b09ac7aa46a18ae62e4231fc4c718ee3c32307c08528b1113625797488827372423b94ce876306c428895670ada183a106cd9b0762368a0c0c793082501a62638f8d098e3ec40c0820d098e01a42268f3f2a4e18fc16496d88c7f3d7441b8f62889b03c40c0420d898e01a40c0820d1f1e3cdc7b0809305923e2caaf881c841b131c0c0820d1e82024c3508faa841b131c0c080690c523cfcb6e809d097a13b436e95270d8e5a7c41d82c90c7e5864ace81a1037a0834425896d05c2100491f84d31a8e35042269488907712f427686dd01263d747b282c32abe09ac7a348378a2208b20c0c14f02d7131c7864069ac8205ac0348f8d03023ec2350c4bd0d4209ac7d1856d2e26179cb4f8fb88d431a847ab4181897a3ddc0c080932d3e3e8479f8813858614447da860d8d9e1a8a0c0cf3f1f523ddc7e0885124ee212c232818110263e82200cf5b0f1a3d2a0c0c1b10a22559c3068d368127024c2cc416b80d23c340a7c0ed2db9024e2be81812b0901a6049854700d210040228599009205ac3308301029e4e0216dc1b905b6051c2a94833a52e0c3a1f6c1db205d0d8e36b865507d9065ea718363032d0fb65e783ed015120b62758b9c90575a7c7da482989c6119c04c88b50c925d22412c79305961e149ba885109a649dc08c482398fa023240fc03501f603aca62882e903b09ac7a64819a32e3e348ed80592742212c920951304d644aa40bd0f512be42aa409c26b1eaa3ea431a8f82901f542ca82480b8b0605b2404c6e1132908c6118816c837f0b4c11193bb036e06fc093480786160f541608f02827f1b6409f48058b125162401c661192d12460cd8490900300c40178fc689af5e7c4239734851b0a3432d84d7183e634cbf947fd91f6173a3fdc6c716891fd6c4491e68fe33a44a7185208fdf538c8a447eda92251023f4c8dd2dc10c3e076865b05ae2a3c94380b32f3e0acc0dd8847061e509a287c039016e4acc28782e30c064ceca9d45538dc238ec2f985530a2d1f6e15f85fe8bd3196c16a8e3b2566088cab884370bd11f668e4988523c11e663cc80351e6d1f4630595cb058e5ffa3e5c0e70f265a623cac2e90c961b2c91086792e620c94b18934328d91dc632d8195031e1c2a3b7c64b2fa91a1675487948173069c342403b807602e22e7c4e90b9d12460298490881b0b14206403f807e1dba0b3d8b102cd1cd60bf87348def0b1c37b418db1260632385c2d52c8512ee38584ba83a70e4c0e9440d806a103226ec4e909b9185623386150ad61dc23d7c19b0f5d051e07b86e3028d1f1631883a48f871b7c27947518dbe13d207ac4af2b9900deb56869b01ea1d4401b87c123420aecb8f47c19ee63e8c6ec8dd70dcd1d468bb914f1cba396c3a88f628f7f47bc9e48f9e8f534e54a4b8f308f4f119c27480990ae606acc5d87a3a9c2212c92088b50d4a4cfa3cfd3dd29511e769ee92368f373dc47cd8dd51ba61b9a3cccf6f1b9a37443738f8e8eff615c47546f1adb6214c425894f248213a491085cf1df21eec3bf86f08f2f551464247959d4a1b9c8f14785859602923c0c03100b20a0ca9b473d87021cdc39e88948eff073c9d54775838a37ea3b9c22318b11bbe8c991a3231a1bbc10b43578d960d5a1e2c3c50bbd1736a54885f129e15542e692208ee31b2c32582e900c248dcb85885b0f7623b463085dc8edf182c163960e84bb1b243c6986d04ba2032290d3f92291009e024852103fe009a290c0492756148440897ba8a47071ca1c852301111db6371978c8ed756dc1f493aa878b0f142ee45ef86ee1c4a265c7250bdd051e22f814687e3132c1f84767816e020a377d18d0dde46ba3b0c5830ec11d960eb94ee8ec70b1c28881b30ded120eb4b91ce8753120c1d442bd857a0b048b04761838616e23adc5272fcd1ce639c82208de3377c7928ddd0de23cf22e7d2410b9d1d6617187548eaf088c16981b7033e049a3aac6612e011d4e62096de8ea310b49d0430fade20c3a1aac3551e1505ce11182d50cb61a5c3d681728e9b5d1c2da45e98bd2551a3a3d21321f6048c89f4745909a1bb49ca46e99a220012219c259011904b60e18583171e56fa011c1c7256214a40b88607009e04b410992d3004610cc0fd416783ca043c0dc83e502cd1afe15d8f5e86ab3bf47818eff06aa5ae2358c44b0d7d0c6e32d801f00e60accab6979e84b338ec9598185086e54b2113c2d51c764acca978259044e10dc6a2431186220c6c374933e8bdf1d0cb7188b90d621abc3b685ef29f51d0e3a187450d651d06ad194628e374a642a1871a824b03fc09287332a911cfe78580f11f551cee0d48f5486ab39b477f81a51df90d460788fb0842f0b1cbe5414786aa57a4c358351028e085a39acd19035606b4781473181063c32397c1c702e25c5a395d1130656432a080c04f256609641ba81008ce3549c33e42f785ee5912103c1c927ee4e6439a857d03324e4433882068e53150c05e4727ac82549a204c2cb08111c8e018802f21710bbea3a82ef28f51c86163986c8e3f) (q (ReplayFast.packedGroup 6 0x46d49c186d902320f941f386c10b8e04cc31884a323a10ca603b881884c347448ea974906e10516009934d028a087c07693572786465c8ea91e7236a090c046421f8026405a0a2c069002609ac89581232369024eb4b912e8027004c87c8145002601a410f8261294e481c130821f01262d848fb4261843e098481980ed00660164903950911ce212403e81592bee0c4e194913c84c340ccbc68049040d087e2328059013212bc106863d31ba3b7c76d85430126584c94c903308a2481c6d4913d093657e428896612ace03ec71685671096213c30183c910d236c49b2808c828b004c87c801300d205148199211247a087ca5392071dbe3b6c1a9913c843f48f4232820d1dbe3b6c89e8353240e14442b696612d22212c2f392411a6e486ca9d86490db20b8c36086c30c7619043e38132828b484427380ed0066053c1068145240e542440b88df227a06ecbd7414581da13cc36e8049029e083401983b109ce3b7c8d583532a8a051489e420d896247da0e8c4b109ce00cc02c88e511ba239c48e924111d22124bc8925b2aca5aec2e385d1062a0c4c4064013802607440348033041a03c410f90e7097a150c04996131d2218f422890ed21965b6c71290ab10a257e42b981ab24ee5e54b4f8507293643f210fc03309c612c486596db0586388c713838483a30744078801300d201dc10f85112ace529c01d86032a4e12bcb4f82610a864a6431e8e9108a2005400f807100a20eacafc8e2d0ace0f2412b4261a33a18348fd421f83a203c400980690066016410f84bd0a86024c94c863d1d22114476291a12b0257e4b6d8e2d2f2a159c429884f2b860f2444988451b6220ea10fc0f104d247c40a191a083a3004c03481d1043e12f42a192990c7a584c748814f08a216447f18e030ae6069cac095f91c5a15842b395c30ebe0f2481b8db10f1604d4217421f82b6542446e88e311d249dc10f8c7701da4d5c3778511233a46bcab2878b0a6e59ec3509112843f00ec80e41d183a2024c0a7902483ab1b74b5b41d182b6074463b978d01da0124377820723410746134902482b712bc25898dd203902f630486050add00ee258950911ba23a4ab2853709c6092c473884911c621ac019805901321194062923f248214442df94592b92491461796bb02b602f42b581d503a209840ae80fb034e193401d888f043e53ca0add5c9248a55dc0ad96ba8027004c87a801306ca01a4019805909ce083404e90ed017603c486596db0586388c7148e271c4a42ac42888ef24ee0b8c5eb93832aea5a5c1f283e7096243f409990e6841b4d348658fd3029e03b49e18bff21cd004e1b2846500d20164106835924021444b3095670362004c42886090c0a49dc76a8727234e18342b78793239115be2d585a90bd615c42b795b48e4f480439395668c1b0b0c3064359841a01a49a6902b01da13bc25786ef234d0b7e8ae8358841b0d94034803300b2139c106923d299603c48d096db0586050c7628ec92266214c42788ef23e2224c465884505c620eca088bd723860f5c1f283e70776482c099c6d9097a18f4099420d86ca01a410682df0a2203b49ab84ef095e542431588e324ee18fa16fcc7701da4d5c27984ef0d8e12bc16f86efaba61a7e9e1808c85bf03b49e186ef229d08361b28069204a20dc16f86d904190b7e28884e700b2400c81b8dc91232244448a88cb2482238492d948f05c604d4a08900d090a1a7a106c06906ca409441b856d0a22016480182df203a198425e820d0c7a380c70284e7201a17c4488924124b60b8c36187c70f9a04ceafc849b08ba1d7c0998a2e841b083481b483781ee1b7427396b72e7212bca84862b11ba23a48808631093e4022106c6cf0f16179c10642df896220a416f481d858230fa40bc1d71c910d96034803306ca207441b96db109649041358816906f4d34865481d80d20d94019846500b2026440e96db0586050c42588371dae3b4c8fa83530b3244ec36386d9242a06dc2b5881f05c620f613d91c8906f00ccb6d884f108a212c92088531196224c02c923d2a760b8c41d826b1b52002441b914090770b0c01995272a8a0234a68822c906f50441eb83bb223d20760348365269a207491e91a6903b4d341359112828700ccb6d884f108a212c47492410586016404c84e3046e5724ab282e705ca050c0198465018a23a416184b12a2e2fe4aab96cd04960304142924886cb01a41b2881d106e3f4a40ec06906ca207441bc0ed09de0ec425795d3011920767018e0506a640ac409cfe302464032354d477080302341d8c1c927750c3625884e30066119402c80992c061d84283878708fa239446e88e7128a490447480c51092496c5a795652d760b9418685390cf2129433e436586ca4d34801814f23390d96034934d096200cc80180ed039213cc9ab85af27761b1c8d782b72a4e11fc47289450d5219c21a9d7db2c0a202c0cd835280d3131c7c684c71f62131c0348401076220dc7cc82c3046e0b8c1348f3f1f42204c36c83648763100426388371e7e00e4b6d881d08ca3ea41d88fa0903b0b0c7d4955f103920de20084c701e23dda200c4c700d23e642638f3f080205ac263883b007a20dc09f819f036e3e842b585112a122374471923f10d649dc41e85a90f161e4c05c8f5a907b06cc0d38f4a907709a4200c4c700d2) (ReplayFast.packedGroup 6 0x12bc32a8364810f021c8e8808723c601d409d8087098e0b0c7c68661010a05aa09dd863232e021ec3180750026131c04391f723563ec425886610dda325a00dc52909f2006c5938318810f09141198171021a3aec75b8f9923e2467402c93a10586214c425884f1196490491f8845010e4aa489881ab010a2574b6682f9270a04ec74d91bf189a13343c9858526f90546af794ce810f46747cc93a11096490442988cb058611948fa8151052654ec69b81b9039e0b8c3248215010e46fc22183d7036a0602122c2330a5213e45938151816e3e648ce91f502a20b0c1494233843e0b0c0428802843f39e473a8f770962257405f884d07d5081e1ea8fbe82d70a549ca415f85860b248a6413585860a1a03ac01302e204d4bf78075027f12f47489795297618ec297813f0b0e13b40248712827f12f494c8015003a05c42a185672dba4c74a6e81ff25ae04aa03ac13f002604d4263971b00ea1b5c20896eb095e04540af8f0d00665aec420821f2039057e009971b202d01d609f84c700265c6c9a682e10536045431480751f96338a03ac3a900e904fe09a801302e204fc36b86d902be12f42a1979529764a642b390010a5e4b6c96b8db082bf04fc36c86d70d8e5904009813509f24aa4b8d901d044640cc3309003201a116481b82c108965abc17182b507ae50f41dd8235118d04feb208013009e04d4263971b02e2091409f84bd0a865e54a5d96eb253211442b3852f25b60144c3283c907a648aca07413f826a1dc4b208013026a5c6c80b92a92e36057c80e903308f60b8c258821f027e227c801900d206e1b3c40e4135898e004cb8d934d026a05ac08a820720323c147f686550dae5bac0188599095e5aecbd49010840f05ac9a684c700265c6c08a82070caa1b5cb758599095e3c3401996bb1082457480e420780265c6c09a903282d7004c09a934d016e05ac32a86d72d8e3bbc16a989c82d75c6c819413580265c6c80b8667269a131c009971b02d60b841d48629053604d408a8ce282d7199c9a684c700265c6c0b8801b204a057c8158223040e12f40b5900d0f260b042cc86d90f6a40dc22585e71b262fc46a48d991c560cec03c8d22840f004cb8d8667204a013c028901d0962081c806879304661b643da90370bce20b46cc4233a01a0b043c98e011c0a12c411186610ada00cc02c804f08ca199c41493311082231c46e96bb08fe11f413c827f0c06141c2848c8b29260da41ba847b08b23f8c6c086bd082e075caec81ed063a129466a4207802605aeb8d900282bf5c6c0b5401b838e5564294989106ee006c00487b0822b170c801406988ca527a009c06921c2004c0af86d709da12bc2cc80690caa0454130415f80261b5cbc68206822b004c0af806900261b5cbc696eb0b3212bc103826921c2045403480130dae195491e823310160982134c06923b508ce034912a840f01a480b4115802604540ef80690dae19542768599095e13247c38f371e9a5d2442584112f1a3dbc782803531723df208ac069022a131c79b411580d2004c36b8655022a131cb758599095e3e1c103974906e23e22103c80b0b3209a47a68da91f0e0e0c7c5411580d2004c36b84c72f1a3c12034c013040e01a408a86d70b32439c32a86d7006613b42578199043e0b7c99888dd02b205b42eb847d08fe141c301856304661a4208ac01300d2081c08a81df1b52596c32a86d7109645742768599095e529c0af91f0822b004c03486d709da1664257978d02be0e12034c11500d2004c36b84112dd6166486584af0caa1b5c87390d7057e325a08ac06900261b5cbc68fd280d3081c1ac80130dae01a4b758599095e529c8f886d70caa5d2416f884b11ba0454b2d40698dae1954405859900d247d491e913086b3081c00986d72f1a5bac2cc84af06b20e1680e86d70caa5d2446e980686b340ac32a880b10250b7e36b865505bd081e103801306b21b5c32a84c72dd616642578f3906cb325cba482b711ba0e24935435980261b5c263978d1df909a626484ec840f004c36b8655040e077c27984ed01e612bc1348da9294e596c425974902be12f47ca42698caa0664134420780260d6410341198232529a1acc359098e5bac25794a71f410d6636b865509da13cc40584af01e636a4b2d884b2e9212f4194cf971aee3d3a103c0130dae195410382698dae1954263978d0b325bac7848f07095e0fe2103c4f3101603cc0768eff1e1603ec2cc8f07029606947814119895e5baa034c6d70caa13b440584af1b525d249f140138026478c00990e100d2081c08c8013269a09a419491d1097a150c748863d2d3e11448cb8ea723aa479cafc860d0a0e5e52194c02f0652212c474924110a625142df80590d360264233821f248a572406286d909c6465c75491d523ce0b0c172860d297a533c28585130c9a193c37988f5121a24e4b50932f09450ca6b3096db2325087e30784ed09b61132103c069005e0464009821f2f1a053c024820723aa4744c6e84af01da4d5c63b80770132119c27183290eae1ed414d95450c522d4c5aa8b572d7619ac65d8842865331dc8cb411980264384009811923b505162b980eb103e0f74268937e823301a40098145269a0ca4330923d013a139c02c91971d4e3aac8ea912b27420b0c2b681b110962144477948511d249dc171969723ce))) (q (ReplayFast.packedGroup 6 0x152203ac1170006130c27680490d8e075426386d12f46014ca049441288a180c311861b0a0e147494283d504660b8c11b816b00ea1a8c8d7837d239d08deaf184cd11dd08ce33085ad27724e020b5cddb1e763e7ca71955f1ea101d603a8f3c822f000cc7180ed098607540b583a900061b4426196eb022e0754c7180ed02d6131c14d811509da3c343309285046608dc29587af00b21b1cbd18261090e52fcb5885fb0eaa0b8c35d8253206246bc273826484c3000c36884c32dd6045c0ea98e301da05ac263829b022a13b43309285046608dc29587af248e2404a19903704a71e2c122d42f1a6a348c43787f31a2908dea22848900324ab42cf93170b1e0b640c886d48467000cc7180ed022e409210fc2e119c507ee3309831288905ae08b8003098613b402498e301da0754b7584c70da25e8c05b80532882511430186230c3605ac94282230922087c0fd87490e9637fc703837b0bce118a0fdc0492dd653b4a7187830efa22c40e6938306020bf40fd95f9042a21bc1769036843f37f48118fcf2016538c0918fe082d7141c7848f0b1e023c4c4038c80822f000c26184ed31c603b40ea84c70da25e8ca04829b022a3f4cb75852509124ab41d492e905c255342de8cdf19ba082408b415185c6134440f413f8ada06c43c58bc8826750f49f34087839e521203acf3319023d12009c3bb05c64e7a001c013000605c409f8151000612f403a808709d901d60a891db02d601d4099802d00b202dc0098003097a5bac0ea801b02a2087c05d912a843f464c31c912682d704cc0098003097a5bac0ea807502a23a440b8809d0372079c0ef83eb1d32126c425851f0a5e0e5492093f508da0b848ed953b2f220b8c0e782af0e2d04ce05b8013000612f4b7581d5003601d49e481511f163e3c7b78f8909ce0b0c09984351e9904ce9e48f890ada12f4b758f8f1b9e3a440b881b90206079ca9e8f7d026616ec2f38f9282a3004c0b8800302a204febf7813e80a3570402780510a8605c4c7494bb0ace619429792db26b21d7c1e4922b04a5054603a8003002602dc25e96eb003605440b5821f0466016401c913d01764842119c0b7097a5bac00d9206843f087c11b8ed2843f01d40a882331f82214493b884b2482214c4658945043e004c00180b7097a5bac0ea801b02d63a440b8809d046e44ec0d5857323921e4c2d485070ac215a42a38245270611ec1eb86d908064852122c2c305c6360499f875f099a52f490a423780ea05441198fc110a249dc4259241043e004c00180b7097a5bac0ea801b02d6016401c809d017654ec171845908f65a5c36c91408467004c03a8003016e12f4b7581d5003605440b5809d0851087e0098075000602dc25e96eb003605440b5821f1f82212c920920112be44ca10fc01300ea000c05b84bd2dd6075400d815102d6443c8cf8635231905ae25e81d52dd63a449e48171013a06e40f381df09360e5423682e1029a3a642838b472a4e481c8e5829b011a46ac0da82831829054605b8013000612f4b75801b279201d40a8816b1f563e8c7ab941f084505ae009807500064f247d48151279212f40ea80b72dd6006c10f816b1f82212ca348f54843f4f242498f510f7e18d47c0416b9eea3d242138f7282a302dc25e96eb03aa006c31e8e91279205c40f3815103be126c7d58fa31ef20e542368f692e56214493b91cb06de3ee436c937902661d7c2c54151897a077c0a8816a83bf0124276415182e2079c0dc84bd1d22126c1ca846d2a4e0544116416b82e2079c0dc84bd03aa3a449e48e7709360e542368f5d2c2e05462838e98829762b41a940878dae478a001c15123a201d40a880870dae478c26380b70026006c0b8814b23aa0b0c36c86c70d363e348f3802d27421e2c330937f10a6212c42884d3128a49044749277299e05ac89581ab00063a4c2d491db0a0e242c11a84af0ac2175c0b6416ba552476c8da83b504bd052e36e9196800706ac03080bb0006052a0a8c0870dae1b1c03a8013016e054436e86d9098e006c8fb919d00725b6c425924110a6232c4a282c31f3247ec8f88059299e1e2ca93896124b60b8ca0886b5237d0546043801300ea077c95480b70dae1b7400d84c70db21a6c0a891ab0302481c7d8816b2279054600992a90d8e01d434d8039043e04ec16196db0962214c4288fb51f423d54a0f894524ee1e2c2b9815083bf02dc36b86dd0036131c36c869b03be06049038edd1db248447d883b72ae9077e26386c70072087c09d82c32db612c442988511f6a3ea47d0894524ee104a0c0c4b11f6105aea8b81ab04dd04ee03084e30072119404c82c32db65b34b65823710961c9430282e511d203141258c5528c213dc99784a5126a4dfc45a87691291021e09d8ea70276474409d84c7010e1954b63807500261044b7584af2e92212c0b581df09f20604016852c8303077c7b78f89283e028c33782b7036e3d8424e926a82d7021c32a8075098e04ec20896eb095e5d2442580132d8e027405b8181046605ac77782dc846710447b786131f1104ee043865500ea02dc09d839b0e1e0714321830b0d820b8cc4e82b7046e3ae209dc13b098e021c32a96c700ea1044b7584af1dde46747cc843b011906060b881c72ab214a4c4882b1276a4b5ca2183210afe158c112804f02a904ee043807509da) (q (ReplayFast.packedGroup 6 0x8ca0b5c10d000e1e641ea816b0c9613a40d88035014a25b4429884f0c06253c434848930a2141cbe4842d1eed08ce285857a843f1f0403a8fa482cb01d47d9411d80ea3eda003c0b7000e020c25780bd81ee13ba02fc6e12d6d001e26380071eed0176347838e80ab10244289277035e1444a6595670f2602f2003c4c7043e00d408680b7000e199cb6d82c310a6212c3788945114a253c3e085cf01ce1e52003c05d000e015423a8003016e4acc16a868f063613c202ec00700aa087c26384750006043405b805d047a3efc429884b0cb638ec16a88cb24820f5c2f48f7f1df2005c0d781cf00be3e54ab396f90c0641147ce405f83b6515c194405d857e0adc0038055098e087c23a8003021a02dc32d8223256659b4ab889cb06120e9c1c98f7f044e06841ef951b02e5001e10f84c7000e3e6c376823c800f087c26381d50dda12f46f78deb05d213a4232803501323efc429884b109e22944a7924110d20c94b98925b1df2107cba68057000e017c02e88d509e24a6444588b30c623eac43686af0d6615d41d281650ca258bc1ff81af023901562638fb1098e087c02a8235047a3e6202ac475021a027402a8599097a5f4c3638233046b0afc35f42338ad6010c17484e908ea000c2328035021a02647df88531096213c452894f248222d443483252e621d0c92d8ef90ca2194c20f805700be017423c888b1166160c1ff886d07be067a113d899246d087e263847500063eca0fdc4c71f6507563638598833f001c02e811d023e0ecc0b2416b8d963dda0b0c4c32881057e0da8c6c828b1e1493c839c820f1b2c192946d28c5031630180c482030c7c11d82e306c10316027810100d6089a03ac00309865bac0ea8075020e46ac37681450006130c0ea98e301da5bac2768075018a05841298901020e04d408b8195009253b40af819f23565514363939510a6229419182e30e3105860af81450006130cb7581d531c601d4062810709da01243688135074646acaa2802d032a4a1433084c7053616443638489262e0b640d08209013e15a42b0884b291a175c362823505c64a0c8b9415f8006130cb75807502a3131c7d84135a50a15ac26184ed0d8e638c07681d52dd6131c36897a302d2141c129813502a25514c1c82e3250642fc8bf970d231105467a08fb92e1a3eaa0a2c0c500ea000c26184ed00921b1cc7181d52dd61b44bd1805328825114311861b0a0e1474942823305c6041c0a28117049905162c8813523963bd4369844b243504d68d491af0d3a4332083c00309865bac03a98e301da40ca062c0750006130cb7580c5240e14940fd8168818b01d400184c309da0124c7180ed2dd6131cbd1805328125104a22902721de3e8c76586230c3614743899285032a538c38f920280eb000c26184ed0092638c07681d52f4601d41d1816b0cc24a140cf856b026a054410f8059005a031415b82c30592057c88186212166119c07d98bb28de212c35d8234818b054410f802d00b204d403a8003033e07ec0b584c309da1b1cc7180ed03aa131c36897a3013209a4429884b109e2514452884504c208dc33e867705c61e2c3c984cd09a246bc083957b018a551419382e705ca01ec1dc962b027223544688871111a22fc0b081451c9d09860018075033e198426181d502d6638c08b84ed009203b4b758603248e1224480852b049a180435c8718843f054409a8003250a15ac03a819f02d6130c27686c703aa131cbd1941f043e1e2c130824584d2214c428894524ee0246048867c843f000c26184c71055054600184c303aa05acc7180ed0752000cc7180ed00ea130c0b584c703aa0a6c0fd8135022a5bac36881510a561ebc81b878b05c2339a0a8c00331c603b403a84c3022e05ac26381d5053607ec09a811502a213b402483a31a62065494286610d8e5bac3688489262e0b6410485690ac252342eb86c505c62ff480141518cc2130c27680492dd61b443019037248e12243c5852b049a1ebc30086b7048904d600192850ad601d40cf81fb02d6130c27686c731c603b40ea97a321da409401a8da9013e212c10f826f226604d402c8099046e0544af1426f8006130cbd184ed31c603b40248075074607ec81290ed006a067c6d4809f1096198408b860323e2491c24482350a56587c126421f8006131c03a8fa103f7130cb7598e30a4a5eeca1c84890e6607fc9f6416b8006130cc718075022e13b4024805328820eb4a2241179fba080cc0c40758006130c0ea811707aa000cbd186d1098e130c0ea98e309da1b1c08b807502d2141c0b581fb2dd6094c076826910a621444529277043d07ee0fd826185860b247ae4253a48e08a4a5f421f8cc2087c8d7954506460b8cbda421f8a0e1a8c6e490f483f709a4428927704c23ed20b5c00300ea05a429281170986075409a816b000601d40b48525022e130c27686c72dd61b44bd181fb0c06121ca5f82372d6217ec3ac41fb822e05ac9ca884b098e000c26181d500ea05a429296ad0da25bac29587af250a15ac14d98e301da491c4809433043e482c122866b04a629043f28a4e82d7131c001807502d214947d04169898613b402498e301da0754b7586d1033a05ac0bd81691b0207ea134d6190f5109863518dc91e79094e635920082d7130ca2284890ad2158400a859f0e5a4c84a46839509e2) (ReplayFast.packedGroup 6 0x9a603a9208817f01d402a91ad00ea03dcc7191e480ab000c05f805509d902fe00380bf04a7009cb7b94a8817f000c05f96a700be13a402e8075000e46840d89661294e521442584b1039e49048ce933f0a8618bc1718252817f001c02c8035017e36ac13440bf817e01741378027234509be00380592cc2212c920926904d313a405f846500ba001c02c91a12356598401d864b10961ca48ce405580ea000c02a91ad00be0996078921880ab0c2c02a830b08ea017403a8003000e099490482e32cc2529c42584b1247e47e4b09862f019e270c89f405580ea017477086e524121f7c772921900aa4732132c075235a098400182652d4e1b1c03a921d0d624732132c6c700ba01d40038035241206c4b308511294e213c2588869243247e416196132df644fc03c957e84c301d413091e500ba001c274933f10b22134b3080272325098612682e9232d094e2f195b7019d093603a91e480bb000c02e857d272213b40248075049a0886293851b0441093627794392f7607fc10493ab176615a2117c4ed0afa1494a0484892f761ccc0fac1f502d90746024897d297656140a181f3124e61920bcc4b116c1017605f805d0b2201d48d380272425050e4be95850a86080c9a440bf800602f202ec003017a017405f8143277a465a02ec003000e02dc02e80f700be03c404196dd0419017605f81432c0a146c2938507315a001c8c681af2f8a12c48ce8e7b00b905ce03a91ac817f050cc568591004e02fa0a1c007247a164403a8143004e44fa0a1c003000e48f405e9112817f16fc03a8007006a5f6c0de9605277a1e1c28385270a36050c03087ab0f4a1f540b981af049a212c9209791039e515c05f817882e73a748dc91cf2aa636dc8e081d12965050eb02851b0a4e06f49de97db0b7e01d4003828f10964904bc881cf29d6515ca7f8779017e05e40d78e9d2372050c9fc8db7238102fe00e874f09424c6440585fd09e1018603a9218804f009c030405da7f236da013c00700b249a442c884d049a0ba401a8dab09d20c2c03a8003016e472c05f822f004e596c7428e8703b638ec95991c9086e140c184923d072644641b38172804f01d40018007016e06846d495512fb658143d687a50a36017401384b104a61c043f88e8a84a7554c6db91be80bb0c2c743931900ba4aca11ec05917b649a2117c007000601649348859109a00d46d5824d239602fc17484e9272a093418582bb318a009cb2d865b096236a46db9158817f4ef42928da909120674a2285ff0c3a185c00c82b73146512c19885b480c3001c02c926910b2213412680351b560c2c08691cb00c246cc651841d17ae17fa030c10d17ae596a001c4c3000602fc2578007006a12f48e891e500c2475411e96610f4e212c402912a80c302fc25e91d1095e001c01a80611b5244ac04f923d109662048ed4061817e018401a800323ca1a148cb80f7097a474427191e3095e001c0de97af236a213420440bf80c2001c05f84af016e020c23a8003243246b40a184bd23f102fe11784af016e020c04c84e9004e0ba48d58e751cf212f44ae919d017e14142b59856845f12bc05b8083294e11d4001920909d2009c17491a080c3018400384af09d2094c01382e905c6119402c8099016e020c1df92b32f8a596c685958d011a212c427822f108a0302129c061098612bc20880071d523a948cb8d97055246d4126c1af0fb508f6274809923a247548ed8467036259842b687a2820308640d0808680c3130c03a84af00c21d9c8f24061897a130c03a91e500ea12bc0038059235a54ac04691f909c65394013c035267e2fac42c884d11be51f4b2d4007898e001c013806100cb1b840c54061800e009c01a806100ca06bc11e807519463dec7b582bf08960db42bc8853114a224c465840f07ae13f4080423d80c2009c003807509865a9c7dd42378dd21032032c0751f090186003802700ca018411b8233239d08de0038027006a06bc11b82bf014a212c920923709865a9c7ce4237800e009c8d7823389865a9a030c06105d23dda0cfc4c30cb608ca030c06509d2001c013819f1efe463465180610d9a3d7c15d83f304c9067e0cf8f768467307c1468b810a5612220cfc6cd0d6101960138007096e5a9c7da80270b32001c34d80650a8612dc3179531033e0b8c174979f1eba46347ba868b0a7a14c47b9419f804e166436380070d3601942a184b72a62067c8c683f32f6e3d7a0cfc007006a06bc3588f5d1eea0b14407853d1e924ef47b94007800e3e320b5c1b11799009e013807503f5009e0b584e9004e001c01a84c71bda3e3c2618233017a087c7bc81b105d25984429884b10a2253c9209277246e49a477c8f9b00ae0e8c2cc84f11f561b1c318856d0d66172c6b085a51cca022a0b5c007006a0434263819f0f32130c119816b043d067e2638007017a130c7c64027898e12bc003819f0466047403a8f911be64ef4a2985251eb23dac24482c92abe009c7d64233806a043405b82330de202f47bb4233800e3e3c9de8da91eae03ec1198235817a3de2119c52509124ef47ab8df105d25aa47d5802789de13b4bdd8195004e51520cfc4af000e00d40868099017a087c0d881650f3205ac7bc8deb1bde37b404f884b109e4904434923724d23e6c25a800b074623c44798fab10ea34dc2ba819f0ca2))))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c0788f32840f02043338225007202741038ddd1bbe1b9c39f8f74840f020433382250072051c103852901e205c4aac98910f3612f42cc856910364b5a103c64b0cce00e4274809901e2087c0348855040d051e0a3822582ca5e8c7c641478102051c01c835103bf3ec46f18f771bce1b9a0a3c1df10b221340a3809d016e3efc0cb82bf1f05051e0a38f8c83bf051c7c68081246e027405b81979eee3f14398416580063cfa0a3c08100065e8c6518f3100ca1e74799412f820606e4a9e81470f6503d62748099272a23bc42588e92f4e1a94b8440bb8e2a0952040c075017648240b28075048a08dc07a921309ce02dc097808103ae0a4ca4286ed0352008c8c64081825e139c0e085292246450c0cb82cb039e23bca5c8171038e62441718223042a57fc04082b4825f139c0e0812f2246065c0e782592971065e0e08059016e25dc0119116825f139c29481d70526521415b81a10b7a05c49db40f5838200b48ef912d12be216442691b92a2a06a4c5c91e90bfe466c32d82b7058a1b8434a8f6722d9008e07b8022817701d400190fb00ea02ec89f816500ea091405d8087025e03d4016819703be596c0da91cb01e25864b6d915483bf06e40b88853109622949209791039e5f4410a844303be46c48c395172e4e07548fe41df837205c4046961712ba141c2578e98832f059403a82450176021c09780f50327013c0dc98af03264e54b2d86ed036a39a48c64193820606e40b8883506ea53040f3804f00b2212c4279241108a2384bc893eb039e12bc95397d1042a3f740cb846109da60dc11288212b02186207ac02d0ada47a4896817101ea45b402794932372141c0da8bba81eb06e40b8805918fa214c42588a524825e440e797d1042a466c221952b01ea5c9a097c165010e139c05d824500ea0984bad812f04ee153c8f6412f817601d489f8261097a05940438075020604bc027949d02e206e40f3883503be0dd424b412f88ca12f42b684e70b220264317812f039e50341498859056e22e4324914903260aca097c5990d8e12f40dc81df082205c4748975b254e5e3c10a84db0b1a110c3f194b1025e005429784f10fde17dca6f8697056e4e5442988a5011a5c9c8d6426180ea47e40b2808709ce02ec122807504c209dc25880b7051a2d447708e8306ba55d2146c4b1009e0c2c28742778b223abc89682db233653948dc82bf11dd09868f284b11dc209847359575036a4582130c0b72a2e2d448d640bb82ca01d401680590176484a129c02d3176213c422884b2482000c2718c2f1d3660fa122c0752f4608de00190fa845f1cec21e4199ab5e12a209fc6e30b3100d601a81b12a1d02fe26184ec80c3192c165926480bb01d48fc4055898608ba013c51d1d65001ea5d929916f60662001c00700ea0174013805504a609a4b30884b2482000ca9d92128007009c02a825300ea484c001805d00aa094c030826900ea5394b53921d011a090c8e6406180aa094c03080bf00ea0154129813f046e532c8f2423780aa01d4129805d241104fe00380bf00aa139c16188ef05c648f4129805d00ea000c09f8ecf1d9a44dc8e3823722f25104137822304ed08de9d0884f10d2214c44982c305060db411b413f817e001c02a8253000604fc0b9c075239904fe2b681b12742214493b884f108a214c46584e7058623bc02c8035021a1e4c09f97a1062a0c5c93d807a827f4e84428927710a6251416180770f26159412240bf80ea015412980272425021e03a921280ab009c03a80552426000c043805f30c2015402e8075006a482490e813f2431021e0b9805584c20154043966110a249dc01380bf234d033e31780cf2b79098602a8087004e469c02a80872cc2214493b8853128a06c4001918d04c2192c3c994cb07aa5e8433d85070c0612248cb426184c2015404391aa84ef188c25d426180aa021c0039661109606c4428927700061b7c3a8975b233a08262b684e924824cfc474948500b2026423397a70a761a9425185370b8e169463d85070412158205fd1af08724632043d66110a249dc0d8802700066184b5b86c7010e192c9be84832391021e001805f30c259844289277004e4844355921a80ab0174001805500be481c001986100ba482c2ed91c280ab01748d04027800e02fc2748027010e015400184ed00920e8cc71811700ea0a1c130425384a6001a130c00300aa13b402483a331c6045c07b80bf00ba001c02c8077013209842b5858704de00dcb30884b248249a48d592a32339098602a98e301ee01d400184ed0dca01243638117017e13a402e800700b201dc2f087cf0f7620543e4826f006e0a6cb3088531096253c9209269267e46ac171864b0d5a18c4ad894450ad2005400c82772bf1057627680490746638c08b80f72cf6162429f854520261b9440a815d002e4e6c10495b10ad1057624687392889009e02a98e301ee02fc0d881af004e463202ac003017a015413040bf80aa02fc185826100ea000c2768049074605748fc428789da01240cf415d800613b402483a331c6045c03a819f017e001c01a800300ba09a4b30884b2482491417282e7109e2114ae484ed00921b1cc71811710a622940d8830b00ea3b842df80590dca3b9490c87df05860654137954500f60c9c0ae8b8311a2248422785eb104909be02991510fd9) (q (ReplayFast.packedGroup 6 0x3b8477282528127019c8fc8ee1098e00842df92a9010a020490683e11de6094a042cee1234a3a0c1299116810312c409d82c30c59019e26384f90041017e17484e9126e0b0c365961922d21dbc131973105125d0c0834021820603fcbd180b70042017c078820680bf05fc0429113000602140bf80ff2f46008407a84650206019c02f80810c960f541f582931096073c1458c6a80cf039407891110382467a010c0210142008407f817102065e8c02f802d010213a407880f702021f62010c59101fe05c4081802102fe021402f808109d21a6c08780f702021ed404981a1036a019c10d91cf10de5fd42f38b68812705c407b810101e25e8c0169485013e073c42897d124ee06e4049410188be0404af4410f8c965e8c274809907d621540349196820703fcbd1802102fe021402f80810d36043c8d49199222a070408191a3032605c40dc81e72a7a1f7404e918d029a0b840da86370525043e07f802100be00b405b810f010612bc01198612396481c90885332435043e07f97a30042478a07fc021000643e400180ff01e2019674a90e0804305fc042805f0102000c01097a30986328c03290a1219242cc9de90c7231a06d45ba853d109621448d792770dbe5d6c3a8820921890196032802081eb442c86181c12325008607a8021014305fc8d34021804203d405080ff038205fc8d0817f231a15b407f80a1037211940bf805f010213a434d8099036a596ca42884b10a2073c92095990a7649dc087933f0d4e097ca7f91af0dbe324a07fc17f028d01fe01680590006210c42c807e81eb03d401040a1814203d605b8fda814305fc0429112804305fc042802122161b8419a85f305a20492010c17f00be00b404084e9000603fc05088ef10a20b8c93b812f038200848c6919523260dbc8d7975b23225a9c25780f4832f06e4be8412fa1860086168802081ff017c016808109d204bc04f884b24824cfc17180ff29ca631207fc2b700431b8432d85f3004203fa097c003013a065c16e86e101fe38f4399812f21a20b1485b412f813a0b740bf8183056e0704097419782fe060c0d08003032e430c710866d0dc2546c71e419783820ed20bfc08500be020434d80b7061652a442c884d02fe06240cb81d92f46040c9ca972b057e087c8ab41d98102017c0bf94a910b22134016800303b2434415f80a083b3020402f81890f3e328c04641978006065c8528ca30f3e427a0cbd7a322550626a54874510b105fe02f8081295221644268059005a36ac9ca82bf2396020402f817f032e0764a548859109a4e5415b885f129e0c2c34d80b700860624112841b06365d6c27887c517790896081830b043f013c10ad2b30446272c01482710611076602f8081295221644269395057e0adcb95817f010a1bb471a9105031238ec88d84952fa50626a548859109a5cac9ca846510b623b442f894f11be01640168dab05d213a404c8188832f52a442c884d272a0afcb95846510b623b442f894f11be01640168dab05d20c2c274869b0006026405b842b0dda387495985e90d1e005427890d3031312c4ab2853917d25b8418884ca82ff017c04094a910b22134042800323920afc2ff8fbf036a039485490eb277a437a072d7a3225207048e9408580be00b4040808523920394a549243317103960428197234d02160cb805f005a0204001895f10b221341f5808501ca472cc5c90cd2f464662072c08100be065c042895f10b221e4426802d2bea15dc0eb817f0006076407298b903125024868823d056e196c71d8f67092a5dc20c4c05f12be2164426802d0006065c0eb857710f2020404295f503b20394c5c817f016e062418c90d08313000cbd190d681cb46340d480e503120f5c71d90b32f46452a0ecc02d03b206a4c5c80e5031242f48a741d9a3665e8c86a408592be216442683eb11be00b4afa817f00b21a6c23293952cb6576415b8419034206a432491cb010a2fec8ad804f1c76143c24a84b12fa647c2042c419056e000c05b808503b21a5c3d2870b064242d20ecc6030d12604c24040858d26180c0428be8832f017c02c808103b2257c2bb885910c2213446f819708ca4e54b2d829d2bb20adc0d4864923961b8434986031f8a2fa20cbc05f03b200b4afa8197016e5e8c103c02323a907660cb97a323b602dc0788fdb2421065e02f808109d2000c0cb81d721ae06a4a424197800643d20a3c0032195039616281a90bfd033e2b697c680bf02040a38225040e033c7cb8fab2eb63ebc02f8f7505d21b3441e405f840e033c7d581471f2e12f402f40cf828e3e6410f8207044a020425e80cf046a05c425e8fdd007213a434d809d016e0c2c17480e51ed25cac15d884b2482557492d8f5700ae07040dc81e709e2472c7d19735036a0b8461640e59bda05c411180e51eae08bc8e540e5809e079c37f83fa819f12f410f84072eb6017c11280810d3602dc067805706360adc16a8fbf03b2212c9209269235e0f6c7b940cf816e020434d821f2fa612f427686c70c5e101cbad805f02e2089404e84f10952150411b80cf2f3e1e0ca6c82b70b1e3efc0dc8853042a229422180e5032d07668c691cf03b23d7a11bd7352ca6079cb4d421f840e08940a3808100063d0479c84bd2eb63d1402f84ed1e661b1c174827b1e69081e11280390102000c1038dc11b8a) (ReplayFast.packedGroup 6 0x445a072c511246a1db406191cb2246023472f8573034e1bd2061c51110ee06cc8a186f72211028ec6e84af2f1a1b1cb8d90cf082248d486d90ff302a4302040c0ed00426374257971b0102028c404872a81475c6c18990f8810313a4c6e84af2e36119404c864b010215cc25688bb11c249d438890ca810303b4010971b2156192c27480ed00426374257978d08ca0264a8488dd11d222d42b5913118aa444c29b876d0bbe17740f9820e80f7027c040803700f600cc03a85bf0002400c041885910b6237c42288ed014640740ad8c55185e321423e9509027a0a1413e40a380ea020403d808310be229404f800120060ba405b84bd297618c405690332eb613b434c90370d8e023469d900c8143000481a409f800201d481a408180ea000481a8411000240cc274807f00f600dc23280010c96024c258808111d6237c11c9509070d024e000901c8103192c27480370616071403d8033000202642589565169e381429b86312cf63f8c2b984ad25463f4c46e97ef02e249d423f847d011a180c28382cd032a371c2f7938c80ff03dcb6e407b898e01c60008f0c806f000401b98cf098663747868075006e009c26198dd0002633c05f8049074634c4c7180f7022e01c405f80490d8e130cbd18075000201ec8108ffd19fe067c80f407b800208ac1f7803100ea0264233807f0106216442d8861108a01ec0ac8fd31fc640d4801808101f63a242b9829d189220c41eb9033056e08741c682b2810700043bb407f800221f442e9245206a0ba48014071806e130c05f98e3022e01c403f820301065114244856900a61cb40fa4083809256c2040c51d0a7e1582038c0bf0092130c2c3807080ff638c07b84c3022e01d42f097ad017e012426186e50f9201c6137808c804f02fc02498e30986045c2c481e9004e05b41c6815c80cf13a43a080c280cb0164174970a80c305ec9c34037806e017e0009016806f01d40a780ed004200dc41991e3225615cc8f2809923a24a8c8cb893d246a1db48da808d0e42479a01bd8dd095e20cc8f18037225a18548924037a3c615cc8f2867f23a100860dd967f05e5000e25e94ba8003008400197a30002104402f9196804300dc000808109d202dc021805f0042020c0308e792cb6213403f4021898e0084000865b031e017c01b808109d21a6c25784b12d4e13b42088061233a52142a181cf0332178caed813280c3131c01080010cb6063c0ed805f222606ac8d0405f80be000426387710041000e01b808109d2000c03082e911de0afc86b4061800210440a3405f806e02043cf808c806f131c0018f3f0002131c01080810d3600dc25e85432dba5d6c94c94bb31d205c400e80150a5e024c2b34037806e017c00084c70042104495484c71f32131c0408f771f42507c113405faf46131c7c640378002131c0ed8020800300040338001098e008401b80810d36000c02a805f00c2430c0bc90c5097a001a030c4c70042000402a80810d36000c05b90e101062d44257800721cd017e2638164806f000404084e9098e008405b830b05d200dc16188ef00be015437880390f31017e01b8081098e0084000857d05864ed4bb881a10f0e028c91d9168806f00042638021000600dc27c8f40806f062404040018102000402c802d006e36ac903805f098e00840408001006e00b402c8dab2952216442698bb255244f201bc05f00ca5e8c8cb808100ca017c03091ab0c96131c01b84e90042225c954911280c301948d08065231a017cbd184c700420004016808109d206d4a42809f039e212cc0c80612356192c8cb84af08ca12c4072919c80c3020400084e9005a06d404f884b24824cfc17582e3109e211442988cb128a5214111805f009e019473b84c700425fbc02c958d00fa09e409c83bd2d1a0adc030860304ae0da41bb942107ae232420a87930f1e39fc73e8d1680c306d40308d0b2331017e032800321960004016808100b2000c6d590f88003131c0018f3f0102131c01085bf2f4601c40508001007249a46e88dcd1f1e216442f842d269622944a7805e8143019404084c703bd01c62638f7700cb01949038065000602848ea84c700ca3e8405b8083095e119426380650102000c01080a1061603d4325869b16a247c476492992976039400a807300e253f4c41884b05de208a07ac1c51d3d0286bd190ec80cb019405040e5810213a4263871b004102860a88e95098e02160788f8c80cb0214032830b010213a42638021016e5e8c0c180f702e24aa46669485039e606410c845b08ae478c04184af30ca0832042c065000643e2032c00301e201940b880f1098e0084016808109d216fc07b97a302020ebc04f8853128a1fd48da408180ea07ec040800323ca5e8c87d40818102104413240818102000c87d84c7004212f494c8015003a52ec2a1817131d2159c29780852eb65b74049d2d7264204ac4938452810b131c01084bd253201cca5d854302e2159ca7e98e90a0e3a4423a809d0e0a4d6402892192c2e0232028c54302e2159cc74929900e201cc0288db103e604a4c0692d6810302dc040841101e208340414081898e00840018085219e43a4040817921fe43c432d80a1031e42ba042c4c70042019c04991f901ca4aa404240e5a3f2131c010951701ea028495480e481eb131c010877122f103963b891088143))) (q (ReplayFast.packedGroup 6 0x195c32c868130a9028660686872885005e080822b01420c3c00792070142005cb5f8fb100ea48640808017024a166436385f4802f040c08f8017098e3de200bc11f014201d4080822b0252131cb8d80ed01fe1f840e485af023a3d047d5801705d204ac7ab85832c0a04b40f195fb2a7a472c39e851b2c221524152836d1aaa356c2e28d56825703ec1a681568253047c05096871f35047e08f8125820646aa08fc0a11dee01d490c81011b2e08348f14103801e481ca3380a1800240cc20880a08147003c00090248143003c00090250142040411580b70642131c03a80010146403c7888fd71fca048c1f640a38002403405182e9020604041158001014202dc1908fd31fc6076c091902a8207131c080822b0002028405b832103b60d52050c0a3098e01d400098ad277a5f6cb0287ad0a360284786810100021e046cb8159095e3f74aa98db7202e12c480e4101811a040494b8102822f24c460f4109a6320dcc98c96ed0e99040e03a81030202012c91a80b705a60424a04972f022b088c0878773193235cc1569827284d043e383866328fd04260079206820f0634082c4bd1d21040e8be8101800240cc0078001204a01d400080b7020a196c16a8d031c76088c2f9839881ff15f407684ef2f1a07249cc93f70a961564b8b83c481cb156410940c38dca13ca05cc64b0f2600ea041cc510bba01ee2c3877b02d901ce0269258806f48d407681b3018606ec59c400f806e131c0398fa9001e20cc7d8856d09ce01ec007814f00ea02647d98f9908ce5fdc7c1407b9eee00dc2088fa901ca3ec2039c00f01da5c6c01b859100e6020c05c807b246a023407290f523921d8c1b6879323b60134261848d068a4abc5be40e5801e48d4046814f2e3601d404c84e70ada03943c980ff21f6192c01d94af21c103fe0079235011a01d40a780e5058e1e4c2b680ed0ec606cc08080ff23ca130c3fd80aa820352bc8e840ff8c9601d4007814f01ca48d404682c70f2615b404c92a3127a19e4363978c81cb15b40079235011a5c6c04c91cd237e435c95188dd2f8252bc8da407b801e053cb8d803700ea02648ce90cb235a469c23384e30c965664488918d0ada1e4c0d9807b0b520dac8cb40b9801e053c01b800f2e36484487c91ab295e0b3c8f1961d041a205c0dd913c810720cc0074073801e131c0398083252e02e2041c0832952216c422800f029e03b4b8d93c323960c2c8fb808d0536551487c925f06da2d341a291e28107003c0a7803700ea020c90c80b9861e003a041c00f2e36012c94b93c521fe47f490b891b228501ce007814f01da5c6c01b807500e6020c94a80b303760af4072879301722dbcb49834716b90396007971b01fe4722041c00f029e5c6c01b8075010603948e491c101fe51dc9e2804d237103fe8e090db1236448a072c083001e053cb8d803700ea03943a340b980ea43dc05c90ae81cb1e4c14180ed2e364f140dd804d01ca03d6874947721c503960d9836d167a2cacbd58b30817301d409190fa81070a5c0074073801e026427480ad2952192c3658cff10b2217c430934b114a253c0738073056e31fc05c86790f2a09fc3c8856d00d219fc3a9407381da4a540464071ae820232007c4c700020264039800f010601c402c809f09d2192c01b90172056119403495d910c23f8ca0681cf201a01ec0cb8fd2811714dcab2408380023c3401b800f00e6017c03a8001205615b481a80010aaa400a039c073001f003c000903280e7000403a9035006e3a540008f0d0106022c000900309863a442b6864b0d9602b403284dd0c621eec3de893d094e13c491180e70b320054039804924b212342a686030cea1e1c36d91ce8107022c2b6800101ca020c7fe84dd127a039c804408381ca0004698808b0ada01d404c850510b2020c00092691e01020e04c850510b2020a072c08b0c96130c000809901265e9c07289110c0661842448247206d0396325800101325e9c49e96e930c240da05cd5a92951003e03a800e81170004815400f8002003c01b902a801f1044000900301720284000800f011640dc20884c70ada028400080b701ca36ec04040e58dbe11942748001013252a442c810511721924a88408b806200042638f0d2eb6023400084c71a6249a442d884524be4072018c001206d003e26380b9014216440008031239e3c4c80d94a92f46130c65188591fb211544008ff710ce22441b682830572003a018c0a10002405c0008411098e5d6c69885912f46130c651926910b2219c448808d1e1a00c408a808d201a3f4c24282b906da003e11d8005001e180c045811e8173028405c84c70002403436685e70f7a15b427480010f1e5ccc4c8898f1226490447c85a70872168ca5485d50ba6068477e85071dfe14dc0b895830ac502e620880a38002400a040c6df0cb64acc71d82d50a2e272c82287a1284e068c084821480f715b4232864b00f500ee23295cf007501eead585f080770b1cc2c4037806e01d4263807b2e3663740a780ed095e008404080a3006600ec05c8797252e439c30a90f881735c6c87d403b8102637425780ed0042028c019950911ba239c920884929525aec8fc84fd00764a5c90c40a381463d54a8488e324ee21ac46e923f007a144443b80b881475c6c79f408181da0084c6e84af0102028c41980e50656) (q (ReplayFast.packedGroup 6 0x2348ea8baf2e82251c25788552d063f040209024805f3e8400792070cb6005c01780171912017c02c93bf05c6019481291c3050212fc90540659fde456c7df8853114a0c9422584bf22f5016602c91d480bf005c3638b7e80b30004846803f9d92521a018c0e102cd003e00780311ec60ae47c0403180023c8c15b93c107823c22007c00f002e0adc0689025002e0c2c20e865b005f38ec9d194d902d9005e000908c801f1bb415b96fd204e0b048054001800200c4185802f002e01d40078113007e017c02c920924d2480432580ad00ca155442d86310f7615ac47680030bba022c8f8405f801e000402f8fa0807f003c000803f1296475202fd687007f028c000c075000200fc033805f2069019e041857d272201d425e96dd03a2166202fc03f012600fc00084c71a6200c417480170d96192c041857d00ce017cb8586150f7612bc25893ab0bba13bc6dc853f03fe0222041c02f000200fc8154067807e00c4017801700ea00042458055205e3c2ca048cff1fe1017e0009017007f017c0178075007e019c2638fac80cf00bc8e48ef7007e00bc03384c71f15019e0188017058200c400b86cb0c9613a401f802f28be07241d8809f1ec900fe018812b005e021a018c03100ce00bc8d340318062519c01f4067806200fc02fc07501fd0176041816c807f0004801802f000240ac018800100aa405c01880f730ba13cc36384ef095e000400b807500aa1dd42be93910cce00fcbdd96050f0e403410b819b011a1dac3d894550e6e51cc1998d24807f00c42be8220806301d40079209001e00048128067098e49840779235002e192c007876d31c613bc27984af0d8e00c439191d5011a470c16397b28063005c0078f811ec63e9c01f8f88805f00bc018805d00025e8c80b405d806201d40009035002e119402e80590c965764018800f00024094018802f000207047f1405d80be017401784e7002e01d404c97a324c202540e581c12bfa14a4ab482b71ef63d247b7864b08ca5764b0581d52d79025602f802f24c20174033c00f2341017e0078001204a00bc02e85bf000202dc26380231e01017601797a3005e005c03a80010062028c0e084c71e0a3c4477f84650ab500c6b8d802f805e019c04a8e6100623bdc7c6802f00ce3bdc01880951a66465c02e8067012a00bc0e1801719fe0a6202ec03100ce040c017403180ce02540178d3300ea00c48d68017005e019c04a8d3300624634325805f03860a62018c067005e025408387610f0e34cc730801700ba1b2c05e830d00620adc08f835a817b019c01780952c06141c00b83570d961d843c38031056e0b04b97804b22b10176033802f012a041c0178067012a398400b807500ba1aa47d94095898e00bc0338ef7012a02f407685af07620adc14d8f552226005c333862900ea551463f8b55225a182c88440bd805e019c04a84e70aee02f477b807501da16bc1d882b71eee3e347d9801701321194a939182817b03d407d802f012a3384091817301da068405994ad056e005c8c683f318fd025604a876d005d0256033802f017a0254081c0ed254a093204ac02f00ce0ec40468067005e005c03a8667012a519c3724095812a019c01780ed272e00ac0e484e7002e13d4257965124e902f6033802f01da16bc15b81c909ce005c32580bd0206226404fc0170c16119404c809f2c15040e017840100cd02f600b864b012a00bc03383b101da4a9405e86cb19fe01943de916e817b00bc0339467005e03b403392a5232d027e28386772526572a04ac02f01da5e4c01780ed00ce4a94a2f83b1272e00ac2d782b7002e01d47da8fb31f1a1b244a84067812a00bc07680672786003c04f8017001e04a48d0409f898e3e8204ac02f012a03bc8a384c3095e1b8c91a8017001e02348ea96a50bda470c16384c104f20cba04ac00f005e48d404680170cce482c8e187b50f1a0b1ca5782cf0c525a946a84067801e09a202fd6030ec2141c3c387d08063005cbf287fd127900be03a8001206a0004018802f200600042638d310146024c17484e724b6216c476801700023c3467f808d2812405c2e69564806300bc03a8001206a00048018017098e00040188631015a3c32018c0170c9601d433380a30b321b9402484bd1d22139c04c84f10a32005402b95a124d2216402f8465117215ac3ad8520805f0004017800f204900be07a802f0dc6027c22f9861031612bc07b80170c96139c05b805f08ca00c40eb94ef034a5f8a018c01708ca192c0008fe30206607cb02402f80ea000481a80f5098e000478680310f7a005c364864b0b7e01d40008059005e3a5405e84af097a03dc80b901d08ca040c03385070ab211f408e821b11ca111c8068349066e251448e825c80cf005c32581030f7a1b242738001013258142db95ff2c163f8c2b582b703ae03ec14e8067012a20e208ec46509ce0264a73847d0b825cfa081c4e7000206840de87651fc503d60008fd301ea047408140f5820601d409280ed076216bc07a90c0824b0494081812b8762005c094ccff0119049608180ed28be0ec42d78f3101eb0adc07a411f80965cba081c00f21d903d6081801700ea047c263814f1dee03d47a1411f8206139c00b80990c961b2c67f8ef7023e3cdc0e484651fe60d5a08fd45f020504768659467020700047e9410189b6) (ReplayFast.packedGroup 6 0x13bc0a1811c822f030c02e857d12ea579cb5387c303fe5002083c13903c103fe01c802d1f19022e2be9391287213eca2e40898586614c9bf405d818615f40db80ff011615f40db805d0a6e05b4324819527224fec0ed8083022e023c27c84c7263201542a180890b6a06843c3810703da078c0f3805b09621dfc9fe4107825a04bc0bc81070d9646ba096c6c9020e056c2ed8132820f00e407883d526e903fe04180fe811715f40b68649036e076c0418147020e022c2918055025a03fe07f8064825b020c0a8812d01e2053436786eb0395030e00b808383e203840fb975f011e60649ff82ff05e2030caf68015003a4ec40dd815d0bca05ec04182192602070c09841c5806612c4a7341c381c25d7c0dd81f131b65c842a595da81870384af680152ebe06ec9d898b701620cb416b80c28383119442788e1109600b404b84e10b2e52ca0ddc08f03e26064070975f2daa06ec21f8d9d0bc506ee07081f13032031c1a541adabf24daa03ec02d272a214c42788a5108a0c94a5b807c83471a2c31441938326001c0f44193906607b20c6c97b01b9061e26c85b482ef1b64b0441758bce47120aed4352b6e0e2a095c83302b901363eb81f9009903f60ba97de811f0124c6d808e81ef02dc09581770f165e8c42988510206251493b81b10c8e024626980908147028c9ab818d0146638c06840a3812e03dc07980a301a2011406e808f2f46130c36882c32742055c27680f5109606c4363864b015625b408e86030746510402c829b2a8a28e4bfe40a381e603dc02280951922061a04ac2c31c8203740ab8095014604749d0955702e22fe4429884b109e5b3430186090c0a549c13c828504fe232c91f88450a0e166c2c9859d0a12013c6458c2f29260da40cf813b082e105407e844504b5063626380f7008a061e0c386cb01e9061e06e82c32742214cb6689450b365f9407a40f781ee5d1420880f7030e01942778037895e48d474a81f50c5200dc0f18007025900de02f971b000e072c01b8150830f104403fc1871d2a01fc08fc0f100bd01fe03f811e830f104474a84c701a22d441a84179817a3a54078812e82ef131c09581dd2f460b0c0b2d4970205058e263818e8253131c06e4115895e130c0fd40ab85861b2c3258097005a02aa077c39507261c72056c4b1294d02ae0b193a080e710fc0544071ac221f74026c43f0199003e0078fa48097196c31784d7095500360ab950901a1001e0388007009a4f12003c07101da06ec05982cf01da01c40dd80b3056e4f1402580212e36001cb438073039a040c0b2815b03aa0a0c11f860b08ca13942b6800c80e703449e2804b01da00840038073231a001c28893c500960d5c0bb40738a2206cc3b1818d030e02b2038c00700e603bc05580ed2e3604ec03881cd02525e4c43b4071800e01cc07780ab02761e4c2b98667246a01c40b2817903ea187a038c0072d0e02ac09d87932e36192c163811502b601c4b4a4115800e02ac09d876301a102ae003807301de02ac07694ab231902ae00387930c9603b494382b7022a19e436380aa822b001c0d68793009a15cc04d893d12864a8c93b85a90a0e4964a55812281df06f408a80ef246a068c0e2876329560702039c19f0326001c0d38573013604ec00380e70f9624f4283851125460344039811c83275c6c0ab4115ae360742038d71b029e040c2588192800f005c10b80071dee01c40e1808d2d0e199c34d804b05a60452038c299000f001c00b8ef701a1001e23a84650456085cb43864b0d36005c06e80450d960d5c03894050a0e12bc258893d2c0604740cf8007304a016210bd467002d0856364807482cb5c6c0b2407180e20342109c70d2da5082634c82d5063612aa006c00d2305081e0d8817102b5061e2b687ca802300442678186800300043814203800210820fdc001177107d6000824e83e7000482d41ed80023ca20f4c0011e55078600081e083cf000484341e3800241fa0efc00120d907760008f1a83b3000482741d78002412a0eac001208d0746000903a839b000481f41cb800241e20e2c00120a907060009056837b000482941b980023c5a0d1c00120a1067e0009058832f000470941938002410a0c7c0011e410636000905c83170004791418980023c720bfc0011b7d05e6000906082ef000482f417380023c620b2c001207905760008efa82b700048204157800241220a8c00120990536000906e828f000484e413d800241ca09dc00120ed04ce0009070825f0004841412d80024202095c0011e3d04a60009066824b00047924123800241a208fc00120f504760009084820f000484c410380023c5207ac001212903760008f2681a3000483e40bd8002426a05bc0011e5902b6000906281470004708409f800236f204cc0011c1502560008e0c81270004704408f8002383a045c0011c29021e161976d0cf9020e0bd81cd042501d6000909680cf000432592a3116a119483d406580023f0a02fc001212501660009090808b0004835400f801e46840008338807f000400783391ee500be25e9720801f3e84017800f002e00fc0ee804522fa01646fe963280b300fc00b80452746088c0f693bf05f6018c06e98bd03ba01640bb966529ea38fc7474059808a018c9df82e301ba1b2cb7d8279011d00fe00086670d3642347648ec5007e)))) (q (q (ReplayFast.packedGroup 6 0xdc013800308ca00c47878dbb1e163c04781856d09ca039cbfb8943013649dc77f80e10be2059c77e4031801e015401f809700a200e404280a7014a507c0da803107bd029e2328001006e214c42589452ffa15747ba40559f66000c013803700770c0c9c180e126720c1406681e50cbd003e007803b1f65014601b80270dda0f3201dc97b1f1a014401380ff1f621ee4028864b08ca00047d48f551f0660940d4884b0f09003e0078001006e009c0018661060606dc135906508f64e0c2bf84eb0db250f4a9694d90d8a0e841cf8391060e190c2a486f92642157a007c051016e141c02a8f8d001e0b0cb66952301b9003e02880551f1a009c07f803b0a0e003c0c0847c801f009c00785291e8207b402880b711ce21543768051001e1ee4053403b9f3202ac02880b7004e1bb401d40abae42037201dc0510a0e12bc25b803a80ab1494007403181c2372c0b3400f80aa02ac7d980271f6202ac0078507000200c402880bf1f5100c6055800f0002000c06280c31e1604946f08031283d0316055800f00060f7c77e81b31e05030e06e80e10c96030c0018dbb02ce1cd477f40c38156003c2328507012e00e4acc88dd2a4611f205bc0ab0a0e000401b802700063dd47808f791ef602dc00780c31f1a0d7405f40c3806e25ec0ee40bf8ada1394325809708ca00e403497fd09aa215446e80a50ce6120205bc001006e3dd40558f7b09ca009c7bc864b0a0e14947c68465000600dc78081dd00023dd43dc97211e9212bc12087e88157037404ac0e120c902160138fb0806f009c01b8fb08107038c92b801f05e20334a9c816c806f0374028808501c6638a013c027010600dc0b9817f012a02dc2088080812b020c0c68f8d025606240008125006e05cc3ef82590aa6003c2188f76810700047d48027097e1044b9084af00a206347c6808f0106003c01b843281073ddc04184311f05020e01b8f6d1bea473c5de81b51c822f840628f44806f00dc7c1405d86820f0a01bc03701b901560c68f8c80a3000c7864037af7e3ddc0018f0d00023ea4a9184bf0616009c01b80511f6a14f4007405185761ee4028873b1f050146b9084af31b612fc0008501031a3e345f0846f0c063ecc6f48fa91f6a141c0c387bd2e8e16c461d4037897e3ddc15d818d1f1a0004013803700a20124341868d0d1601547d981cf0106003c02e81c71f523d54a358f3e810700e4a0f80a510963ea47da88f909ca033a02ecf77004e12fc01b868d031a3e3415d805101c216f4283846f2cc639b202acfb302da0384066921f0192031cc17801f00ae01ac30080550342507c007972101ca16f202ac2bb031a3e3401c8001014a212c6f48fa91f6a3e6447482ff27fe4ff47c1853707b657e4007875d2895014607087b903ca003c0668e41054a101479f403bad9a3e3201bd8db01b9009e06e80e131ad000e0018f7701aa000c0ee8c770325000e06e80d70d3e20cc7d884ef095e000c7c697411f66419406e40039dee3e0c001818b20ca003a001c8331f62000400193d31c960ae4b8d8793004e3cf4797906501363d0c32584e52a6a00ec2338f8d01a63ce2013c763004325ec7c64003ae3600040c9812502064d5c12180b68003020c01380d1098e020c06e8003004202ac041883300ca0154000965d10a622943b8808d2a8a545c15d811d2eb6166403a86c7024204ea010c083000620cc032805516e601540418003106601940d88511021a00e4013859101e6596ca53884f095e21a4b7580dd015a04742a196130332067c10980fb296a1582001c0ab0106000c01080652552009c02a84c72c2600340f1803703ad003616180d1001a239c42a93a102c9003600680dd0962047201bc117006b02b40f3402181da0082001c0030106067a001c0bf0106009c0688083006a5c6c032805d005a01dc02a81ab000604742588095028a04ea001c083032e05c4047971b00ca009c01b8543000612f4c7492990ace141c297827526b20aac96d8051011900d6041805f00aa15cc01380830b7e02fc06180fb01ee01949d082c301d6258c427842510d203442889713006a183408388890bd503de02a81a70ae6009c04198dd2f1a001c25780d101ea003428886d911c601d493b949a8187020c0ab40bf810604a2013c083004e027e4a58064804f02fc2498027013e020c0cb84c3050d02fe04f808309720472055c083006e011204fc0270dae02fa013d8cf08ea00dc02a8083004e017405f84c32f461b44363809103ba0b0c07b4091808a022e16193a110a621440ab8075128a49dc0d886470f16024202ec08300bd009e041805f004e020c07a402780ba009c0168055012e00dc041808f0746022c0de81230ae6306cc5d408b89860b0c9d08853128a05f430184890a0e4e844289277023a02acaf9819e80bb633c01b80550106077404f81ed03d2009c1d181b90ae6025c0c7846709c25fdc0c4403788220154041805d00ca637463b803680bb3a540418411023e034202ac05d0186020c02a80650afa07242dc978d02da012440886630116177202ac05500ba020cc2f804480ab020c02a8128822f131c0f64055822e020c02f80c300aa04b404180d0825b4e8442788e110a625140618083025a141ca1c97bb0f0e45a407a80c300ba4ea40ff9356825b00b4061805d010652ccb7084af09da) (q (ReplayFast.packedGroup 6 0x36a40d0802b01e2037c0e98e95007a0c2c0c190d11d0e00d200dc0110342003401580f11d2a027401897d10ff100460028045001a00ac078934d01be074c74a803d0616060c06d8003005a027401880a510964794895801b09ca192ca7a803f247e00441204045801a00ac0788e950002476a015c411000248442088045269a00ac90c4045800a037c0e98411007a0c2c0c1800d006206846d491cb0352391c856803582de53d2015c005006a119400680db000600b4052884b000a1044018913d0056609201fc1cf00c100d62088e9523c5003600280d5000a0034bdf9032801b00141788005007a00dc185818301c6398c00a806b001a00fc19f80b11c0a00d414897070119003600280e3019a00f4185818303a6116c10094f5001a381201fc00501c60d3c15b80d5006b0014071963b006e1b8c8069037006e4d3400086c70f1a40d432597e5006a24f201ec00501c60bda01bd8db000900d6018902b1fc6541c80e40238686008a018d481000900ae32480828047001407181d3066e0f649f98e6280373aac0788e04802f25fca939206801f05dc002400d800a5a1468d80b280174da40024009812a0012003c2c31861001600280072e360192003c00d001e03d4005800700ea0014bd180d1001201140008059086204ea007c0090d3600da006c009000e01d42638003001a01149d08851000249dc02c836f0275003600297a301e20342003c0052f460344003800900be04ec419975b00ca04740da965b1096213c4748845001a1a6c00596eb22e2011425780032a2e342cbe2924f00021c9413f80592a42102a006c0370011002e002926100ca0c2c02f81152dd5001e0028667000e498403f8064800f0014bd180d1008a00340328009000e03a4005969f095e000c00295d3037e0232003c00d00ca001c9ab80f4801b131c004800b0db213b40008009000a5e8c07f84af0146002402c800f0275002600280170002131cb8d80233122000c03287870056199c00d80f5001a0fac91d8008805700ac00b80052ab2071c29492d70562017a015c017000a071c9da857f02e2000429485630ad212f425085493022054c02794b8801b0b2c09d40098c960014bd191690cf21b1c10a8599008a61a40184005800200240688013000a00f4032803f005600240ab8119023e01dc022800d006900f601f8005005601640ab811d2d0e144401e8003096252cc4719277106603b49ab805f0a2218ac31f403f829e019425e800500560024068805902ae14442b696eb00be05ac3c9813a801301640048005007e004c02384c31d2a252c36884ed2dd60194363809103cd011e0048005007e004c25b969f00ea15b42f38157029e019401681b12d2253a4283878b24b2014c09a403f801601dc05a8162800b001400b4009800a005c0158009007e130c36884c71d2a252c27696eb0006077c03286c7012100fe2b684c30da2141c04f84c709da5bac00186c7011602f4b8681d6806f131c005402b800a131c0154009811e001402380090057002c00b400980121c043868707029205a2004d44909261b442618363288a13b402986270b3e1cb4a1440058012130c015800902ae3bdc03293bd1b52122c29284890006502404680450c060aec141866f10a6224c002836d027500ae74a8009801200dc0688009023e519c032400981a2011401f804b0056017c004803908ca000400993a101ea212c32586cb26fe01643c398252fb6067a004c03f0056017c02580010012055a009c4c70005002626380032742214c42588cb00b2065c0a5819f00121b1c2768599095e0474aab86692a0d0026004807500aa07d4009813a80ab56743c6813a80a3025c232857511d2139401c805b0962597c24f94b3018214e43198515130900ae01f806500be00fc02580070fc203b4a2f81c9076200ac00180f526ae13cc27781f50c520a6caa286c7095e34746118e6f08fe1924472880b128a19c43c385bd0aae34a43fb81d903e606948e7404b856e012cbce806480971bb415b81df2f3a0f54032403f808a131c00181571066019401c80970cce119401f805b0962545c025939517f260ccb669557109609fc088851510c620ba025c83300ca0afc09d403f9066019401f82b7057e04f42cc84bd0dae0c6c025403f898e04740018599097a5d6c36386d7027601d44198065272a214c452844b2e4e082404640378dc2166401b40138d9e06bc00986b0806f20cc03286e128e200c6001811d16a20342010c64b0111002e01880f5006e192c0108065000600b404b856d09ca00fc9d082c30d964dfc429884b10aa1e443c48945129e4a8cacc80690cee6144235800b08d2180c028981d013205840494051a742214c44982c326e60144a95403f81ea00840328037007e015406896612f46055a02ac065007e01540224051907e014202ac0651d2a212c272856d012e019c25e8055027e04ba02ac85124ee212c47c8853123a13942b696970d92179c3de80cf040e0d7a028c8f1096500fe0788044806f00c402f8003004201940cb813b006e034401f811d16a20114a8b8431011a020403a403f82765d6c25e841100ea082410183da806f0084032813b00be00c405d808d0a7a08cc03a403180020162013ce490b8e606a010c0f51066001c02f400f8ada057a001c0dd0042003c02a803f0002) (ReplayFast.packedGroup 6 0x23744a288e9302e47242e485c52ffa597c8e04059809a0164a9380170586019c0099557045a12bc2d084f50d8e567202cc017009a0b0c01c80a5109e23840099527015e555c25782c3013a199c03384f50d8e021c2cd808116c9013600c8012802f199c009804d00e65b0c03380d72e360064000801b2f1a005c31495450082011402e85ed19ed013600980192742214c4a780670002480402684b123e2033408b973905c618c435c92e124110136009801905865b2ca93860308ca019c03f806d1d92000490080192742213c4228853114a212c161809d0cce023c00695f901e6482402b864b304a09e4899806701c601646d88065009a086202bc323270a0b8c02b805e810b01cc000801900ce03b4015808b1f7e214c45280ed00ce00bc01b86c7010a55140208b5917f22d4c19387f323f502160c2806700fe03b4042408b830a019c03f80ed05760234042ce3b0dfa509c71d805903220322039c073030a019c000801901161a6c01d80ed00fe01b4017808f1c0a40ac81b80d10f7a0e54afc8085204a00d42bf8259201a3f4c2a49545008202343ae836d07023402042c06702e901ce00c800100ce023c03f806d1c0a03441ca807280ff01fc029806480e700dc033806d011e0eacafc808b0d36011403b875f00e600ec413407380ce022c34d804525ca1d7c017808f00e602142d9859480e7152437d870909fe13ec3db8569095e05b432490332cd21b1c34d803300e639ba045c067206a635c006406d80da022c02f407781d21174068407380660064333804500921b1c32584652a4e5b0c702800101b240ac7f1900d09ca026c2bb8241058223fca9a886511ba21fc3c3847d0a0e582cc2281a11fa65224a7780fb07ee073c08d815901c100c6018807280eb033435c811680d3018c034805e80e701dc03a404180ee01ca001c041000501a6034800280c7018c00140218d960082042c3970359020e00d91e480fb06d4369405dad26017203dc39701dd00b6016850080df09b4038406b8452043a026c06b18e5010e0828eb48047012c0584019805e0022005c5f90c490026004802300ce006406e929b001601c49e1807d0146029c041808d013615cc27080b9106602ca01dc0050cca11ca016c07b0099008e011802c8017008c00c800b0059006600c80948047006404a8023006a020c01d806702e200fcc6b80ed01b60004015817501ba14f4037870b0dfa38ea01dc03500ce01f40b8803f00e200cc01d80910aee010c0d480dc808702d404e809701ba1e14006884b2546026201fc0590c2100ee059809d01ca15b4038809d012e00cc06e878510964a8c00680a6806b019c01b81150e5e624200cc01900470004055401980fa0064016803b010600d406d80ed00ce01c4258818301b24d5c6d4803f017e027c06080930046073c03280e100fe03fa01fc0dd1b5201c4232810708122f84237884b01ea182428680bb017a029cc2680a2806b019c06b85bf0076010c03080c700ca005400f806b010600f43ef807108ea060c27980d9008a00d4080816d0afe01fc01f812704b20554afc875d0346099a021c0a7003200b402c81cf0fbe01c46d484f3008a010c051802389be12c4232857728d6534ca77810d10f6238447696e117d2092c28685152dc5006601d807108ea060c01a808301be00dcbce87e103920ec40d180150032008c05080f701090286c6080a0810b011402581830fc2030c0e4801500aa4b9401a803f00bd00ee00080ab015a033c04280b7007601c443b80dc810b02b4067856d00e21444258805b09be07140428e710b8e392405140ad80e201f4056802c810b06cc06e407180360212002c071000901360268004822f310c002402f805e001201dd52300090036002800d007504560069662822715440024111a5ee0012086c00d0831041e00683d482074f0400240ff86fe001207bc33d00090096012800481eb003417a40f3801a044a078c00d05b903b625f800481d7003498040e992b60012063c0c7000903960068b9481c7599c00240e1adaa001206fd72100090376006918c81b700348d740d98f72001206bd06500090356c6f800481a762f400240d1a9ea0012067d3d300090336b1d80048197487c00240c9801a5052062d3670009030e9d780048183003473e40bf801a46c205ec00d1cf102ee0068e7480db01b4002406b80d6001205bc00d221902d600691a2816700348d540ab801a469a053c00d2359028e0069112813f00347404099801a469204ac00d2195024e006911481230034887408b85f60012044c00d08c102160069196810700348d04081801a0b8203fc2ff000901f6006919c80eb003414f406380c60012039c00d053501be006915480d30364002406781c20012032c0cd00090186064800480bf032c002405983ca001202ac1eb0009014e0f780048097035c002404780de0012022c00d0dc900fe9ff8004807b0014c1797550c8900d60068e7a806300140368cb0805b0034801402b800a110403980cc8047001427592c30195006e4bd800480230014161946b039e4e8c06480cd0006015c171807c801b001406f82f1019a00c400682b724ae007c156982707d100360028e95007a037c006809d006200ac0788011003607ac016865d0ff206a4c6d92b10c0e38e41a48022805b001400680310022))) (q (ReplayFast.packedGroup 6 0x6c8e840118022006c8ea401580360052005c0070051001600d8027038246d2001c0110016001400d91e680030044029806701ae000cb8d8005011e006c00096c31d5601b402080c52bf20174bf64015a3ce002e033800b002a004400d800501e2004400d800500e220cc03782a122d500563ef8019002a005c01140158fbe03a400a801d0796022200ec0e90fbe002c15b80eb27a900563ef801900160adc081806d002a013c00e83cf0022018400b801b000a038c100821105d90076008806101d2023c00d82050a6a034200bc00b0fbe00440028001056e006c85387b5006e066c344868125be08c441980e32c9203c2005c7df002e00640158011005a1f7c07480eb001605c401f971b000a000400d808919ea0f3c17682010196018400e8015003e04c430c854b1686476a016c0170fbe00b2005c0170fbe002c016c02b0032008a005c00b002e1f7c074808900560f3c00c8b690022001400d844907c5002e0088005003647540088001000a006c00585e723b5002e00880010402018410587df01d2005c04483cf01960e54015833b000a01c4009801b0016158c1fe8b3516d1002e3ef80e901d6006c2a484ff0df61c2459a849908e255140b68db10d06002a015c01125fe13ca011c023171a2e2c3f28b888047008c5d587ff173d008e3f387f317390066015802d0fa613cc10786bb0bb2019200bc7df0002005c0158b70802f1eec0184011803200443ef8017004500c65b28b710fd61fcc3f28b6d16be13145b74027a39203548df4019802e03dc00640118036001c06c8035004e019c01880130032005c27984ef0d8e478c2578001202e44ac8ed801121c100c604780130032005c02596c301ae5b74aa28629008200f46e381c902822cac7108e39034a3a1a013c0130032005c8f58035006e037c03386c7008a12bc07b80268053006c8f1402780024854897901b0022439200bc0170036001c755402580363aaa00bc007004a009c2d881a1002600dc00d85830b0220cc02480df00ce12bc00b82b701e201ac08440179066008403880370d8e17fc429884f114a211400b8056804f009c003801b006a4382013c8330042001c01b86d703b6009436f85010b0636a400d8067167e479c8ed87bd23c9009601b8049020205b2010c013003601cc80b401784b25512003c0130052019c06b80170066001406f84af006e1b1c010979d2d860adc4a8800500425e7403387e1002a017c152928d03925b0c012801b006e068c000807f004e005c00c80230fbe549caa2800719ee341c6118d2d07ea5262011c045006d00860398021002e001406f84af003200dc36380d900ce0004909913f006a004487d4021802e00649d08853128a001406f84af05865b34283884b012e0004033807f004e01b401980370d8e1194047864b00425f942b58787254622d4c2284e5239254b4021988901a248541ca845d07e21b6a00bc019004601cc00280df095e00dc36380670002023c036807f004e005c3a780d1072a0034b6e80350a921bb427f939530ae212c42788431142238402b9211050609fc87c92191dba01448fb402780764d5c054401780ce01fc0368037011e009c00b8031008a4b9476f80d08063009c00b802300e6037c257806700020684be2850724222d0c0fe806700fe01b401b808f18ae158c022875f01a1009e00c802300e6037c25780370d8e019c00080270342596c376808110a6213c5b18b7116ca229442285c500ae0a0c8bf4027800a00d400c802300e6001406c80670dda0204c148b2c8047001401b8067251a0724b6180d700460112012c379078e0942011d1cb00320364000805d000e551489e90f92e2a0232003c06700620f44a1b4005802600a40028007240d00160098019000e019c000808f0046011c0a780cd022e0094b9c854701a6016404282e304e61b1c03a80272caa0114383875f000a4f944134027888601f48e540238026001c03380010036008cc6b921123ee083402d84df007243e4a1681c5004e44f406794a700b100e603398d72e360032011c01300ce008c0678059010a013401c8171007d01360098007041a529a01cc0070026008c067808521f1008e0098007004600a490c402380260064003800100523b7476c913d242247dc10684e5004601640d59517112e342cac797c48047001c76f8067011e5c6cbc690f9008a01b403b81368007033cb8d806700c601a400180610046015415182a7021500a64198084802f5b0c00640078cce0134b618059002e00a400680068053004c00c93a1109600e404b800108ca1b2cb1f97fd2391001e00b804d000e180c00996c300b200649d0885124ee019c000808f00f243ec0b8803f0052141c23b8c571ce6484c89f856d2d2e4874070806d039e03149c5827901f900a60338171007e013c00980192742213c470884b247e00e4333847d296612bc03384f50226023c02291f9227e0384023862f039e03e40144079802600649d082c300ce144472081b1095e13d4363848f2399001e00996c300b200641618067011e4ccc00396cb045a12bc28384f5033a1b1cace859b16ca2e5c1248b5300f22c940bd8171022243ea02cc0730025013600b804d00b2549c33380670002119400d8013006601cc06b814f2f1a00ec06f86c70c52551402084af148a34b468e847f11ca) (q (ReplayFast.packedGroup 2 0x7c000801c800b008400685bf005e002400593a110a625140038011001e0014041400f801e0036017800900164e84425809d012e001c0088667002e006423397fd001a020a002c64b22d2039c0024011800e0042005c067000e002c3e18014803f023c03b401d811e01ea00dc08f01a1006600d91da802f) (ReplayFast.packedGroup 0 0x26000c0028007004a012c036807f0036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40849 : (runProg 6 (evenMask 217) (s40849,get4 s40849 0) p40849).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3914 := (m.poolC true [21] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [4, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4287 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 63] [58] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h80 h85 h94 h102 h103 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u108 (R u104 (R u80 Z2479 80) 104) 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40849 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3281,Z6977,(R u1 Z3 1)⟩,⟨(R u80 Z806 80),(R Z4164 u112 112),(R (R Z7833 u52 52) u116 116),(R u80 Z806 80)⟩,⟨Z1513,Z5060,Z1513,Z1513⟩,⟨Z2537,(R (R Z6085 u52 52) u116 116),Z2537,Z2537⟩⟩,⟨⟨Z176,Z3456,Z7135,Z176⟩,⟨Z1000,Z4408,Z1000,Z1000⟩,⟨(R Z1737 u38 38),(R Z5177 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2781,Z6484,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z434 65),Z3708,Z7292,(R u65 Z434 65)⟩,⟨(R u85 Z1189 85),(R Z4664 u112 112),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2106 121),Z5351,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2936 121),Z6719,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z621,Z3879,(R (R Z7561 u52 52) u116 116),Z621⟩,⟨(R Z1358 u94 94),(R Z4840 u8 8),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2310 101),(R Z5689 u112 112),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3149 121),(R Z6833 u94 94),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3308,Z7007,(R u65 Z27 65)⟩,⟨(R u65 Z859 65),(R Z4228 u112 112),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),(R Z5081 u112 112),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2586,Z6196,Z2586,Z2586⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3546,Z7176,(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1041 u116 116),Z4472,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1789,Z5203,Z1789,Z1789⟩,⟨Z2813,Z6550,Z2813,Z2813⟩⟩,⟨⟨Z497,Z3758,(R Z7350 u94 94),Z497⟩,⟨Z1223,Z4728,Z1223,Z1223⟩,⟨Z2148,(R Z5400 u112 112),Z2148,Z2148⟩,⟨(R u57 Z2952 57),Z6739,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z671,(R Z3976 u8 8),(R (R Z7674 u52 52) u116 116),Z671⟩,⟨(R u91 Z1388 91),(R Z4892 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2348,(R Z5847 u112 112),Z2348,Z2348⟩,⟨Z3186,(R (R Z6870 u52 52) u116 116),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3351,Z7043,(R u65 Z62 65)⟩,⟨Z908,(R Z4287 u112 112),Z908,Z908⟩,⟨(R u91 Z1598 91),Z5107,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2642 u116 116),Z6273,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R Z324 u8 8),Z3593,Z7213,(R Z324 u8 8)⟩,⟨Z1110,Z4536,Z1110,Z1110⟩,⟨(R u108 Z1853 108),Z5253,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2855 u103 103),Z6656,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u27 Z529 27),Z3813,(R (R Z7394 u52 52) u116 116),(R u27 Z529 27)⟩,⟨Z1241,(R Z4768 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2198 108),Z5458,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6761,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z704,(R Z4040 u8 8),(R Z7703 u94 94),Z704⟩,⟨(R u27 Z1404 27),Z4931,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2383,Z5961,Z2383,Z2383⟩,⟨Z3233,Z6895,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3390,Z7085,(R u1 Z101 1)⟩,⟨(R u27 Z941 27),(R Z4344 u112 112),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1654 u94 94),Z5134,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6386 u52 52) u116 116),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u104 (R u80 Z388 80) 104),Z3635,(R (R Z7253 u52 52) u116 116),(R u104 (R u80 Z388 80) 104)⟩,⟨(R Z1147 u94 94),Z4600,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u37 Z1970 37),(R Z5320 u112 112),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u104 Z2901 104),(R (R Z6693 u52 52) u116 116),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z3839,(R Z7520 u94 94),(R (R Z588 u16 16) u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4803 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u108 Z2271 108) u112 112),(R Z5544 u112 112),(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,⟨(R Z3100 u116 116),Z6796,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z749 u16 16),Z4100,Z7762,(R Z749 u16 16)⟩,⟨(R Z1472 u21 21),(R Z4995 u112 112),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨(R (R Z2432 u103 103) u112 112),Z6012,(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3265,Z6926,Z3265,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3285,(R Z6983 u94 94),(R u1 Z10 1)⟩,⟨(R u80 Z814 80),Z4180,(R (R Z7838 u52 52) u116 116),(R u80 Z814 80)⟩,⟨Z1518,Z5067,Z1518,Z1518⟩,⟨Z2558,Z6113,Z2558,Z2558⟩⟩,⟨⟨Z187,Z3467,Z7144,Z187⟩,⟨(R Z1013 u52 52),Z4424,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R Z1759 u102 102),Z5182,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2790,(R Z6497 u94 94),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z450 65),Z3719,Z7318,(R u65 Z450 65)⟩,⟨Z1199,Z4680,Z1199,Z1199⟩,⟨Z2122,Z5358,Z2122,Z2122⟩,⟨(R u121 Z2940 121),Z6725,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z642,Z3883,Z7565,Z642⟩,⟨(R u27 Z1371 27),(R (R Z4852 u8 8) u112 112),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2317 101),Z5699,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,Z6842,Z3166,Z3166⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3314 u112 112),Z7026,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4244,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z5085,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2590 u116 116),(R (R Z6220 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z287,Z3564,Z7183,Z287⟩,⟨(R u85 Z1073 85),(R Z4488 u112 112),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1813 u103 103),Z5214,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2824,(R (R Z6555 u52 52) u116 116),Z2824,Z2824⟩⟩,⟨⟨Z504,Z3764,Z7357,Z504⟩,⟨Z1229,(R Z4751 u8 8),Z1229,Z1229⟩,⟨(R u108 Z2156 108),Z5405,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2956 57),Z6745,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z679,(R Z3988 u8 8),Z7679,Z679⟩,⟨(R u91 Z1392 91),(R Z4902 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2354 u38 38),(R Z5851 u112 112),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3196,(R (R Z6874 u52 52) u116 116),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3359,(R (R Z7049 u52 52) u116 116),(R u65 Z66 65)⟩,⟨Z922,Z4300,Z922,Z922⟩,⟨Z1617,Z5112,Z1617,Z1617⟩,⟨Z2700,Z6285,Z2700,Z2700⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z3602,Z7233,(R (R Z348 u69 69) u103 103)⟩,⟨Z1114,Z4552,Z1114,Z1114⟩,⟨(R u108 (R u104 Z1862 104) 108),(R Z5292 u112 112),(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2861,(R (R Z6660 u52 52) u116 116),Z2861,Z2861⟩⟩,⟨⟨(R u91 Z546 91),Z3818,(R Z7501 u94 94),(R u91 Z546 91)⟩,⟨Z1245,(R Z4782 u8 8),Z1245,Z1245⟩,⟨Z2222,(R Z5492 u112 112),Z2222,Z2222⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6767,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u80 Z712 80),Z4052,(R (R (R Z7723 u52 52) u94 94) u116 116),(R u80 Z712 80)⟩,⟨(R u91 Z1424 91),Z4939,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2390,(R Z5986 u94 94),Z2390,Z2390⟩,⟨Z3240,Z6905,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3415,Z7109,(R u65 Z118 65)⟩,⟨(R u91 Z967 91),Z4360,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5158 u112 112),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2754,Z6394,Z2754,Z2754⟩⟩,⟨⟨(R u104 Z392 104),Z3642,Z7263,(R u104 Z392 104)⟩,⟨Z1158,Z4616,Z1158,Z1158⟩,⟨(R u37 Z1974 37),Z5326,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2916 57),(R (R Z6697 u52 52) u116 116),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z3859,(R (R Z7527 u52 52) u116 116),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1307,(R Z4808 u8 8),Z1307,Z1307⟩,⟨(R (R u108 Z2275 108) u112 112),Z5588,(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,⟨(R u57 Z3111 57),Z6803,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z754 80),Z4116,Z7766,(R u80 Z754 80)⟩,⟨(R Z1496 u94 94),Z5000,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2458 u16 16) u44 44),(R (R Z6016 u52 52) u116 116),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3269,Z6947,Z3269,Z3269⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3292,Z6992,(R u1 Z16 1)⟩,⟨(R u80 Z824 80),Z4196,(R (R Z7843 u52 52) u116 116),(R u80 Z824 80)⟩,⟨Z1523,Z5071,Z1523,Z1523⟩,⟨(R Z2564 u52 52),(R (R Z6155 u52 52) u116 116),(R Z2564 u52 52),(R Z2564 u52 52)⟩⟩,⟨⟨Z191,Z3489,(R (R Z7163 u52 52) u116 116),Z191⟩,⟨Z1026,Z4440,Z1026,Z1026⟩,⟨(R Z1763 u102 102),Z5187,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6512 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z463,Z3742,Z7338,Z463⟩,⟨Z1205,Z4696,Z1205,Z1205⟩,⟨Z2135,(R Z5366 u112 112),Z2135,Z2135⟩,⟨(R u121 Z2944 121),Z6729,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z654,Z3888,Z7643,Z654⟩,⟨(R u91 Z1379 91),(R Z4874 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2329,(R Z5735 u112 112),Z2329,Z2329⟩,⟨Z3175,Z6846,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,Z7030,(R u1 Z38 1)⟩,⟨Z892,Z4260,Z892,Z892⟩,⟨(R u91 Z1584 91),Z5093,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,Z6237,Z2594,Z2594⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3570,Z7187,(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4504,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨Z1822,Z5232,Z1822,Z1822⟩,⟨Z2830,Z6564,Z2830,Z2830⟩⟩,⟨⟨Z509,Z3783,(R (R Z7366 u52 52) u116 116),Z509⟩,⟨Z1233,(R Z4755 u8 8),Z1233,Z1233⟩,⟨Z2160,Z5413,Z2160,Z2160⟩,⟨(R u121 Z2976 121),Z6750,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z689,(R Z4004 u8 8),Z7685,Z689⟩,⟨(R u27 Z1396 27),Z4913,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,Z5869,Z2365,Z2365⟩,⟨(R Z3206 u94 94),(R (R Z6878 u52 52) u116 116),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3376,Z7054,(R u65 Z70 65)⟩,⟨Z930,Z4312,Z930,Z930⟩,⟨(R Z1630 u16 16),Z5122,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u37 Z2712 37),Z6292,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z380,Z3614,(R Z7238 u94 94),Z380⟩,⟨(R u85 Z1125 85),Z4568,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z1883 37),Z5298,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2880 u40 40) u52 52),(R (R Z6673 u52 52) u116 116),(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u91 Z555 91),Z3827,(R (R Z7508 u52 52) u116 116),(R u91 Z555 91)⟩,⟨Z1251,(R Z4788 u8 8),Z1251,Z1251⟩,⟨(R u108 Z2257 108),Z5497,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨Z3052,Z6773,Z3052,Z3052⟩⟩,⟨⟨Z735,Z4068,(R (R Z7737 u52 52) u116 116),Z735⟩,⟨(R u91 Z1428 91),Z4949,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2401,Z5991,Z2401,Z2401⟩,⟨Z3251,Z6912,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3434,(R Z7118 u94 94),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z4376,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5165 u112 112),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2768,Z6469,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z396 80),Z3652,Z7281,(R u80 Z396 80)⟩,⟨(R u85 Z1177 85),Z4632,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),Z5337,(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,⟨(R u57 Z2926 57),Z6702,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z3863,(R (R Z7535 u52 52) u116 116),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1330,(R Z4812 u8 8),Z1330,Z1330⟩,⟨(R u37 Z2284 37),Z5596,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3123 57),Z6820,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z759 80),Z4132,(R (R Z7783 u52 52) u116 116),(R u80 Z759 80)⟩,⟨Z1504,(R Z5040 u112 112),Z1504,Z1504⟩,⟨(R u57 Z2493 57),Z6020,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3273,Z6954,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3299,Z6998,(R u65 Z22 65)⟩,⟨(R (R u80 Z828 80) u112 112),Z4212,(R (R Z7849 u52 52) u116 116),(R (R u80 Z828 80) u112 112)⟩,⟨Z1553,Z5075,Z1553,Z1553⟩,⟨Z2574,Z6185,Z2574,Z2574⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3509,Z7170,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1037 u116 116),Z4456,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1775,Z5192,Z1775,Z1775⟩,⟨(R Z2805 u102 102),(R (R (R Z6519 u52 52) u94 94) u116 116),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z478,Z3747,(R Z7343 u94 94),Z478⟩,⟨Z1212,Z4712,Z1212,Z1212⟩,⟨(R Z2140 u44 44),(R Z5383 u112 112),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2948 57),Z6734,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z666 u69 69),Z3922,Z7649,(R Z666 u69 69)⟩,⟨(R u91 Z1383 91),(R (R Z4885 u8 8) u112 112),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2336,(R Z5772 u112 112),Z2336,Z2336⟩,⟨Z3181,(R (R Z6852 u52 52) u116 116),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,Z7034,(R u1 Z42 1)⟩,⟨Z901,Z4275,Z901,Z901⟩,⟨(R u91 Z1591 91),Z5100,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2618 u52 52),Z6256,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z317,Z3577,Z7209,Z317⟩,⟨Z1106,Z4520,Z1106,Z1106⟩,⟨(R u108 Z1846 108),Z5242,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2839,(R (R Z6586 u52 52) u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u27 Z518 27),Z3789,Z7387,(R u27 Z518 27)⟩,⟨Z1237,(R Z4762 u8 8),Z1237,Z1237⟩,⟨Z2181,(R Z5436 u112 112),Z2181,Z2181⟩,⟨(R u121 Z2980 121),Z6755,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z698 80),(R (R Z4024 u8 8) u112 112),(R Z7695 u94 94),(R u80 Z698 80)⟩,⟨(R u27 Z1400 27),Z4919,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2379 u102 102) u112 112),Z5954,(R (R Z2379 u102 102) u112 112),(R (R Z2379 u102 102) u112 112)⟩,⟨(R Z3210 u94 94),Z6882,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3384,(R (R Z7064 u52 52) u116 116),(R u1 Z89 1)⟩,⟨Z934,Z4328,Z934,Z934⟩,⟨(R u80 Z1642 80),Z5129,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u101 Z2734 101),Z6364,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u80 Z384 80),Z3619,(R Z7245 u94 94),(R u80 Z384 80)⟩,⟨Z1133,Z4584,Z1133,Z1133⟩,⟨(R u101 Z1899 101),Z5305,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u104 Z2893 104),(R (R Z6689 u52 52) u116 116),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨Z565,Z3831,(R Z7513 u94 94),Z565⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4798 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2264 108),Z5516,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z6777,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z742,Z4084,Z7758,Z742⟩,⟨Z1457,Z4985,Z1457,Z1457⟩,⟨Z2424,Z6007,Z2424,Z2424⟩,⟨Z3260,Z6916,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z161,Z3443,(R Z7126 u94 94),Z161⟩,⟨Z989,Z4392,Z989,Z989⟩,⟨Z1728,(R Z5173 u112 112),Z1728,Z1728⟩,⟨(R Z2777 u38 38),(R (R Z6479 u52 52) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨Z406,Z3665,(R (R Z7287 u52 52) u116 116),Z406⟩,⟨Z1184,Z4648,Z1184,Z1184⟩,⟨(R u57 Z2074 57),Z5347,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2932 121),Z6712,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z3873,Z7555,(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1354 u94 94),(R Z4827 u8 8),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u37 Z2294 37),Z5648,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z3138 121),Z6826,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z770,Z4148,(R (R Z7792 u52 52) u116 116),Z770⟩,⟨Z1509,Z5054,Z1509,Z1509⟩,⟨(R u121 Z2519 121),(R Z6058 u94 94),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3277,(R Z6971 u94 94),Z3277,Z3277⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3282,(R (R Z6978 u52 52) u116 116),(R u1 Z5 1)⟩,⟨(R u80 Z808 80),Z4168,Z7834,(R u80 Z808 80)⟩,⟨Z1514,Z5061,Z1514,Z1514⟩,⟨Z2541,(R (R Z6086 u52 52) u116 116),Z2541,Z2541⟩⟩,⟨⟨Z180,Z3460,Z7136,Z180⟩,⟨Z1001,Z4412,Z1001,Z1001⟩,⟨Z1752,Z5178,Z1752,Z1752⟩,⟨Z2783,Z6487,Z2783,Z2783⟩⟩,⟨⟨(R u65 Z437 65),Z3713,Z7308,(R u65 Z437 65)⟩,⟨(R u85 Z1190 85),(R Z4668 u112 112),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2109 121),Z5352,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2937 121),(R Z6720 u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z622,Z3880,(R (R Z7562 u52 52) u116 116),Z622⟩,⟨(R u27 Z1363 27),(R (R Z4842 u8 8) u112 112),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2311 101),Z5693,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3150 121),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3311 u112 112),Z7022,(R u65 Z31 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4232,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1564 27),Z5082,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2587,(R (R Z6217 u52 52) u116 116),Z2587,Z2587⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3548,(R Z7177 u94 94),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1069 85),Z4476,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1791,Z5204,Z1791,Z1791⟩,⟨Z2815,Z6552,Z2815,Z2815⟩⟩,⟨⟨Z498,Z3760,(R Z7351 u94 94),Z498⟩,⟨(R Z1224 u8 8),Z4732,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2150,(R Z5401 u112 112),Z2150,Z2150⟩,⟨(R u57 Z2953 57),Z6742,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z676,(R Z3979 u8 8),Z7675,Z676⟩,⟨(R u91 Z1389 91),(R Z4898 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2350 u38 38),(R Z5848 u112 112),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3187,Z6871,Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3352,Z7044,(R u65 Z63 65)⟩,⟨Z909,(R Z4288 u112 112),Z909,Z909⟩,⟨Z1606,(R Z5108 u112 112),Z1606,Z1606⟩,⟨(R Z2644 u116 116),(R (R Z6277 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z326,Z3595,Z7228,Z326⟩,⟨Z1111,Z4540,Z1111,Z1111⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5255,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R Z2856 u103 103),(R (R Z6657 u52 52) u116 116),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u27 Z531 27),Z3814,Z7395,(R u27 Z531 27)⟩,⟨Z1242,(R Z4776 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2201 108),(R Z5481 u112 112),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6762,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z706,(R Z4043 u8 8),(R (R (R Z7719 u52 52) u94 94) u116 116),Z706⟩,⟨(R u91 Z1421 91),Z4934,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2385,Z5962,Z2385,Z2385⟩,⟨Z3234,(R (R Z6897 u52 52) u116 116),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3401,Z7090,(R u65 Z115 65)⟩,⟨(R u27 Z945 27),Z4348,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1659,Z5135,Z1659,Z1659⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6387 u52 52) u116 116),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u104 Z389 104),Z3637,Z7255,(R u104 Z389 104)⟩,⟨Z1148,Z4604,Z1148,Z1148⟩,⟨(R u37 Z1971 37),Z5321,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u104 Z2905 104),(R (R Z6694 u52 52) u116 116),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z589 u44 44),Z3840,Z7522,(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4805 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u108 Z2272 108) u112 112),Z5572,(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,⟨Z3105,Z6800,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z751 80),Z4104,(R (R Z7763 u52 52) u116 116),(R u80 Z751 80)⟩,⟨(R Z1473 u21 21),Z4996,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6013 u52 52) u116 116),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3266,(R (R Z6928 u52 52) u116 116),Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3286,(R Z6986 u94 94),(R u1 Z11 1)⟩,⟨(R u80 Z815 80),Z4184,(R (R Z7839 u52 52) u116 116),(R u80 Z815 80)⟩,⟨Z1519,Z5068,Z1519,Z1519⟩,⟨Z2560,Z6129,Z2560,Z2560⟩⟩,⟨⟨Z188,Z3477,Z7158,Z188⟩,⟨(R Z1014 u52 52),Z4428,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R Z1760 u102 102),Z5183,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2792,(R Z6500 u94 94),Z2792,Z2792⟩⟩,⟨⟨Z455,Z3721,Z7333,Z455⟩,⟨Z1201,Z4684,Z1201,Z1201⟩,⟨Z2124,Z5359,Z2124,Z2124⟩,⟨(R u121 Z2941 121),Z6726,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z643,Z3885,(R Z7633 u94 94),Z643⟩,⟨(R u27 Z1374 27),(R Z4857 u8 8),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2320 101),Z5700,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3172,Z6843,Z3172,Z3172⟩⟩⟩,⟨⟨⟨Z35,(R Z3315 u112 112),(R (R Z7027 u52 52) u116 116),Z35⟩,⟨Z883,Z4248,Z883,Z883⟩,⟨(R u27 Z1571 27),Z5086,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2591 u116 116),Z6222,(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z290,Z3566,(R (R Z7184 u52 52) u116 116),Z290⟩,⟨(R u85 Z1077 85),Z4492,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R Z1814 u103 103),(R Z5215 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2825,(R (R Z6556 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z506,Z3775,(R (R Z7358 u52 52) u116 116),Z506⟩,⟨Z1230,(R Z4752 u8 8),Z1230,Z1230⟩,⟨(R u108 Z2157 108),Z5406,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),Z6746,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z680,(R Z3992 u8 8),(R (R Z7682 u52 52) u116 116),Z680⟩,⟨(R u91 Z1393 91),(R Z4903 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2355 u38 38),(R Z5852 u112 112),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3198,Z6875,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3372,Z7050,(R u65 Z67 65)⟩,⟨Z924,Z4304,Z924,Z924⟩,⟨Z1621,Z5113,Z1621,Z1621⟩,⟨(R u37 Z2703 37),Z6289,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z3603,(R (R Z7234 u52 52) u116 116),(R (R Z349 u69 69) u103 103)⟩,⟨Z1115,Z4556,Z1115,Z1115⟩,⟨(R u37 Z1879 37),(R Z5293 u112 112),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2863,Z6664,Z2863,Z2863⟩⟩,⟨⟨(R u91 Z548 91),Z3820,Z7502,(R u91 Z548 91)⟩,⟨Z1246,(R Z4783 u8 8),Z1246,Z1246⟩,⟨(R u108 Z2251 108),(R Z5493 u112 112),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6768 u94 94),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z715,Z4056,(R (R (R Z7727 u52 52) u94 94) u116 116),Z715⟩,⟨(R u91 Z1425 91),Z4940,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2392,(R Z5988 u94 94),Z2392,Z2392⟩,⟨Z3245,(R Z6906 u94 94),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3417,(R (R Z7114 u52 52) u116 116),(R u65 Z125 65)⟩,⟨(R u91 Z971 91),Z4364,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5159,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2758,Z6395,Z2758,Z2758⟩⟩,⟨⟨(R u80 Z393 80),Z3644,Z7278,(R u80 Z393 80)⟩,⟨Z1167,Z4620,Z1167,Z1167⟩,⟨(R u104 Z2056 104),Z5327,(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨(R u57 Z2917 57),(R (R Z6698 u52 52) u116 116),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u108 Z600 108),Z3860,Z7528,(R u108 Z600 108)⟩,⟨Z1319,(R Z4809 u8 8),Z1319,Z1319⟩,⟨Z2276,Z5592,Z2276,Z2276⟩,⟨(R u57 Z3112 57),Z6804,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z755 80),Z4120,Z7767,(R u80 Z755 80)⟩,⟨Z1501,Z5021,Z1501,Z1501⟩,⟨(R (R (R Z2460 u16 16) u40 40) u44 44),Z6017,(R (R (R Z2460 u16 16) u40 40) u44 44),(R (R (R Z2460 u16 16) u40 40) u44 44)⟩,⟨Z3270,(R Z6948 u94 94),Z3270,Z3270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3294,Z6995,(R u1 Z18 1)⟩,⟨(R (R u80 Z825 80) u112 112),Z4200,(R (R Z7844 u52 52) u116 116),(R (R u80 Z825 80) u112 112)⟩,⟨Z1524,Z5072,Z1524,Z1524⟩,⟨(R Z2565 u52 52),(R (R Z6156 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z192,Z3495,(R (R Z7167 u52 52) u116 116),Z192⟩,⟨Z1027,(R Z4444 u112 112),Z1027,Z1027⟩,⟨Z1765,Z5189,Z1765,Z1765⟩,⟨(R Z2802 u102 102),(R Z6513 u94 94),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z471,Z3743,(R (R Z7339 u52 52) u116 116),Z471⟩,⟨Z1206,Z4700,Z1206,Z1206⟩,⟨Z2136,Z5370,Z2136,Z2136⟩,⟨(R u121 Z2945 121),Z6730,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z660,Z3890,Z7646,Z660⟩,⟨(R u91 Z1380 91),(R (R Z4876 u8 8) u112 112),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2330,(R Z5736 u112 112),Z2330,Z2330⟩,⟨Z3178,Z6847,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3321,(R (R Z7031 u52 52) u116 116),(R u1 Z39 1)⟩,⟨Z894,Z4264,Z894,Z894⟩,⟨(R u91 Z1585 91),(R Z5095 u112 112),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2606,Z6245,Z2606,Z2606⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3572,Z7203,(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z4508,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z5235,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨Z2831,Z6577,Z2831,Z2831⟩⟩,⟨⟨Z510,Z3784,(R (R Z7384 u52 52) u116 116),Z510⟩,⟨Z1234,(R Z4756 u8 8),Z1234,Z1234⟩,⟨Z2161,Z5415,Z2161,Z2161⟩,⟨(R u121 Z2977 121),Z6752,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z690,(R Z4008 u8 8),(R Z7691 u94 94),Z690⟩,⟨(R u27 Z1397 27),Z4916,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2374,Z5890,Z2374,Z2374⟩,⟨(R Z3207 u94 94),(R (R Z6879 u52 52) u116 116),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3378,Z7056,(R u65 Z71 65)⟩,⟨Z931,Z4316,Z931,Z931⟩,⟨(R Z1631 u16 16),Z5123,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u37 Z2714 37),(R Z6357 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u80 Z381 80),Z3615,(R Z7239 u94 94),(R u80 Z381 80)⟩,⟨(R u85 Z1127 85),Z4572,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1885 37),Z5300,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2884 u40 40) u52 52),(R (R Z6674 u52 52) u116 116),(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u91 Z557 91),Z3828,Z7509,(R u91 Z557 91)⟩,⟨Z1252,(R (R Z4792 u8 8) u112 112),Z1252,Z1252⟩,⟨(R u108 Z2258 108),Z5498,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z6774,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z737,Z4072,Z7754,Z737⟩,⟨(R u91 Z1429 91),Z4967,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2403,Z5993,Z2403,Z2403⟩,⟨Z3257,(R (R Z6913 u52 52) u116 116),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3437,(R Z7119 u94 94),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z4380,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5169,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,Z6473,Z2771,Z2771⟩⟩,⟨⟨(R u104 (R u80 Z397 80) 104),Z3660,Z7282,(R u104 (R u80 Z397 80) 104)⟩,⟨(R u85 Z1178 85),Z4636,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),Z5340,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112)⟩,⟨(R u57 Z2929 57),Z6703,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u108 Z606 108),Z3864,Z7536,(R u108 Z606 108)⟩,⟨Z1331,(R Z4817 u8 8),Z1331,Z1331⟩,⟨(R u37 Z2285 37),Z5641,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3132 121),Z6823,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z760 80),Z4136,Z7786,(R u80 Z760 80)⟩,⟨Z1505,Z5042,Z1505,Z1505⟩,⟨(R u57 Z2497 57),Z6024,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3274,(R (R Z6955 u52 52) u116 116),Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3301,Z7000,(R u65 Z23 65)⟩,⟨(R (R u80 Z829 80) u112 112),Z4216,(R (R Z7850 u52 52) u116 116),(R (R u80 Z829 80) u112 112)⟩,⟨(R u27 Z1554 27),Z5076,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2577,Z6186,Z2577,Z2577⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3510,Z7171,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1038 u116 116),Z4460,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1786,Z5195,Z1786,Z1786⟩,⟨Z2806,(R Z6525 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z480,Z3749,(R Z7344 u94 94),Z480⟩,⟨Z1214,Z4716,Z1214,Z1214⟩,⟨(R u108 Z2144 108),Z5388,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2949 57),Z6736,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z668 u69 69),Z3926,Z7650,(R Z668 u69 69)⟩,⟨(R u91 Z1384 91),(R (R Z4886 u8 8) u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2341,(R Z5798 u112 112),Z2341,Z2341⟩,⟨Z3182,Z6853,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3337,Z7037,(R u1 Z43 1)⟩,⟨Z904,Z4276,Z904,Z904⟩,⟨(R u91 Z1592 91),Z5101,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2632,Z6257,Z2632,Z2632⟩⟩,⟨⟨(R Z321 u8 8),Z3578,Z7210,(R Z321 u8 8)⟩,⟨Z1107,Z4524,Z1107,Z1107⟩,⟨Z1848,Z5244,Z1848,Z1848⟩,⟨Z2841,(R (R Z6587 u52 52) u116 116),Z2841,Z2841⟩⟩,⟨⟨(R u27 Z520 27),Z3792,(R (R Z7388 u52 52) u116 116),(R u27 Z520 27)⟩,⟨Z1238,(R Z4765 u8 8),Z1238,Z1238⟩,⟨Z2188,Z5437,Z2188,Z2188⟩,⟨(R u121 Z2981 121),Z6758,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u80 Z699 80),(R Z4028 u8 8),(R Z7696 u94 94),(R u80 Z699 80)⟩,⟨(R u27 Z1401 27),Z4921,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2380 u102 102),Z5956,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3211,Z6883,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3385,Z7067,(R u1 Z92 1)⟩,⟨Z935,Z4332,Z935,Z935⟩,⟨(R u80 Z1649 80),(R Z5131 u112 112),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6377,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z385,Z3620,(R Z7246 u94 94),Z385⟩,⟨Z1134,Z4588,Z1134,Z1134⟩,⟨(R u101 Z1901 101),Z5310,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2894,(R (R Z6690 u52 52) u116 116),Z2894,Z2894⟩⟩,⟨⟨Z567,Z3833,(R Z7516 u94 94),Z567⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4799 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2265 108),Z5520,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3090 108),Z6778,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z745 u16 16),Z4088,(R (R Z7759 u52 52) u116 116),(R Z745 u16 16)⟩,⟨Z1463,Z4986,Z1463,Z1463⟩,⟨Z2427,Z6008,Z2427,Z2427⟩,⟨Z3262,Z6920,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3445,Z7128,(R Z162 u8 8)⟩,⟨Z990,(R Z4396 u112 112),Z990,Z990⟩,⟨(R Z1733 u38 38),(R Z5174 u112 112),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6480 u52 52) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u1 Z411 1),Z3666,(R (R Z7288 u52 52) u116 116),(R u1 Z411 1)⟩,⟨(R u85 Z1186 85),(R Z4652 u112 112),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2093 121),Z5348,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2933 121),Z6713,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z3874,Z7556,(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1355 u94 94),(R (R Z4831 u8 8) u112 112),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u37 Z2296 37),Z5669,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z3142 121),Z6827,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z776,Z4152,(R (R Z7793 u52 52) u116 116),Z776⟩,⟨Z1510,Z5057,Z1510,Z1510⟩,⟨(R u121 Z2523 121),Z6062,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3278,Z6972,Z3278,Z3278⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3283,Z6979,(R u1 Z6 1)⟩,⟨(R u80 Z809 80),Z4172,Z7835,(R u80 Z809 80)⟩,⟨Z1515,Z5065,Z1515,Z1515⟩,⟨Z2547,(R (R Z6088 u52 52) u116 116),Z2547,Z2547⟩⟩,⟨⟨Z184,Z3463,(R (R Z7141 u52 52) u116 116),Z184⟩,⟨Z1006,Z4416,Z1006,Z1006⟩,⟨Z1754,Z5180,Z1754,Z1754⟩,⟨Z2784,(R Z6494 u94 94),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z441 65),Z3716,(R Z7309 u94 94),(R u65 Z441 65)⟩,⟨Z1193,(R Z4672 u112 112),Z1193,Z1193⟩,⟨Z2112,Z5354,Z2112,Z2112⟩,⟨(R u121 Z2938 121),Z6721,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z639,Z3881,(R (R Z7563 u52 52) u116 116),Z639⟩,⟨(R u27 Z1364 27),(R Z4846 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2313 101),Z5695,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3155,(R Z6837 u94 94),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3312,(R (R Z7023 u52 52) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z866 65),Z4236,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5083,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2588 u116 116),(R (R Z6218 u52 52) u116 116),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3550,Z7178,(R Z272 u38 38)⟩,⟨(R u85 Z1070 85),Z4480,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1799,Z5205,Z1799,Z1799⟩,⟨Z2819,(R (R Z6553 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z499,Z3762,Z7353,Z499⟩,⟨(R Z1225 u8 8),(R (R Z4744 u8 8) u112 112),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u108 Z2154 108),(R Z5402 u112 112),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2954 57),Z6743,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z677,(R Z3980 u8 8),Z7676,Z677⟩,⟨(R u91 Z1390 91),(R Z4900 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2351 u38 38),(R Z5849 u112 112),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3192,Z6872,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3353,Z7047,(R u65 Z64 65)⟩,⟨Z911,Z4289,Z911,Z911⟩,⟨Z1608,Z5109,Z1608,Z1608⟩,⟨(R Z2645 u116 116),(R (R Z6278 u52 52) u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z334,Z3596,Z7229,Z334⟩,⟨Z1112,Z4544,Z1112,Z1112⟩,⟨(R u104 Z1857 104),Z5256,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2858 u103 103),(R (R Z6658 u52 52) u116 116),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u91 Z541 91),Z3816,Z7396,(R u91 Z541 91)⟩,⟨Z1243,(R (R Z4777 u8 8) u112 112),Z1243,Z1243⟩,⟨(R u108 Z2203 108),Z5487,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6763,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4044 u8 8),(R Z7720 u94 94),(R u80 Z708 80)⟩,⟨(R u91 Z1422 91),Z4935,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2388,Z5963,Z2388,Z2388⟩,⟨Z3236,Z6901,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3412,(R (R Z7091 u52 52) u116 116),(R u65 Z116 65)⟩,⟨(R u27 Z947 27),Z4352,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5136,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6388 u52 52) u116 116),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u80 Z390 80),Z3639,Z7256,(R u80 Z390 80)⟩,⟨Z1154,Z4608,Z1154,Z1154⟩,⟨(R u37 Z1972 37),Z5324,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2907 u116 116),(R (R Z6695 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z3854,Z7525,(R (R Z590 u16 16) u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4806 u8 8) u112 112),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2273 108),Z5578,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3106 57),Z6801,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z752 80),Z4108,(R (R Z7764 u52 52) u116 116),(R u80 Z752 80)⟩,⟨(R u85 Z1487 85),Z4997,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2434 u103 103),(R (R Z6014 u52 52) u116 116),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3267,Z6930,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3288,(R (R (R Z6988 u52 52) u94 94) u116 116),(R u1 Z13 1)⟩,⟨(R u80 Z817 80),Z4188,Z7840,(R u80 Z817 80)⟩,⟨Z1520,Z5069,Z1520,Z1520⟩,⟨(R Z2562 u52 52),(R (R Z6153 u52 52) u116 116),(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨Z189,Z3479,(R (R Z7159 u52 52) u116 116),Z189⟩,⟨Z1016,Z4432,Z1016,Z1016⟩,⟨(R Z1761 u102 102),Z5184,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2794,(R Z6509 u94 94),Z2794,Z2794⟩⟩,⟨⟨Z459,Z3722,Z7334,Z459⟩,⟨Z1202,Z4688,Z1202,Z1202⟩,⟨Z2126,Z5360,Z2126,Z2126⟩,⟨(R u121 Z2942 121),(R (R Z6727 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z644,Z3886,(R (R (R Z7639 u52 52) u94 94) u116 116),Z644⟩,⟨(R u27 Z1377 27),(R Z4858 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2322 101),Z5705,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3173,(R (R Z6844 u52 52) u116 116),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3316 u112 112),Z7028,(R u1 Z36 1)⟩,⟨Z885,Z4252,Z885,Z885⟩,⟨(R u27 Z1572 27),Z5088,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2592,Z6226,Z2592,Z2592⟩⟩,⟨⟨(R Z294 u69 69),Z3568,Z7185,(R Z294 u69 69)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z4496,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1817 u103 103),Z5221,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2827,Z6558,Z2827,Z2827⟩⟩,⟨⟨Z507,Z3776,Z7360,Z507⟩,⟨Z1231,(R Z4753 u8 8),Z1231,Z1231⟩,⟨(R u108 Z2158 108),Z5407,(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),Z6747,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z681,(R Z3996 u8 8),(R (R Z7683 u52 52) u116 116),Z681⟩,⟨Z1394,Z4905,Z1394,Z1394⟩,⟨Z2361,Z5854,Z2361,Z2361⟩,⟨Z3201,Z6876,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3373,Z7051,(R u65 Z68 65)⟩,⟨Z927,Z4308,Z927,Z927⟩,⟨Z1628,Z5114,Z1628,Z1628⟩,⟨(R u37 Z2706 37),Z6290,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z3604,Z7235,(R (R Z350 u69 69) u103 103)⟩,⟨(R u85 Z1122 85),Z4560,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1880 37),(R Z5294 u112 112),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2868,Z6666,Z2868,Z2868⟩⟩,⟨⟨(R u91 Z550 91),Z3823,Z7503,(R u91 Z550 91)⟩,⟨Z1247,(R Z4786 u8 8),Z1247,Z1247⟩,⟨(R u108 Z2252 108),Z5494,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6769,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z722 u94 94),Z4060,(R (R (R Z7728 u52 52) u94 94) u116 116),(R Z722 u94 94)⟩,⟨(R u91 Z1426 91),(R Z4945 u112 112),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2394,Z5989,Z2394,Z2394⟩,⟨Z3246,Z6907,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3432,Z7115,(R u65 Z126 65)⟩,⟨(R u91 Z973 91),Z4368,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5162,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2764,(R Z6449 u94 94),Z2764,Z2764⟩⟩,⟨⟨(R u104 (R u80 Z394 80) 104),Z3645,(R (R Z7279 u52 52) u116 116),(R u104 (R u80 Z394 80) 104)⟩,⟨(R u85 Z1175 85),(R Z4624 u112 112),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),Z5328,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112)⟩,⟨(R u57 Z2923 57),(R (R Z6699 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u80 Z602 80),Z3861,Z7529,(R u80 Z602 80)⟩,⟨Z1324,(R Z4810 u8 8),Z1324,Z1324⟩,⟨(R u37 Z2278 37),Z5593,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3117 57),Z6805,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4124,Z7768,(R u80 Z757 80)⟩,⟨Z1502,(R Z5029 u112 112),Z1502,Z1502⟩,⟨(R (R (R Z2461 u16 16) u40 40) u44 44),Z6018,(R (R (R Z2461 u16 16) u40 40) u44 44),(R (R (R Z2461 u16 16) u40 40) u44 44)⟩,⟨Z3271,Z6949,Z3271,Z3271⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3295,Z6996,(R u65 Z19 65)⟩,⟨(R (R u80 Z826 80) u112 112),Z4204,(R (R Z7845 u52 52) u116 116),(R (R u80 Z826 80) u112 112)⟩,⟨Z1525,Z5073,Z1525,Z1525⟩,⟨(R Z2567 u52 52),Z6162,(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨Z193,Z3496,(R (R Z7168 u52 52) u116 116),Z193⟩,⟨Z1029,Z4448,Z1029,Z1029⟩,⟨Z1771,Z5190,Z1771,Z1771⟩,⟨(R Z2803 u102 102),(R (R (R Z6517 u52 52) u94 94) u116 116),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z472,Z3745,Z7340,Z472⟩,⟨Z1208,Z4704,Z1208,Z1208⟩,⟨Z2137,Z5371,Z2137,Z2137⟩,⟨Z2946,Z6731,Z2946,Z2946⟩⟩,⟨⟨Z663,Z3891,Z7647,Z663⟩,⟨(R u91 Z1381 91),(R Z4882 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2332,(R Z5737 u112 112),Z2332,Z2332⟩,⟨Z3179,Z6850,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,(R (R Z7032 u52 52) u116 116),(R u1 Z40 1)⟩,⟨Z896,Z4268,Z896,Z896⟩,⟨(R u91 Z1586 91),Z5096,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2613,(R Z6249 u94 94),Z2613,Z2613⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3574,(R Z7204 u94 94),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z4512,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5240 u112 112),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2834,Z6584,Z2834,Z2834⟩⟩,⟨⟨Z511,Z3786,Z7385,Z511⟩,⟨Z1235,(R Z4759 u8 8),Z1235,Z1235⟩,⟨Z2168,Z5417,Z2168,Z2168⟩,⟨(R u121 Z2978 121),(R Z6753 u94 94),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z691,(R Z4016 u8 8),(R (R (R Z7693 u52 52) u94 94) u116 116),Z691⟩,⟨(R u27 Z1398 27),Z4917,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R Z2376 u102 102) u112 112),(R Z5910 u94 94),(R (R Z2376 u102 102) u112 112),(R (R Z2376 u102 102) u112 112)⟩,⟨(R Z3208 u94 94),(R (R Z6880 u52 52) u116 116),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z87,Z3380,(R Z7057 u94 94),Z87⟩,⟨Z932,Z4320,Z932,Z932⟩,⟨(R Z1632 u16 16),Z5124,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u101 Z2729 101),(R Z6358 u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z382,Z3616,(R Z7242 u94 94),Z382⟩,⟨(R u85 Z1128 85),Z4576,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5303,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2887,(R (R Z6675 u52 52) u116 116),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z558 91),Z3829,Z7510,(R u91 Z558 91)⟩,⟨Z1253,(R Z4793 u8 8),Z1253,Z1253⟩,⟨(R u108 Z2259 108),Z5513,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R Z3074 u52 52),(R (R Z6775 u52 52) u116 116),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z738,Z4076,(R (R Z7755 u52 52) u116 116),Z738⟩,⟨Z1446,Z4979,Z1446,Z1446⟩,⟨Z2406,Z5995,Z2406,Z2406⟩,⟨Z3258,Z6914,Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z139,Z3439,(R Z7122 u94 94),Z139⟩,⟨(R u91 Z982 91),Z4384,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1712,Z5171,Z1712,Z1712⟩,⟨(R Z2774 u38 38),(R (R Z6477 u52 52) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u104 Z398 104),Z3661,(R (R Z7283 u52 52) u116 116),(R u104 Z398 104)⟩,⟨Z1180,Z4640,Z1180,Z1180⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),Z5341,(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,⟨(R u121 Z2930 121),Z6704,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u108 Z607 108),Z3866,(R (R Z7553 u52 52) u116 116),(R u108 Z607 108)⟩,⟨Z1347,(R Z4824 u8 8),Z1347,Z1347⟩,⟨(R u37 Z2290 37),Z5644,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3136 121),Z6824,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z765,Z4140,(R (R Z7787 u52 52) u116 116),Z765⟩,⟨Z1506,Z5048,Z1506,Z1506⟩,⟨(R u57 Z2499 57),Z6028,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3275,Z6956,Z3275,Z3275⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3303,(R (R Z7005 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z830,Z4220,(R (R Z7851 u52 52) u116 116),Z830⟩,⟨(R u27 Z1558 27),Z5077,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2584,(R Z6189 u94 94),Z2584,Z2584⟩⟩,⟨⟨Z247,Z3512,Z7172,Z247⟩,⟨(R Z1039 u116 116),Z4464,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1787,Z5196,Z1787,Z1787⟩,⟨Z2810,(R Z6528 u94 94),Z2810,Z2810⟩⟩,⟨⟨Z481,Z3750,(R Z7347 u94 94),Z481⟩,⟨Z1219,Z4720,Z1219,Z1219⟩,⟨(R u108 Z2145 108),(R Z5397 u112 112),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2950 57),(R Z6737 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z669 u69 69),Z3930,(R (R Z7656 u52 52) u116 116),(R Z669 u69 69)⟩,⟨(R u91 Z1385 91),(R (R Z4887 u8 8) u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2342,Z5829,Z2342,Z2342⟩,⟨Z3183,Z6855,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3339,Z7039,(R u1 Z44 1)⟩,⟨Z905,Z4280,Z905,Z905⟩,⟨(R u91 Z1596 91),Z5103,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2639,Z6269,Z2639,Z2639⟩⟩,⟨⟨(R Z322 u8 8),Z3579,(R (R Z7211 u52 52) u116 116),(R Z322 u8 8)⟩,⟨Z1108,(R Z4528 u112 112),Z1108,Z1108⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5245,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨Z2850,(R (R Z6588 u52 52) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u27 Z522 27),Z3810,(R (R Z7392 u52 52) u116 116),(R u27 Z522 27)⟩,⟨Z1239,(R Z4766 u8 8),Z1239,Z1239⟩,⟨(R Z2193 u44 44),Z5440,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2982 121),Z6759,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u80 Z701 80),(R Z4032 u8 8),(R Z7699 u94 94),(R u80 Z701 80)⟩,⟨(R u27 Z1402 27),Z4925,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2381 u102 102) u112 112),Z5958,(R (R Z2381 u102 102) u112 112),(R (R Z2381 u102 102) u112 112)⟩,⟨Z3219,(R Z6890 u94 94),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3386,Z7083,(R u1 Z99 1)⟩,⟨Z936,Z4336,Z936,Z936⟩,⟨(R u80 Z1651 80),Z5132,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u101 Z2738 101),Z6379,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u104 Z386 104),Z3632,Z7251,(R u104 Z386 104)⟩,⟨Z1137,Z4592,Z1137,Z1137⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z5314,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,⟨(R u104 Z2895 104),(R (R Z6691 u52 52) u116 116),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z579,Z3835,(R (R (R Z7518 u52 52) u94 94) u116 116),Z579⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4800 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2269 108),Z5526,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u108 Z3094 108),Z6794,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z747 u16 16),Z4092,Z7760,(R Z747 u16 16)⟩,⟨(R Z1469 u21 21),Z4988,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2429 u103 103) u112 112),Z6009,(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3263,(R Z6921 u94 94),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3446,(R (R Z7133 u52 52) u116 116),(R Z163 u8 8)⟩,⟨Z992,Z4400,Z992,Z992⟩,⟨(R Z1734 u38 38),(R Z5175 u112 112),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2779 u38 38),Z6481,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u1 Z417 1),Z3668,(R (R Z7289 u52 52) u116 116),(R u1 Z417 1)⟩,⟨(R u85 Z1187 85),(R Z4656 u112 112),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2096 121),Z5349,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2934 121),Z6714,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u108 Z611 108),Z3875,(R (R Z7557 u52 52) u116 116),(R u108 Z611 108)⟩,⟨(R Z1356 u94 94),(R Z4836 u8 8),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2304 101),Z5677,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3143 121),(R Z6829 u94 94),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z804 80),Z4156,Z7794,(R u80 Z804 80)⟩,⟨Z1511,Z5058,Z1511,Z1511⟩,⟨(R u121 Z2525 121),Z6080,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3279,Z6973,Z3279,Z3279⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3284,(R Z6982 u94 94),(R u1 Z9 1)⟩,⟨(R u80 Z811 80),Z4176,(R (R Z7837 u52 52) u116 116),(R u80 Z811 80)⟩,⟨Z1516,(R Z5066 u112 112),Z1516,Z1516⟩,⟨Z2551,Z6100,Z2551,Z2551⟩⟩,⟨⟨Z186,Z3465,Z7142,Z186⟩,⟨(R Z1011 u52 52),Z4420,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1758,Z5181,Z1758,Z1758⟩,⟨Z2788,(R Z6496 u94 94),Z2788,Z2788⟩⟩,⟨⟨(R u65 Z443 65),Z3718,(R (R Z7316 u52 52) u116 116),(R u65 Z443 65)⟩,⟨Z1194,Z4676,Z1194,Z1194⟩,⟨Z2117,Z5357,Z2117,Z2117⟩,⟨(R u121 Z2939 121),Z6722,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z640,Z3882,Z7564,Z640⟩,⟨(R u27 Z1368 27),(R Z4847 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2316 101),Z5696,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3158,Z6839,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3313 u112 112),Z7024,(R u65 Z33 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4240,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z5084,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2589 u116 116),(R (R Z6219 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z285,Z3563,Z7182,Z285⟩,⟨(R u85 Z1072 85),Z4484,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R Z1812 u103 103),Z5206,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2821,(R (R Z6554 u52 52) u116 116),Z2821,Z2821⟩⟩,⟨⟨Z501,Z3763,Z7356,Z501⟩,⟨(R Z1227 u8 8),(R Z4749 u8 8),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u108 Z2155 108),Z5403,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2955 57),(R (R Z6744 u52 52) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z678,(R Z3984 u8 8),(R (R Z7678 u52 52) u116 116),Z678⟩,⟨(R u91 Z1391 91),(R Z4901 u8 8),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2353 u38 38),(R Z5850 u112 112),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3195,Z6873,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3357,Z7048,(R u65 Z65 65)⟩,⟨Z920,Z4292,Z920,Z920⟩,⟨Z1615,Z5110,Z1615,Z1615⟩,⟨Z2646,Z6284,Z2646,Z2646⟩⟩,⟨⟨(R Z347 u69 69),Z3598,Z7232,(R Z347 u69 69)⟩,⟨Z1113,Z4548,Z1113,Z1113⟩,⟨(R u108 Z1859 108),Z5282,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2859,(R (R Z6659 u52 52) u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u91 Z544 91),Z3817,Z7397,(R u91 Z544 91)⟩,⟨Z1244,(R Z4781 u8 8),Z1244,Z1244⟩,⟨(R u108 Z2205 108),(R Z5488 u112 112),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6765,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4048 u8 8),(R Z7721 u94 94),(R u80 Z710 80)⟩,⟨(R u91 Z1423 91),Z4937,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2389,(R Z5985 u94 94),Z2389,Z2389⟩,⟨Z3239,Z6903,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3413,Z7108,(R u65 Z117 65)⟩,⟨(R u27 Z954 27),Z4356,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5137,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2753,Z6390,Z2753,Z2753⟩⟩,⟨⟨Z391,Z3641,(R (R Z7261 u52 52) u116 116),Z391⟩,⟨Z1156,Z4612,Z1156,Z1156⟩,⟨(R u37 Z1973 37),Z5325,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2915 57),(R (R Z6696 u52 52) u116 116),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u80 Z592 80),Z3858,Z7526,(R u80 Z592 80)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z4807 u8 8),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R u108 Z2274 108) u112 112),Z5579,(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,⟨(R u57 Z3110 57),(R (R Z6802 u52 52) u116 116),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u80 Z753 80),Z4112,(R (R Z7765 u52 52) u116 116),(R u80 Z753 80)⟩,⟨(R u85 Z1493 85),Z4999,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2438,(R (R Z6015 u52 52) u116 116),Z2438,Z2438⟩,⟨Z3268,Z6931,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3291,(R Z6990 u94 94),(R u1 Z15 1)⟩,⟨(R u80 Z820 80),Z4192,Z7841,(R u80 Z820 80)⟩,⟨Z1521,Z5070,Z1521,Z1521⟩,⟨(R Z2563 u52 52),(R (R Z6154 u52 52) u116 116),(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨Z190,Z3483,Z7162,Z190⟩,⟨Z1018,Z4436,Z1018,Z1018⟩,⟨Z1762,Z5185,Z1762,Z1762⟩,⟨Z2797,(R Z6510 u94 94),Z2797,Z2797⟩⟩,⟨⟨Z462,Z3724,Z7337,Z462⟩,⟨Z1203,Z4692,Z1203,Z1203⟩,⟨Z2134,Z5361,Z2134,Z2134⟩,⟨(R u121 Z2943 121),Z6728,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z647,Z3887,(R Z7640 u94 94),Z647⟩,⟨(R u91 Z1378 91),(R (R Z4869 u8 8) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2325,(R Z5734 u112 112),Z2325,Z2325⟩,⟨Z3174,Z6845,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3317,Z7029,(R u1 Z37 1)⟩,⟨Z887,Z4256,Z887,Z887⟩,⟨(R u91 Z1580 91),Z5090,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2593 u116 116),Z6232,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3569,Z7186,(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z4500,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1818,(R Z5228 u112 112),Z1818,Z1818⟩,⟨Z2829,Z6562,Z2829,Z2829⟩⟩,⟨⟨Z508,Z3780,Z7361,Z508⟩,⟨Z1232,(R Z4754 u8 8),Z1232,Z1232⟩,⟨(R u108 Z2159 108),Z5409,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2975 121),Z6748,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z688,(R Z4000 u8 8),(R (R Z7684 u52 52) u116 116),Z688⟩,⟨(R u27 Z1395 27),Z4909,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,Z5866,Z2362,Z2362⟩,⟨Z3205,Z6877,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,Z7052,(R u65 Z69 65)⟩,⟨Z928,Z4311,Z928,Z928⟩,⟨(R Z1629 u16 16),Z5119,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u37 Z2708 37),Z6291,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),Z3613,Z7236,(R (R Z352 u69 69) u103 103)⟩,⟨(R u85 Z1124 85),(R Z4564 u112 112),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1882 37),(R Z5296 u112 112),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2874,Z6668,Z2874,Z2874⟩⟩,⟨⟨(R u91 Z554 91),Z3824,Z7506,(R u91 Z554 91)⟩,⟨Z1248,(R Z4787 u8 8),Z1248,Z1248⟩,⟨(R u108 Z2253 108),Z5496,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6770,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z724,Z4064,(R (R (R Z7729 u52 52) u94 94) u116 116),Z724⟩,⟨(R u91 Z1427 91),Z4947,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2398,Z5990,Z2398,Z2398⟩,⟨Z3247,Z6911,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3433,Z7116,(R u65 Z127 65)⟩,⟨(R u91 Z977 91),Z4372,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5163,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2766,Z6457,Z2766,Z2766⟩⟩,⟨⟨(R u104 Z395 104),Z3651,Z7280,(R u104 Z395 104)⟩,⟨(R u85 Z1176 85),Z4628,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),(R Z5333 u112 112),(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112)⟩,⟨(R u57 Z2924 57),(R (R Z6700 u52 52) u116 116),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u80 Z603 80),Z3862,Z7530,(R u80 Z603 80)⟩,⟨Z1329,(R Z4811 u8 8),Z1329,Z1329⟩,⟨(R u37 Z2281 37),Z5595,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z3118 57),Z6819,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4128,Z7782,(R u80 Z758 80)⟩,⟨Z1503,Z5030,Z1503,Z1503⟩,⟨(R u57 Z2490 57),Z6019,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3272,Z6953,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3297,(R (R Z6997 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R (R u80 Z827 80) u112 112),Z4208,Z7846,(R (R u80 Z827 80) u112 112)⟩,⟨Z1526,Z5074,Z1526,Z1526⟩,⟨Z2573,Z6168,Z2573,Z2573⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3508,(R (R Z7169 u52 52) u116 116),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1036,Z4452,Z1036,Z1036⟩,⟨Z1773,Z5191,Z1773,Z1773⟩,⟨(R Z2804 u102 102),(R (R (R Z6518 u52 52) u94 94) u116 116),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z475,Z3746,Z7341,Z475⟩,⟨Z1210,Z4708,Z1210,Z1210⟩,⟨(R Z2138 u44 44),Z5372,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u57 Z2947 57),Z6732,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z665 u69 69),Z3914,(R (R Z7648 u52 52) u116 116),(R Z665 u69 69)⟩,⟨(R u91 Z1382 91),(R (R Z4883 u8 8) u112 112),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2335,Z5741,Z2335,Z2335⟩,⟨Z3180,Z6851,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3323,(R (R Z7033 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z898,Z4272,Z898,Z898⟩,⟨(R u91 Z1590 91),Z5099,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2616 u52 52),(R Z6251 u94 94),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z300,Z3575,Z7205,Z300⟩,⟨Z1095,Z4516,Z1095,Z1095⟩,⟨(R u104 Z1845 104),Z5241,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2837,(R (R Z6585 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u27 Z515 27),Z3787,Z7386,(R u27 Z515 27)⟩,⟨Z1236,(R (R Z4761 u8 8) u112 112),Z1236,Z1236⟩,⟨Z2170,Z5425,Z2170,Z2170⟩,⟨(R u121 Z2979 121),Z6754,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4020 u8 8),(R Z7694 u94 94),(R Z694 u16 16)⟩,⟨(R u27 Z1399 27),Z4918,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R Z2377 u102 102) u112 112),Z5918,(R (R Z2377 u102 102) u112 112),(R (R Z2377 u102 102) u112 112)⟩,⟨(R Z3209 u94 94),Z6881,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z7058,Z88⟩,⟨Z933,Z4324,Z933,Z933⟩,⟨(R u80 Z1640 80),Z5125,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u101 Z2732 101),Z6362,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u104 Z383 104),Z3618,(R (R (R Z7244 u52 52) u94 94) u116 116),(R u104 Z383 104)⟩,⟨(R u85 Z1131 85),Z4580,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1898 101),Z5304,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u104 Z2888 104),(R (R Z6676 u52 52) u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z560,Z3830,(R Z7512 u94 94),Z560⟩,⟨Z1254,(R Z4797 u8 8),Z1254,Z1254⟩,⟨(R u108 Z2263 108),(R Z5514 u112 112),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R (R Z3076 u44 44) u52 52),Z6776,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z739,Z4080,Z7756,Z739⟩,⟨Z1447,Z4983,Z1447,Z1447⟩,⟨Z2420,Z6005,Z2420,Z2420⟩,⟨Z3259,Z6915,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z141,Z3441,(R (R (R Z7124 u52 52) u94 94) u116 116),Z141⟩,⟨Z985,Z4388,Z985,Z985⟩,⟨Z1726,(R Z5172 u112 112),Z1726,Z1726⟩,⟨(R Z2776 u38 38),(R (R Z6478 u52 52) u116 116),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u104 (R u80 Z399 80) 104),Z3663,Z7285,(R u104 (R u80 Z399 80) 104)⟩,⟨Z1182,Z4644,Z1182,Z1182⟩,⟨(R u57 Z2067 57),Z5346,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2931 121),Z6710,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u80 Z608 80),Z3868,Z7554,(R u80 Z608 80)⟩,⟨Z1353,(R Z4826 u8 8),Z1353,Z1353⟩,⟨(R u37 Z2291 37),Z5647,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3137 121),(R (R Z6825 u52 52) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,Z4144,(R (R Z7791 u52 52) u116 116),Z768⟩,⟨Z1507,Z5049,Z1507,Z1507⟩,⟨(R u121 Z2516 121),Z6046,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3276,Z6958,Z3276,Z3276⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3305,Z7006,(R u65 Z26 65)⟩,⟨(R Z852 u21 21),Z4224,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1559 27),Z5079,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2585,Z6194,Z2585,Z2585⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3545,Z7174,(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1040 u116 116),Z4468,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1788,Z5199,Z1788,Z1788⟩,⟨Z2811,Z6546,Z2811,Z2811⟩⟩,⟨⟨Z484,Z3756,(R (R (R Z7349 u52 52) u94 94) u116 116),Z484⟩,⟨(R Z1222 u8 8),Z4724,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u108 Z2147 108),(R Z5398 u112 112),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2951 57),Z6738,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z670 u69 69),Z3950,Z7673,(R Z670 u69 69)⟩,⟨(R u91 Z1387 91),(R (R Z4888 u8 8) u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2345,(R Z5844 u112 112),Z2345,Z2345⟩,⟨Z3184,Z6869,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3341,Z7041,(R u1 Z45 1)⟩,⟨Z906,Z4284,Z906,Z906⟩,⟨(R u91 Z1597 91),Z5106,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2641 u116 116),Z6272,(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R Z323 u8 8),Z3589,Z7212,(R Z323 u8 8)⟩,⟨Z1109,Z4532,Z1109,Z1109⟩,⟨(R u104 Z1851 104),Z5252,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2853 u103 103),Z6596,(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u27 Z524 27),Z3811,(R (R Z7393 u52 52) u116 116),(R u27 Z524 27)⟩,⟨Z1240,(R Z4767 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2197 108),Z5442,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2998,(R (R Z6760 u52 52) u116 116),Z2998,Z2998⟩⟩,⟨⟨Z702,(R Z4036 u8 8),(R (R (R Z7701 u52 52) u94 94) u116 116),Z702⟩,⟨(R u27 Z1403 27),(R Z4930 u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2382,Z5960,Z2382,Z2382⟩,⟨Z3232,Z6891,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3388,(R Z7084 u94 94),(R u1 Z100 1)⟩,⟨(R u27 Z938 27),Z4340,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u80 Z1652 80),Z5133,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u101 Z2740 101),(R (R Z6385 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u80 Z387 80),Z3633,Z7252,(R u80 Z387 80)⟩,⟨Z1140,(R Z4596 u112 112),Z1140,Z1140⟩,⟨(R u37 Z1969 37),Z5318,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u104 Z2899 104),(R (R Z6692 u52 52) u116 116),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z586 u16 16),Z3837,(R Z7519 u94 94),(R Z586 u16 16)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4802 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R u108 Z2270 108) u112 112),Z5529,(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,⟨(R u108 Z3097 108),(R Z6795 u94 94),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4096 u112 112),Z7761,(R Z748 u16 16)⟩,⟨Z1470,Z4994,Z1470,Z1470⟩,⟨(R (R Z2430 u103 103) u112 112),Z6011,(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3264,Z6922,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3449,Z7134,(R Z164 u8 8)⟩,⟨Z995,Z4404,Z995,Z995⟩,⟨(R Z1735 u38 38),(R Z5176 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2780,Z6483,Z2780,Z2780⟩⟩,⟨⟨Z429,Z3670,Z7290,Z429⟩,⟨(R u85 Z1188 85),(R Z4660 u112 112),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2102 121),Z5350,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2935 121),Z6715,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z618,Z3876,Z7558,Z618⟩,⟨Z1357,(R Z4838 u8 8),Z1357,Z1357⟩,⟨(R u101 Z2307 101),(R Z5688 u112 112),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3144 121),(R Z6830 u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z805 80),Z4160,Z7795,(R u80 Z805 80)⟩,⟨Z1512,Z5059,Z1512,Z1512⟩,⟨(R u121 Z2529 121),Z6084,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3280,Z6976,Z3280,Z3280⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40849 ok40849)
