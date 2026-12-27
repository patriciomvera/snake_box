import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s34205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 10537345169) (lf 1035944475614822484) (lf 10537345169) (lf 10537345169)) (node (lf 95509714830349899919687708) (lf 130849266171955) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 1585337444088922204) (lf 8117459186528457113620) (lf 1585337444088922204) (lf 1585337444088922204))) (node (node (lf 9740205152083657170948) (lf 3211601) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 26940786663461) (lf 1144037460319125600) (lf 26940786663461) (lf 26940786663461)) (node (lf 56630687899719) (lf 8117206978352254140424) (lf 56630687899719) (lf 56630687899719)) (node (lf 8523735087) (lf 8191246171619522560036) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 16040583343) (lf 9150593961442522431532) (lf 16040583343) (lf 16040583343)) (node (lf 51132995510293) (lf 8117234002149041668108) (lf 51132995510293) (lf 51132995510293)) (node (lf 2040055) (lf 140750642741316) (lf 2040055) (lf 2040055))) (node (node (lf 85232590831888008332066826) (lf 1035935127282958366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 891811142442729492) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 738668409583337486) (lf 14967087323) (lf 14967087323)) (lf 70927023808609))) (node (node (node (lf 1597603) (lf 3375401) (lf 1597603) (lf 1597603)) (node (lf 10699552943005363372067) (lf 1144039662764933220) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12953575599) (lf 999907975236206643) (lf 12953575599) (lf 12953575599)) (node (lf 6778806307) (lf 8117306067439661121562) (lf 6778806307) (lf 6778806307))) (node (node (lf 1206980094170578948) (lf 3178845) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716705222793) (lf 6641602571436743295004) (lf 101716705222793) (lf 101716705222793)) (node (lf 44535120453641) (lf 9445426594857286320136) (lf 44535120453641) (lf 44535120453641)) (node (lf 1007733) (lf 7305793455477668479024) (lf 1007733) (lf 1007733))) (node (node (lf 117108525670533) (lf 107215269789760) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526761) (lf 9372062987713613070400) (lf 97318524526761) (lf 97318524526761)) (node (lf 134705007206549) (lf 90169349013516) (lf 134705007206549) (lf 134705007206549)) (node (lf 8523833403) (lf 1071977664975962192) (lf 8523833403) (lf 8523833403))) (node (node (lf 51129237069845) (lf 1026927928967725100) (lf 51129237069845) (lf 51129237069845)) (node (lf 3825541145) (lf 98416626106394) (lf 3825541145) (lf 3825541145)) (node (lf 68725987057693) (lf 8117450176030667472910) (lf 68725987057693) (lf 68725987057693)) (lf 141304359002305))) (node (node (node (lf 13221568645) (lf 3506487) (lf 13221568645) (lf 13221568645)) (node (lf 88255274414894044026257412) (lf 1144000076923781148) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11806492703664705568816) (lf 135805658841168) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 16443547813) (lf 107762474844186) (lf 16443547813) (lf 16443547813))) (node (node (lf 96216999387271) (lf 3359079) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538393350181) (lf 7379454321087469649950) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465223) (lf 9445615746041636225032) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 120958090969136) (lf 2023603) (lf 2023603))) (node (node (lf 10671546515) (lf 878307490654584856) (lf 10671546515) (lf 10671546515)) (node (lf 434227) (lf 9127223304) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 8191246158425383026700) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14020102025498824769596)) (node (node (lf 14832345229) (lf 1116999922052169780) (lf 14832345229) (lf 14832345229)) (node (lf 67624059232283) (lf 11006828580) (lf 67624059232283) (lf 67624059232283)) (node (lf 1135028616763703452) (lf 140747018862606) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3227907))) (node (node (node (lf 10134560903) (lf 3547567) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 837768496401563700) (lf 1368103) (lf 1368103)) (node (lf 1859779) (lf 17181335680) (lf 1859779) (lf 1859779)) (node (lf 9076870067985174806694) (lf 130852219371546) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9731940489) (lf 3473779) (lf 9731940489) (lf 9731940489)) (node (lf 61026184060943) (lf 7822320299542938452008) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978770998018190) (lf 130851011411976) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852564533) (lf 15972810812) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893333) (lf 954870333855924252) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 999897532962947084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101141145) (lf 140746884644876) (lf 15101141145) (lf 15101141145)) (lf 141304358985919)) (node (node (lf 10671546511) (lf 1026927930309902400) (lf 10671546511) (lf 10671546511)) (node (lf 68723570860085) (lf 11812134960) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 7305703368091958116372) (lf 140202699612375) (lf 140202699612375)) (lf 3293453)))) (node (node (node (node (lf 286727) (lf 3244315) (lf 286727) (lf 286727)) (node (lf 15101075613) (lf 1008923977362178134) (lf 15101075613) (lf 15101075613)) (node (lf 4362592315) (lf 1112510067393658948) (lf 4362592315) (lf 4362592315)) (node (lf 141302345490653) (lf 999880487445594132) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 110511187435657) (lf 3162451) (lf 110511187435657) (lf 110511187435657)) (node (lf 26940786647049) (lf 7379454317788934766616) (lf 26940786647049) (lf 26940786647049)) (node (lf 98531217821732469624815622) (lf 6493920521460625080328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773255855) (lf 990882084149657636) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004497941) (lf 3473791) (lf 29139004497941) (lf 29139004497941)) (node (lf 8781505959783715618958) (lf 8264979113515059462196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832804051) (lf 693631312455745548) (lf 14832804051) (lf 14832804051)) (node (lf 2039929) (lf 1071965570347958342) (lf 2039929) (lf 2039929))) (node (node (lf 102815008792731) (lf 878296496611885096) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564823) (lf 999897533499818004) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 7231916388498450808846) (lf 14967070931) (lf 14967070931)) (lf 70927023611969))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1409359877) (lf 1409359877)) (node (lf 1368227) (lf 1135043458626453624) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 16577511494) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 792718202181648410) (lf 15504007331) (lf 15504007331))) (node (node (lf 95117487743109) (lf 3162463) (lf 95117487743109) (lf 95117487743109)) (node (lf 828755251310133384) (lf 6862999529118679597084) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 9445471630853560107016) (lf 110514274869385) (lf 110514274869385)) (node (lf 1007715) (lf 107763951239216) (lf 1007715) (lf 1007715))) (node (node (lf 7822230220957885309074) (lf 117660831580246) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783057) (lf 1466487) (lf 106114751783057) (lf 106114751783057)) (node (lf 52232641470535) (lf 8117360102938608271372) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980598971) (lf 17180917840) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537050976269) (lf 878307492130979886) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416622761) (lf 10335182874) (lf 12416622761) (lf 12416622761)) (node (lf 12839492374438441861148) (lf 9445615749340171108366) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224751841))) (node (node (node (lf 11074183301) (lf 3440955) (lf 11074183301) (lf 11074183301)) (node (lf 99517413531813) (lf 810740301567524904) (lf 99517413531813) (lf 99517413531813)) (node (lf 17248559295) (lf 14764703795) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 8117459189826991996954) (lf 1892455) (lf 1892455))) (node (node (lf 113811198697607) (lf 3506535) (lf 113811198697607) (lf 113811198697607)) (node (lf 11879686309) (lf 8264916056523206393896) (lf 11879686309) (lf 11879686309)) (node (lf 6375989319) (lf 990866690986868744) (lf 6375989319) (lf 6375989319)) (node (lf 1859795) (lf 130853695766576) (lf 1859795) (lf 1859795))) (node (node (lf 14429642887) (lf 1035935126880305176) (lf 14429642887) (lf 14429642887)) (node (lf 1482931) (lf 1153019920025387016) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 990868890010124300) (lf 14430150809) (lf 14430150809)) (lf 17249050869)) (node (node (lf 17044242358287) (lf 900827140340645946) (lf 17044242358287) (lf 17044242358287)) (node (lf 11585104751532957909018) (lf 891809487940640816) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825498701911) (lf 7305604288900155785236) (lf 69825498701911) (lf 69825498701911)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3260741) (lf 11208351879) (lf 11208351879)) (node (lf 6912532515) (lf 864793392700719162) (lf 6912532515) (lf 6912532515)) (node (lf 11953868501719538221060) (lf 5682227753418909384712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980418733) (lf 792723699739787300) (lf 16980418733) (lf 16980418733))) (node (node (lf 792713258540826760) (lf 3408249) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11879702695) (lf 8265096200508301541416) (lf 11879702695) (lf 11879702695)) (node (lf 5704933395) (lf 7231763265011608305676) (lf 5704933395) (lf 5704933395)) (node (lf 16712114389) (lf 8781541999571487998020) (lf 16712114389) (lf 16712114389))) (node (node (lf 12416393365) (lf 1035935127148740636) (lf 12416393365) (lf 12416393365)) (node (lf 466967) (lf 16577036300) (lf 466967) (lf 466967)) (node (lf 1008923978503880856) (lf 8117234003248553295886) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824415)) (node (node (lf 14966841503) (lf 1144021520621748288) (lf 14966841503) (lf 14966841503)) (node (lf 35738221977645) (lf 107756703416371) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371954918371161194702) (lf 96766955749396) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3408159) (lf 1204357) (lf 1204357)) (node (lf 15101075601) (lf 1026943873429831776) (lf 15101075601) (lf 15101075601)) (node (lf 4228341807) (lf 16577495108) (lf 4228341807) (lf 4228341807)) (node (lf 17248821471) (lf 8191345242015231868948) (lf 17248821471) (lf 17248821471))) (node (node (lf 7379454313395251101828) (lf 3473749) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10920724715757726105608) (lf 9371657643955939688476) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 8486466157489772093634) (lf 81372987424776) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139654017433774) (lf 1153011673150914596) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 46732801187861) (lf 107212853870620) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719405) (lf 9298167918430513791028) (lf 3288719405) (lf 3288719405)) (node (lf 117112149942421) (lf 8117261023746805940236) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693423836756623416) (lf 8781641079862801956934) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 837756402579759250) (lf 1135014319756378152) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 2023575) (lf 16577101844) (lf 2023575) (lf 2023575)) (node (lf 16846119067) (lf 8191147080333092323342) (lf 16846119067) (lf 16846119067)) (lf 8658067553))) (node (node (node (lf 2483134469) (lf 3309873) (lf 2483134469) (lf 2483134469)) (node (lf 55528088969251) (lf 1008889889079164952) (lf 55528088969251) (lf 55528088969251)) (node (lf 17114325151) (lf 135804450734160) (lf 17114325151) (lf 17114325151)) (node (lf 64328208785445) (lf 8781442897289941483546) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 94567664820356) (lf 3375457) (lf 94567664820356) (lf 94567664820356)) (node (lf 12550791341) (lf 7084387479601361141788) (lf 12550791341) (lf 12550791341)) (node (lf 745551) (lf 96766150443016) (lf 745551) (lf 745551)) (node (lf 679987) (lf 8191246178216592326704) (lf 679987) (lf 679987))) (node (node (lf 1677910035) (lf 126456924602470) (lf 1677910035) (lf 1677910035)) (node (lf 106114751733905) (lf 693629112828510216) (lf 106114751733905) (lf 106114751733905)) (node (lf 12618104422856248573974) (lf 882782497342455820) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1144052860663316666) (lf 140752253354076) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 10537361557) (lf 1144021519413788718) (lf 10537361557) (lf 10537361557)) (node (lf 12953526425) (lf 90163980427300) (lf 12953526425) (lf 12953526425)) (node (lf 139103053766869) (lf 990869989521752078) (lf 139103053766869) (lf 139103053766869)) (lf 1157564759124410592))) (node (node (node (lf 1105927) (lf 3309885) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 963862688898400296) (lf 125906229502117) (lf 125906229502117)) (node (lf 17248559281) (lf 1071977664975962163) (lf 17248559281) (lf 17248559281)) (node (lf 13208400242012120989734) (lf 10335420442) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 927837191354318991) (lf 3539307) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1417381) (lf 6862999535715749363752) (lf 1417381) (lf 1417381)) (node (lf 6375989263) (lf 1152996279988125704) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 1071964470836232252) (lf 8389599349) (lf 8389599349))) (node (node (lf 31337759285257) (lf 878288799225069596) (lf 31337759285257) (lf 31337759285257)) (node (lf 1482805) (lf 792710503654096908) (lf 1482805) (lf 1482805)) (node (lf 14430052505) (lf 1152998479011381260) (lf 14430052505) (lf 14430052505)) (lf 1153060609606975708)) (node (node (lf 10551816850382935736334) (lf 1035935129162006586) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 16845856923) (lf 990890336124108848) (lf 16845856923) (lf 16845856923)) (node (lf 69825364418591) (lf 6493992585651732906004) (lf 69825364418591) (lf 69825364418591)) (lf 3178761))) (node (node (node (lf 7305658333200028598407) (lf 3211591) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 1116998270368809024) (lf 11342766215) (lf 11342766215)) (node (lf 125908377215173) (lf 8117197971152999383048) (lf 125908377215173) (lf 125908377215173)) (node (lf 2064556) (lf 891802890870947876) (lf 2064556) (lf 2064556))) (node (node (lf 1812127763) (lf 3506553) (lf 1812127763) (lf 1812127763)) (node (lf 97318524477583) (lf 7084360466799689891884) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 8781289767206029213708) (lf 14430150867) (lf 14430150867)) (node (lf 16980549813) (lf 1071964470836330564) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393365) (lf 878297595452440606) (lf 12416393365) (lf 12416393365)) (node (lf 516119) (lf 9529876494) (lf 516119) (lf 516119)) (node (lf 1117015867118911640) (lf 6493947546356924235790) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 9445881521099734106302)) (node (node (lf 8191210140077751713934) (lf 1026930679290298440) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311917) (lf 108856349261875) (lf 68723839311917) (lf 68723839311917)) (node (lf 9371954918370892693662) (lf 1071938082557100052) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3195157)))) (node (node (node (node (lf 1335431) (lf 3391779) (lf 1335431) (lf 1335431)) (node (lf 1008911880251736208) (lf 1144037463741677664) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 8523341871) (lf 135802974240838) (lf 8523341871) (lf 8523341871)) (node (lf 2105569) (lf 122055723565076) (lf 2105569) (lf 2105569))) (node (node (lf 106507) (lf 3424599) (lf 106507) (lf 106507)) (node (lf 97318121824393) (lf 7379454319987958022172) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486466157489704943750) (lf 8117261021547782684680) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449747505) (lf 130852890460196) (lf 7449747505) (lf 7449747505))) (node (node (lf 83418980840616371454885892) (lf 107213927612460) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3288703017) (lf 9298167921729048674362) (lf 3288703017) (lf 3288703017)) (node (lf 16443416773) (lf 6493992581253686394892) (lf 16443416773) (lf 16443416773)) (node (lf 2056315) (lf 140750776959046) (lf 2056315) (lf 2056315))) (node (node (lf 981886983952621714) (lf 900827139401121836) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 8120639541) (lf 792718200235491354) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057755) (lf 990869989521588238) (lf 68725987057755) (lf 68725987057755)) (lf 70926620958785))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 954848892573876252) (lf 55528894341157) (lf 55528894341157)) (node (lf 70922862567473) (lf 1466448) (lf 70922862567473) (lf 70922862567473)) (node (lf 15369789637) (lf 10335256602) (lf 15369789637) (lf 15369789637))) (node (node (lf 9961593097067773902854) (lf 3539297) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 12483674284) (lf 9150593952646429409308) (lf 12483674284) (lf 12483674284)) (node (lf 1794255) (lf 1071931485487333384) (lf 1794255) (lf 1794255)) (node (lf 2007267) (lf 999895880608383024) (lf 2007267) (lf 2007267))) (node (node (lf 10268893331) (lf 878287699444989976) (lf 10268893331) (lf 10268893331)) (node (lf 864788446912544912) (lf 891811141637423112) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14967038151) (lf 882782498147827724) (lf 14967038151) (lf 14967038151)) (lf 14020102025499227619420)) (node (node (lf 121506572230805) (lf 954870335466537012) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622809) (lf 990882084149420068) (lf 16711622809) (lf 16711622809)) (node (lf 139103053717661) (lf 8781641049076476379150) (lf 139103053717661) (lf 139103053717661)) (lf 1157564758855778496))) (node (node (node (lf 4764803079) (lf 3375425) (lf 4764803079) (lf 4764803079)) (node (lf 8412490009117514285188) (lf 837764098355052588) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 680003) (lf 1153043558988234803) (lf 680003) (lf 680003)) (node (lf 1108016365720846534) (lf 120956614574106) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 97316511015053) (lf 3457393) (lf 97316511015053) (lf 97316511015053)) (node (lf 11611185293) (lf 9297996775047603634216) (lf 11611185293) (lf 11611185293)) (node (lf 13893165199) (lf 9445723832432693313544) (lf 13893165199) (lf 13893165199)) (node (lf 8389566565) (lf 655420) (lf 8389566565) (lf 8389566565))) (node (node (lf 1261038683667218440) (lf 878304192388087836) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 101716973625493) (lf 891811141905858572) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711852233) (lf 9445723834631716569100) (lf 16711852233) (lf 16711852233)) (lf 115457138711704186634616894)) (node (node (lf 10671579287) (lf 900827140743299136) (lf 10671579287) (lf 10671579287)) (node (lf 35738222026781) (lf 999897535378866224) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202833862875) (lf 8117306064141126238228) (lf 140202833862875) (lf 140202833862875)) (lf 3178765))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11745419399) (lf 1035937875122503752) (lf 11745419399) (lf 11745419399)) (node (lf 1026930679425286276) (lf 9445363544462503018504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8523735147) (lf 107763145932836) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161191059) (lf 3375485) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 7084387488397454164012) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 666609714691473420) (lf 1744981) (lf 1744981)) (node (lf 991351) (lf 122058944790596) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 954870333990141982) (lf 1269787) (lf 1269787)) (node (lf 1564857) (lf 738671706172063764) (lf 1564857) (lf 1564857)) (node (lf 8255152219) (lf 8781343811501069385742) (lf 8255152219) (lf 8255152219)) (lf 2105473)) (node (node (lf 15100797081) (lf 1144024269602144328) (lf 15100797081) (lf 15100797081)) (node (lf 68723570810909) (lf 491571) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329693) (lf 107762072190996) (lf 70925010329693) (lf 70925010329693)) (lf 3375385))))) (node (node (node (node (node (lf 155653) (lf 3522841) (lf 155653) (lf 155653)) (node (lf 12953297049) (lf 1117009268907638868) (lf 12953297049) (lf 12953297049)) (node (lf 95509714830349899919622172) (lf 1112497972765573188) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1585337444088922192) (lf 108861583835156) (lf 1585337444088922192) (lf 1585337444088922192))) (node (node (lf 110512261111943) (lf 3244369) (lf 110512261111943) (lf 110512261111943)) (node (lf 22542605918217) (lf 1144050654458658936) (lf 22542605918217) (lf 22542605918217)) (node (lf 98531217821735768226848834) (lf 78074452492296) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 61030076833839) (lf 108862657576996) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 15944596496403) (lf 3359103) (lf 15944596496403) (lf 15944596496403)) (node (lf 16040452239) (lf 9371954890327439704108) (lf 16040452239) (lf 16040452239)) (node (lf 64327672045589) (lf 81373255860236) (lf 64327672045589) (lf 64327672045589)) (node (lf 2089207) (lf 990900775847329862) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897477251082) (lf 1116999920575774750) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 81369229582356) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 8117306060842591354894) (lf 14832853203) (lf 14832853203)) (lf 70927023808577))) (node (node (node (lf 873787397950718084) (lf 3408169) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11208532131) (lf 1117019164512288870) (lf 11208532131) (lf 11208532131)) (node (lf 12953575583) (lf 13288128563) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 90170288537626) (lf 7181492323) (lf 7181492323))) (node (node (lf 1206988890263601156) (lf 3195229) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 6789194545579406164104) (lf 6862963500321660567580) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120437257) (lf 738665111048454152) (lf 44535120437257) (lf 44535120437257)) (node (lf 958547) (lf 882802289357127728) (lf 958547) (lf 958547))) (node (node (lf 117110136348821) (lf 109960827043851) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 9372063005305799114848) (lf 106114751783085) (lf 106114751783085)) (node (lf 134704470204565) (lf 7231916387398939181068) (lf 134704470204565) (lf 134704470204565)) (node (lf 8255266875) (lf 14898937936) (lf 8255266875) (lf 8255266875))) (node (node (lf 33537051025421) (lf 1116999921515298860) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120639529) (lf 135800021450778) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 8191237152325639897102) (lf 68725718556701) (lf 68725718556701)) (lf 141304358969569))) (node (node (node (lf 10000375941) (lf 3522871) (lf 10000375941) (lf 10000375941)) (node (lf 88255274414894044227608580) (lf 810734804009386014) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 11806492703664571351088) (lf 140746078945331) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 15369543845) (lf 8781532969282489057306) (lf 15369543845) (lf 15369543845))) (node (node (lf 96217938927759) (lf 3408231) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941055082509) (lf 6641602572536254922782) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005711) (lf 891787498379329544) (lf 6376005711) (lf 6376005711)) (node (lf 2056419) (lf 8781641067768174051376) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 900827138058944536) (lf 14429642899) (lf 14429642899)) (node (lf 483379) (lf 12013600776) (lf 483379) (lf 483379)) (node (lf 15101255893) (lf 108861046964236) (lf 15101255893) (lf 15101255893)) (lf 17249050875)) (node (node (lf 121506572181645) (lf 1135014320561684532) (lf 121506572181645) (lf 121506572181645)) (node (lf 11585104751533025091634) (lf 16577232932) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1135030266232471708) (lf 6493947549655459119124) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3252619))) (node (node (node (lf 11208302727) (lf 3178821) (lf 11208302727) (lf 11208302727)) (node (lf 2751782947) (lf 864790094165835828) (lf 2751782947) (lf 2751782947)) (node (lf 1613893) (lf 17181892736) (lf 1613893) (lf 1613893)) (node (lf 7449960547) (lf 140747824168986) (lf 7449960547) (lf 7449960547))) (node (node (lf 97316510998665) (lf 3539315) (lf 97316510998665) (lf 97316510998665)) (node (lf 61026049777679) (lf 8265042157312772997160) (lf 61026049777679) (lf 61026049777679)) (node (lf 6510223433) (lf 140746616209416) (lf 6510223433) (lf 6510223433)) (node (lf 7852433461) (lf 17180917820) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893321) (lf 963877533110681628) (lf 10268893321) (lf 10268893321)) (node (lf 1098977826827436180) (lf 9395658764) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950489) (lf 6493920524759159963662) (lf 16711950489) (lf 16711950489)) (lf 141304358887647)) (node (node (lf 14966579351) (lf 1035935129564659776) (lf 14966579351) (lf 14966579351)) (node (lf 33539064438813) (lf 16577331248) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699612319) (lf 792714903646765076) (lf 140202699612319) (lf 140202699612319)) (lf 3326221)))) (node (node (node (node (lf 286739) (lf 3277083) (lf 286739) (lf 286739)) (node (lf 12953264273) (lf 1035945575126450262) (lf 12953264273) (lf 12953264273)) (node (lf 4362592303) (lf 1112511166905303108) (lf 4362592303) (lf 4362592303)) (node (lf 15101321437) (lf 9932767252) (lf 15101321437) (lf 15101321437))) (node (node (lf 110512261177481) (lf 3342675) (lf 110512261177481) (lf 110512261177481)) (node (lf 31338833158153) (lf 9150395792063801491480) (lf 31338833158153) (lf 31338833158153)) (node (lf 98531217821735768159698950) (lf 666607515668217864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139654017630414) (lf 999889283538616356) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 46731190542357) (lf 126456924258315) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 14295916741) (lf 7231817308207136849932) (lf 14295916741) (lf 14295916741)) (node (lf 1693423836756623476) (lf 1153030364848586822) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 120409073885339) (lf 878300894658461736) (lf 120409073885339) (lf 120409073885339)) (node (lf 2023615) (lf 9932529684) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 7305703364793423233038) (lf 16846151899) (lf 16846151899)) (lf 8658067577))) (node (node (node (lf 2483101701) (lf 3440943) (lf 2483101701) (lf 2483101701)) (node (lf 1859747) (lf 1144050657881211000) (lf 1859747) (lf 1859747)) (node (lf 17114325179) (lf 1153030368271532102) (lf 17114325179) (lf 17114325179)) (node (lf 1035953273856082082) (lf 8117360110635189665818) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 95118293082253) (lf 3211615) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099802173576) (lf 7084360458003596869660) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 13490512009) (lf 7305703361494888349704) (lf 13490512009) (lf 13490512009)) (node (lf 1007699) (lf 8781532981377116962864) (lf 1007699) (lf 1007699))) (node (node (lf 7822230218758660702340) (lf 123154966773827) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751766697) (lf 806221308240166920) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232641372183) (lf 8191147079233580695564) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114816731) (lf 1153052355081388112) (lf 17114816731) (lf 17114816731))) (node (node (lf 51129237020685) (lf 900827139535339566) (lf 51129237020685) (lf 51129237020685)) (node (lf 12416622745) (lf 12013748250) (lf 12416622745) (lf 12416622745)) (node (lf 12839492372788973043740) (lf 8117459183229922230286) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 141304224751809))) (node (node (node (lf 13221666949) (lf 3522875) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 837761899331797032) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953526449) (lf 14765416540) (lf 12953526449) (lf 12953526449)) (node (lf 61029808365639) (lf 108861986488346) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 783713206245908614) (lf 3539303) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686285) (lf 9297933724652820332584) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 999873890375827464) (lf 7449731143) (lf 7449731143)) (node (lf 1859763) (lf 140749300564016) (lf 1859763) (lf 1859763))) (node (node (lf 7895918115861830975622) (lf 1116999920173121560) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 1153057303420731400) (lf 1532083) (lf 1532083)) (node (lf 15101255881) (lf 999876089399083020) (lf 15101255881) (lf 15101255881)) (lf 141304224719069)) (node (node (lf 52228882915343) (lf 954870335869190202) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325083) (lf 891811144321777712) (lf 12819325083) (lf 12819325083)) (node (lf 53332690001951) (lf 693635711844433940) (lf 53332690001951) (lf 53332690001951)) (lf 3358983))) (node (node (node (lf 13355835527) (lf 3293509) (lf 13355835527) (lf 13355835527)) (node (lf 6912598055) (lf 900822189719748666) (lf 6912598055) (lf 6912598055)) (node (lf 11953940559313576148996) (lf 630578718649188360) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2064612) (lf 8117360116132747804708) (lf 2064612) (lf 2064612))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 9298113868637915480104) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 7305550241306580729868) (lf 6107619411) (lf 6107619411)) (node (lf 16712114357) (lf 9445624786226239815748) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253525) (lf 1116999920441557020) (lf 1253525) (lf 1253525)) (node (lf 516147) (lf 1071955127001006092) (lf 516147) (lf 516147)) (node (lf 1117015867253227672) (lf 81373390077966) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578824383)) (node (node (lf 122606218076303) (lf 954873085252239432) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221977629) (lf 107764152565820) (lf 35738221977629) (lf 35738221977629)) (node (lf 8265145767599913156766) (lf 882786895388966932) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3440927) (lf 1335429) (lf 1335429)) (node (lf 864778000343957648) (lf 1035951072684589152) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 4228341791) (lf 1112519962998456388) (lf 4228341791) (lf 4228341791)) (node (lf 17248821469) (lf 120956211920916) (lf 17248821469) (lf 17248821469))) (node (node (lf 7379454317793297612932) (lf 3539285) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 10920724719606218145800) (lf 6420223628153316507676) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7896134315035445444742) (lf 693629113432489992) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1144045712428351662) (lf 120957285662756) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 83417800140907063963435012) (lf 107212988088350) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 35737416622121) (lf 9371954894725486215220) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 8191048000041778364428) (lf 14832804037) (lf 14832804037)) (node (lf 17249018101) (lf 122059079008326) (lf 17249018101) (lf 17249018101))) (node (node (lf 981871590655615122) (lf 878300894926897196) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076653869361316282518) (lf 1071938082557026324) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 9224371956933029675162) (lf 96766553096206) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8658067521))) (node (node (node (lf 4630618117) (lf 3375413) (lf 4630618117) (lf 4630618117)) (node (lf 29140078370853) (lf 756690508969213980) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 122052099571763) (lf 1581121) (lf 1581121)) (node (lf 1603345245797105732) (lf 882790193923850266) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 94568470151309) (lf 3440993) (lf 94568470151309) (lf 94568470151309)) (node (lf 12550774947) (lf 9150485866255372320796) (lf 12550774947) (lf 12550774947)) (node (lf 745539) (lf 8781442887394336833544) (lf 745539) (lf 745539)) (node (lf 111830139851395718072385586) (lf 108863462883376) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080579607) (lf 136352529252472) (lf 2080579607) (lf 2080579607)) (node (lf 7084346957107568115856) (lf 74770817638408) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967038163) (lf 891789696731414540) (lf 14967038163) (lf 14967038163)) (node (lf 2072701) (lf 130856782774366) (lf 2072701) (lf 2072701))) (node (node (lf 10537361549) (lf 878304193998700596) (lf 10537361549) (lf 10537361549)) (node (lf 16711688377) (lf 98417297031204) (lf 16711688377) (lf 16711688377)) (node (lf 121510733455517) (lf 9530114062) (lf 121510733455517) (lf 121510733455517)) (lf 1157564759124410560))) (node (node (node (lf 1006706695) (lf 3326269) (lf 1006706695) (lf 1006706695)) (node (lf 125906229436549) (lf 1008898685172187176) (lf 125906229436549) (lf 125906229436549)) (node (lf 1153027620231119024) (lf 14899634270) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407143526599) (lf 1071941381092147226) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 927837191354310790) (lf 3285391) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 1417357) (lf 7379508369780556333096) (lf 1417357) (lf 1417357)) (node (lf 7449731087) (lf 8191345235418162102280) (lf 7449731087) (lf 7449731087)) (node (lf 8121131109) (lf 990900775847247932) (lf 8121131109) (lf 8121131109))) (node (node (lf 1261021641035644936) (lf 878294296783290396) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33538661720085) (lf 806241099718197260) (lf 33538661720085) (lf 33538661720085)) (node (lf 16711868569) (lf 8191345237617185357836) (lf 16711868569) (lf 16711868569)) (lf 2089087)) (node (node (lf 10551960965571011592206) (lf 1116999922454822970) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126004372998078618) (lf 990888683031461936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105785658228184424664186958) (lf 7231862348601457147924) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3227975) (lf 1122313) (lf 1122313)) (node (lf 15503532199) (lf 1135012668878323776) (lf 15503532199) (lf 15503532199)) (node (lf 125907571875973) (lf 8190984947447971807240) (lf 125907571875973) (lf 125907571875973)) (node (lf 16913301676) (lf 990882084149493796) (lf 16913301676) (lf 16913301676))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 131403519221927) (lf 8264952087519248678956) (lf 131403519221927) (lf 131403519221927)) (node (lf 14698602707) (lf 9445372553860781031436) (lf 14698602707) (lf 14698602707)) (node (lf 16443547861) (lf 1153029265336959044) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393353) (lf 878300893987373086) (lf 12416393353) (lf 12416393353)) (node (lf 974871) (lf 12013649934) (lf 974871) (lf 974871)) (node (lf 1794139) (lf 7231817309306648477710) (lf 1794139) (lf 1794139)) (lf 9445881521099733975230)) (node (node (lf 10671595665) (lf 1035937878545055816) (lf 10671595665) (lf 10671595665)) (node (lf 68723839311901) (lf 108863664209980) (lf 68723839311901) (lf 68723839311901)) (node (lf 9371950412022486253726) (lf 7305793440084505690132) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3227925)))) (node (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 1008911880251703440) (lf 1035953271707844708) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 8523341855) (lf 990900775847247923) (lf 8523341855) (lf 8523341855)) (node (lf 1859683) (lf 130851816718356) (lf 1859683) (lf 1859683))) (node (node (lf 122891) (lf 3473751) (lf 122891) (lf 122891)) (node (lf 101716705222821) (lf 7822176177757792567324) (lf 101716705222821) (lf 101716705222821)) (node (lf 1646665) (lf 8191047997842755108872) (lf 1646665) (lf 1646665)) (node (lf 8657707057) (lf 140748495257636) (lf 8657707057) (lf 8657707057))) (node (node (lf 83418980840616371656237060) (lf 107214061830190) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 4362477613) (lf 9150593972437638709312) (lf 4362477613) (lf 4362477613)) (node (lf 14295802005) (lf 738667308729532428) (lf 14295802005) (lf 14295802005)) (node (lf 8523849851) (lf 9445804931310846591046) (lf 8523849851) (lf 8523849851))) (node (node (lf 1286173) (lf 954870334929666092) (lf 1286173) (lf 1286173)) (node (lf 4362543145) (lf 84666422288410) (lf 4362543145) (lf 4362543145)) (node (lf 53332555816989) (lf 9529950222) (lf 53332555816989) (lf 53332555816989)) (lf 8657838145))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 88253503491431971867082756) (lf 1008892088102420508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 96718788228421268288241712) (lf 974928) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 15369789605) (lf 1071941381091983386) (lf 15369789605) (lf 15369789605))) (node (node (lf 9961593105863866925062) (lf 3375461) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12483657890) (lf 9371954881531346681884) (lf 12483657890) (lf 12483657890)) (node (lf 1794243) (lf 882780299124572168) (lf 1794243) (lf 1794243)) (node (lf 2007251) (lf 11811815472) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 878294296514854936) (lf 10671562903) (lf 10671562903)) (node (lf 864788446912512144) (lf 74772159815688) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14967038103) (lf 107761535320076) (lf 14967038103) (lf 14967038103)) (lf 14020102025499227619388)) (node (node (lf 121506572230797) (lf 1008913530995081268) (lf 121506572230797) (lf 121506572230797)) (node (lf 9150449853405299277976) (lf 999889283538378788) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1135030266232520916) (lf 122055320911886) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1157563659344150720))) (node (node (node (lf 4764852231) (lf 3408193) (lf 4764852231) (lf 4764852231)) (node (lf 8412526037914533249156) (lf 864785696119324716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1614019) (lf 15972810803) (lf 1614019) (lf 1614019)) (node (lf 1108016365720846502) (lf 8781641055673546145818) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 9731956873) (lf 3482023) (lf 9731956873) (lf 9731956873)) (node (lf 1433647) (lf 7379562412976084877352) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 122054918258696) (lf 16040845519) (lf 16040845519)) (node (lf 8389566549) (lf 14764703804) (lf 8389566549) (lf 8389566549))) (node (node (lf 1261038683667202056) (lf 864776894858919964) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 828761849185206420) (lf 98415686582284) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14295834777) (lf 122055186694156) (lf 14295834777) (lf 14295834777)) (lf 115457138711701987074490430)) (node (node (lf 10671579279) (lf 954870336271843392) (lf 10671579279) (lf 10671579279)) (node (lf 68723839311931) (lf 999895882286219312) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202833862871) (lf 90169885884436) (lf 140202833862871) (lf 140202833862871)) (lf 3195149))) (node (node (node (lf 9740205143286557491204) (lf 3195211) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15503581351) (lf 1117002668415320136) (lf 15503581351) (lf 15503581351)) (node (lf 8412670170696942895236) (lf 6493893499862860808200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449960495) (lf 8781532974780047196196) (lf 7449960495) (lf 7449960495))) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (node (lf 11745419407) (lf 9297996777246626889772) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 7231790286609372577804) (lf 51132995625029) (lf 51132995625029)) (node (lf 1040503) (lf 8781650085962545086532) (lf 1040503) (lf 1040503))) (node (node (lf 32437673631771) (lf 963877533244899358) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515687) (lf 806234503185203220) (lf 1515687) (lf 1515687)) (node (lf 6241869851) (lf 9445426598155821203470) (lf 6241869851) (lf 6241869851)) (lf 8658083965)) (node (node (lf 12953313425) (lf 963886881576763476) (lf 12953313425) (lf 12953313425)) (node (lf 68723570745373) (lf 1466428) (lf 68723570745373) (lf 68723570745373)) (node (lf 70925010329681) (lf 8781532965983954173972) (lf 70925010329681) (lf 70925010329681)) (lf 3408153))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 286725) (lf 286725)) (node (lf 12953297041) (lf 1135023667417153620) (lf 12953297041) (lf 12953297041)) (node (lf 95509714816837451367415836) (lf 107764152664132) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1585337444088905808) (lf 9445624759837960749076) (lf 1585337444088905808) (lf 1585337444088905808))) (node (node (lf 110510650499205) (lf 3260753) (lf 110510650499205) (lf 110510650499205)) (node (lf 26940786663433) (lf 6346382606463792283672) (lf 26940786663433) (lf 26940786663433)) (node (lf 98530627489893313900199942) (lf 8781289765007005958152) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291503) (lf 8781541981979301953572) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46730922074131) (lf 3383707) (lf 46730922074131) (lf 46730922074131)) (node (lf 131403384938639) (lf 9372062976718496792620) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308438262509879316) (lf 9445399575458545303564) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023655) (lf 999907975236288582) (lf 2023655) (lf 2023655))) (node (node (lf 85232590957988797898440714) (lf 1135014319085289502) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 98416223453204) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 90169483231246) (lf 16846135515) (lf 16846135515)) (lf 8658083937))) (node (node (node (lf 1089541) (lf 3457321) (lf 1089541) (lf 1089541)) (node (lf 1351843) (lf 1135033563021803622) (lf 1351843) (lf 1351843)) (node (lf 17114341567) (lf 13289021510) (lf 17114341567) (lf 17114341567)) (node (lf 7181459491) (lf 7231916395095520575514) (lf 7181459491) (lf 7181459491))) (node (node (lf 1206988891270258698) (lf 3277149) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 828759099802173604) (lf 7084324429206577840156) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1477224663142154248) (lf 8191093033839028895752) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 958515) (lf 8117450194722365145136) (lf 958515) (lf 958515))) (node (node (lf 6641530511650192507012) (lf 109964250185800) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783081) (lf 9372081019704308629600) (lf 106114751783081) (lf 106114751783081)) (node (lf 9003002017000365523092) (lf 7305703363693911605260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114833147) (lf 1071978764487606352) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237069837) (lf 1135014320024813612) (lf 51129237069837) (lf 51129237069837)) (node (lf 8120639513) (lf 990876586591281178) (lf 8120639513) (lf 8120639513)) (node (lf 12839492374438441861204) (lf 107761669537806) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141304358969537))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063587) (lf 774711504548495400) (lf 99517145063587) (lf 99517145063587)) (node (lf 12953575601) (lf 140746079264848) (lf 12953575601) (lf 12953575601)) (node (lf 134705543946405) (lf 9445615755937240875034) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 113810124972175) (lf 3424615) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538393350157) (lf 6641602578033813061672) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449747535) (lf 108860778528776) (lf 7449747535) (lf 7449747535)) (node (lf 2056403) (lf 122057602613296) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 954870333587488792) (lf 10671546503) (lf 10671546503)) (node (lf 417827) (lf 9127780360) (lf 417827) (lf 417827)) (node (lf 14430150857) (lf 8781541968785162420236) (lf 14430150857) (lf 14430150857)) (lf 141304224768221)) (node (node (lf 990878240020267148) (lf 1144021519816441908) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 94905178124558541550665754) (lf 96761050193968) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826911) (lf 693635710502256660) (lf 1826911) (lf 1826911)) (lf 3326211))) (node (node (node (lf 13355786375) (lf 3195205) (lf 13355786375) (lf 13355786375)) (node (lf 3154452519) (lf 900818891184865332) (lf 3154452519) (lf 3154452519)) (node (lf 55531042054213) (lf 5239505895649074839560) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255299691) (lf 7231916400593078714404) (lf 8255299691) (lf 8255299691))) (node (node (lf 11879456909) (lf 3252619) (lf 11879456909) (lf 11879456909)) (node (lf 61027123585039) (lf 9150485872852442087464) (lf 61027123585039) (lf 61027123585039)) (node (lf 1513262256791076936) (lf 9445804897225986129928) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980582645) (lf 891820483728162884) (lf 16980582645) (lf 16980582645))) (node (node (lf 1253527) (lf 1008913529384468508) (lf 1253527) (lf 1253527)) (node (lf 466995) (lf 12013633548) (lf 466995) (lf 466995)) (node (lf 16711753881) (lf 7231790287708884205582) (lf 16711753881) (lf 16711753881)) (lf 141304358887615)) (node (node (lf 12819095695) (lf 1116999922857476160) (lf 12819095695) (lf 12819095695)) (node (lf 68723570860077) (lf 1071953476324278320) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699579599) (lf 8117360107336654782484) (lf 140202699579599) (lf 140202699579599)) (lf 3162383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326235) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100747921) (lf 1135024766928781398) (lf 15100747921) (lf 15100747921)) (node (lf 4362592287) (lf 13153894451) (lf 4362592287) (lf 4362592287)) (node (lf 17248821471) (lf 1071938082557263892) (lf 17248821471) (lf 17248821471))) (node (node (lf 6198790635083801870468) (lf 3375445) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 7895918118056491204636) (lf 31339370061833) (lf 31339370061833)) (node (lf 118211393167559) (lf 666607517010395144) (lf 118211393167559) (lf 118211393167559)) (node (lf 139654017630382) (lf 11006509092) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 46732801155093) (lf 107212585435160) (lf 46732801155093) (lf 46732801155093)) (node (lf 26941189365801) (lf 9371810779537410097204) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916693) (lf 7305604284502109274124) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070710259515448) (lf 8191345269503022563398) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 120409073901723) (lf 900827139132686376) (lf 120409073901723) (lf 120409073901723)) (node (lf 1368215) (lf 12013699092) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 792711605111881742) (lf 14967070875) (lf 14967070875)) (lf 70926889590881))) (node (node (node (lf 4630585349) (lf 3506479) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 12819226783) (lf 120952453726259) (lf 12819226783) (lf 12819226783)) (node (lf 1876069) (lf 8191147086930162090010) (lf 1876069) (lf 1876069))) (node (node (lf 774704907479523460) (lf 3318163) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 828759099802157192) (lf 7379508363183486566428) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 13490495625) (lf 792708306576998408) (lf 13490495625) (lf 13490495625)) (node (lf 1007667) (lf 891809488611885104) (lf 1007667) (lf 1007667))) (node (node (lf 7822230220957683957892) (lf 123158389719136) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 97318390276241) (lf 1112466082901360648) (lf 97318390276241) (lf 97318390276241)) (node (lf 12618104422856248672278) (lf 96766418878476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17114816699) (lf 122060555403356) (lf 17114816699) (lf 17114816699))) (node (node (lf 51131384569877) (lf 963877534318641198) (lf 51131384569877) (lf 51131384569877)) (node (lf 16711622837) (lf 1153006175592538138) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441811996) (lf 108861181181966) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 141304224555201))) (node (node (node (lf 13221798021) (lf 3178813) (lf 13221798021) (lf 13221798021)) (node (lf 125906229469349) (lf 864783497096069160) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197695665) (lf 14764925020) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 990876586591518746) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 927828394321764486) (lf 3359083) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450157) (lf 9371720700947792756776) (lf 1450157) (lf 1450157)) (node (lf 5302181903) (lf 9127460872) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056518695862450) (lf 891820483057057852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 1466531) (lf 806225706555179020) (lf 1466531) (lf 1466531)) (node (lf 16711950551) (lf 9395896332) (lf 16711950551) (lf 16711950551)) (lf 17249050845)) (node (node (lf 52228882882575) (lf 1008913531397734458) (lf 52228882882575) (lf 52228882882575)) (node (lf 16845889723) (lf 891809491229130800) (lf 16845889723) (lf 16845889723)) (node (lf 69825498701855) (lf 8117261028144852451348) (lf 69825498701855) (lf 69825498701855)) (lf 3383707))) (node (node (node (lf 13355901063) (lf 3342661) (lf 13355901063) (lf 13355901063)) (node (lf 11342766243) (lf 900825488254632000) (lf 11342766243) (lf 11342766243)) (node (lf 97926681115941660810297348) (lf 7305541231908302716936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16913301676) (lf 96768029491236) (lf 16913301676) (lf 16913301676))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 11879702671) (lf 9298167911833444024360) (lf 11879702671) (lf 11879702671)) (node (lf 5839151123) (lf 639588118269378572) (lf 5839151123) (lf 5839151123)) (node (lf 16980549861) (lf 999906875724660804) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715094446217) (lf 1135014318951071772) (lf 101715094446217) (lf 101715094446217)) (node (lf 417831) (lf 1153019920293822476) (lf 417831) (lf 417831)) (node (lf 1117010369560772760) (lf 8781316789903305113614) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140203773386943)) (node (node (lf 122606218043535) (lf 963880284506996808) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723839311925) (lf 107760126033980) (lf 68723839311925) (lf 68723839311925)) (node (lf 9371954918371161194654) (lf 990873288056471572) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3490079) (lf 1597573) (lf 1597573)) (node (lf 1008893188419813520) (lf 1117015865977405536) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 8523341883) (lf 1153057307447263300) (lf 8523341883) (lf 8523341883)) (node (lf 1843421) (lf 8781641052375011262484) (lf 1843421) (lf 1843421))) (node (node (lf 7379454317793767399558) (lf 3359063) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 6641584557038233780252) (lf 97318121824421) (lf 97318121824421)) (node (lf 8486430125394151096454) (lf 7305604282303086018568) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8657952849) (lf 8781641061171104284708) (lf 8657952849) (lf 8657952849))) (node (node (lf 83418980732527781374738436) (lf 92368640958504) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719401) (lf 9372062981116543303732) (lf 3288719401) (lf 3288719401)) (node (lf 16443482325) (lf 84671790792716) (lf 16443482325) (lf 16443482325)) (node (lf 17249018041) (lf 8781650087062056714310) (lf 17249018041) (lf 17249018041))) (node (node (lf 981886983952629915) (lf 878304193461829676) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 1153002877057654804) (lf 4362543157) (lf 4362543157)) (node (lf 1810525) (lf 8781442890692871716878) (lf 1810525) (lf 1810525)) (lf 8658034785))) (node (node (node (lf 2483200005) (lf 3391797) (lf 2483200005) (lf 2483200005)) (node (lf 55528357437477) (lf 774704907478728732) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738356260913) (lf 135804584968272) (lf 35738356260913) (lf 35738356260913)) (node (lf 1603345245797105700) (lf 891797393312808986) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 94568470126724) (lf 3490145) (lf 94568470126724) (lf 94568470126724)) (node (lf 102266259734690) (lf 8265105201110486532124) (lf 102266259734690) (lf 102266259734690)) (node (lf 12175328519692063621130) (lf 990866690986704904) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 2023669) (lf 8781541988576371720240) (lf 2023669) (lf 2023669))) (node (node (lf 5838675991) (lf 138551552508028) (lf 5838675991) (lf 5838675991)) (node (lf 864788446912544936) (lf 135798813327368) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14430134471) (lf 990868890009960460) (lf 14430134471) (lf 14430134471)) (node (lf 70926889361469) (lf 140752387571806) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 14832345243) (lf 878307492533633076) (lf 14832345243) (lf 14832345243)) (node (lf 12416524441) (lf 891811143516471332) (lf 12416524441) (lf 12416524441)) (node (lf 139103053766813) (lf 1152999578523009038) (lf 139103053766813) (lf 139103053766813)) (lf 9482770506747171569856))) (node (node (node (lf 1543577607) (lf 3211583) (lf 1543577607) (lf 1543577607)) (node (lf 6641602578041397330052) (lf 1026913083681701928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 565315) (lf 16577708126) (lf 565315) (lf 565315)) (node (lf 127008828350631) (lf 1153006175592775706) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 79724190736521) (lf 3375473) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686309) (lf 8264952085320225423400) (lf 11879686309) (lf 11879686309)) (node (lf 14966972615) (lf 120955406614536) (lf 14966972615) (lf 14966972615)) (node (lf 8121131093) (lf 13288128572) (lf 8121131093) (lf 8121131093))) (node (node (lf 1261038683667218452) (lf 878296495806578716) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 93091568025198314593337380) (lf 792710508217499660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101239497) (lf 120955675049996) (lf 15101239497) (lf 15101239497)) (lf 70927023726687)) (node (node (lf 10551960982613777399830) (lf 1135014320964337722) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 35738222026805) (lf 1112510066051481648) (lf 35738222026805) (lf 35738222026805)) (node (lf 105784551419033653416149022) (lf 7305649324896429572116) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227913))) (node (node (node (lf 22541666164743) (lf 3342663) (lf 22541666164743) (lf 22541666164743)) (node (lf 11745419427) (lf 1144019868133081152) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276696404162) (lf 76974940848136) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1957999) (lf 11006345252) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 9297969755648862617644) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 5682263784414951669772) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 120959433146436) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253513) (lf 878307491057238046) (lf 1253513) (lf 1253513)) (node (lf 93696104730989123072213014) (lf 16577052686) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6376104027) (lf 693632413309550606) (lf 6376104027) (lf 6376104027)) (lf 9445881518900173848766)) (node (node (lf 12953313437) (lf 1117002671837872200) (lf 12953313437) (lf 12953313437)) (node (lf 33538661785629) (lf 120952453562419) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 882786896194338836) (lf 1843297) (lf 1843297)) (lf 3277077)))) (node (node (node (node (lf 1335443) (lf 3227941) (lf 1335443) (lf 1335443)) (node (lf 1008911880117485712) (lf 1117018065000661092) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 96114251527134608856825886) (lf 990900781685899334) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6913040483) (lf 140747421515796) (lf 6913040483) (lf 6913040483))) (node (node (lf 221195) (lf 3490135) (lf 221195) (lf 221195)) (node (lf 97318121808009) (lf 8264898035527627112476) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120453701) (lf 84671522357256) (lf 44535120453701) (lf 44535120453701)) (node (lf 202318730346576) (lf 882802288551755824) (lf 202318730346576) (lf 202318730346576))) (node (node (lf 117108525670547) (lf 107214464483380) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362477609) (lf 9298167925027583557696) (lf 4362477609) (lf 4362477609)) (node (lf 16443416725) (lf 7231862344203410636812) (lf 16443416725) (lf 16443416725)) (node (lf 8389615723) (lf 999920069864292432) (lf 8389615723) (lf 8389615723))) (node (node (lf 15944730714125) (lf 963877534184423468) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362543129) (lf 891797393312735258) (lf 4362543129) (lf 4362543129)) (node (lf 68725987057749) (lf 1071934784022216718) (lf 68725987057749) (lf 68725987057749)) (lf 141304359002361))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414894044227608610) (lf 1026906486611935260) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 11806492703664705601592) (lf 2023504) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 125909316706469) (lf 7305793443383040573466) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9961593105864873598986) (lf 3391845) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12483674274) (lf 9371981903129110954012) (lf 12483674274) (lf 12483674274)) (node (lf 14631420098) (lf 8117450172732132589576) (lf 14631420098) (lf 14631420098)) (node (lf 2007219) (lf 1071953475720052784) (lf 2007219) (lf 2007219))) (node (node (lf 10268893319) (lf 878296495538143256) (lf 10268893319) (lf 10268893319)) (node (lf 864788446778294416) (lf 990866690986631176) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14430036119) (lf 891789697402585100) (lf 14430036119) (lf 14430036119)) (lf 114852675792889672658288700)) (node (node (lf 10537312397) (lf 1026927929504596020) (lf 10537312397) (lf 10537312397)) (node (lf 1531963) (lf 11006271524) (lf 1531963) (lf 1531963)) (node (lf 1008927827197329564) (lf 8781650056275731136526) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3162371))) (node (node (node (lf 79187223900077411688054791) (lf 3440961) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8412526040113556504708) (lf 900814493138354220) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 15973376110) (lf 1630403) (lf 1630403)) (node (lf 1108012517094375590) (lf 122056126218266) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 97316511015049) (lf 3359091) (lf 97316511015049) (lf 97316511015049)) (node (lf 26941189316623) (lf 8265006128515753967656) (lf 26941189316623) (lf 26941189316623)) (node (lf 14966972559) (lf 8781650052977196253192) (lf 14966972559) (lf 14966972559)) (node (lf 8389566517) (lf 1071977664975962172) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 878307490923020316) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476296319140) (lf 135799081926668) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711852185) (lf 8781650055176219508748) (lf 16711852185) (lf 16711852185)) (lf 141304358985967)) (node (node (lf 12819095707) (lf 963877535526600768) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504365) (lf 11811577904) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202833862863) (lf 8781388850795878055956) (lf 140202833862863) (lf 140202833862863)) (lf 3244301))) (node (node (node (lf 9740205152082650513412) (lf 3342667) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15503515783) (lf 1144024266179592264) (lf 15503515783) (lf 15503515783)) (node (lf 1026937276495052932) (lf 639585917903945736) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523735143) (lf 9445615761434799013924) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 9298023798844391161900) (lf 16040452263) (lf 16040452263)) (node (lf 51132995624981) (lf 7305577262904345001996) (lf 51132995624981) (lf 51132995624981)) (node (lf 974951) (lf 9445732872617296904260) (lf 974951) (lf 974951))) (node (node (lf 32437673615379) (lf 1008913529518686238) (lf 32437673615379) (lf 32437673615379)) (node (lf 1515671) (lf 792714901700608020) (lf 1515671) (lf 1515671)) (node (lf 8255168603) (lf 6493992582353198022670) (lf 8255168603) (lf 8255168603)) (lf 70927023841377)) (node (node (lf 15100797073) (lf 1008922877850550356) (lf 15100797073) (lf 15100797073)) (node (lf 95507501207548606221221916) (lf 974908) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 70925010313297) (lf 9445615752638705991700) (lf 70925010313297) (lf 70925010313297)) (lf 3424537))))) (node (node (node (node (node (lf 155655) (lf 3195163) (lf 155655) (lf 155655)) (node (lf 15100780689) (lf 1144030866671910996) (lf 15100780689) (lf 15100780689)) (node (lf 95509714830349899516968988) (lf 135802840023108) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15101321437) (lf 990873288056635412) (lf 15101321437) (lf 15101321437))) (node (node (lf 92919001391241) (lf 3342673) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061861) (lf 6346391613663047041048) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 9445372551661757775880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452463) (lf 9445624768634053771300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46731190509587) (lf 3441023) (lf 46731190509587) (lf 46731190509587)) (node (lf 131404458745999) (lf 7084387492795500675124) (lf 131404458745999) (lf 131404458745999)) (node (lf 12544308434414017740820) (lf 6493947545257412608012) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2023639) (lf 13288210502) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897410068490) (lf 1144021518340046878) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564839) (lf 81371847065620) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 9445471634152094990350) (lf 14832853147) (lf 14832853147)) (lf 8658083905))) (node (node (node (lf 872488965) (lf 3506473) (lf 872488965) (lf 872488965)) (node (lf 15235063971) (lf 1144040762276560998) (lf 15235063971) (lf 15235063971)) (node (lf 12819325103) (lf 13288529990) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 7305703371390492999706) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887652997285959254020) (lf 3342685) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 792726454291169416) (lf 7084333436405832597532) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512069) (lf 90169080578056) (lf 13490512069) (lf 13490512069)) (node (lf 974931) (lf 8191237171017337569328) (lf 974931) (lf 974931))) (node (node (lf 7822122132367603810436) (lf 116561319952468) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 97318524493969) (lf 135802974158899) (lf 97318524493969) (lf 97318524493969)) (node (lf 1761367) (lf 792710505600253964) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 15972810832) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569883) (lf 878300895061114926) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526453) (lf 999883785980239898) (lf 12953526453) (lf 12953526453)) (node (lf 12839366271999406669852) (lf 8781532962685419290638) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 141304358772929))) (node (node (node (lf 13221601413) (lf 3391803) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 783718703803252776) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197744817) (lf 999920069864292403) (lf 141300197744817) (lf 141300197744817)) (node (lf 1099004218327990436) (lf 891797393983979546) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 113811198713999) (lf 3457383) (lf 113811198713999) (lf 113811198713999)) (node (lf 33538124849165) (lf 7379472340983537303592) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436465167) (lf 9445624753240890982408) (lf 5436465167) (lf 5436465167)) (node (lf 2056371) (lf 8781650074967428808752) (lf 2056371) (lf 2056371))) (node (node (lf 14429708439) (lf 1026927927625547800) (lf 14429708439) (lf 14429708439)) (node (lf 417811) (lf 16577003528) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 9445624755439914237964) (lf 16711868629) (lf 16711868629)) (lf 16980599005)) (node (node (lf 1302559) (lf 878307492936286266) (lf 1302559) (lf 1302559)) (node (lf 11585104750433446281242) (lf 98418102337584) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332690034775) (lf 7231817312605183361044) (lf 53332690034775) (lf 53332690034775)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3227973) (lf 10134610055) (lf 10134610055)) (node (lf 6912548903) (lf 1008905282241953844) (lf 6912548903) (lf 6912548903)) (node (lf 11953940565910847266882) (lf 5460866824533992112136) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1630370142700265570) (lf 7305703376888051138596) (lf 1630370142700265570) (lf 1630370142700265570))) (node (node (lf 11879456905) (lf 3375481) (lf 11879456905) (lf 11879456905)) (node (lf 11142328850567662002214) (lf 9298059825442386935848) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5839167571) (lf 6493893502061884063756) (lf 5839167571) (lf 5839167571)) (node (lf 16712114405) (lf 108864805060676) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268876937) (lf 1026927927893983260) (lf 10268876937) (lf 10268876937)) (node (lf 516153) (lf 9396215820) (lf 516153) (lf 516153)) (node (lf 1117015867253227720) (lf 666610815545278478) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 141304358756543)) (node (node (lf 14966579343) (lf 1135014321366990912) (lf 14966579343) (lf 14966579343)) (node (lf 68723570860061) (lf 1153019922709741616) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202699514015) (lf 8191147083631627206676) (lf 140202699514015) (lf 140202699514015)) (lf 3211535)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 15101075609) (lf 1144031966183538774) (lf 15101075609) (lf 15101075609)) (node (lf 8523358271) (lf 13154803780) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 1153002877057892372) (lf 1843423) (lf 1843423))) (node (node (lf 7379382255801213173892) (lf 3391829) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10920724719606218145828) (lf 8264852999531353325596) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 127008023060679) (lf 8117233999950018412552) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407076245678) (lf 1071946878650286116) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 46731190509573) (lf 85771571191836) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416622125) (lf 9150593965840568942644) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785941) (lf 693631313797922828) (lf 121510330785941) (lf 121510330785941)) (node (lf 1693419988264583224) (lf 120959567364166) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 120409073868947) (lf 1116999921246863400) (lf 120409073868947) (lf 120409073868947)) (node (lf 2023591) (lf 9933086740) (lf 2023591) (lf 2023591)) (node (lf 14698569883) (lf 8117360104038119899150) (lf 14698569883) (lf 14698569883)) (lf 70926889590849))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 24741763391523) (lf 900803498022076440) (lf 24741763391523) (lf 24741763391523)) (node (lf 17114325167) (lf 120958292295760) (lf 17114325167) (lf 17114325167)) (node (lf 55531981545509) (lf 96767358402586) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 85771571798148) (lf 3342687) (lf 85771571798148) (lf 85771571798148)) (node (lf 11745468579) (lf 9371756723147742019612) (lf 11745468579) (lf 11745468579)) (node (lf 110514207752328) (lf 8117360100739585015816) (lf 110514207752328) (lf 110514207752328)) (node (lf 811091) (lf 8117459201921619902512) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309060) (lf 125357412974692) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 666607515064238088) (lf 106114751766673) (lf 106114751766673)) (node (lf 12618104419007622332438) (lf 8781442889593360089100) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16846119099) (lf 130856648556636) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 1035935128356700206) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953526441) (lf 792723702357032996) (lf 12953526441) (lf 12953526441)) (node (lf 139103322218715) (lf 9445624756539425865742) (lf 139103322218715) (lf 139103322218715)) (lf 141303956119745))) (node (node (node (lf 7231862348606289805445) (lf 3277117) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125905424130181) (lf 900812294115098664) (lf 125905424130181) (lf 125905424130181)) (node (lf 17248559289) (lf 16577691740) (lf 17248559289) (lf 17248559289)) (node (lf 13208400242012121219110) (lf 999883785980477466) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 927837190414786694) (lf 3441003) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11611185293) (lf 8264925063722461151272) (lf 11611185293) (lf 11611185293)) (node (lf 7449862223) (lf 1071931485487497224) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 13153894460) (lf 2007157) (lf 2007157))) (node (node (lf 13745439023113) (lf 1144021517937393688) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466515) (lf 806234502648332300) (lf 1466515) (lf 1466515)) (node (lf 16711868617) (lf 1071933684510752780) (lf 16711868617) (lf 16711868617)) (lf 16980549853)) (node (node (lf 52231030431759) (lf 1026927929907249210) (lf 52231030431759) (lf 52231030431759)) (node (lf 138001528610971) (lf 135801497845808) (lf 138001528610971) (lf 138001528610971)) (node (lf 52232909938719) (lf 84672327663636) (lf 52232909938719) (lf 52232909938719)) (lf 3424519))) (node (node (node (lf 13356032135) (lf 3162439) (lf 13356032135) (lf 13356032135)) (node (lf 11745435815) (lf 1008911879311720512) (lf 11745435815) (lf 11745435815)) (node (lf 11953940565910645915652) (lf 630578719991365640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1867948) (lf 882795691481989156) (lf 1867948) (lf 1867948))) (node (node (lf 5570207763) (lf 3473785) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 6862999537914772619308) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 78074720927756) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16980549845) (lf 13153992772) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268876937) (lf 1144021518205829148) (lf 10268876937) (lf 10268876937)) (node (lf 417815) (lf 806234502782550030) (lf 417815) (lf 417815)) (node (lf 1117015867253129368) (lf 9445399576558056931342) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 9445881521099734106334)) (node (node (lf 122608365592719) (lf 1008916280780783688) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738221912093) (lf 135802839924796) (lf 35738221912093) (lf 35738221912093)) (node (lf 9371954918371161129118) (lf 9932603412) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391763)))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1204359) (lf 1204359)) (node (lf 1008911880251736216) (lf 1135030264486920288) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 4228243487) (lf 108859637760070) (lf 4228243487) (lf 4228243487)) (node (lf 17248821469) (lf 9445723839029763080212) (lf 17248821469) (lf 17248821469))) (node (node (lf 7379454317793767399556) (lf 3408215) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 92919941079177) (lf 7084306414808068325404) (lf 92919941079177) (lf 92919941079177)) (node (lf 8486466154191170060422) (lf 693629114774667272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8657952817) (lf 122056797306916) (lf 8657952817) (lf 8657952817))) (node (node (lf 83418980840616371656237074) (lf 107213659177000) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 4362477615) (lf 8265006138411358617658) (lf 4362477615) (lf 4362477615)) (node (lf 14832803989) (lf 8781343810401557757964) (lf 14832803989) (lf 14832803989)) (node (lf 1153058410315284664) (lf 130855172161606) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 981886983818403986) (lf 878307491996762156) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639449) (lf 738675004706947098) (lf 3825639449) (lf 3825639449)) (node (lf 53332555817045) (lf 882783596854083598) (lf 53332555817045) (lf 53332555817045)) (lf 8658034753))) (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 55528894308389) (lf 810733704497758236) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222010417) (lf 655411) (lf 35738222010417) (lf 35738222010417)) (node (lf 13134604253569890156580) (lf 990876586591354906) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1171471) (lf 3514795) (lf 1171471) (lf 1171471)) (node (lf 11678351522) (lf 9371909845535072895004) (lf 11678351522) (lf 11678351522)) (node (lf 1695939) (lf 9127297032) (lf 1695939) (lf 1695939)) (node (lf 2056437) (lf 990888681219424304) (lf 2056437) (lf 2056437))) (node (node (lf 5838725143) (lf 139651064135806) (lf 5838725143) (lf 5838725143)) (node (lf 797232803100295312) (lf 891787497708085256) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14430134423) (lf 9395732492) (lf 14430134423) (lf 14430134423)) (node (lf 68727329235005) (lf 140753461313646) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86322065875085) (lf 900827139937992756) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622825) (lf 90165322604580) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218709) (lf 120955809267726) (lf 139103322218709) (lf 139103322218709)) (lf 1157564759124213952))) (node (node (node (lf 2617319431) (lf 3350935) (lf 2617319431) (lf 2617319431)) (node (lf 8412526040113757855906) (lf 810742500590780460) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 581699) (lf 1112519964743286878) (lf 581699) (lf 581699)) (node (lf 131407143297191) (lf 8191345245313766752282) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731956877) (lf 3441009) (lf 9731956877) (lf 9731956877)) (node (lf 11879686285) (lf 9297969753449839362088) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 8781641045777941495816) (lf 16040714439) (lf 16040714439)) (node (lf 8121131061) (lf 1071965570347876412) (lf 8121131061) (lf 8121131061))) (node (node (lf 10330428896601853558792) (lf 878300893853155356) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93091568025198314593337364) (lf 98415686418444) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16711950549) (lf 8781641047976964751372) (lf 16711950549) (lf 16711950549)) (lf 115457138711704186634747966)) (node (node (lf 10551960982613777367054) (lf 1144021520219095098) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738222026797) (lf 999895880608145456) (lf 35738222026797) (lf 35738222026797)) (node (lf 105785658228184424664121374) (lf 738671708118220820) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3326217))) (node (node (node (lf 40134926082057) (lf 3375433) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503515811) (lf 1008916277358231624) (lf 15503515811) (lf 15503515811)) (node (lf 954873085387358340) (lf 8781280757807751200776) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960551) (lf 882795692287361060) (lf 7449960551) (lf 7449960551))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 9371756731943835041836) (lf 131404458762415) (lf 131404458762415)) (node (lf 8043744303020015894674) (lf 6493920523659648335884) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443416757) (lf 8781641078763290329156) (lf 16443416757) (lf 16443416757))) (node (node (lf 1515673) (lf 900827138461597726) (lf 1515673) (lf 1515673)) (node (lf 1515699) (lf 693635709898276884) (lf 1515699) (lf 1515699)) (node (lf 6241869907) (lf 84671925010446) (lf 6241869907) (lf 6241869907)) (lf 9408965512754617893054)) (node (node (lf 15100797085) (lf 1135017070347386952) (lf 15100797085) (lf 15100797085)) (node (lf 68723570810925) (lf 122052099407923) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690051153) (lf 8117450179329202356244) (lf 53332690051153) (lf 53332690051153)) (lf 3293461)))) (node (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 12953575611) (lf 1112510067527876678) (lf 12953575611) (lf 12953575611)) (node (lf 7181475939) (lf 738675006653104154) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3539287) (lf 1155085) (lf 1155085)) (node (lf 101716168319113) (lf 9297915703657241051164) (lf 101716168319113) (lf 101716168319113)) (node (lf 40136939708425) (lf 8781343808202534502408) (lf 40136939708425) (lf 40136939708425)) (node (lf 202318730346544) (lf 11811651632) (lf 202318730346544) (lf 202318730346544))) (node (node (lf 117110136316053) (lf 107214867136570) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681343016) (lf 9371954901322555981888) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 121510330671253) (lf 738667310071709708) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615675) (lf 14764703824) (lf 8389615675) (lf 8389615675))) (node (node (lf 33537051025429) (lf 1008900880973979692) (lf 33537051025429) (lf 33537051025429)) (node (lf 8120705081) (lf 84667764465690) (lf 8120705081) (lf 8120705081)) (node (lf 53332555767837) (lf 882783597659455502) (lf 53332555767837) (lf 53332555767837)) (lf 141304359002337))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 88255274378863047984037892) (lf 1134992877669023772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 11806492703664705601584) (lf 130853897093200) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16443547845) (lf 882790194729222170) (lf 16443547845) (lf 16443547845))) (node (node (lf 81605370723245044522893318) (lf 3457381) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1417261) (lf 9372062967922403770396) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 107761266884616) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 8191345257408394657840) (lf 2056439) (lf 2056439))) (node (node (lf 14429659287) (lf 878300893584719896) (lf 14429659287) (lf 14429659287)) (node (lf 1466419) (lf 999873890375589896) (lf 1466419) (lf 1466419)) (node (lf 122609976631495) (lf 8117459182130410602508) (lf 122609976631495) (lf 122609976631495)) (lf 14020102025499227422780)) (node (node (lf 14832345237) (lf 1035935128759353396) (lf 14832345237) (lf 14832345237)) (node (lf 34638710399003) (lf 12013830180) (lf 34638710399003) (lf 34638710399003)) (node (lf 1135030266232520860) (lf 130851414065166) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3195139))) (node (node (node (lf 9597689991) (lf 3522881) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855876) (lf 1008900884195442732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1728707) (lf 16577839214) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 9445732849527552720922) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879456911) (lf 3391859) (lf 11879456911) (lf 11879456911)) (node (lf 34637904994319) (lf 9298023796645367906344) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040714383) (lf 9445732839631948070920) (lf 16040714383) (lf 16040714383)) (node (lf 7852564565) (lf 14898937916) (lf 7852564565) (lf 7852564565))) (node (node (lf 84122774184073) (lf 900827138327379996) (lf 84122774184073) (lf 84122774184073)) (node (lf 1098979476296319124) (lf 990890333708189708) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 16711950537) (lf 130851279847436) (lf 16711950537) (lf 16711950537)) (lf 141304358985951)) (node (node (lf 14966579355) (lf 1008913531800387648) (lf 14966579355) (lf 14966579355)) (node (lf 33539064504349) (lf 12013928496) (lf 33539064504349) (lf 33539064504349)) (node (lf 140202833862815) (lf 7231916391796985692180) (lf 140202833862815) (lf 140202833862815)) (lf 3260685))) (node (node (node (lf 9740205152083657170950) (lf 3178833) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1384489) (lf 1117015862554853472) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 7305550239107557474312) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 891802891542118436) (lf 7449927727) (lf 7449927727))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226767) (lf 8486511174787770613804) (lf 12819226767) (lf 12819226767)) (node (lf 64327672045637) (lf 666609716033650700) (lf 64327672045637) (lf 64327672045637)) (node (lf 974935) (lf 130855037943876) (lf 974935) (lf 974935))) (node (node (lf 85231410240267290920763402) (lf 1026927928028200990) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 2023609) (lf 792714906264010772) (lf 2023609) (lf 2023609)) (node (lf 6376087579) (lf 738668408241160206) (lf 6376087579) (lf 6376087579)) (lf 8658083961)) (node (node (lf 15101075615) (lf 1026937276360065108) (lf 15101075615) (lf 15101075615)) (node (lf 95509714830349899919687724) (lf 2023484) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12987084341976450695248) (lf 891794095449096212) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p34205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c1426484cb1e49210e1ba8861108542e66a99094900f23dc40350b7803a04aa85ac39300d20bec06950b38fa61f6e47b87daa163092c1534f4988be12f272bc45b009a11e26a9c34b1e91234e4ef89e90f022792452c8a511a621a2689ce571aa6069c6894e57834606bc72b50af83b641ba856c72b0ee5416e013905aa1570bfc1c950a980be00f404643d3869610a41e950a786063d1a852c34b07a541d6305858120e9428e0ba821a859f0b3c7c650a1844a0aea462c8ed118913c627886cc91bf237c359509f808606dc07b812ca123006412c506b8606424240ac8b710291fc60f5906a810323dc3f8407f8102000403f509d88621dca84dc1190fe723943f9509991d622ca402c80511ea218a44cc8ed1131425e23084bca12b0c0c34850358b0240d2849c6130b7d424615e801901a53c5622d8041095a11e2782c8dd1e12133c78248dd898a130c78a488f91ba223a834c1df20d1423e2c584bca11b06fc2de508b877a0aea844c22b0579414e3089052a10f1d8c348495192a207ec4ae5077808a41da842c4610d99420e2c084bca103089412a507f836602ba83ec5f90b5141ee1d78452909f234c42747e390ae1f8a83cc5130b7941de16780b4914723dc45150758a2e16f2833c0d720ce003c06650738b0217ba838c3031f5d41be07b8faca0db017c06d80cca0d703dc834c58d0325419e06b9065838202ba831c0270145418638387030bd107be0f7842f01a5417e1128022a0bb0e0c365865aa0b702843ec87db11ea23dc40287d30302001c03e505981be415e17c80cea08b079c8225055804e01f2405c8d31015414e3b185eea0a30104049504f82d6413628d8126a09711242278392a0930d3c1a68022a08f0a2411d50458606034a821c303019d410638a856a906322b4418503f83ce17aa80ec033203940f600880b4a077012c28f84769e7307840f283928be3099c79c45ed8be212e42f64fc78e0610ac7e347738e061dca23dc041095a11ea81cc71b0df61dec34087568fcb1f9447a87d0a06f0df41bc81f0a06b182c2df487d90fa12d2819c865110140c6019902f814640b6272902b8fc6215c4434ff3884a114a481c0a30fba01f43eac8e50fa90f167f9890282f70d0c0bd83c4a053241448147178e020edc38b50278afe072c0c05025a036028a811c7e710cb23dc43250218302407e7a987d8a03b0284234901b8fc6215c436501990e623943f45017915223d443f49018dfa3ce242fc85f10c2240280ac16f011d404e0868356908b241442250119d763acc24e8ea8a01f09cc32e500d8e021c5a805c175011d3f063808fc0a01314e42f5500782ea085a802c5090d99400e0b58124a0031c041db8fc09fff10bc34748958df21b547a5870f1fe622527afc28f06ea3d7c4104f8f83aa0dd47c788129ffb06bc6f74d11835a34421abc34106ad3fee38187250edd3fe647e888e9fef3f940ab4ff586920e9c378835e9f931c147e44ff3920a239a7f1c3a30df23f8a412c8db10493fc61d384529fdf04442cf817b1b993fb642e88eb91da23aa7eec3e91fb93fae7368e751fd30b146904fe78dda1d427f2c7c711e10d8e1a483629fc70a4c3878fe1904a236c4774fdf86920e9c1af4fdd87461be41a086d704661c3c1aa8fdb906a23a26e2cdc5034a37b27ecc6f10ea11f263e4885e9f873f0c0ac47fd91da1ff27ebc10102a93f5644d88c791b6231a7e9c59d1de93f4638086e71f920dec38b4fcf8e021bac1d6871691bb23f43fd47cd8f9a23743594fcd9f6e1fe27e5c8350ff53f26313865c906b23f441a4fc78e5a1dca41cc7cd10720dd2460c90511813f160aa83751ebe1fe27e1c7fd11da21727e0c6e50e2d236646d88d88d8f1b1c1c94fbf85e60e4a400c17501251f1e3e388009f7b0d2c381872d0d990d761a4835c86c30d241b04fbb82de024a208c4111f731c7c1e1c34307853ede48288949f6b1c943b84fb38c2a05ac7d8c1bf04393ebe11282b68feb234c3fa4fad8b0e064a1adc34906b53eae2058fa988820dd47af88589f4f1c1413b86290cb53e961bc838705513e8e0df851f0b793e860ef8f9f81ee064a7cec1c11f37011c0574f998f4e10943b94f97837a010c0574447889a111c1c94f958a72124a7c9c2d9008a02c2433c8e510cd14c637f85309f23011c23c4f8f91da20f224ac45d09293e3602380b0855b09cc32f42a7854e0dec1564f8b84f6189c32d4f898fb623dc4174f8785de1a3a3e1c0a30fba1f0c433846a9f0b16a47c1c7df1f03234c4524f7f84561b327bec16702493dee435881f915a207a7bcc5890d993dde1708f6a9eeb0b4c3384f738b1a12f27b8c26d05493d3e0188f4f014702640514f6f80720a2424f8f6d80b201f27b5c09b01753da61668a5c9ecf0bb40674f658a5a1acc44b8f6391fa237a437c8f510dd3d8640d88f70fa53d7e48288389ebb0a740484f5b80b602ea2efc4310e4a177a7acc7d91eaf23d43f24f5582c60e4a7a9c8f510093d4640388f70fcd3d3e11f8f4d8fba2076472881c916b22dc45a4f4b89ce14b22efc7030bbe1e7c3b94f4988561cb41e94f4789be034a7a2c40d08813d0e38186871e8309ec3304f3f8cfe09ac1734f3d84e6196a09fc541027e15c211cc395068208e41f483549e7701b424c4f398c3a193a385c6f90e152a2e1ca839d1515) (ReplayFast.packedGroup 6 0x1464366516b8af606127aac1731ea945a685286b70d861ca43238672a2cf21b48b2c7e30141458e24d900aa2c321bc431515f8a7a052a8aec033093e3d8c8adc23508d54566394844508a242940da8750a2af0b6c8815155884e42928a9c18b0b1e16447bf82baa2a318fc33986ef08f9453e091835e82c711443088339067a0bac472816303c6444a894c0410a3644a28a6c8710fb602828a5c6ef0ea1452643787d0a28f12a4032808ea28b1d8c2f4514381da06840c051418e5e0f4a89fc393227b05040a28022a2773d5c05c513990161fac05c513781da060289ac6150b7d44ce00b808ea26310cc10b512f859642fa896c8630af620627b9c4db1ee544ae28d8476a25312b423b5127806a090c08c862d09f211f2892c0650045448e29c8490a11703b42bd809b22420b6c7b587e7100e003482f821f2115448615b82b9043e0ef43e088090309447e87b846aa23b05d404a511981ca446288dd0c9011902b616580aca2330b2c7c6511780a63dda88ac2ef0d21444e228911181ce086a887c1b11f3d443630785eaa2170bac1c951098d2617b432485270915441e2ba887c8447088c01151058af6060a288c5110d990cee228833aa1f306ac01780a6a1af012c23e48b7836223da322c013056d18f631e86450d9913f62c688b689df140423740ef89fa14a407784eea15f1d8c3db50a382c6239284ac04921f1417e2bd905381da0612813c03f053a0232810c0e72145407622290d6a013009c0504f958096147c23e4f5f8afe22f20b4c053017105760ae816907253d2e26b84929e0b037c17c84df01a124160298f6a91fb1364035904291f7136403580d291ef03dc09348f585c23d6a476c1cb115a001c05c48e585320a841c948e389b201ac06648e180a61f6446fcf571ed5233e26a88ce91bb019422e905e91b7137c83548d18e5a4292467c581201123360138f5e917f026480e47c380661f0a09fc707027d22f60179020916f136c82948ad813a409a2f8c6fd0be11d6626a8f948ca31bf4328464f8dfa193a234c45508d111b622a846c88df1154237446788aa119a235c45508d50f261a183c88a5b1bfc29647118dfe3d2a37cc6f90e211c3637c870c8e1f1be4387452f8dfe14ba37dc6fb0eb11d6e37d875a8eaf1bec3ab448b88ae122a1e3c343078d061e04e818682ff02740bf4185813a06120c1c09d0305120e22b84828913115c244448788ae121a0c0c09d030102f604d80bc86ab0d041aa40bf813602fa05cc09b0171121622b84848143026405040a581320292053c099014d22a60d890ae90af215c782486189be425242bc4c111b9212e430884a902f218440b480390c2200a3e7c8ed0f9d1efe47687be8f8b215c3e2485390ae214a406c85710191fb642b87ec896b23dc25a400d91ee003240dc8f71035227645b889c9117236c45f488991fa237a110c8fd044103ce47e80f290f723f447d487991fa22f2423c8fd108d20fe482883e80bb241402e4829920a20a2407c905101d214645688508f8323943e0487391ca21ca41dc8f51075206647a88188f7b23d43de485591ea22a2359c8e30d65210647086b28ccf2344333483f919a199a41ec8cf0ccd13be44584ee9077222427744b590f612d240cc8790969107642a841c86eb21041ba47ef907e0dd23e7c83d06e91f2e41d83748443206411040f38fde03ca02ec7cb00b91efe3e7805c801b1efc00647c58f8a00323e0c7c100191ef63de800c9eb7133404d8f5aa17b010423c447b88b611ea81cc4192071403e382900e9f6b1c0c7da4f998e063e627c5c7051f150ab638282ac8933117424c449188ba124279dc45d1e751dbe381876e95170e7c54547778e061dda3b8c7030ee113de22f84f688ef116c23b47758e061dd207fc34f01fd0d7e1a4835e8cbb1c1432e4f418e0a3d02330c7050cc11966382865884731b8411c4f3d8e0a3cf232dc7050cb5197e382865e892f117424b449388ba124a315c4610c5511d622d847488fb116c23e447988b611e22a0c7070a81417626f90bc8d831b0482e503b88b640ea881c2d11f5d3e4622d8f90a20313e42de4f6781be01ac26c8f66a04302640ce80ed2042029a87fc2c91f5d43f60328167007a43ee255808ea1f30e4c0b48359024943de43287d2a1eb0b2412c50f38c2a41e2878c4d7097942ee2c290baa1df1174253903aa0bf00fc82f50ed85420a640ee90eb83b20e4a874c4d52011439e25c85bca1cb037c0ed8fad0432005c07d84450896032c178c2f10725438e1648256a07f137481f50e188b6144c23e50df85920bb47d750dd89ba1604305903ea1b7137c17c868ea0af137c82b50d98082116c28984ad08ed432e07290caa18f059c86350d78896432205dc05b0136115c3e987e710e201ec03e80b90176121409a841704ca3d7a86ac7290575434e04d87d30fce01ec05c814d21a3071c10a50c980c24322867c44505ee0cea866c0e50382432e16580b2a18b038486250c980c60e4a863d0c7024d3d7e82a807b07423d7a415c375107a23b441582e6a18f005c04650c5838200ec05747d790ae1f5a861c1b51f59025e76f85fb1db1025604a800f012d430622d8513009a11da85fc2ef056d3d8e02c905484bf0dd43598f631075095e12f801304ad42f60348305019d0ec61d383b1024942ee2c186cc9e0b)) (q (ReplayFast.packedGroup 6 0x1c9c25e52d38c8e49960259264a5a30c1c0f280d0a59f127427252cd838216f2965c41f21494b2603584d9019d4b1e38d8756a58b1b540aa8fe50e194b0e3788729214a0de421392c1a2060d7295fc40d08794af609992b5821a05520c4c18907a54a7e3c7839f0e1a3fb421e526f8e4a1dca83ec57520f9461e2c0907989b612f268dcd1b196d413e85d87470b75346e76a8e9f095e4464257904f004a009c015929f1a36146c8c3504f895e126c76c9079237639d402c84c11a6e3b6c166904f01424ad43ec87dd0fb621bc3ea8881090e121403e807b09ca0a0c09a926ea09f3b6c69b904f0356012c6f752b580b2130405086950fb21f747718f5710de1f54228848700fa19fc13f8f5b066a0bb46cd504f833634dc76d81ab034a37bc71c80f7209d41e6257845b09363b6495e851308b62ffc5fd82cd257e19bc3388ee10c7e473c31c8747217e12e4366801d256a41e295fc6950ce21d3477152bd83363b642608d3701420b343ed867111021d342da84e51dc612f404b869509b63b8295dc2c9044a161c2c28faf05760bac85252b988621dda94bc613252d4ade3998670a4df17dc2fe88d78d3e235c44cc8c51132193c357852c9ecb01642ba8f649f3f49bc7cf4823851e208c31a52b58a9613da959c0df03ce086a872c1b521c94ac62c09294a55f06d42c385bc904721e441145238e1a3fb421d41c38086070c05a45118a461442956c7cb09c94aae0bb81650725451626d9144a55344ec3e84fa183623e82953c1db04294a963e087dca54713740f380cca543114410e529f804e00a467c529d88a20cf294dd13b10fd221e3f688868f971f5c44340f3801a03cc3e552998ec617b294bc74d0b7521ce4398882a52b13742f552938af612d2948c02f01454a0637a9280a51f03d41c9417182e2049a435c46b10d621b440f87d7047e002403e528d8c5a4a2e39986729ec33d8411f4f7b9ef608fa944c27f066d45868b0846aa50f189c36652858b161624934528380b6133405c4f658af215dc016849f090a01ec09a846908d6121424384ff0c3a3d92940c25106b949fe3b1868aa4cb146c932527d85c202f293dc06508ba12ac3ac40e38076038a7bbc4d31eed49e61cc870ca4ef14e432d8498a4eb0454003807aa4e713e423452718e5a10ac3b8526f8852065a8ccc037233149b61e88730a4d716442c792698c7218fc36652678a2649962538476a4c70b2c05a40e381c6498616580b0a4bf181c2dd525d8c5a3d3a928c04108b642f423b863924a245b292dc4cf10310bc606682f1019d49661d5835ea4af4834053525588ca2782929c305060e0e4a8f1c22523c542ae17d90aa85e310b417852518b2212f2425c7d30fb64022123c24700451ace42586b2a49f184c2dd489180ce01a41c9488b91162242895c04b225543c622e90f09f7700f47dd48f7837223da926c06f0725492e07b803d2493145c0b78126a48f14cc27b524581723d6405050f5844a43d2921cff504a914863a785210b8146ee32191baa483190c7ca523f80a601ea91ed20d014148ee15b82bb04de48e62138308a46f011c918523580760384057523381ae293a918c2d3016948be80d84eea45b0284915c7f50fbd48a616180a2a44f08ac3155225839622f2905d20b1eb5488e1d782a4a4430ba415b521f89a2072c05e521d81ee04941228022a4371ca41e9521990721fe40ac521783ce1374836521581b6137c82e8f3920d9484e06d805f2087137c82152118a2e04a2907c6150429416626f9058a41b406c235520b8fce1f6c0515209824a049c903c6f706b9481639985730b55480e37a8362a4030b3485f51ff81da067445651fda17e47ee1158646a3f3095412c864106bd47de3a68670a3eb121c16d86490d1d04be097823aa3e70c0c15e51f18c5a11aa8f7c45b097947b62c883d1032d47ae2688904a09b012c82651e9859a19ba8d8c4d12361395e3218e56a36f0b0c14491b71ec5455e7ab91571eb5479e24391e5a0323d6a097c351025304bc0088128a3c70b4412c51e18b0a161c85251df85860a248eed063216641528edc2db23b30b3415b51d780123d3a8eac177043946f6320863b2379474e3a386cca3a3076c06951cf8c7218fc8e6d0bb0979472e1619062a393163c36651c78606440a8e2c61d04ce193c36f91c3918621e431a51c18cd63d263a7874721763d2436651bf83b6443a8ded0bb0b7e16f43a39004a26f067489b51bb85aa19ba8dcc2c31ede46de8599062a36b06ac28088bea36721943ea915da2ba418a8d8c1cb017146be168866ea35b013432190e0a35700ec8d4c0e1234f0b4c058519588f211dc8ca84bca34b0c0c8c0514f85a2453a8d1cf591eb546863ed80a6a33f2394046519d8e921b328cdc74d0cd5451e073804102ea451a8ccc50108d1465e3f387db014946562c5863922d9464e12c825d22a20ea41af519187521bdc1af518f801e11e28c6c7330cd5462e3ec80a6a31301348c3c64308f946163dd87b923071c943bb5181819e07cc069517f88561cb43bb517da2ea11aa8bdc6270cb5210631a888b1081231e3ce87508fdf231c3f75179819a019c1c951778a3611f288bc4d3222d45d6316866ea2e7115402c849f0f8a21b4234517182ea02328b7c0eb0309453e026864308fa08948a8825d04b20ea48a7516d8a16) (q (ReplayFast.packedGroup 6 0x16142c386cb0b6604e41c8813d041602bc0099317057904f61dc87ba82731d2c36583b9027a03fc04285850b0e0e443dd84490ce20b448cd933b0de64c6483582fd0d260c0409c815d009d4c5e17e933b02ca412a3a5c177010904f6289874d0d9504e625d813d0272008a365c3b9010a170c10187ba81ff02140ba86cb0d7a0d2c3a583b9097203fc2539267001e12543a6931688e706fc28f804b025903fe36586bd06961d2c181834d07060e141dc85830b0215040389329009a011c07f919b08e6159a365c6bd06960d3415d86cb0d6a466a991c46b20661392965c4a3005a01ea844c033014523b62638f6a877302140b587010e2602141dc85870972059447690bb06024224521cd530d210c0617e8301072523b6389834b0b02161c3a5830305b64cba35ac2d10c8d1a4e17e83011ea916d67a98f5709a223b21c8cd5325961ed2042c6930d7a1ad425c85870b0a02141c885b50b0619ac93486710c5a1bd43738641057e1eec10281f5038206fc2d9819b0b0e16042b98a43268a48f424d8570948733bc6908d151a06356c69b81cb06a6290a98fc1892596086a79dc3a5021a4b12349c4b90b0e02141c885b30d261d2c992906b05760b4415f85b50b6606fc0e0819b1e7546861448c909e7716042c3932505b64c7c33582db1e7618b42c185850b0e16046d993411b4a48f424d84a3093a320c6d6806526613cee33591a12646134431682db0b0616142c38581014a1f647ab8f6b00a23cec998849b247a4cbc9348e409e77161c79d53318b0e160425c84950ca64cbc85d53238b0e160472e51a185b64684998802f0cd60b6c8d093310c5a160405387e10fb2207c7ab932305b6131c7b580091d2e09041a98edea663160470c51a1a43e4c6c3f3800323414c9638387010ad548f6019923ca173219c23541438286008a835c34d045642ea79dcd771eb6392a3a5c14526311a4e2c38585010a16d46a992cb0f6d0e461819181003242e415e40858b0a161c25c808506060514835874d0cd645049a993188567194c24c40ff8b06161c25d85130a2e03fc0278022855f202c3ef80a6828b12e438287030d25021604285870b0212ec79d9325028a10a4159913d03e105169928f3b010a1d2c2c3858109764d2c0f88391028a050498c82af00454c9604285870b02450415d82b9069a08ac18081f107224c9279dc587010a004c79d914105753cee79d9355010a16042c3801326a207c41c8838522820af43439227264b42ec3a5c74b0a2a170a79dc581010a161c009935103e20e441c293532176189c25c81471e7618b415f85830b0a1a3c16d82ef0e9a0b4c93485c309f200942b99347043a4c942b784af007a4cc29a3c025268e4cc29aac581010a161c009935103e20e441c284b923364d4c85d86270d154d4e3a586f30b854c7e68a931f01da340a9a8c42d08520af29a7c51521754d3681488b0a6970e2c216931886270c4c1328faaa693131c05e5347807a010c074533f80b6133405f4f3b8ca63cea042c0850b86145499f5343806e11a299fc085042e161c2c292cb08a2112422782150ce20b4c168933b26320bf416d933ea4f31b5c93c533f8b86144c074933b0ce20afc335862d0b86161c2c0857309720a94323933f0d96189c28b8393264a432427c93430a8a47940129331a68a11bc431886d1eae1f8c05193311eb6350a9a2ce411b4a34ec77c92251bf14d0e0a5856f01d6126c98f933d1c82369477c8df9033a4c6a98fcd031a2a34dc677931f1ab54d069979268a67f019432386270956125299ec033204a11a299dc4b926731c14381868aa66f00ac99ac05300f94cce05a801305754cc667792911ad54cbe5fd8bab16e6314c9908b8ca65b0124092532b9a863d6c67747c388aa1f0a994c4bb070a01c48245327a1ee3dba811d0231eb54c9625c87a50d154c8e76c8db31c163c8c990c0ed263f067c98d531d9eae3d6a98dd21f115b3d444565319857a42241a690baa62f1a1c3d84085842e161c2c292cb042a12e42d8874b0f561e84345869105b602142b5528f809204a40938349251d4796864809281530044007814a810b1c1432485830b0e160425d8527262e0e140a48143217608ac32982bb004604fc15f80250152021424d91e526321f6405153199eae4c646dd8f5b1e254c664378f57263236b42648482a6331344482921f193947966ad8cef1a8613448f28482a62f15042478570a0d7085c965906aa277014c89d87d8a62b071c2f5531380d61d62988c1a50af60602987c1ab25ca4c367c185a6a61722044329198a613128c65353058946127498253078aea130c25a53059d064c0e93d8ca6a5f711440ba92faa603151c24952ff8fba1f6c433888108d2139427c85f50b854bf602d8486a5f7039c10e52f9861a418a97bc011015d4bd602d8484a5e716340ef85eaa5e3417c08c83e10b55450e2bd9142a5df0b4c15d52ed89be41b2975c8a50b55214e42988a6901b203445352e9914a169a466c167007a11142259209219203d48cf430d804e014c48280b920aa01ec20b8133061a099446652e790fe13928cfc0e7233d4b9601781ab01414b8e34c8e6ca5c3016424252dfa06611a296ec1a525b700cc0504f9984f6196a2edc7250bb63e6296cc26f054922e640188b884eb008c824827507254b5e0998158a5ab) (ReplayFast.packedGroup 6 0xb14219911117914eae30583430682420c2f78d5312b242844d981bf06c61d3c9d5543b89aa117484154398b0e06d42df543786b62992a1ac1b50b0e50ce27c94318c2a16f284dc033068e0d0484d92daa85f2cbc624542d88420c22914d229058609063f0881f048117562ba85d4965f2cbca0a8b8aa02f405c2eb54258cf63daa597cc37165e5094a118c231752487603284ab1f76117401e80f7004609b490e542b89f2507aa0ec1a5283950a60d881dd0322107c10b5427857e42fa3acc45d0eb15096263803308aa026c1a3834500b612743de92a510c621fc234859f09c92cbe61b94272846505459794251661509e263803308aa026c1a3834500a61ef4952886310fe4dbc2cf8b06a84b115404d9425035e50849525425986e00cca108fa108aa026c1a383450f7a21fc5998bf709464fd290ec03d01ee40540b381b101ce024c09283a9243a0a92a11c1a525ba407ca0e537f807a40540b381b100c640749bf542180a62d02a0fc03d02ce22daa0ec347068645aa952c347068a00cc95292da9fff3ffc345541b83ba111410c4f3d8c4e3cf2a0cc60b0b79505e2558fbaa82b00cc1a3834125ca1404a0a522f806648bc9724241868a0d040188240a82b06ac84dd09b0fb944069b6910125b5504e22a88bea823011c05a540f837241baa06c4a92179411e1a28341208d502e1a28341006208eaa04c58524d148b61a38341005e48b2a03c0592595497e26084a126d5428e2c0925e80c7018c04790a30121018e03180611eaa239404a54058aea4c3aa01c8a70fc64b92a00c167204d3d7601f8f5ca7ff406c87c53fd80ca2002805c05f01b6402a9fdc4d509794fe60c984b9019949ce93990e6a7ef42cc03f50d380a6434a2d7c5af09794fd626185f709c94fce25e908588be42129f8c4b109c94fbe004823ea7db01ac9ae528985b64a229f5c4570aea132440c53e98c5a11d28bbc04b22ed3e862c68fa0a7cf161c0da90f2a7cb0b4c7c653e38aea16aa442c5a709863e0444253e1808212a423b53df90c621b47ab87d71ed60c5403e5141831a45027bdcf7b08d54f768cc8154a7b7011c2898476a7b314e42b453d789a202e292dc57524b53f6e26a84db0cb10d561aa8fdb24f1064607b8190844711740378222a7ab03947c953d3835606a465a53d18a7617aa9e7c68909794f3617790fe8e7b1c7c39e46e18dc20d5a0adc5cb02b5047e37b811f24b14f2e135867f12014f2636993c787461c327e1c133073a3f0c95f53c5826a05529e1c8451f7120ce4228832a7830e6c36b87970a454efe368870c90bf10f442f873a86ab1b5c1aa53bd874e4eee378835ca27744ec8044f4d9e9a09029dcc74726e94a7e368929ea6f315ec9bc901f01494ede39086fa9097009c029884b00f94ed6316923ca7670eb41af53b1875a1bac1ae4645899a1912427c0a7080a213c3ef53af8dee048c7ef53ad8faa01e2915d22b014d48b69168112a7571bdc2dd53a9925a008a7f9c3b30f4a3fca80ac03d20294e9e3b381e90bdd4e963738716a74747d443f53a1837602d29cfc2c5035e02929cec03124514e6e79e8494a73312642a28494a72f03c40998180a68301549a053958bea4c329c9c06b00454e4629e865707252be62688af8a2df0ef48b744038872100a833c4dd03ce419a9c7c3ab06b5448e26a9122a0f714e483d538d81ce44729a8c90504ca014c05c802700f604cc20b9350a15305bc85440d985960362989c45d26254aa6954807aa123003c848538b80323e9c24a5389807e43d29c3c06509294e163138658a70705342fa821aa7033ce406544038e6a100a45ec57b11794dfe0ee821281f703ec0ec8192a6fb0ea41ad537b81ea057c0955379834a06029bbc29d01ce0cf29bac6410c761b329b9c4dd019907de10381f711c54dc606981fd019d4bd626f806b0ca612528fac4cd25e9428616890a090831994420464580b63d5c43791f51ed5036606c82ed0c8a02c28b4c0b100260adc15d82eb22d14dbe01684a308d14db60198468a5eb21bc7ab805b25ea02e42939314a6d7016424353698c7218fc85d85baa203066c880536788d222942d25365819a086c033806920951ae635c8524a6c73e2c23a51658b524594453536181fa13da9afc0d703ce238a9aec45d094e1d62986d30d01494d6e2c09296a56b0e5c95a415b826e1c420a9c15b06d2054a9acc027268d4936036924ca6af16d43ec535586a60b04550507b8b0213542f44331866241ea9a9c4a300a6131c3ec87dd1eae1f547b580b900fa4b2c099841704ca4d461d08fc4a697068c2da534780a6131c956d2ad00f54d0602b8838a6630074009812aa16f012485b825ca65f0a3c7f0870ea653126c91e531989ce1412442c88509c940b681680a0a62f01ac26c8492a0d7129c23a4b0789461392531c3d714c52bf626692f495f7131c2724af9839605a257ac1a901412bc616380a695df07040594aa58daa1c3252fca5f09c62972551c63d009a11f21f1c3ef07ea0f8c58343b987721d2c55083d515491d2e1dc83d907be2bc2365c2d50ce11a4e02992a900f916ce076802f055f0abc0c243b995462bbc1f58af887230e4457e8af507aa2bea1c8c39115f20f84578439187b60fb4577413d82ea03a209ccc3d093a30a2042c74d010903fe016911f2595021607f83b9010a)))) (q (q (ReplayFast.packedGroup 6 0x6525cfc61317312e6e783849f19992e662df934f0b852e5e02f803f2091091e129824685370a6c1ac8256972b00cc0d28b7917273e0c0534b798af606942d44b7788ba12bc49242f181be01ac47181e105e12dc6382870700d612625a0cb41034606bc72d4b419c76069476e4b3b8a024ba48cc4b33814e406c2344b3181be0bd40f280ca958715ec2ba8c9a950f4664402914291f31a5479848098bee17f466f47bf9d2614046ed41eda7fe46620b0c06703da14ec07a816102951a96382849887ff132c970436f8af615d4727436b85da0ae2157c5a90b5a12c423284e484830d3c1a5819683a309045b881d100ba0afc01980a30fc2207c543836b055e311c1688bb686d7017415f803301461f8442881d106d60dbc3a6873306860d045d6840507fe06a421c88a917290dbe0e8836b0e9a1a6c771436b80ba0afc01980a3068e1f647a987e110a2207c0e8859504820dbc356836b0d4a0d0c1a08ac3101210141fe84390e7223e440787bf16620b4459d8b96966306140bf857f03ad1efe0da87be901301741688bb1109e2022561c03308aa02641a2834700ba0afc05187d90f7a01440e8819b206a2b0c0d481a30f7e2e9c5bb84c325fe126c8aa84a316612b0e0e8903500ba0afc01980a30fc2207c5fb82d109862ec497f8c472816126c599827f01b64472543c05d03a20b345cc484f8c5a19aa0e8ca8700ba0afc1a183410066028c3f0885103a230b476c9423282a213c0d78b9f17061cd41fe816b03b606c4621843306cb186410b41d19892508c02e82bf0066028c3f08851103e0d0c1a082d115860d945cd81d107fa2cee18e940a958701741688c49282a0afc01980a30fb622043f0881f15862d042518c4727ea2de47d08bba9587076c83684b909be46fc34c8b92950f2f74166805c911b071c3a985d680bb017488847bf8b0e44d2157c347068600cc76c8b3b058a485c61987bf173e068c2bf82ae8f7f0d1c1a0803311522e0ca1a81a924560462358c22521350db614f808c86cb0d94a1181af17350d965fa81a3174907465dc9423172d017661b866f0c5a48b412086b106de0d941a3836d06d61a941a283410066115404c8bdd1802128c24e8bf9058a028c3ec87dd0f7a1fcc43387bf00ba11bc40987f9111a05640e89071175216540d181130a0907460bc81db03a22b0c54386f502d649628e4c59123914b0e02f915581b64052838cba928463122600c809006611ac43687e301461a641628c0120e22ec25d6c2c506860d04399874d080a0ffc0d184391759426e15d9155056d2f5e12e8bc5a58619ca5ccc347068600cc5e2909b1732068c05087d91ea605fc0c281c70ae615fc5eb84dd2755426e0bc81b50b0e4b140d494332135213e1a183410066213a962cb99237e2df2427c2c5035e213a916d22d22214af629a86cca4ef13740f380d0a49700540108254a4931bd41ae51798d6e1b0c3234c519e7245e25c9cc51282a2e4a923c707028e0e4a916c2ed056e08ac86f8463245319bc32392258dda19c290fc2bb214247ea8fed3cd23f946d69f5887ea2e711ac819d03327e944461208b70a0ff039c9bf406381ce018a7bdc0391ef50c4e1cd8312a0eb00b48b9506f863a4f023a5c1a526f10f8e1f1874a81ff128c07f505f8afe48922d9c19d0b65411e1d292c498b70e5c95e4c5989aa49da077c45701dd311e015904686ab0e641aa4c238c224e9a610c78b277d2bd601b8af4810b185c0424c1b876e4b6241dc455236908861a2822088b3116441d44ef806e13ba5f8c03d26f52e7606b907e9717133497e4415882a4eda159c4d705652cfe26f92d0967b162492344fd83be13f2597c1a120bd07be26e81ee9017011c23b4809806648a2200c7bd0fa201f2120c80b285e100459e8c5b04822f7434c8c3684830b341209103279a0b6c62d880909a600cc22a9421165d202e405942e90130b344044b3d9752308c59bc58721e12c9e80e821c901350bc20080331016090414e803f08aa0cfc8818225279a0b6c12c8c5b09a62cbc0288b2717522374112803f101203dc1bf91f8964f4284112833f173a2c9c1e8937508be03f40114b2f81360d1c1a287c10fd23daa120cbbd17f245d4120480b97f21004019845501360d1c1a2805b099a1ef43e092a50fb21fa40cd81a901463d6c05c8b8b058e0b6c0e3906f22062e5a404c03f11ba089485080fd04b20f449ba424180660b1c12080a28fd706e49254401965e00cc22a809b068e0d0c1a28401033606740d18b8b17ea2cdc5fb81cb0afe061c404880b0f821f7c3f58053166600f4051921f057e0b6c15b801d24912cde597840103462fd40ce8b8b033641d2200cb2f08aa026c1a38343254a4b6c02987d91ea616d40c28573166e2cf46238bf7186643c462d8b3f0802185c34a8c58967f2cbc62384f92136145c5c54401a5b61f642da8b2f188e026c22a92a500a62cfc1a383431ea606142b9817f038e1f8442883410b7a16ec0df873317161014200922d058a10cc0a6911117ad2cf6597943b24f62cf259bc34706864b6c3ec8f53030a15cc0bf81c70b6a1f84428809b08aa4a94029805b165e0d045f88c1b166e3084305943d1716059c0df82170b7e10cc3998400a87b0d1c1a192db0fb23d4c0c2857302fe071c3f088510682426c91684f9029a16ec39984050802) (ReplayFast.packedGroup 6 0x3fe428285fd0b2e1a7c33d8818a8330b34338405d80ba00cc7e253d98bf640c2944c581037e50625c9c033035e2e4c85b42af8bfa1cd415750b78e6a41f284ac60f27b11c46260925f0e2219dc72d4fc581461f74433928e9f7f1144166833c9f6313146de4bc58066028c3ee886708d61f6c44087d910de3d5c99e8bf915f5188601e80e7288d098e1318621104529ce831803326a5223e09984171f89057611482bc81ff1414447815480bb01740ae80ff057e00cc881938905b618b423588631eae3d6c024829d290a500414d80651851057686380ff00ba0afc0ae48cd898e4a24947415d8066428488193cd06960b6c8f4862d0c8218ec235886310ce3d5c441815d1f7e33320aec19b098e24145a3949128a103fe07f805d22060bac17490a116ea2dcc02482bf08aa057446688bf247a13e431690b7116e2f12466cb7516e6066c0d181af1aee36dc07b858701f6425202ec0ff058e361402e8ca7218e039c1638bbf1786066c1fd83ef034606bc4668e231d263ec453985b7283d01761638e8d058e2f0415f805d0066131ca25886522f90a6e01e80e702ce0a6aa4ac7350b594ed69da9388a88b0124a22548d81ee51360d88124a51f11ac87ac62d23d1431e9da91e8964f3b8434a8ee281ff366c07f803308aa3b640738b27033622fc91e80a10fb21f6c7ab886f110243f457d8ed517f351fc0ad4b2782ce039c5fd8bff007a0afc593829d0542513490480f511ca0bac15b4b2782ce039c01e808d164e059c01e90c70aaa025214dc08d203a0cf214ad23d0142212c3ed8235289503fe15f80331db232dc5ff8bfb1b362fe45fe84c701fe08b4a2587db10ca02842358469033618b427c829b009243d487f829505d64a3a07fce7501fe066ca46923c81ff131c02982bf0066525423580ff10c621b40a68f570fae241499a82db04fe0adc19a801d0026112c904528990c621b47ab87d72511525615f9174a92705543fc882905cd524685d86710e8e1b34842850f097a16f425f948f8bea1392944d33525122412a46c2351095522e16d948984fe0cd27eac7d11ec5056e5c58afd25063d6c13589011faa056aa43c4250d2152065b78f5b17690bce1799480a74f0d3c9d3548586920d3412a548389ba07ac066548185ee0e4aa3fcf5b0cfe2e2aa3ec2ed11f551ee2c6860d21d12e6e8d98b9aa8f330e424e8c24a8ef076c0cc5475a0b2006478281db05f20af4430872d07a551ce43792e0a89318649c8532f86960d3415e5277835e068c7264c518362512217ac0df24ee0bd430781e7258a4a8c03484dd18a14ace1d1932e98a34aac628844b256551c606f946f85da49daa36cce328d7127c78c501ba1f2406c2775469996e127c76a546789a22062a32c653244d2a860d483531541518e00c8013011d518603284969ebb039c7ae5389853a4e22a2fcc9103da3352896d12d233151765a38b43072550060739400a8b706fc9fc545983523b6a7fecffd1c25515e76c81a91c15515677181a91c39514e70d81a91dc14aa602992a8a8a332dc0d78cd4a89f15d42d2544d8026006400e8167011a0a84904544b8fa61f9c1864e17835206bc70b4fe182d606fc28b8fe127f1512607b9094a88f06fc863544581ee48b2a21c1a9014d510683190b3247d50fe27c88b6a87b1274741543581ce0a7488e54339eb63a0a9c8c7010e061ee2926c1af1db1433e26b87bb0f6e1c543b2924d09264e4424a4fbf920a134c7934859a19e3efa220c7cd10b21102a17d1c90331508e0e391129f63059c7d8528f82ba4a3a880c7db10ca440284ec45d21e21a448c385852139401628a9004a84300cc2dd85bf09f2066c5994c1f96e2307aa0ac19d014104be004812ea7ef0a249fb939c82e7017c06d817324291fc60dc87f0a7ff18643db4195836a065212fc40904bd4fe630a85170b854f060b58615037e170c10b93bd02514efe07a8540a45b05ac28b922ca76f127c7b14bf597ea01ea9d5ce0b1e463d7c72853a7869204aa9bfc60d253115f6332857d10314dee13d865e815314ec054534d878a1d5a37dc6fb269a18028d9c49d09463312619c881110646cc61951558c324552974c03f20152e769748b9ca6f306f4092534f89ba079c069480da5a220348a1532d8bee466445292d0a5fb149c0e385d4a5d3003c00880d703b606cc9fc52d18af614040d085a6a58b1c1c38185eca4b3227c40193dca45b06fc093522b83ce471618188faa387192471d515583ce4552388c059005a01f49708487280e04d438848418cc62102822c4dd208945563b185390bd944463d08fb486db076c8614173807e05cc1b650718e0215ba7f0d3bb025130b661682ba9cb711544378f65103130b61de8184913b2274296450d8a1a30b271dd2270d99326e3e58b06989316ec623c5470f6130ce02c84c1005a220443f888310ca21bc3ea936f08d64dac8e2807c985b03e459e47118e223f542f8488d89be0c0c430888d01a5089e113862a98030a145dd4bf780d614e424c4bf5820a1ef25ddc61d2386193a5dbc6991abd05b60b68bb697733f84148429f853e0a5c1c9413b82760e4a5dbc35926592ec601180f52155057e0af80f502952e9601f829f17492dc626c8b70975b1d8c43043fd86a60ff25d4c49d1a852e9e0058118974b0d6412a41b781ee06dc09341958b0e)) (q (ReplayFast.packedGroup 6 0x449415f82db169a00e4595849d16b22fcc5c080a306a606a43ec87dd1eae1fcc7b58009000e3d342328118969b2ecc5bd8b4f29023d6457a4b2b984a2f145b24a49978a2f2a060c0c114922caa239c38306ee52cc23982d505552caea558053098e0d2c85092ef176a4cbc15f82db1ed61f9c3ed8bbf0056028c5b24a4994920d2c8508bbe94934bbc5b294b117be03045b7939d0fb23d5c524912518492926a2e8f5a818352c45b98b6f08b60d341a794a90046014403580c1295652f4a5b91dd04fe11cc5248b2a96730d2c8504b2b96722f2a524c4a1004e028c3ee87d5298111ce1a683490c86096a060d2ef01820d2c8508b4e8183116c1a6834f004611cc060932e88e70ddca548383045a0a8c22d834d069e008c035805106924bbc5958b5916a612840158289098201f452487d10faa21bc44184850a4e2d5c5a6847316be4fd4272869916c21a6c2fa8b6b03ce17b43b18b6c96af0d4c5ab4b6f96de011c5b24b6fa76a47cc025804d178e2dbc5bd8bb3098e06a4a5f9008978f47cc5e38b7280eb002403a4bc7804a2f1c05187d91eae4ed426394b8978f0b0c16394b1178d52fe3ec8f5729732414a2ec2db265d4ed602094aaa3e701041c1838106ee0e14a2e8047069a4ed488991f329722d4aa56c35315894fce1a5834f27e54ed6a5b804d004a028c3ee87d5276a52b4a5f94c1984a2f7c5df82891ec552fe00784d9094e52faa56c49b001e52b426c94bf892a47cc36054058bee501253cca790cfa29f28f9c34d069647ca97fc033247a028c0cd92fea97b0e0c1c08377070a51e46128c0f094252a4a2e54bb8d323172a5cc69916d53006600925ea96f0afc5dac34d06960aea59ccb3905122ed2977c34d06964bbaa5ac04108ed52ce1a683490c860972a58c34d06960b3415d54af894601728aec7db10ca1f5c8ae54ad89423092a55c38307020ddc1c2945ca05b00bc8165125869a0d3c22e9124a953017ca0b54a7807a05bc9d3473d8dba1cf2a52c5870481528e8a088faa9431bd4366549f8a6a040a223c447230952762b991eea9371f6436f84fb10822062275c0270132128402c84cb08ae240c05187d90fba1f6c43787d51102497c1ff807b09ca19dc09a83a11032055427585c70ff23edc2965161a2c24b82a4cc49b2255525e1638cb6a64718b49915491855a4e147d38258a63312e42e052958c8645da947c02d251d222e4459318820703f408145f38bde150c2f950b9a1721f720f5c58d03d64a52a42c88111061f6c43287d520124dbc0859406a8bf03f459e54538a261d3494b866b2813160ca04545189ba420aa23c0dd18e9467e8cf8476a86f0e8c14754218de20d8aa0dc041095a402aa0bc45b008241229f9c1db019a12e40cc53b586960dae166836aa707068c578c03115e14b4602084ad00c5374e018802f1ba53d360d483531e9a029a921d43d1d1948a624e8f16a33f004c889c2ed23b1431e2309228a173219c2374ba997523532852c6951ac13f160ce8e3696631d1c3a793f281bb05d402f8b3101ba0bb416691d901964cbc15c801303c2076c85286bf233d37160ba861922252ffe6e281a3035e3732284c5810c1214225c7c6130e9a1eda517c517252d21661638ed88d8f004c8ec45098e9a50821b9c6bf0d8d0a5628780f9024d098e03294168207142427b405d80ba040c85c8295267a0c2c1b981ed04c633540738f1f02ea2f1478780650956409c9c68a2f05420434a1b437383a20c2c7058e130066028c3ed888106e62f149fa945f2486380a14ad0b90206017414a47c58af616aa14ac2950f8a20ec78f47c59c160a56185829510761f1466a8edb10760b1c0d493b51d251f1641d94590f890a560e88859171e131c6488ffd05292ff68cc88691f021fd42808a8701da4b440e39383022921665fe8dee866f087c3de4103820601740198fc528a20cdca238ed8866f0afc863945101ce066c0d4819d17fe2fec71c858701f605d430a8671043a506c3a6844b11ca515419b88590d2a514aa28c0331bde2ff47e25243a4f638625fec2bf058e376c14e803f26ee089492186708207017485c830b02063334705826328ae1f12081c1d106161854a42810328a2511c65b4103a90a0afc33890c70e8e1d3c0e881a9033a32dc5ff8bfb17fa38e408190850b0e12f2a42c4c703a20c2c6488b91171a2e3c1b98295033637bc1638ddb237a47a285cc05d1ad6511c6cd427989824b3a13ac27504f20e4a131c03308aa028c99e87dd04c642e2a28c03301461f74433846b267a1154131837280eb08ec00380750225098e36f80a30fba1f543ec809904c51f1601984550f89511e0d490c6852b00cc14a5273967a1b3272dc4c1160e30ce26080330132220443f88830fb621943ea915d186611ac2348e5b0dbe13ec4204103897e00cc0cd810324e5098ea208053266a0e845fa823104c51f1691e88bf01421f743ea87d90dbe0264029884b247e2fd411a94468207014c0198455013221b443287d7289648fc99a822f02061f12a23c15104c543560d285b48e2f019425580930e2e15c266cd0d52135223e9dd866a90130e8402989050172099444747ff8dca1d42353c80919a617ec66c4373a67a00cc05187dd10ce11ac36f87d50fb23d5c263903108aa0264a20933514e624141d083730d4e05543ff87fb11b2) (q (ReplayFast.packedGroup 6 0x3484231883b009e309693d924297b313549214bc7a45e18b497287df1f0206ac94585aa97670ad469092e50fb23d4ca4193731c46071c0769310856b3e5c5d982b51b0a469c00792a2856b0ad44328bc7234d0ad63f385e3056a3dac0298ca70076469a15ac28d1d323a4c6ed82db05c239b416580b30162004c5e382b510c60ef47a98b2f0366388a5e3c047007639e465387bf17cd2ece6ed8e7517662f1a5e5c4a31d192f1e2c0860b0382419c8628f9d20ca4b346c28ca71cf2004401284f9147e388c0768bc7038e08540a681150fea21a45f34bc780a6178c05c87e710ca2f9a5d9c19b033e02bc7118011147f077c861490f9cea06a40d1890e94774d7400792669473009c3ed8b588c6f126c2508ca701ba010486c91291b0a11dc7498ddb09f215ec972930f0fb217d42fe8f571d364a0c0ba9422851b0a347369419051a39b4166863709b62f0c5df866f12321bb425e918725aa2f443a84637851a39b45e18bbf057e19bc33886ed09b62e248fe428d89b62f0c5df8bc71d262f2c6128d21147628f41468a390c6e388c2bd91ef250a28fc972851b1bb528fe3ef8f81117746342d546379476116c7b9428d978e3a4c6128d21147a18dc431886d051a1f8c71192e5117528f60d281ab121f388c45dcfa11bb518de51d845b176613e451d8bc71d26309469084db051a1f645ac92e5004a376c23e8bd923dd0a365e38e930af62f2c4878a3b08b63094690809909b6178c5e18bbf1ea6206425e928509f2118c1858bbd178228f423e847b21ae1b7c30f800f194e0a9c6ed8637254628cc59791431176361414682850826072441c4a3b978e3a4c6128d21179639e40198c2b1f42388c2bd81a525ba1f743ef88671f02314c27c860f02d628ec10e81290b3a4ef451f4c5388de16ac316918c985739e47498ddb0f7e4b9441d87dd2486219c93d8be7194d30965e58bc71d26178c7cb80af246a3e6c6ed800f002600546538e7925461efc6c2805317ce218c7ab8f531ed60b6c7b982bd1c4630761de8b2e97cf4dbc7464bcb9796162c2c68be71a4230061698bfb8162004c84d4be78616027c7f58be697e718448574be783362f1c74980a50fba219c3ec8f57013e2f2c2c68e230b12162c26d8bc3177e07145ec866b0e66229c74685fd1d361d8c3a488610d161a443668d8505b6194ca194bd997862efc31692851cf200cc91e846f0936490c27c816b21292f462c4858b09b61d8c338866f0d161d249434bcb89b62f1c749819b097a117400d845b09763a0c9518e791b0a490c5e5860f23e92f2e3ec886325b646646908f971bb52f1e26d85810c1612f45b690f10036005473c8e83208636148328d21178e066c96d87d9248647d25e3c01520ca348400f860b0b022f0c5df90350b7a24443778e75210a068c8f68e2297673dcc7114b8da1b2329a2f1c5e31b0a131c74645e38bc62e3474145e38bc63a5c2618e8c91fb42dc73a45e39d1a12fc2628e9921e223f48e280c30bc61a425d8ce791bb62eae8948ca6971b13047464b89a50a47ba5bdc1a52011236e06e92e2914f06942bd8b791142229c7a987e316b202940008003004e06149888ca7077a071c7468b7b1b0a037473688db17031a6474c4b7b877a0afc7ab84c71ed60b6c15c4b21804e029a314c2770c521972558c225176122fe0d2809908aa4b7445f949b24792aae06e805c955303847cd43e387c60b141618e6e87c73a741638e6487730ee41f18ab115520f5c5554ab187d20f745584b1b96f62c8458d878716450e46160839096431e143cd8b2096f71e5c3ca877f163d2dce69a8cf9034234225b7c55926012db622d918696d7033c21680cc87871c841e145dd8bba176425e4b618c86013412c4b5f837a48d2178c4d905e12d660d280a096af068c16280a696a7014c9eb4a47949a0c5c5234b4f80d6136424a4b4d837e05ac90842a3900e06020b3c03d06920d3c0b3944c818303041518c0e96730d241a790029653131c4824903807a3df2151d4b1054514263cb8354869b136c843433f89464cf401990630fba219c23586df0faa1f644378c01276d0a8e1a580c10a124284a5582a317be2efc0b58b4d16ca0a240b58101005a128c19f8349296e2ce49fb933d12061f843ec84f90012001c02a881f1ea604a47bd823b256a066c0df81b1072e1fe43fd88350dc22ca46258bab26820efc8b542a3a95600b4251837707060a8c5c68bdf177e2d3c2578bdf177e0a24977804f16ca0d34a5b890300a62dca5a7c28906922b4c1a98bfa969b0d241a7804326f12ce6a5b80a29657035c7cb434d869a0d3c22e93928a132cac0078025007a2ce45b98b4d296e1424a3c8b8d24f62d4c629850120be2d3a5a9cc5320be50145a7cbab189629260da94a48a1352dc05187db11021f74433846b0c5a142452481ed27ea2e22524c4c72062292434d8c612336312a524cbd917a217ec335874d17cd1426a5b8b4f1076142493d8a488a131a6c5e2927b183a14246154b4fa4f62f145c04b4da5de2d9259cd2ef17be2d94a5b8b3909be52ea59cc0db27e6485c83681c7171a314c7af8baa96572cac59c838306ee0a945b9805f01b645c2595d2ef06962cac8508167274e13e41a78349024a066c22a838306ee0a945a688bf16c92d3624d93fd28f12cae1a590a1098e02dc9778bb5265e) (ReplayFast.packedGroup 6 0x2e3459885a90e663dd25d9c02917e92cc60d681a71662376a5c6c04f1d2e15d427c851b0b4e06b46ed463791fa39b434d8e9b1cea22fc44088651146013c74b84a3005a11ac23486370c5a13e474987bf0cd615d42fb80430e6616a40d38b319c4605ac45b48fd917e220443291191cf2128c94748bf97862efc45f849b0946128473c8e8324ca376c5988e9b0d361a547368e99171a348447e8e930a2611d431f8639217643c25c6c80b05ae43c428586710e4e49a47c848fd809e3a5c97281ab0fbe3e0447e4b319662348445f84a11d06128c73c849b17862efc5c68e9917663a4c30985130e9a16eca048474976722fc2518e7909423a0c9328ddb009e3a5c97285750bee06ac3ef86991f0239b42d48bb18e6650625c6c04f1d2e2f0c5df94531d2617dc26b92651bb6013c74b8bc3177e4b942ba940503561f7c27c8f8108ee16a400787330926125429e86570c32412c8674b31917e128c73c849b17862efc4058f910a1649a43a18f74917f013c74b85e327ea139474985fb1d3622fc6908a3d8e9a3dd245fc04f1d2e178c27285fb1d364fd47498027117e028c15f91f6917f009c0278e970bc613942fd8e9b27ea3a4c3ee88670c6f2f0c5df919b0c5a11ac73c85130c7e18e485d92968677037c17c833a809f3a3445f8e79009e3a0c253804f1d062efc5e184d526ba070e22d800f2329013e31b8e2303861f7c7c087d91ea62f0c5df804f093612846538041217a44a486c8477250a18fc31c8ddb1d2613e428586cd03422cbc2bd85ab0b4e0ef439985fd0e621d7c74d404f83861f640278b311b09013e0e187db11021f64437804f0bc62f0c5df84dd23de16042c58589250a3a4c27285fd01b63a6c3358ca70e92470c92f48bf9d1a070c3ee87d50fb2013c45f8101147a3a0c9218b311b0a036c06f80d7194e39b46908f63067f1a6418c833e966321bc7ab8f5b171651fc16d86491d32136c3474a438a2e4a2251ec45d09aa12f422a86371c4602740e187db11021f7443387e30bc62ef45e085730b0221f4749927b194e00b4583936f094617f427f84fb08d64d4c74d88411b0a455474c48bf9d1a070c3ee88671bb622fc22e84d5097a16043df936f260522fe01b8e8d03861f6c44087dd10ce178c5e18bbf1d06490c45f92cf233211a46c285f51d2613e426e8581166216ea45fce8d1d061f6c44087dd10ce1f644378f570bc600dc92192cf26862fe423546379d1a0a3474181c3009e18dc74c88bf1b0a037c97148bf8fb23d5c3ed8bc711ea128473680e7194d18de7d08ddb0b1a070c3ee886709b63dcc31b91ef003e39e451f87bf268518de2c684db21e247bca1e8e78851b163422e93fa838718dc0e18e93051a34849728033004e2ec2146c28d0c6e009402780b501c206f451e428d83863a4c15f828d117d28f665380291bb5070e31b81c3148639e41698a3c948700cc45fc2d31a41070e31b88bf1cf200cc01b8d210386376a45fc637117e28f66908027171922fe0e18ddb00522e3231bc6371d2622fc6908e8d009e290c055867117862efc51e4a439d1a2f0c5df9035147b1d1c3a6874f210a3a6c8c386951d3128ee0219230921f45e433548bf921e028231bc6371a4228f40504637856a013c0708ca701ae36140728e6d0c6e376c3f8c043037a48c231bce2300a6178c16986370fce445c7b58e9905b6136c52182b88c6f03b4029809b100e2cbc1de82bb043e0064006845508ae39e49ae8e82856b16340ef81b303260044918428d947a0292027c2b51a4228ec73c804f1c460a345d592da851b22fc74985811d1a28ec73c9305176618dc5bb84bc809f22fc7498e8d147639e498282b51a42013c1468e990fe2017497148bf9d1a28ec73c9305056a3484027828d1d32178c5de8bc1117e3e847114bab834639d245fc57b117d28ee0278a3b17552f1e3f3887128fd28ee51d804f056a34840138bc717663e847118b591d26147c9444bc7809e012c22d851b08fa12f45e18bbf250928eea4c804f856a34841468e9917862efc6ed804f14763a4c97287d91eae3a345e38e791796126c5f38ca711b642f46c282cd250a47bc73684d511ea3a0a5e5cddb14763a4c7468bc71cf20ad469092e5051a2f2c74c4be7893612847418bd9a6ba448c007806f22f611e25e3c2b51a4220ec31b930894770ad46908ddb1d1a2f1c51d8e790c6e329c2518bb316ee420a31bc2b51a420a3474c8c2515564b8a027cddb009e3a4c31b8a3b971a28ec74682b51a420a3474c8bc717972ecc6154bc7805e02840d48e7494773a342508a3b1d0518de73c8637194e2f2c73c86370b020ad4690828d1d323a345bb92e300ba137425e4637856a34841468e990c6e126c55592e31d1918de15a8d21184a2aac7f58a5c809f376c15a8d21051a165497287dd10ce013c31b8e7910761efc24d8bd924862f9c5e38ca70ae6019484b939b012118de6ed82b51a424b941468e990c6e2ecc7468c2b97862efc34c8e6d23de4a148f44bb38fb221bc7ab828d1d32137426a8d8528fe3a0a31bc45b009e376c15a8d2125ca1f647ab828d1d322f0c5df849b08ee11e49428639097a137426a8d851d1a3a0c47a8f5b1cda0b6c31b82b922da0f44711404f9bb60ad469092e50fb23d5c2f1800f00262ecc6c2804f1cf20104653890505b60ada027cddb056a))))) (q (q (q (ReplayFast.packedGroup 6 0x69c6e54c99993231c40d18cb4a6873a7c0d781a71a0d2ba657485a315d9344e6898ede812f025c771533785d2057298acf0115563582679cda900ba33ca987c64324913f1606e8cef1556369267acd151a6e069c6aa4bff897616f25b9ccf516e62ffc0d58fc496e733d45b95309834606bc72c53059bde34dc0d58eda9a2331d42518d4c9a03390476781a31a752ad65cd8ab51dce12847774cf5a60a344467a81a71a0134460cf8d10a60b06a45ff530380420af23adc75b02d64e3a55bc5a30b4227f255acb9b197d2a460139440951f1674797475b82d61d6a546ca8d151e2ad42e88aba951f17342e58ab6951b2a3c54685c915211d6e168875aa6030e8c44a52e38cfe2eea3adc3ab06be1bd47fa8672848f091c924427184e21d6a96fc4c920594b3e01684d1109620ec05087dd0faa1f647ab9350a55b05d42568094a1f701940ba90fa8bc715fc2f1529b8aea17dc80e50e1808e4382947c1bb24614a2e0e585e2a05b1284816528981363d5c40c80b90ae64c5292cc67726d534d6260802d093e016413c8d35110221fc441886510de1f5423492e100fa13ec09a83a124b214b2943c2d12142089433786710c8218ec66c8729210a1b342c784bca41b017469b512f805a483483140d5802644ba058c03b01aa02c293ec14d0add49d6263886310ce3d5c437888325062bf42e584e490133d5c3ea880920a948467e3868ca41f0cdc15e51fd8b3a119a8f9c2ef05711d0612487408eb709b401146d38da61c3220cc6810efe106438683c50eb5479e2c0874d26b616fc27c819b2825070e26a935d094e070a80ec501261d2f2e13783088c2f137c25e424383422f2a054c6170e9a170a047c175271a0a8414c808f03d2078c923907111c9023e9c6817501ce4b1410d901d088a023c05488e4847b00ac03c40058486001411e51d58e5e426a8e7c04f238b3b041448cd496232c441ea8b1ca3871b243618592a32b1c843ab490991b224228b3c1cb0d254426a09923d0fb644248b35183a506221c13c5167910209e28a6c027229a2e2a8adc4db23dd45560ed906ca26f3f3c2b84f51a3fe3d4457c5133835640b2892c07b22021f4a890c175241d44263ec886f1eae2fe287cc51521453d1e00e8198860f0c1c7a350f3838e450a863cb59034a4d5a60dc32118351d061d493ba8e7f1cfc35087409f531bf41cd82671f5142e61a483a9072542be21791829f73104c7dc44438f3a3fea21fc44306ce10fa84bc787164942561e882bca12712e43984fed88763fb493c440188ae01642508400a117011c843c1c12461419e035934e9edb00ac1448f6ca0cb010425480650125416e65b90438512013a741c6191d0511ce02684728e7b0f8439e503588b6431a80fc51727810bc65b882f081df15d40774f9f81ee3e7a081c5830205374e2c7949e82bf00cc6e9406180c2057a610c3a318413fae0d0908a8177133405d4fa3813a44827cec4db22113e6e22d91ce9f2f027482d4f85805249d27bec7d925b53dee3ed939c9ec303b40d0931a9d3b0a24013939d1e9e1f7400493ac9d37076ca3e41f98b0e012c28f940f1f4607e445b4e99809605ac28d88b682b73d5c437815a9d2f131c029929b160d02b607281bd008602b2749c5cb1dbd3a3602d876309b61a4434582db0c92479a264c4a1099215fca0a85e30fb2172ca394e83889e4752719cfa11c6539e622893fe978b12745e24e75895a395a737c02b051201f2736c289266d399601687d510ce456c99a4e2380563d8499a4c2589be30926edc2d3016212f400991410575361666c86729a6b130425092ac9a431a2c7ff90ac9a1315cc9ca4cf98a1611da653d26f121e1dca629c49b107530ae1de90a0984b410c1818019003612f4068914105792ff61128cd897eb134c93e4be7808212b40474bcb806e2ff25e1c0112265291652d831d14892f060d58f8521f12efe0d78af0977b3d6c80c8afc9757407410d4b8d884e0aea5c0c0332172029a47ec03322ce11ba027c04f1d191efe0e591431ea24a0a31bc07d101248fa0dcc587037216f22f1c02f226e407ca0a40cd8e9a424a027c637194e013c86c8e79019a388c2c38615036a16fc2de84f90a2e376c2f187dd10ce4d0ca1e90f11d321d3434a8e9a8bc718542c381b50b7a145c6ed90d91cf243146908af51ce9013e0668e230c6e329c0278e970bc63a4c2fb87bf225239e447e8d210066507c90e84f91d06490c96f92ce8f7f03347118637194e1efc69088a7836648d23dfcddb009e3a5c74985f70bc650140d5902d09f21efc24d94b51cf1033631b8ca7009e3a5c47e8d21019a3a4c4538041095a44a423b8ddb11b713e4a0248a7809e3a5c0668e930bee23f469088a70e6606940bc8637194e39e496e87d90fb616d44408d8527ea236c24d943d1d3219ac878931722f214d42c940cd91fa34845d58637194e436473c88fd1a42013c74b857f25b61f647a985b51b0a037402f80db1cda2cc46ed9137038e033426f8b8096633ecc0df8b4d277a4fe247ec6372356329a31bc8bf11021f6c31b8d21201223f45d58e2291fb22fc44087db0c6e348480488fd1d2606bc73a48fd917e22043ed86371a4240240cd86150b0e43cc73c84a3220118de45f88811146013c74b8bc3177e23f4736869b1d3639d431b8e79008e514c74985750bee) (ReplayFast.packedGroup 6 0x2c0457982670dae4aca2f2c6ed0cd2190c00a803f176a003c31d84bd0e4e42ec35284ae8bbb1e143ca8b04885f06a491e41038c860054022803f061610bc2c384bd0a1203a408191028a13136425741038a12190c01f842f0b0e110c18580110cd201145da83870e8e1d34183824f06120e3c1bd937508a6040c2a58b1b1dc635841628a448a13190c01f842f0cd22ed43a3838b26ea374c257442f8cd2004c66c43878e8e18ec37687010ab24dd485d854f09ed0c1e3348bb5060e126c129803f002a18ec32186690dda18b42178387088612e4284453f9b4a3be46fc8f511c8114263819286888743c425743878e4a1c0c024804500223fec95c917f0e9a1e84a1781c507723b3c1c38d36885f1c0c5758a9f09790e1e3a687250e0601240228011257245fca178b7324790c1e1c38307215e440a183c669176a0e1c392870304a600fc127863b0c8619a437693750a7e0c1a1c3c7250c7619a437683870eda1d8c5da9078870f1c943818253007e093c022800f0c76190c33485dd08863ed41c08425085e07bc9ba8335070e03a428445dd8f3a3f041bc8fb488871e743d080150bba1c0c129803f049e190c33484430696354c881828d0bce4a1c2f2856f04022ad4284ca4f14ba299453d8fdd14d9110e32186690dda487a183c7250e0601240228011045a0c1c2218ffb257245fc3bc874d0f4250bc2844307809200fc0228015045a0c1c3bc874d0f421e745354509838a1422535c22d22064f3c2c781c51aa614265b98ab307720d5455643078e4a003c83c8fc725520de4218842f060e3f0419a80e914ca29ac53d8a6d14ba0f74284453f956a003c26b849309e643c21c3c49b070e1db432d8ab50a7e125a83cd26f002a1c0c3b88aeb20f11c9e383872724e5540ea6a847886570cbc1958094aa03019413e865ca9934dcc0cb4f4785da53221dac4ad008211dc928850b217a12e493483d11e8e425209dc3b5027553e62dc914a9fef1e44a7c470f874a3fdc36a870ea9ff04cc2068838a5c709ac97154fd8f565102a7dc2d5009d53e62ce873ea7871e4c18e843a91ff4f0c473473d91fe1cf22e1c5130b8541462569050951b08140fd8a8c8d470e943c08135278a1fe44018fb711e614b4351870ca9eb53d43fc92d691232244069513f8222042c49f45d98bb244faa7bc95312ae08dc4b354f58dfa09ac9d648ff91fe53ce4759278a9e31a2c13d8690a9df190c33754eda2f24ae2a75c031058e028aa74c6290cba118401154e78fca4cd2365c74d0d9553967968e5920be384a838c70720e104ee137813aa9c7161496a85c0a9c316142e054df83ce085aa6ec4ab0ca64e1aa6dc7770f69536634a8ecaa83313e4a0c44918e0e1c14248419d8356067472c54d7833a06a471c4e9d85863a729d3c11106ad474e9d390bb052a474c2e054d5a50a456aa69c021083e108415e54d18e861d24842486b894600b443554cf84520bec15b517d89464f7c8be54cd85a6137c18182b70572006401080d3228212f2a65c6f106bd4bc6076857b0a02466443188691ea61fd47c092f08d0b09ac34289009ee33ebc7b882b68d13483476745e78e524dd43dc92870b1e03f434481930bce45faa64c0df06da076c00b80caa7e321a44338f8111064fc42d254c78aea2ac2a62c4ad011f183c04748858bee15d444254c389b6191443153e989f24fa2a60c2c3206152fe17591d8a97b175c16d94bb8ea61a42a5cc2cd23ed46de25091b6a7bf014c263802d09464f7a388c4a327ea21bc38854b799b219c2a5ac3cb05d60af2a59c7a50ee11c7e38f817aa95722b457c548384de520c15550938b161d7c84985eea94b2be40e5857f01da0a8e15187e6a3eb1274431886723ea220c2fa8278900b2cbc40284eea93f050c030527389e64dd28f3c01d045649ca304c60923cd526e25180531cca1fa44764bd7a1420894321804d17ad447e016911f2669520e1bc8308a9030b4c563547780de195c24a547385b6519e16982b6a8bb1a645dd925ea89b18b48cd40b185a602c294fc053266a1f947bb5047874220aa558c09b28cd1df60248ab0883716743be841a9fcb04240aa8fe524f13f2e2db914a8f1f0e7c36a8c5b1f96404a1b8c10b0f1e4a7c1b89046a8830ecc806513f884a42b2216c42d227d04ee216813aa87b162c2f453b38f42114a1b0c6eb2765052637583ad06c1050e0a481429f9b1eac2294157826a055a297c13509ce04342978fcd02ad50ce7fd867097e711445f9542385aa191aa0cc62d2049505624f936aa8130b5c33753ff893601729fec5750bee45927accf5916a54fee2ac85550f754fe61a5834f28ed4fce26e860b03ce41ca470c8e120c542ce01380a321664eda9ebc03708dd4f067ab911692070d241a78902a77b030461c53b585b623b29d6c417026620e22f0c5e121591e363c686f8a737116c2308646a04b00cc812846ea72b117c22d85bf0a494e4e3989084a71f1b5438552a9884a1dca576c3191d812bae3958f7895d3131c25192a8953f13542574a9b953e2ba42d0859d15352a7e5758aed0b3e2a7a574cae9153920365d48d3a8e3700ec05a46fb8396203220dc71b0b9a106c37d417b882605ea84cd0990c012af6340867f15794de684c86029213257c011469f92121a7a1e2c7810e160f1420a5373803a0af29a8ced9035a)) (q (ReplayFast.packedGroup 6 0x350c4068afc8acf18542dd453f8c76190432182250d6a426a237cd3b006e11bc23584f9093634444068615252e094c0ba8716869f1a546af42979a5a098e34d8d60849f190c69d86410c762da4024834f02d6093c63a802d0c5a098c6b08d11052e11ac696886310d23d4c7c0856709f2355469b87350a7e356c7d08d1519ea1f122b3c2d51aaa012445b8d150af6159c093801d01d633d46164567833634dc39a85a90bfa35321a7c16b0acd0a5e1318d610d363532131c6431a76093c63a804916d22d9431682631ab60d3c9ba80f9245a0a5c6aa434f84c6356c1278c750e86516c1a78d54870f3ef4850434f8c8634ec31682979a9a00b4251917284c7190c5b48b650c76190428693750e861ad4338424f96d22d940b7824f0a1a49ec1c393751a8635542c5834f0c1e485c6a68cef0982098c2fe8d61052e34b47468bb685371d7c307858b184650f429d854f053e479214bc2d5053a0a6a131d21719de2da43218d3b16ca098c26d8d5f23061a640e38d2d2802039c5d54263a42e33bc9d18afa849f093c06e8d2d16d22d940b98bb71a99093e6778d5b049e16c46aa424f9a9a190c0b780491a7618b41a785f7049e350c8c192750396119ca1f8d14849f098c03284ab243a0a7414b8d15049e34b22d8cb6902de1904024863b0acf145c0df91d2870f145c28693b921450d3e321834f24f620321a7c49b0c86356c961943519de35344068d2d04c6019490e82971a2a093e0e5824f092e124c26b917a849f17dc2688b6916ca149c29e85350baa0a7c9ba88af0fda2fd405e8d5f05b6135c3b5869081fb0d3c07e9374833b18643d5820b0ad5040e0ce81030092190c3168387049e384c76d81a90b61093e1c3819d02060124321862d049e37e47fe9328849f0e1c0ce8049007e011401286430e6618b41278c53197e159c77743878206012402286430e6618b46aa8d031a7634dc28081ad070e15d41278d5a8b63126c91e8ef48b5f16bca2c8e128b5f06ac7fe453f8aea17e49b3424f8cd2190c01f819d176a12bc00784d50a72093c24c4307a9e23f24345419d8206012402286430c5a06746a68f1f1c1648bc777419d82060c1c024803f008a009400780110c8618b406085b1049e14fc2d7819d0bce340c69d8d5f09de128c4318a790d323d5c4378d2d0eb2037c6a1947f19dd179e2d7819d0bce37e477f92e50fb61d647738ab5178e1a646d282f51d51179e251922f1ffa48f20cecef51aaa384c251923d033641a40ce45b18e6616bc2b38ef51aaa384c25194592479159e2b38d031a76356c28084ef094617dc9f845678b623be42b38df88b63128c917846b206638622d7ccd518ea32fc9178c908a7f0c1c127853e8acf06ac9fe453f89b61a2a27bd4030b550e1e97584ee84a7003c008853509ee12e4249424f8e0a005431d8fdb097a4b542c4937482071d1c3a68015002218ec3348103230e093c5da9375200a2cf2081c53f0e0a005431d86690dda040c25e8bb52175040e081853f0c76135c7cc9102820714fc3448615070e040c3a3874d060e012401f8045004a18ec321862d0cba094c9c294f1097e123439385668a7f1a2430a838702061d1c3a68307002a18ec32186690c5a16bc36b853f097a1a2c2c18bb5049e4dd229fc049007e011429f84b9097e012401f8045004a08b42b381d1220248f4a2a85dd0bce16c46d68c27289516c625c80250b620164293927d2249159e5b28b6918ea350c2d88527200a159a393c05d247a03a4a2a8a7714fa1e0453d448d9a763be47778ecf197e3c046fc848d1dcd1b5e0818747001e19a424b8707176a14d49ba45af82061d1c0078253092e1c1c29a93bd26e9094e30a83870e8e012401f80450c76190c129853f9822303c802853e84a700fc34486150e8e1d341838253002619a4a34946d0bba16bca7c872714d61b5a393c77f0f0a2c3c1fa8ab88bbb1774581877f16011a2630a87470e9a004c31d86690e023f041bb90050b5d179e63a8cb700ba0b1465845b1897e458229fcd3b197e4abc29f45afa55e33621c3c103002a19a41c384bd0b5e2ed42d8863b0dda1c9c85d85e58e02159a1c3c7470e9a18ec33484df176a0e1c1279004870f137c26c84dd0e8e1d341c3442f9dc60b1476543878c8600fc55a84b9097e01240228025002218b4127937509ee149c2f283871dc63c042178e1c8bcb350c63a91611a750e1e55a84bf070e3be47738eef1d9e32fc6fc848d8bf606a4816438788d6219c44184bf247a066ca2b948f21cd093e61e8c630d2a317a081c03f002a18ec32186690dda2ed40818509097a42ec5b884ae820700443348643002a011401f8bb5070e004c31d8103049e161c66c424f8c2a126c3a384bd01d212bc246824f200a2da402e8c10849f16f4100856a82071854321803f0bca12e4221863b22063e6416d84bf0206004431686ed0cd201141298bb5070e126c3a3874d060e093c009822d0bce4dd480291bd167a13dc0cd85270a6a1a24536923d1dcd29b616d8bbd14cb364c02e8da48d131a2463a8cef1a86356c02983ff10ea1fb405f81cb255e3452344cc771aba3514678805315fa21d43f680bf03964abc68b45e787160e3c18482bb067a45643448c630bce29943c28a6b8f2a2c541fa8abe94cb1b5c522c77f14fd1b5e58983f51575179e2ee8aff1592) (q (ReplayFast.packedGroup 6 0x25921b9c52f090212ec22f84b708ba0dcc1c48381084a108c20f838b1432275c4c385ef0dd615044e28a0f07c23a4a1b9c3730a5e0ecc2294b0f88b6117c374852486e7318409e84811696111429783b3161e52cc3ba8ca7266e0dca653c4bb096e078c9e84b0f961e0c8c9818c61827a12045a58021240249c25a5c79114312d2625d8015003e04ac2dd81c4962b081c490452f8a5e1e2c09e4a7984d6246a4b2c9650412084448849658042005400d801f12ca08149d44a6b883e3fc2297c29313ca04f45358a7a890304f4240852e94d708444994991824e2dca1c5c4bb0716107c9c9452f8efe1dec5144481827a29ac58a8557169229e429789c3153e11742a6855f0ac628344fb894d08ca0e5c50f93a51fa226442408a2494f3155c53c452f8ef604f2240c077090214ba5a4c77b14092c563bd8785142d29e600a801f0ac6082458a4a6b852604f43bd89e6852704f4149875314f123765028465143d0a4e46e8b49145a04f4230845f08ba31849d286e71fa226447de8a2516960e6c18e826713aa1bf42a6856306861024506894d026a20e441082930abe29aa630cb49153e04f450f8b4b0abe27dc23285571409314e4fc8a2108ca281a616c45b08ba2ad24bcc97f08ca25e2416c8151059237646e813c942311945084c2788b6117c37b8524980b44fc4dc810912892ef645c878513d12eae5d594d71a62067c6854bab9bd6371c0d18cfa96ef1b9435ec6bd15712d7e25d85bf0aae17025a5c7930f36285a469ca6d02791e263c488d2841b083449048b98f361e1c50c47998f3622e23c4c78914321e0c50a47898f321e245154b498f2604f258dc45b1de92c560938360962712ec374939484b7008400a86ed04b5108625b8421290d2c3e01090be960b005400d80910416024a55fc6ed0d692a7e54f813d08b62afa362c45b002a006c22e91710d892c0e501877f140d2a7e54f845b1d5129ae53589f68fff1c0423084b70e523d243ff4b0188623ed257fc0c118092bae22d8ece957f1a6c77740d3819e07ec0694abba9a6114a55cc7030e4a4212559c59d12c9022e22d845d011612ba1f1c3e31a62348c1608d1c955b1b9c323408d8aca023254fd3bd059a40d453e84b7250d29f622d8c108d7b0ddc35e900c94f729ec50a878b142d29ee3c88795145129b653687870f2e28aa53cc7870f2628b2536c9e90efe2792535c077129923763cb8793145122e63cb8a14915f1bcc49348059eae21bca3f47c5a01e1a3a330c2730cc11dae498867d126d096e378825a8d1349544ed45b18b62265c1ee89b48b630f5c1ea89928acf071c853413d88ba159c2d8813d0ed61a243e280d71b811f1609e8d608ed751b40708d51093a351a344c13d1ac216c479486891d96159c070876b19c6013c01682d922f91dae2b380e1045a1a24765845b08ba338c2579043054e2632344c13d0ace03946b0413d8b62159c22e8689016e04f4073946d00b904f609e8f288d4f002c11d413d827a1a9c76586890b6212ec00a801f0dae1c9c0cd84f9024e3b8ca188e168e4f12740198469267a218c188931c8daf127488492da827b027c34480b7027a159a353c45d1e311a262d880330ace005400f845d0d121b5c76586a71d0e36bc9ce82c301b61f843ee946d198e207c3ea933d05124fdc73784f9029a002411d8351021a04ac70246a78dae3b2c34485b10ace11746e080db28da1a9c7488ca9085e1c9a353c45d0b62159c6e080db28da1b5c765803308c2006c25b91b9058633445a58b490f8613043168699205e470467290450d4d1b5e04f85b10ace116c22e86d68e4f42243e1933d21661f6436f828510de5172344c5b1013e159c22d845d0d121b5e07380df28da33ca344c5b10ace117421782d11b82036ca3691750f85159e2d885671d9600549308f290dae159c765845b262a1a2238bd4d725bd1b5e22d845d0dae51b477584a119811b5e00a801b22c5197622d845d0d89159e22d845d0cba159c362cab516ed159e22e85b11e52358478c90c5114e48d45af849d1e62398c0cd85671c39197622d8f0108b6117432e807328d62dda344c45b08ba51b45bb465d99c6118422e8015003645c48078c611e32318c0198601061612dc3478fff0d160b6c32e8dc1085e482a32ec45b00364a8c0b98ca68c033ca42f3c6991e6d14fe0cf853e8b63116c78045679dc614fe01b92f088df137484741eb83522bc20efc51320d505fe30088b902a502fe1278d030c8634ec31680bf1aaa077c68a817f07a242820bfc62d0c8634ec1278d03017e35540ef8d1516d22d949ba858f02fd077e615880482ff2da45b293750c5a093c68186431a7602fc6aa84ef10d23e044318f571a6e440c29f82db02fe356c0ef81ad1a7614046a683871ac2184429990e903d64caa1c3c5fd292905fe27788691f0206b428085750b4e17dc6a640bf849e340c5b4864316ca18ec320862d217605fc0da838726ea02fc3f3886508dd0e1e3a39134817f06d45b4863b0c822d9485d90a122060f4416d908501fa12f40c9836d097e071c677933f017e350c02988dd18e905fe5b4863b0c822d9485d8d37049e340c321862d1a2a03b40cf8c2b0a7e1b143a3856710c63d4c0bf81c7070e16c22b3cd3b1a064f5c27c85668b633d4c43790530afe356c305907327e617b426a8cef0a4e) (ReplayFast.packedGroup 6 0x80c4888015015e12ec22f84b708ba0e242118f9f0be6085448985410b6e17fc49445df811a0f1449386ef04060c8c00a80210036007c3ff85b72752177c3c083791575177e010801f002a006c04683c5124e080c37787ff0b6e4ea42ca891d0ef21e8449b84112132177a3c0c08d078a249c3778323027a114c1bb83b3157224cc3c089368fff116c00a845f003e400c292432388a20c8a2b1c7850efe2852191c563064604f43c2892c8ac74ef404688030dde2ae449b4323878a249c2b18a9f277a023422d845f003616dc37785251572155480a832313f1158e3a9813d0efe04f41e2808d08b6117c00d87ff0ac6245c58186ef0a4a155480a491798c202323ffc3c5011a16dc4934563a77a0f140468461096e158c2db8d311e91158e9de8015040602bc1e2808d0976007c48b8a0312c2158c3ff8127032e2dca48bca9f0aae155419189f490070f1449345db8dde176a3e2c6ef1571080e0fa8203011a066c1e2892712ca243448993af0dde176c099891d02020e5c0aa880311e6177c3bc878529f21c9449b45df811a04f493c87ab1265176e22d845f0b721492210c77f0f2a286220cc46108ba024432c43c5811a1184010801508be006c00f83c5027a1064381872508424ea49de87950d9a1b944994421811a10642ef89130bb624a409b8425078a49bc2e287250e061084230845f277a1b343729301126510661e2813d011a24dc3bf8c6112650f16210808d0042005400d801f0f421eb43d58937275224cc1d186d5082210641e2891b123e0d2ca6889370042007c00a801b2752104425d84b720c24ce4230845d1e821dac62b441193c21042210c08d122e10846198661126e1dac3e28c5d143f317ca6847c5811a04f43bf90011265108648b809108421f141d793b301191f1623084b708ba0c943e246818d02351a497c49f125d27862e285c9028e24a22f8c8c10cfa17c24cbc66b250219c249ac9e3137e0fb49e1492f893a32b2362c03324ad023604686c4915f287c4de83ed13c110462e689128123005400d84b7003e1174a7894e90d1502363358671011a0ea4940408d882219c415889350cd60c8447f808d01211ce6230845f06925282226c99707da264a048c1530ef21134490408d882209bc0469223126a054c3bc822d0cd60c84125824d12662464048891c8dd31c0438187b28ca34d3493c45ff8ba2344a208c4b708221a443308935126e246c498877b2072241c46288eb279624bc190893324f22474291c24d0dea4e6a208c411084a0a4c3b385ff0f4624d429189208bff1c0c208838108c2117c21282930ec21b343b289350dd2246a208c93502a635743d387a502a61de438184b70036033c25d845b0042005400f891b275224cc3688daf0cc2104449885c50ebe19fc135870b11ce23a447888c110f622d49e5864f0ca224bc35485ff09c636fc77f91f523fa1ce22ffc1530ef2118422f8c3f0bfe1b342ce88ae9b5f118425b845d0f89104636881530ef2116c3bb917f123e1984498870b11ce230442293cb125e104448c824b22f11986230845d0cc1148e48d83170816118425b845d12661f141cf86d102a61de48bf891f07b6148a6aec91b277a24d40a9870308c2117c6ae87630ebe1b3430686e992420c5c0a9808d0976008400a801b003e1eec9d483730dd224c42dd89270cfe16747614d5d9236248418b84b7011a0dcc347917f123e0f6c74f414788be11740a38540945b0e9438648ff8dba1b444e0465d884e4282240c26f28591136499891f073e1c3420483db11fd0a4e149815313cd0d560a9848114590c8e22e8b9a86432ab412586708467116c22e84ae81230fdc1aa408d8cba0374046845d08c2403c04883210ce10246498845b002a12dc22e891b0d1e19fc77f8f27245201749308d5e811b02440468932812324d40488153122e0c2c38486d10f6635746d74091811a08cc499408d802a006c32e808d012108ce0a9844d0ef2245c18586d1278e23bc41282330646246c1328daf9fc601cc32e4233922e008400a845d123208cc027943704b209841338fc9126108ce1168233046a2474924892e9abb118422e826504ce246c7a18930941f172c5074d478cfe289a4d7c67d135d34c63808a029a470fb41ed89b29a3b0e6c20483db2785345e20483db08752ab6230845b15591b6e01a86da871710941c54bbd8bea2ef2688c6e3274d33ee21293b299e70eb47e64cf1872e404a1b8c3f306e1331e1d293c4994f00cc235471f89ae53721f3c3e70e3d2f5e1688bd688230f9420848cf8c0e233a0dbc043036d306e1258c1a98c31b94a7e45d98f4e1762624c4d728ed30ce212911082a71ccc0a94b4b8026469a258c4b11ec92c5624f8c329493127472d40bb804e02ea508c4d7213927f69c890ce93bb00b49a949d7899a3a3203ac00100e9224e3098c488db70b1c7a645a388aa4a922bec4ad24a11536267857c8a5f48a4793450582ce41fa20fca4921c90dce230845d201d083e010832f056d083650889fc82a70a4c09e820f02a61e444ef41538526083c58a820f052614bc2ab89db0db615344ee8a9f097625742e085a3041a25744ed84e7002a007c22e8941024e042c70085051126157c40189d9093e054a107c52f09760dcc2ab82090b82082400f8015041e049c10880af097607fc0c985f516e6)))) (q (q (ReplayFast.packedGroup 6 0x118422e898f201e288c515845d012219f429743239db2127476a431b847228645078986847308e44be85c912f508e62e685d1141106260438c530646083c25b877f0cd60fdc344839f081e062433a93390d220c6c23286d311ce23a481488350eae1c643908453078626e4158823913350c6e207839f0efe27fc9c788e720521d5c2ff87190562114c4d089bd06360fa47f64189810e10641078c5308ba062429784650cfa28021fbc3230cd6021c629877f027a1eb4046820b0ae10626043820f08ba1064297867d143502be0578944827f30b41074087810e19ac392813f0f3e3f2c09f879f027a10940438797064504fe21284330e4a021c107845f08ba0ec421d839507ee1f14191820d24f2138c47888f31db222d43e483d507d20fac1e18399031225e47a28603062e17142e5813f133a0ac44d6443b8e061c942298087041e11744de8465137251e43e24425884a10ea229c46108be22e221dc08706464ef43e24425810e083c1fb87c50d121e8409e8795078a08321fbc3f7041d021e107808707120fde22e9478810f021c1e2861905250fce1a883f70899021e0438a7b027a1eec1a8808d002a007c10583e7024a0f5c2b843e7840a02321ebc4bb07ad021e107842502a61de404387a707ce23fc4dd89c109c61c2c47888b502a61de404683f3040a255a1f9c5a10c090f9e0438371874e265a043c08707e626d2196c6f508c2116c1f3408787e627041f9842502a61eec33881530ef20e7c368870d011a118422d843b1316092c196864721621bcc04389b9127e0dc41038956887723cc3e488e71052118422e831d1a3a26cc15889a704ca102c1738f3f0cea196449a442593860fce37a846108b619c41f3c2510c8d0f5e37993948787272c23289ce87332584232896687131bb455c438192ee051c4f6420f870227bc10789d90f3604f41c487b72722177a1c4c20f070227bc4ec879b027a4e442308021002a117c00d801f071227dc3dd93bd073219ac19086e7131a3ef4366839b13921c641ed8d1710b621ec39d8ff70e7e1b744f585950b4226dc587812312110e661c4820f070227bc4ec879b027a1eec18e85f113190e269de820f13b20e044f7879b027a4e44a68420f870227bc1e1820f071210943d083d706ee114a1c4c9f907860e044f7808d0042005400d801f0f0a04f43d589f507120d244db820b0732250c0fd820512ee24240998fe487130f0c4fc838113de1e141c4813c841f083c04643d78f422ae409e86e50f2a27d2107c329041d0f0e1e189f702a61e944fa86d10ef202341058943145a239c422808d0976008400a801b003e07ec10289771212064c1f38d531391083e107808c87870e0425d84b7078617a44f6841913e627e44f785c9096e1a2c33e8f3287870f0c20c89f2878727e44fb815313de12ec25b86490786151c449868b13d619f454743c393ee1ec40a9438187021a7c4fa83f307860e7c1d2839913b2250c3ad89b6878702342f989f513f21dfc09e808d08661ecc37c88e711e6230442287c907860f5c4e4834b0e5219444db83a9277610ec19390fe8ca30f5c4e489f9096e0fa44cc82b10cd21a444d589f10cc21a144f9443b88c2117c37887410d9a266418d8be287af0f541eb89b70e8226621e1c40f0efe10ec18b831b1356266415883c313910fce34f89f50ca21de43cf87a713ee2764368839f0e1a23cc3e4808d0042005400d801f040e07f4484897707e64afa328c65101191a7e1c083b70d3e27dc3d48fc08d3f0e0439985f1864219aa1c0c98d070227d42f889f702a61de43d787a313b227e418e840f083227cc33e869f258d17c61c089f5011a1ea409e8b7713f21e1c2f94381931a02341c089f1231a27dc2f88651827a1e5c2f9c21113b117c63bc879f279227e420c88e70be227ca1c0c381027a054c3bf89f713f21bb49de8ab887030e044ec83c5842202321c0c98d277a0e044fb879f13f20e26a6884b70e0a4ce462f867d13e50e0621983a30e121184010801508be006c00f873318421ba43d988e911e620d43e48d1d13921cb47de87390de626dc4f583ed20de34442068909031225da191ca0313ea119450e40af928611944a3408d871204f419180af011a24841e2879712661b9455c83810c1e49ba1e2c389027a02bc4908787126d0e26191808d096e1e7c40186490d160e241a4876b143d0e26191808d0f3e24dc46388030c920e24191808d0f3e1de420786a9078a17cc390891d0ed61942354c8c70ef2243448e86a929e6241a354c389081e231c1cf88030c920c8c046879f0ef21dac48f875724f23fb435488e707d2230448c864f056229e2486c389081e231c3bc891d073e0f547f648c7864602343d4893291730d2437886cc90070c8c046879f083224c23ccc74d02791e061f489948d471c9437288c68bff28848ca89ce8be7247c15883171235177e9de94d087631e644ef879513c90c8e1d88323125910465de88b913bd0ec69de83b0878b0c6c48c43b1815e04f49c894d101190e260578920864702bc3cd89208407005400f899112c1047e00a801f076102be19183c5011a008400a801b003e249c2ef811f1fea0e9c67d890d020224dc0578cf308a624cc3bc87ad074a4ea420886a31252151449284e326f21be2057c323011a177c1d38cfb126e3fd41e28927023e) (ReplayFast.packedGroup 6 0xa6c10285be853704fc09e8709010e156c4a68545141a23c43e3829b1386309c0808cc6853704fc3848087027a1514506855b129a04d41308a7b011a0a6c102896c85370e947f24261827a155c2aa8086848304244b5420d92c2064e6028939021a255a0bdcfbd0579051e0a38a0512da167c50b4147956e2acc4b0413d828e04fc0bd8ff3027e12ec04686710cd6081400f81fb032600541058127042216ec219808714f604f4227928104822dcc4a8893902660832120c08d08b611741204147811a084409f80af011a116c22e814704b70224257420d92d624e44b08f3b12ad051e09f8355097616ec3d8813f002a007c119814b0256051a0bdc08d065e19c20a3c433011a12ec00f80e1040a07ec0c98b73040625940a3895082970d841d98015003e265c095414792de106c4b6413f828e052c130813f082204f209fc26102f6052c0a3813f093602341d493910466096c3a6874329a2114c0608ed9185e08342ac94a701562e1441d8b5a84b70d2c394825a84c30f9c0bdc45b08ba04fc046817b04830384257417b829604fc0bd8bff0ab205ec0a3814b07861e620bdc14b028e04fc046817b027a090410585650f1109060a5814702f6090410b813d18c20f0a120c13d011a07ec208417b8296051c04684bb096e05ec3a1874904820ea40fd85ef277a5344383870526720c6c6898c5712de19f44b44241802a1c0412d845301822ce43ff8b85185e2dcc280896082f7023425d801f0482065c0c9872903f6096c1d4414b803e055c0a5813f0de215542b08015024e0d7c1bf817b069253420bdc14b027e15542b0808d002a007c0bd94cb040e049a0bdc13d029604fc2af8147074e29b20acc08b0119055e103808c82970234103813f0ac20f1419081590e5215544b0895712ba24e4371814b072a33c408688370f8e08cc03981570a96258a0acc32104c204fc00a801f024a1554602815902f604f43a28b73016a0b2c6e18e9f034e37920bdc13f078a051c1a04159827e007c00a81250aaa301419087290e3209841e28147011a05ec1ab813d0abe0a6c0ac81fd06b90d5e3a293511c0d05ee190869b0e8604f20acc15913ca26d44e389410daa0f7c0bd883319e105660ac8a8b06ae1e0c4e2878f129d0d5e4e089d30dc60d5c419817a86bb260c4ba8783130d0d062af8a6c86434ef41e2814704b61864469429b940e280c3c189da84c3023425d801f03fa064a12dc7010dca4212124c561025508362d889c70f0226ca0acc14b12ae0f644d9414b87d60f544ac4147827e023422d845d095e022404593bd07121c0c3928453210a096c0a3804f003e00543e2812b011a1d243a7813d029653dc6028ffd01c2340a0a5c08d040e08141d841478dca1e7435e413f841e11745cd93bd010e005400d817501260edc04386e50e02534480640af810e0c84149813f002a006c04681470402024c1038701041e118422f845d28f21c4c36680af029608349d8414b811a051c0cd8321052604fc070845d041e2ea496d87e1103e021c380871308c2117ca3c86cd0e32005400d820101260edc1b9827f03e6039c039877904922ab492182a504c209bc14d83410296056437e8a25137e26041f68fc286831034205897082b3052c1ce8159130a25fc4b986d907da217a0a5c947129a24fc0a58631072a217a0acc39d1f8604cc1638159281653fc3fc429b928226d44d489e312ea0d041cb94f4849302bc0468321052604fc22e820f010e1c04389846108be51e436680150036051c1008093040e083614f87610f6d052e4a683ed127d02be04383210526083c09f8015003602340a3820101260edc0f980e700e61de400f838d02960a942a3820d04920fcc10789790d123f0c057424987e2092c46e8689115e0fb423289b8841b021c04681470402006c09f801501260edc073838d041a0a920a3c13f010e051c00a801b02ea024c9d8820d849a0924339417f897612dc3af85e8828f04fc0ba8321052604fc0398779010e1c041078461002a117c00d84b7003e11740928b5f161e024c1db94790e2618642b486cd042e051c2e2829b155a0e6446e80af041a301455b817e8643083c046845b002a007c22e820b040a10841ae8125156a0234102808704222c4c25d801f03f6064c2df820f160a03841908b7307310d76224808d03f60814105808707661c0410780150036007c22e83490dd60d741af81270a8e052c5cd829f1609108625d801f011a08140fd81930422082c043815306aa26147e78a1712da12ec2df808708c2005422f801f024a270c5898421140a3ef47f789d48843021c10786e50dce23721f9c321010d0fc61f889e707e626d21f8c3f113860fa44d243f187e211320c4c953063a2572043c421277a021c33894d1041e117409c40878312118422d8abf011a021c21087b304221ec2210c087011a04f453682110785103e17083f78066482a1e1c563084228aa1d4c3b10f7204f20c4c1890cd61bbc22e820f28f2118422f81390d9a021c1e183a90b6e1d14210813c8753117410781890cd604e419186ef28f2118422f86cd0e522e6c04384bb08b6005400d801f0a4a3eec0b783f7024a065c3a083a9240e02d414e8ba920220b14984895487ef117409c845d28f20234a68813d040a29b21e1c45d041e2e6c043801500360f0c13f88008787)) (q (ReplayFast.packedGroup 6 0x279c010801b010e12ec22d85590abe16ec4ed8fd313bd02ae01085650035022e045839b073a008400d831b0aca24ea045c08708b6303c0ab808b0692008438086eb210a1c64219801b010e2a7c25d846108b6117c22e85590abe153c2dd87b702fe054c7de865901561bfc7738c0d1dfe3bd477c85290a56042450989cd0c9a192c12f4109810e116c2fb8eee815712ec2dd808708b628344fd8fd31411022e2198021003619ac37385590abe159400fc46108be021c54f87b71f7a19c400a801f09760234055813c802b007c00a812b097616ec043845b02b100860438a9f0c32022c01080870f762a7a045c0210116064c08489e3028e0d241a589bf07aa27420a3c08b0212051c5098087153e1d2425d845b096e534455c870720c2289c50585c91815051e0458109144600844f1839f1216021c54f874d0036126c22d845d0bea15842aa879f12922bfc5008a2729a21c1c601829b04c2302450584cb0cf204d444a93eb25cd04260438147153d00860438a9f004204240a3c7050bbd04260438a9f00421e840458a270f5a177c043808d0976116c25b870720c2302c0fd8238804304240438a9f0f4e1c0c04684bb08c2116c22e8c0f004219643ae9085031216ec77a8205028d00861b8808b011a28944df802107f20672084c01b011a116c22e825b08320dc40cb808b011a25244df8109033b08144b4419786e2065c00d8087153e15543d84197810e116c00a801f025637e20acc19d028e37da045c1590116092c00d8087153e1de4230845b08ba065c4d189a5041e148c36886f5131212bc323826707464f1c039822d1771065e0458159065a19aa0acc08b0692055e043813f953e116c0cb408b827e055c0ac808b010e2a7c04693bd29a208149c841598036005400f85550491055e0468157027e006c230845b002a007c335815901120834095415988b61174257801a82af04fc00d808d08b6005400f845d041e0564257924b01124e6c379812a827f021c22d8df90116021c54f808d027e055c10287ba841b1bcc35a413f81160234103808b0bb6021c54f87490e9a092c046820d0156264c4cd810d027e24f2106c08d0976118422f801f038a08140f983a91f7a0662045c08b0036005400f812d0ab604920cecc05041904fe00d808d0ac2021c54f845b15fe2ae42a8819d0751022e00d8087153e116c6078c111bf253440458561027e3bd42ad81468117090422d8087181e2a7c60894d108ba006c3bc808d08c2022c2578073173e3bd4190826707461be44778825052109064e0824112950c864c5893b0212254a148c2911d9e0d4c0d6895686370234045801a8537021c22d84b72672304a130c08708b6301a107c087153e116c107867284970afc0438a9f08b619c4107cc0f032f3044a684193810e2a7c22d8beb17de53420bdc2c51d9d04fe25d85bf03262ffa010c08715d5006e0438a9f0c3204fc0438a9f05264ef40cb829b0e26421400d876107161eda00dc46108ba04fc14993bd010e2a7c14d8713210a054c32c82610042117c00d817b0495006e09f8293277a021c54f829b0e2642140a9845d08b6083c55a808d002a006c18d8f5501260c9c06d8bca8637117422d820f156a005400d826f10010a6e0438a9f027e0a4c9de8197011a15c410587ba85271c1c2f24261810e116c77f424b8d0226bc4d842038cfa3bfa0cbc08729a22a7a09fc189027e021c30c8a9e827f04fc0cb93bd210a021c22d89ef04961f1439489f91392080c1308eed0b9217341c04261810e2a7c3bc85c502fe10542a38549120e27d44a188eb0525080e0cb813f277a4214125872913921f144fc8087153e27bc10187790bee105448388eb04c205fc2a3854913ea250c149c3a50df10986043845b1df1092e0cb89ef027e4ef48428203010e116c12582610bee3be2130c13f032e4ef4842845b08be080c2ca852513de27dc2d0895f0246021c54f808d040a06c44ec87b71aa6348c76c424b810e2a7c0bf875f188d080e0438a9f08b6080c3098ef48407080c0438b1a8407065c4f78203010e2a7c3bc846108b6117c22e85170e8a27dc0a9824b0aba151c32c894313da05fc4f986ff026a09844fc87a51f7a27644e4839d068610241ed843d10ba1f3c3268efe84c3021c22d85c90cfa3bea125c19713ee021c54f877908c2117c4fa87bb0f623f7c7de89b70e7a2722101c08708b61174773419788b611740cb81751569065e22d845d156a04fc00a801b0126062422d8087181e42140438a9f08c2116c3a186710cd6092c3234153810e054c54f4193810e2a7c22d845f0dde14943a2908483131bbc379866a82a71d74048413f810e29f208fc5f7230502be260827910e6121a043c321027e021c14980af155a047a057c0af027e021c149811f8c321eea057c08d0536022c2af8565027e021c14987150e26126c05784bb249e18b4230845b08be007c3db86711f7a4a04a1182d9023e04f65a481f30331047e00f80150256021c25d819704062dcc0c98189247a33da057c13f010e0a4c9fd80ae810f0234102813d04c20a6c2ad813f010e054c18d87b108c2008400a845f003e0c8437983d71f7a049408f928105750c8609f866a8637156409e4087827a04fc0438a290ab20a6e09f80ae810f1c240438261027a04fc04684bb14f6156c4a683a50df2) (q (ReplayFast.packedGroup 6 0xa447ab87d51ba23d6c354c3152669199e6db80dd19a918967ef833c8bbf4a0c7ad8b8b15fa105c135813703aa2264409445b81c23e4a06cc29b01b10b2e431886f24be00b402c886d0fae01f413392cb09824b8409a93df100a235a14dc2d904d30894a5b40d981b20b5c07292610217004ca5b40d981b2396435480d9021609a46c180d70536116a134c2691b1e035c36c4269805a177c7b7410b84d2042c165886327be201475f94c31d850b2e0168460821703b4016838124ea072c9b7810b15d109a63f88e1281b31aa4016805901821304134830b01ca03648cc886310da219c43787d71106121c24292cb00fa09e49fa813504fe099c2fe88d70e42201431282cb253918966bd82f51cbd036607287f105ae036401688cc88271f9c4388bf884d31aa4134802d00b2104c8cc886d0fae01f48218e2e88271fc46e74269805a01642608457013a1ce48cc850101da0684543912d10c621a443690751ea621bc0a387f50fae18945978487090a3e1439184130dfa19dc134813502a2210c33347398e761ce406b870900e6118c23f9043054e12bc527473b8fe2047c69a8de90d3213fc2ae88be8e731fc46b5438180b60e02390c53f048611447714719a1ea065a386c9d71d951c2e29f8e9e8e131fc46f446a98dba1aa48d58c828d531aa48d58c9c8d5346ac66a805b0136115c380803701da46644318f570d521ef2380c7f119211be698593f48deb0a549df46f3873e3b12378c39f19b51bbe52186eba03e40dc7f046e98d3633922efc5df0fa51b8e1698b4b1b091b7606b8b9d0db30b4c5a594b68dab06cc83446d39d3e1b4622f862d010e0a243e88f571eb60b6c1889467043e388a367c09b09820a449fa84e50bfa117c31686bd1d561a0475346bd810e0a2416087d11c461ad67ab86a9843e51cc7ad469f90c64662344c2ef23e6354c34646858d0a19ca2aec02d27be1572119c4db04651a164eb84530ea113fe016809b110221fc14888651eae21bc9b7846b1eb62e2c27f92e28d03136c4eb86451cfa3b2c3e880868cc30a449fa4659893a128465e4651a36a4fd2326c6991d51192e73a8c748c2f16348f746058ea61a322ffc39f1ab517ce69d90d918e917c606e8d2c81b303646b545e98d36338a25ec4bd1bbd065e01c849d032d179634c8cb08bbf219423045db99b6436477c45d185ae19c22e6cce121b23bfa2e4c69b1e6d16de64190d91b4916c63a790f88b434a0c7ad81c705b64dcc0cc4565874e0d6a030c53b00c1132e26d83df0995158e27083d68ac31bf437f84828abf136c99d90608abb4dbc235808702b61f422abc4db07ce132a295c8050fa1148e2c8875d0e8649b2278ccb70e6a338a265c4db26723de41eb44bd8d3637f225dc6991a5912de34c8efe89630b041a98735080d0eae34d8f30836f06dc84f83ab277511be01c804e88cf0274949446188d618b422fc2d30cdd117666b8699195d116e74a86991cd5114e26d83de889b136c05186450fb110f6256816f1786413221dc1c705b63e72216cf7b009d005600a846e884b0054a714421802a44f220dc015085909d600a8274828700540a14271802a09c2123c015048d106600a8616882b00546ed4411802a5142205c0150ef90fe600a8b9687e700548e643f1802a420a1f5c01520910f9e00a92d487bf005484743d9802a3dca1ebc0150979008e00a8022878b005402f84df0c2e0c0c8539141057a0f0e314868e8767130433882bf109e4bfa1d8c0a50753455c3ec43a3802a017c11282d122062e943be439f802a461a1cec01923b10e6e32285fd10fe09e21ccc49d15550e569758466871733641a14389853e446a1c0c8ad23610dfe3a68eca86e712b4a814371809e0d8601a8fea86bb140445188650b564a3427743578a02169a1aac88727e90d1e2da887e868b126ca81411f8396047a17ec015220608945d282fd060210b4a4f4343a2f219ca1a0d1d505750cb689c9104864315d42fb85a88637020440d912685370c0c5a59466852300ac02c845710fe051c13ec87f048221bc37e925e82af00540ab8f731aa509de86d862922250986438915d10e9097e015888110fe220c43287d508d611a403e82311765096e0cf94a484a3172c970424b8942201443f42498136130422b888110fe220c4328f5710de1f547ad925f09621a0c40c4241813600ac02c84c10942115c440887f11063d5c43787d51eb64a0c92f92e100fa09ac20b813705161f3c42188131196193c31184b5260e15ec0ea42398bee44ca119c763060d083e8d6804e841b1f1c0aa4203850a51720cec2d929dd065e2358193900a218a0c8c7cb27e906261b182c1295905fe3a1919c82b33e9c889415789b644520a9c01501ee012c011414b836206420a3c345068e1ef209fc2731f9104f63f98ba682371d3433882bf289a4bfa08bc1cb09a2069492241098de613c2055c92f1d5a128c65540918236000c08b408d802a09dc13e802281171e747da4089802a42b425e408789423db2010cc750356324200fd0431d89006e15b8faf23f5005600d808d004208cc044808b0d9e021c338866b155a09442ac855f002a0f9c00f408788b6021c57f813e811700840438a9f08b6022c055879d0f5627a420c80910406278a055c0210036021c54f808d015604243d785590296081400a41098116) (ReplayFast.packedGroup 6 0x44ac23b84f9280a2e441da8dce821f0ef410f82bc820f00a469680291aaa04dc01480c11a76041c6ad804116d20dca083c0291a7601045b480c10cea041c24d912b217a11dc681863922da1efc68a852304c5041e2fb857500b6026c260845709ca1944440887f1146206c7ab886f1ed64a0c5c58afd05ba0b7c0e686cf0dfa188c29486a10d5a1c7432785a50b52230c4658ff910f2210c2838633021e044408387bd04420a1c18880048483016c7ab886f1ed610ec94141c98916174c3248604826f04dc658813719aa072409b8029016e03a402d84c10482138c34d804f054e338c9ce87d91eae3dac18a84678c32294a216c74322d9090612093f50d3610b401882c308b7113466d442d8da63292120c42d1101072606c813780b6026c33a84c108ae12840e480270482066c804884b229a49143ec87dd0dfa099c7ab886f028e1f547b592e100f6105c18a8137208d09060e48029016e03a433a82411d8246dc0274291862a468a120c02709421304120829109ca17d486987db01420dc60d78e9e8523009c250805b0136130422b888110fe220c14887db1eae051c3ea8baf25f1090601384a100b61304120831b09ca17d486987db16b2418c27f83191fa90c6e44088830fb61f54831831920a909069fa85f710fe40bc7ab83111ed507262508675005213040e48d191a522d445aa824109ca4fd42fe870d1a5507260148d550cea013c250805b0136130422b8e6d00560a2414887d30fa21a4c9fa8f5710de13fc7b5936b25c2072423382dd0c461b3c32786ab113a2322167d16d08e9036663a80298052036206ac0d524c500a60e0802881b3432c01490c501b212742508cbf09364f6c01440d981b20b3c18d8b9d1b250b3e014831b037641dc01490c506362e7439d80d90fe200a418d85870376033416786150b7a13e434d8da9190e361c01b932708d10b3e34d8d6e81b31cec014831b0b0e036402d81bb09820b4c9188aef207a00947d681c703fa02e42de87e709f221942348ea881b31cec18d802900b613040dd8587019a431483b82d324622bbc81e80251f5a071c0fe80b90b7a19bc3f387e909f218b443287d508da1a6c6608e6f1cf900d62ae8c9a805300a406c85df006900a60148035093a1af41678ef4805300a422d803480530dc423f8ab5006a00a42efc1b320ed0dc601a873b0327126c72b403586e200d40c9849d1de900d60c9849b101613e47c8862d06e21fc43848aa901c2229c0cd8f8d057e384c72c804f1db603b401a92ad06a6177a384c19306e21af62508cd486e30dc40c991ab08fe2ad21b8c73f06e1177e08c827f0fee207c00243718326011c25083710e72320a1b8c19309421fc42608c910da2016c22b83711939064e18d81b321960c6c5ce85df03261af44538c808d7b064c18d8b9d0bbe363c35e87f11ad200d404387d310ca1b442308da08d7b177c0c9831b173a360a2efc5df06361a060d990ca8bbf0c6c453804f06362e7439d81930fe2364c6b58da51906466487b808683270c6c0d990cb063606cc91b819289ff3d5c43785de83271a0427f8721063606cc0c98ea5005a1af20c9cea90e1246640c98ec88e431a0418d81b30e411cee368831a89ff0c6c0d992370d020c6c0d984ff0e4348c4009946705b63d6c3f487d50e7513fe340867506360f647608ea909fe1c069fa8ec48d030c6c34086d1808e06cc9184681863606cc453870119621a0401b86bda462117c009862d28ce11ac35ac2db20451a063408cbc8d1318a43444685833e0e0218dc0d903820626169810b2461036606c873f01b2446406c80290fe20c6c71b8e2b1b9a011c5eb82d31c42454415391cf0311157e1b18ac486370c6c2af440189b60d041eb431b81da0364023802917ae469c91880d7033610046c78d8319020c6c6cc4401a39e03b404e804f006a335499a84010d6a1f422afc0d9008e00a43f88de5191e2f5c16991a7246237b46ec915101ae066c0438d690d321f442da86bd1c2a3844316868486370a2404382c106350e2e930801305ae0e2c5fd40d981b23bd4014c029223200a49ea802905ae03948b440298da2157c06c802917ae3902014c4c108ae3e4c07080d717ae32fc6d2805900521c823a0c035035a0b041a986a705820d4c89346d18da2157c06c8ea91c5e011c260804f0e821ce46c9474188ae016c01a872185a63faa368c7410da203643908e41283635da390c7410da2036439080470e7235da3a0c55f0da203643a080472352013c02387390e890c6e1a9831b0fa51d1601a80ed013a320c821840105a6087ca5b4741a3561c8623f8cbf1b4a0a9c257904324651b468d58721009e1b4464e47218e42157a39fc0e127c91cf61bc835a8e7739b4027472180b6130422b83708da7275c654437185a60dc2367cf5710de3d6c5c582dd0c46193c462883c8d031a6465f804f0d9e1b4a167c0e1059d157e2af80d90fe22f5c6fc455fa3561fc46f4855f0d021a64390473981ae469a390c7f119221a6c39087f10fa221bc92f86491ad6386c70e84dd24fd1c86043804e8d031fc470c87f127ea220c3ea868100b23242340c7f1192239bc0274347868e4fd22afd1ab01b20304380855f0fe21a646f4455f8abe00ac027455f8fe21c849fa8afb0bea17f470d87f11c32117c2af94d50d011c8604d887f1106)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc404c845701462a448ee87d9100a0a2c1418f5710de051c7ad92831716105c09986fd105504de0bb8c15083e04da0bbc6950bf63bea09bcdfd1dfa13247224087880a101c2048fa8806b00a401a80871a59041e203840507820efc22040f188ae0a02043c04f01e200d409b810701e2074424e803508c6130423f8be114ca12bc658826125c2149c0438ec1107637a458a8a4902d64fd42fa85691d8a13e47d09413034a38ba043c08721ba3b12083c03501e2041c09bc5b31789041e01a80f1093a118c53292171d8a021c760883b27ea37a444087db10ca4b749b6942b1c5d021e24e84c107661d3474f8ecb058e4f6201ac04f02ee03c424e802900721a6434d84871abe31d46b08087020e00d43e987d50a4e33bc432888308d618b48cd81371aa900d624e84c1006a021a243c69b0d3203c401c849d02ee00a46af8d61242633bc4eb8d5b24ea11a423584f90c5a466c08fcd55023e466468a941f1a05120e1608d3682ef05dc0274203a1121f743ea87d910de127499e87c30dbe080c9db4177890605dc34c84c101e21274060846308fe46dc9ce82c30fb640c499e8bc5110217d427c869b19c212bc5a38c8319aa338c41d93f51922336c0b58161069a15c438a92528907013c0bb84c101e212748db869b0236338a0bbc69901e205dc027939d05861f643ee8f5310de219c34d849d267a13e45e284c12062121c90985f5093a13046db8dc1233217dc6b58dbb283e136c3b18d7709061a2a243cdbf1e5e485c2fb8f32890719242438483000e149c98884ff838e17b20bbc04f0d321304078849d08fe0b0c5e2869b02363cdc1e28dc081e300a40bb8d2d02ee03c4764804f02ee159c27f855d19623b042d484eb0b670b1c74f45a989420264260845725ca08e43ec8ec510de20149b58d930cee1374a4e881889ff13fc02745a596b238ba27fc55d095a00c4020856702ee2f7c260941b17c63b046c9805b09fe3b1489584770c1e42f46f4850b03564b9493492450fb2071c7ab8f531eb61a5416d8ecb076a1d0c8498c1d1c5d159e2ae85130ace05dc762935b29b1159e02780310ace15740bb84c127ce32c471784a11d3e0b1c27584c9205d159e86c855d82ee3aa2140c81910de49620bbc699050105960bb816521690a060788eff0d320a0402791b701e215742e68f2e8abb46dc670939d0fb23d4c34d8f370082317462f84ad225211dc85e8e1b09f2142c93494050e863ccc942875f0e620ef459783d11cc1148e3f592c30ddd0ffe0148d5e850303c40148bb6830345241ff41078982021c8a492e081e3041c0c08281009e3aa46d291b70586137c07885231de914a61cf8ef88a4732fc8aa921720da036c72085db038e2cc47af8df881e306041408ea9009e4e740838da5236e1f647a987df1f021a6c7808cbf09be3044607921522aa05d490b906d01b6186438a8e831c823be40e3819b0af64c442fb91430b4e03c4518870f14fd141e42a888c8503060408384c1009e00c414090d90a0e2f7c5f18d9319620e7c20c8ec50b0e16142c18e2f24d23e5438b8de88a0f43642898031098246dc16185b7168e2d0c1cf84190bb616142c1926908ea126c81785fb07fb466c6714281809e00c41408ec11b26137ca0d8be317be32c425083fd1bd2012c28d917702d622dca6a8e2f1d8a2d6423ed02b27e90ff625084c125ca44cc11c87d90bfa3b144378ecb0ec6497c324868a86e7079c94c4281809e4e743ec8f53050212b402080c128362dd46db8477225642f427c850b1ad650149348dbb0ed2136c30783d9250a35dc87985ee8503030402791b70982320c66a837309360a021b9c04f273a1f6c44082c3006240bc9fa85fd19b62eb4671428189be47bc2b991b7168e4e743ef8f81005244ac0108c910502336ca6a847509f222ea140c4df23de15cc9ce87d910aa13042fb940509f211dc007888c8303041c01484c119de013c5b48b651a5a34ec26f941b18ea128404387d30fa21f54403886f110647bc97085730a4e04dc6aa851327ce16142c18d1524d234dc7ca847d1a06003c076819f0ace060209bc4a100524fd46ad869b03ce4dfc6b04107809e041c02d813705023aa48db939d058632fc3f087d910a23d5c94181c7073e176c8d88e410c2a407c0ba8587036a16846fc82171d9e0ef421981a907f90a0609b804f020e02dc01490d901d20a0437990d919624f9c5988e2f1ea237a2140d0d9236e4e743ec8f5725060e7c2ed81cb27ce327209bc04f020e00a42f98d2d1a76021c9f387d1073e34547ab8af91ab5044614382812431041e09b810702223bd4760804f273a1f647ab9283038e130402d8f6b05b60b0c0208c4b189e12b489583b52a065392088c107026e044475484ff1d8a01045f18bdf06e513fe02084ad225611dc236c8db1bd110ee0e3910e844306bc85b4111820e04dc2608111009e4e7434d87d908763c0477c860d044110ee260804f273a1f6434d82c3018201047ab9283038e016c7b582db009e00c404d8457095a10ec1a68c632a0510ee2568c5522560ed470c81c91cb908863b18240839315ec2d980ed077a483a088c107026e016c26085750bee013c9ce803105861f643ef902f022e3d5c43788551f02126c34d8f6b25060b6c0e381c90a4e0444780861902ea15a476784f9035e169a088c0410182) (ReplayFast.packedGroup 6 0x4f7207fc4a10a55003604d802b00b21284260845724ea11ac0068f5710de051c0e98f5b25064dac9708279039e073437e826b0b9e220444184b50faa1a0c03e890105161fba006c4a1005649d4235936f0dbe026c02c84570fa221fca03807d04f24fd4145823108260034098810509d203fa128c09b094219820e9cf5710de0944941411f809e021c01a802903a6118c24e8c751f8a047c6ad83c71aaa0f3c6af89d709b60e6c6b043cf805231d485280e716d24ef46e281e303d223947df43c780520e1e38c839f1abd047e2318035005212747e28039010e49d423484f9023e118c7e280e701ba185459892af1a06483468a80ed0d090986166840883a700d40438029288e021c01a80291a7631d467780e700822da49de90d9095a16dc04781752256355485e84771ab62f0c681863f0c7245b43df8d1503ba0f3ca17410b893a13043ec87dd10de1f54433936b276e501c9b68ca704ce0e8430e86df1045021e0278087093a1304085805904c2121437f81d329d6021c24e803500ba4b6c1e38edb277a0bd476f81d1070d0f1e01a8087093a017406f822f166237ba1c3c5f7149108be0cd805900661274a4294d704f2076c2c385f5042a053489241d384c212742608059090a1bfc019809908ae1f643ee87db028e1f544338881276e501c9b68ca7051608c409a871109ce18c45d980fe821700d4043849d1556042c0bbd4eb196d042e24e8aab277a017405b85ef0fba1f6c4338881194e09e49fa862d0bf60ff42ae4087809e00d4085808702ed055e37f848a810f00c401a8567010e0b1c1c381d3045e107401a87d90fb63d5c7ad82db057e32dc76f84a105722f1c0ab8ee0845f016c2b38031022e16641e380a083a700c42b382c7070e0c2c9de843d0bde107402c84a1058e00c404c84c108ae1f643ee87db10de051c3ea888126d64b8482a807b09ca1bf409a828b050608bc2fe88d70f7a03c433f867d09da15e42bd81d2887b00c42b382c7070e166420ec0a116b20f1e9728e391d323ff21c3d3bd095a023c1c38edf01ce0f1c05092e5033610721e3c4c10fb23d5c94181c71b8a10f41e3438781ba366a043c0350ace0c2c043844d070e32dc01880a30fb23d5c7ad82db0fb61f7c7c0843f19b611ec67184f10bfa1a545bc8ce10adb0f6464e447b869a33845e3849b23d24764895862d043e1b6c648443f835e00c45d893fc870f00c405187d91eae4a0c0e393bd09820104256808f1b8a0e1c21e8edf078f12b49c68175078e3b8a21ec0e7033606ac20ec43d1bdd0f1e2ba85f7095a1f7c7c087d910aa4ff42d3877b09f2174c23d8527274a15b21c3c0a30fbe3e040d783c71e6a16cc1c343c7835e1f7c7c085f70aea16f2043c03101461f6c3ee87d50fb221bc01a856706164ef404c84c108ae173404385990bde128402c91dd26d64b8403d902f028e0a2c14186fd026a17f446b80f10cfe19f42bc857b0aee074e2968897113e211c3e4881710860f1c21f81d3083916663ed888127ea128465b402180421ccc9fe40878062028c3ee87d50fb221bc3f08851013200d418584c108ae06bc2ef85ef094201648ee936b25c201ec8178283026a051c2fe88d709d603c41a98599010d17be64182f519b5177e0d787db11021f7c7c080350bee4fd411093fd0942338c3998c8308a218643dd80df14de4ec41f68a668b9b1f7c7c093bd01ba0104256808f1b7617dc2ba8d9b035e16f62d385b389f211da2b3c5670b6516de9de92d08b670c2c9de855d00b600c405187d91eae113466a84ad0b66023c72c91b11e5916ce62793bd008212b4073817500c6518ca5a455d8062199c6db82f51e5a15742b3c2c71db5157602c84a101321304051902f23ba1f642fd827f10de3cc4970833b0b8e03c479741779dea157423f80310616130405187d90fb63d5c44085671b4a4a0c0e385b3156a05dc65f45b381461f7c7c093bd1b8a3c042fe902f0936023c77c82211d9d159e9de80dd05ea2ad49fa8ef8889b12840bb4441894202642608457178e1f6c050859b096a19ec33b8f5b20324daa204c0df06d6444c1768019019619c40ed921a87833bfc34a94b91e01042e1e08409058e0afc01a830b08fe436428993e71a36042c23b4409881200c401a830b088205dc260902f01461f644378afd1eae4a0c2e587db178e173422685da888300c405187dd0faa1f6420484c1205e1f8c1e080350ace01648ee807b05160a0c0a6886f09824dac32485f5277a144c9f3932528a611042d990db16da36ea2d9d3bd090e0bd479a85a98d2a3cca243cdc10d2a36fa220c86f09824b849b584870881159e9de90d90b6e2d1c17a94530bb617ec67144098782128420482c721b232da204c3c10936128401a803101461f647ab84091eb60b6c2b343cd859a0f3415c45678a261b1c23b44098a26467c2db43c1806200d41e084090abb0b1c767440981461f647ab886f0aba10244028efe8abb00a423f8da51f8a037c2578f68878300d49de847f09362ad406e80e70a464e340478da51bf24df477c8ecf058e0f02243c675026a192404c84c108ae171c43e862321b6193c6bb88c909920832220c059098221bc24280990b8e03c46df8e6101be13245988e1a881313048179283089a2bf42e58ef88783417c1a981a91c8206d451b428186a606a4048417780b6)) (q (ReplayFast.packedGroup 6 0x2fc006822d04061a641628edd238e36621cdc49d017e13040d78387015e3a7c18c859f276e43dc9b6424782e602fc04193d3001a0e6c06081af034a31f459a8c8b192646fc25c928682e702fc96d8083001a08b41238173073732048e3845c848f020c07f8cb10d3203fc041800d1906471c670417382e6091a1ccc059093a02fc3168ca710da1f8c3eb906315da4152057c059017e127405786fd14910e1e99e859f20610d7e0418cbe848f080c0854173817e4b6c3ee87d5093a0034116805920aa0c6408540ff8982127405f92db0fb221bc2b087db11021f7443387d5247a504c04c80590b461c4207acd731f42368a06cc5950b5d020e0068083093650d406c4083801a03fc04180d9079e03d20a9cef5035e3b3a07ac00d01b20b5414e80ff018200fc608822522064e2417582e921022e94864839301ea091a06cc0d9001a03fc92083a881b303fc00680d90107395c11282d117ae2d84041815281b303fc06c8675018200340b9849b093a30440b7803f044a440c85082d107462e942138bcb23c905ce0b980bf06be1a6406c417381b2193405f86d725b61a643ed8ec11b2622049fa805f07323b1207fc0d9001a05cc1e3838701fe11fc006867501ba0a7401f80bf0736535c2c380e722e2005c51f8562870f00341e38173070e46b46fc43cf955602fa1e3c00d1cea05cc1d4c0d90c9a0dfe05f849d07661a6434a837e82e705cc2d780be82e700340b980ff0737003405f802906660e6c01783a901410e6e6fc86d7066505ce0068e7501b205cc326439981b64a8a0b9c0bf093a1a646f4883b1d8103660b9800d1cea036477f8387873202fa19dc5170c410cce06e8fc5093a36920b9c1731cea0032173c1af0356069476f8e331bd505ce0b98333001a00fc23f8eff1d52471c6d28ecf02ea0cec6fc81bf05ce290c37a922c867702fc162800d07524a420b9c33302e602fc36b849d018200341d9874d178a10bc34d8be31d923a7c0d4824b1bd105ce19980c1001a0cec5f18d9302e63b2219dc49d017e0ecc3a680c1001a172434d8dc118c605ca199c33b066603040068eff1dea30441c380bf001a0ea49724387849637e219dc333017e1b5c19d835f86e23b0219dc0bf178a1b5c39382c506223d6c7ab887f04f2167c76d433381820ccc77f80bf001a12746df8f2f18be20ec1d18e1a866703040068333182205cc6d24333817e003424e921316ea36dc41d824b1ad50bf611280228493395c2aa918881b34f3400640bf817e00349e680d8817f00a46968249001a00a405f82f5a336098a173c61528b62d3428b874d0e9e0d64806856a84fb17dca274249805209f41248d55005234b406c84a1001a00a488182db1eb63d5c43f869b27ea35844eb8d5a85970894026864323122f5c16890a122ee14641e8914f0ce609741af8e83229509f60148d2d005209f41248d5500520b2c06080d9001a1a6c5b48c751a7635844eb8d5b24ea46641258d02859711fc406427d8052192c006413f827e5404828424980520924677424b807e0b4417e4249801a471c06c42378c1e4bca06cc3ff0496036207fc6432711036611b847f001a00a406c84a10d3209f416a8b6319de355407f82e7017e2d9c69d802d04924cd49fa86950596089413f919904b2012468142e796d20b54060804d0c864624a48822722da19cc39490a081b30364173869904f90b9e0ba800d00520b54073829d204e0a8e05f909084fb00a46964237805208dc6af424b8052003434c8d2d0d96429211bc029001a437c25d408d811a53a211ad22722d9074e17782cd23d20adc33891f70dda18a411581068373076c976419f85ce20b40ea41978a2e06e437741318c324a82043c0e7010d047e30c92fa820f0bbc8f985572421021e17782cd217e47cc19c8629088a11447c3868d09b61cb43b9403581ce05d45f3400d806a021c08f804f001a04c40148d5516c612849de84c105ea33bc0838d5f04fa13942fe89d71ac1041e01493bd05ea33bc6aa802b16d2016425080ff0d2a01ec6b0814d04d6041c69d819f1a2a074c681850d24d245da083c02919de12842608b6716c6092c4028863109a00ac02c80ff00fa0a2c34a84e50616065c9b791990c5e18c411a823709f616742cf8d031f4248340838d1484d71d7c3a18e7883a715ec228860f020203b40d081d3038e09460e2821683a70a8c941419fa77a2da416691e90ce218fc31c874322da517c3664131810e00340278035277a00a417a8cef02620e1c69d41318052021c00685810c16144c2dd93e7006a4ef45b485b10e8e0b348f38cd8801b047c027802b00b2128404380350052356c0988d3b001a33bc0cf811f00e611fc09884af0942021c01a8029009e356c69d800d19de037c4918b69277a185420f8a771a2a17ec2bf8d6108a2074c6af8f05167e417419d8f3925560edc74187bb0b7215c20e9c02b09421304078886323e2466a098c0870052356c027811f094204c40e98d5527ea092c12841d3810e00a46ad8131023e4f9c68a80b71a6e1bbc12d8d028263047c027802b010e00a402c84a1006a33bc098819f9aaa4fd444187d500fa09fc06f802916d24ef417682cd2226533c199801908964e02098c087006a047c027802b0052016422b80df27ce2cc468a8d030afe03b469b819f05da0b347d14105a72e) (q (ReplayFast.packedGroup 6 0x206c3a040ffa2b6535422985891c75036606c807a81eb49ac1eb40f1a0b63a7a05fc0bf19990366a6680ae817f410c75d40bba08634b2057c00d1a9901ee0068db2805306fc0b5804d0a3e0a5430a932521ce1094551400d805202bc03d800d237646b47604029817e00a406080af094201ec00684c101760b1483187d90d3621bc9b586490c8646248d68227189e3cc4216866a817746b476d40af817e00a401384a100f60034260810b015e02ec07f80f525ca06bc2728441252a37c2057c0af01e2036405f40f18182042c01484a1098202fc02c807b001a402407887d906361a6443793f526d619246df8c5f1e66190c8c4822709ba0f7c8b6410b8052128405f807b001a04dc05d80ff20c606bc08591bb1d3d04de05780290942130405f807b001a190c09b81ab25ca44cc3ec87df0bfa21bc7c0936b0c9205140609189044e13e4335822f0e862dd48b641459b82462427c822e826f003405f807b0052190c2ca918909f253bc15f90630fbe16bc6b58f81045d00a6006807b032600a403d91bb001900a61238029010617940418ce0805300a4057c07b252a0032014c00d017e020c03d81370052054c66a93f504ce00bc22d40298182054c014808300f602fc006888110fe1f6c7ab886f1eb64a0c5c582db038e192409b80af252205ec13c910f02961cbc0a2858f1546144431e922684f3322c0d78c8e84cf020c648415380f600348dd8153048f00348d6807a82a7020c66a80831962003403d918909f2190c05f81530fbe3e040418699252a32449e98ce1190608be20c92050cd505ee64e81a51931054e00680bf010601ec057813725224a5464581af235a323a09bc643009a0afc1129295232502be05280a1005e4a5464482c5191501ee0a9807b017602ba085c31906223d8c3f28f5a817702fc013805909420264006822d0982115c3ec87dd0fb63d5c43781470faa3d6c2b09055062a02ea057c0af021602fc0a9800d20c60afc8fb813702f64f34780820d8d2a3bfa0bdc10b1d5104de34d82c51dc503d605f9063004e01642508099001a08b4260845710fe220c7ab886f028e1f542b0830c80f7003405f80af02a6042c01380f5094213043ec886f25c2149c9b580590fba1f5482a807b026a0e84133827f010608b4014847f026e0c2c14788270f8e05540808a6505aa437406f929d091904de08580f51b4a02fc0a984a109821f6c44084e50fb221bc9708059004e1f743ea807b026a41541d0936b04ce1924293810b015e026422b90dd041a0afc0bd810102aa13ac3fc81371182171c3278623103105ee0a984a1098202bc05f87db11021394085817b004e10642948df90b0e1324720420d82e605ee25b8ea882e747dc26f8d21083104de2948efe81eb054c05f900920c605cc15f810b02a6128405780bf0982091c272813723ee08bc6cb8da9034617ec07a41378bea02bc0cd810b02a6128405f800d005213045d5817b0b0e1f442df886f0e9a4b8429393cd041a17d401390dd026d091e15f810b015e02fc006847f11061f540bd822f1b2e068c6b985871f424f342b1422f821602bc01488a91a0105ee0a984a100b202fc013807b029a415413f819b021602bc0068029175605ec106cd97035235920bdc36d03b6037c008801d0426112c8fc417382a602fc804810b015e05cc6c48e9f034606a471288a91bbd05ce0a980bf20c605ec085c153094202bc05f800d045a1304085830b02e6091c3e98871276e501c970936b0742099c02e813501be0a3c117820c848f054c2508247017d042e0a984a1017e042c123c865194e18b43ed82472111042e25080bf001a08b426087d310e24edca0392e126d604d41d0826704f23a7c085828f15ea0836106882684f302fc3e993b7001a08b419f415386be02fc0a980b7093a0174057849d017e0ecc3a6815301062f14217869b1961054e24e80bf001a054c86f805c82a702bc041815304f20dfc6594279893a02fc1d9874d01061a643744153815e020c0068153238e31ea0a9c49d017e0ecc3a680830bd102be0a98279015e3bd425080b7017e017405f8399178a091e15f866e815f02fc0a9827901fe06ac0d780af0942130402d82e717da2fa42fb93f526b221fc404888281ff128405f900901e20a4442540af8942130405f802700b6026422b86d7070e091c7ab81471eb602bc18880fe84f3054c05b8083017e09e465e865900ba02fc0198083001a32bc88182db24160b1465a427982a60d7c05f86d7048e3d5c7ad82db22060032123c49d017e218c43f936d0b3e09e20a9c3731dea02fc1cd837302a60c2c07881af1b2e091c0a940f1817e009c02c84a10132003411684c120121f643ee87db10de1f5444092e126d6415403d93f504ce0e8409a828f104223047db852d0d5e15dc078864e87370d7c1b9c153093a02fc02e8247a1be0032101c219027608720b9c0bf001a08b408592da81ff02fc26080ff093a02642cd859f0bfa17dc9b6886310da21bc07887d725c24dac9db9407026a099c46b415382e602fc0a981731dea02fc10184a1098240243ed888109ca17d43ec886f25c2149c0b9809927ea17f412384a1098221bc97085270d3203c46c48ea70ae640fa123cda51df23c041b98efe84070d7c0b9c24702e602fc006822d03a20e6c1cc82030cde0afc08590628407) (ReplayFast.packedGroup 6 0x5e00b93bd08fe074c00d420f8a02359a0e4c031005e375a0ddc3810b6a000c8c5403b858e417a00bc03b002e006c0cec04505b24e8413440178392005a0c3c1a71a1d005e00d8017001a06746a5818708fe04da0cec017001a352c0c38b5b16ba092c01d4187802e00345ad8b5d0076006c67f8615037633b40c38d0f036a06720ddd1c7007506768de91ae830f016c2bf80ed039646c43f388071856061a01dc03b003502be1b186f70e9e170201dc017007602bc169800d15de035c6d9403b802e003423f819d007602bc0dd80bf054e161c30a8137259a4f9c28a8443156a3b641b18ad315320fd4143403b815e00ec947419d873e0034791847f041e04dc30a800d017e0a9c00b819d015e0a3c55a84af15320a4415f80b500260afc76c83fb19b22b9a148c47f001a02bc05f82a7050d0a3ea0885c30cd24382143d08b05a62ad42578ac6841f005c00690c51a9906760cd81c118de343ca528cfe821f535c0d18dca80f700bca2140178392083c0ce810f0036003486c8eef00f6003414790890fb23d5c0ba86152506071c1438587036a4abc2d090c32242401c06684f90796004400b933d09360cc4049428780b61f647ab800d1e4646c472842858cd650642dd420f821e11fc1e241c9873e006a087c00d1d76043c00681c9237233320e4c00d199a016408782c30062006c006847f0c2a04dc14393e71db2072424d8e6f0fa61f6c5908b570352372a0e4c00d0a260a4c23a86390c7e0e7c61c8f231ca2382c85d8f51083236ca09bc615169a06fc0b5815b0a2e0d2499284af21ce3e6c86b410f801a006c09b8ca3235a11fc65d84af1736027c08780e905a20a3c52e415b8c2a516c5a6816b0a2e1d3489b4137841e04dc00d86750c2a0a14148846308fe12bc24f809f001a19d40748a770392056c57a8ed882b7127c00687d90fba219c9b68ca702b636ca142c615093e016400681010a2e516c5a6816b1db242343a78349264a0b1485d9089216644bc99e861b0fb20a1436f886f177618d44458488841f006c1078287801a3bba09bc5950035043e8e38ca2815b0b6ca3380132461023626f81c7018652ec2eb401b801a3c7c006847f011a016c05693bd003604dc087929505ba0a1c173803105950b9e6518e1f1d16009c08b42dda52a0034a4c82dd0fb20b7c6518027249a028216fd4eb1db10a1e8bb84db26720c1c3b4817d8a1a49a2087c01b225202b200dc08d00b6026c0068457026e006c705802f25ca1f643ee8f571ea63d6c16d810f1ca1006e056801b011a04dc0ce91bb001a0f640e481ab25ca1f643ef8f571f023d6c16d804f1e463b6416390b71e521144166948902f907260068e0a821f03b4597810f0f8104de00d80ad001a3aec88c8d4c815b023405b800d08fe07240568137050d0b767ab8645250612e421d4137815a04dc0e493bd011a016c0068c3d1dde2aac019849b0a0a023c165ce51022e3c8a14ac4db05b61a3c3149200815b04dc0e4800d015a3532120c1cb065904de0e4808d016e003423f813704820a1e55a828180ba3bba120c1c908fe021a09bc1c9011a003423f8241156a3bbc7058d4d0a0204dc16b84db281219c48658f230c5a1ccc0cd85750729090600680e31a99072600d819d801a3aea06cc1bd20ed023600d800d08fe3aec13b8db28037003478f801b011a016c266800d08ae067402380d9009e0b4c91881b31ca20d840de8e0a833b006c046805b01360c2c00680af033a013c161939d0fb21f743ef8f570faa3e047ad928305ba072470591292256333424d8e6e8393071c16d804f0062003461c8c3d187630dc33a84570356072472883d9076a3c8c66680bf047a05449d688d51db242dc34e419d816e0c2c73a80e9059505f615b866f043e497206cc01b033a023400680d9015d006e046805b099a026c0068457003602bc78f8eef00660a5402782c3273a46e490587e10fb21f7466682db05be0b7440f88511eae1fcc94181c71db206bc1408e0b05ce394408b8f230c1e0d341208f291aa6100c15e817d066d0a060d782c3006630ec61b83530a020a0408c8133001608ec143921885cf3b640d7804f058605bca0f81b9221e13e46844295801a00cc88182db051e482a0dcc03d01ee06c49048125074e085a06cced9058a06bc1d8401b811a11fc06c804f003646ac55a401b801a3bbc01c82d308be19c431686ed08d61ad400d40d9801a11fc06c8f1e81c306cc13440d99dde3e4c83b80e1037a06cc76c8ab51c1614fc728408d81b20264006845708fe023424d81b922563c7c61e8db31872382c26f8295061a00bc9728ccd0fb2016418181c91ca203d48c791d08373023424d80d9001a11fc55a8f1f1b660c340dc408d81b2003423f8db3011a0a54666805905ce477c0274295808212b478a84770a160c6a046c0d9001a36cc7778295001a036478f8eef1076382c6d984df08fe017c01e886106064bb434784310c52023415e80f711a10c6e26f841929524ce4183872b250a49ac2c9430d89be0afc18183c3056d06e626f81b920da4b0c72881c7117a382a173c00d238e36ca14acccd23720a468e3804e851f0b1476c42679f9e4202127d179045d091e39285e10d46452c2b5422fa386164c35d8646832718b4127846f08d5054e392879f0ea1051607b8022826f191434f410b8102)))) (q (q (ReplayFast.packedGroup 6 0x21e04380171e1d021e18380ab0076005c13b82950732128c043839b0bfa005c1c4439b802e00ec18380ab04ee0a541cc84a3010e118c7598f13054e12bc144860f15c5021e01884c30bee021c817439981560c1c13b801707320e6c2fe838986060e221cdc0c1002e3b9c6148eb31e264e74a6a83d90fbe392c7c0918d16f10e66183803b015609dc14a80170bee130c0188ee71d660a249ce82c30fc240bc40f849b2256380c19b84f908ea18b474e810d00090a5600b8cc4815700ec00b80ab061603a46a18f0f002e00ec66282951b5a4e743ec8f57098e1a6c48282db07133c4c1a68f18852b17dc34d828906160a9c2338f188323064473640ab802e3c3c01d80171a8602ac1c48eb3002e33147258f131b5a2dec3ec8f57098e0a544824389802e3c3c00b80310712392c5bd81a50fb216d46d64389992a431c63f40ab802e0e241cd83991d5e3ac4055883b1f4237821cdc1d102f2005c1cc8cab1b163abc5e680f2873346cc02e43898712005c1ec8f128713005c75980171e1e005c77385750bee130c0188389205e126c8958e0317622f021c4c2c71da908c60e585f71d2d03ce25184550056014c04d85f727ea3a5c440888304be07340e788650faa4dbc235933509f60a2c141823101e50e1e34d8f348703126c9fa403ba42600ea1bfc5070fb10de626b94b904a1093e878824f08bd0ddea5e934885e7001c9224145807a051207fc47d25b5025600b8f0680c3466c78c403ba356018404a927b095603fc59b852305e63b6401d8d4d06e70b1418d403b9cd236346938eb91bc600ec71442f3a77a0bca1b6c4ef114a0d5a07fc06100ca12ac7a585350a7a1c7c93d809501fe3b641b68eef18720a146a683731d123a447348e8b058a2e4a1b9d27b058e0d821b6c06509563d2c29a853d09ae1c7c93d93bd050a09421b0cf1f1e522e4c791435f873e3c8a18dcdb304973c8c72881cb275502561258061012a030403284ab0e3e3d2c29e8535050a0bcc6c9869b1b810bce25580651e9614d438f853d050a135c2488615271a0a8447282f3088a2844810424b80c2025459b84d701fe01cc125808524f61bbc14b831b009e041c84487d906be0d8434d8ec486c31a6c717905f1bd10d7e731835f03463b8a18dc3e31c82176c2bf9344810b02141eb42dd9c5e3b14157c1a526ae4b720afc2db038e4d2204ac31b00c203fc0af82af06c202546db82dd0182019493d84ab0e3e3d2c29e8535050a366c6dd8b931b810d8607f80610636057c6d282af81820194157809524f612ac38f8f4b0a7a14d41428361066242243ec8edb1cb23cb498485b486c349ec027810721121f641b08e63034a0d7a1b0c1070d363a7c5c98ec486bf398c2da8f34855f0304032809509561c7c7a5853d0a6a0a14754869b1e01025606084d700ca039c99c8175095643f404a8f4b038a0a8429e88e505e6111434884310425057e18d80c100c201940af82af24f612ac38f921d1e9614f429a82851b6e00cc6cd8dbb0b5e370439a93fc85bb041c6bf82c51af90abe0608065098e49ec255871f243a3d2c29e8535050a0b74157833f87563b02157c033009e16bc08380a10fbe1f6c7c08881067e406c28094051dbe0abc79a433f9c3a1a6c6f442dd80ca12ac7a5853d0a4e135c248921d02ea49ec01980c101ce4e345e1827f05422394179844505ba0774348821304360afc3a9842b033617d484481990fc21f643ee8573103e21543f9804f0ba63cb476f828f1c310cc60838e6b058a39ca0afc31b0182018426b806501fe49ec255871f243a3d2c29e8535050a057c12883e31dea028c3ef8f81097a06ac7678ef9216e3c0218dc24b0182018403284ab0e3e3d2c29e8535061b0a1414b42f79a6e34b46aa8d031ac2006c6ad428589ae12446248619209605fc4fe424b80c2135c99c80e7018201941254251859a47cc7e39114849743ec2558013271a3d2c150853d05e64762043c1071cce0b147384061802e3c1c0308017010e03fc6a18ee7009e005c30a81071d66092c34d8f1884971d340428284827f0d4c0d4824a80c3005c7838017010e03fc6a18ee7009e005c6d68f0f1d66005c34d8f19273a1f6c440813f0fbe3e043ee87f30fb2186461480c1064606bc1288e0305ee392c2da806085ef13f4a0f8f1309f20c6a128c1af006614041a9940502323c4c07684fd1c9504fe30c8c29018220ec9fa8e0300c33c4c26d8061069a1d8ca78904b0f721c5418040ffa1b203fa083c2c7061903fe07f84a900ca1d6408380ff27c212a40328f4b281a18e431f84d7092231242a49065054a0df41bb8379075e150c07a81f125a6094207fc0171e0e005c78780c105ee05d42568f150c1e18fc31c813f20e203fa17bc017020e010418384ad225211dc27c832d06620bda19bd4051c050cc69ce87df1f020c6c789432d9d6250146f0431b8bee15d42d381af1da90c361618e9e860f005c6a142f79baa50147404107a962039c0209147020d0b9e02084ad19f1041e17782cd217e454433883390c5208ac08387a10d190b7617b844506710b6630a91bc82db03dc0b6803f042a50a40ec838884fb1ccc13e42cb89b62f441eb406183c6018209ec35303d61b6c09e87dc8523126c88e428f8a020d4c125c6a7023102ce16986d9036602ca00dc1ad08721cd483e88530961) (ReplayFast.packedGroup 6 0x16140608b7103220236060862d24d202341448ea883232dc426b8190839f041c26b802b0182418c3ee886708d618b40c8d465238105de0608ef9022349a40ef410d873e128c76282c3225e18b48cd838681570e7c1bc408da3ae4772010c4d7267201ac86d82f920ae194c47d83f31e92470450886e70ce20cbc30987ba803f013c01d801f00423352043c4c3202e1392010c021011a007c04380c1021a02ac088849b09ae124477a926523de384c7a88e5901ea057ea3282468223014c8ef8ec10156030426b83771de902ae02984a30156477c760410d811a007c04380c1007604346db806b0222126c97a931720b2098c19f41119b6e04445b880c1238a3b0477a82c323be002434d8f4f1e6218b433584a70e864bd41674111832636da086c01f1b6e021c046801f0156074426b803b00d6128c01891c51d8231349ce82c327ee477c89787e1267a053400480551062207c27c823b06a20e5c08692b51c261fe43fd8129268220d48c086e105b610d418f40ab832652ba010c08d003e021c01084d701823cb4055849b0946124408840ab80a6477c05584d726720304088c2951de902ae05b94af1d81008600f8f2d1b6e48ac043401f803e097c046808709ae00ec0bb80e9190604440af85750bee131c01880c1197e32c45a3939d05861f64817849b0156072c64e80f508f219ac02580208223135c0e8815f0bee15d480e85750bee2d1465882a719224e7434d816b0fb2338c30c80ab14a628c40e681cf0221057e66d8cb1273a1a6c29c87d919c63d5c1a6815f26fd05de00f825f011a021c26b803b190606440bb85750bee131c99c8031018232fca4b80a3205e1f643ef849b01563e040e58c9d01ea11d433584f904f905de64184d70bee15d480e8c9102ee05ac2e287d90156071c0e58c9d036209440cfc45106c9064601d808704be007c26b9339011a03040c885fd033e336c14a8cbe833f030402e849b19b6338c89182f717e506460188cdb032206942bd91650e662fcc27841918ada336a00fc01f0bee130c046825f0062021c26b803b032203a4153819f0472014c08b827709360a5c1778289273a294c3ec91ef1eae2ca416d86910bb2291a177c491018238bc07a926508da11d214bcea905121a6c52986191e0109de2fb84c30062041c81742399b260a24529869b0c3237020cfc03109462c1c8178883058639946c94191a95e06441c484d70616067c24d823929d63b3a11cc5750bee130c26b87d91eae215459482db0d221d4c2e98527073a3d2a0cfc5750bee130c018867504724fd49ac887f11063d5c05587d5165207340e7933505160a0ca49419189ae03041bb8da4803f023412f808700760a5c074819f0bfa0304153819104ee014c00f82ef09c6477a177cbe3052a3aa200fcef9003e129c2718a4e8323118c251883b0322014c8ef81d117c2041c539419194ca36ec6b58dc1051214e47d0937f1aee071c0c8419f84be00ec14b80e9011a021c1538675061a0bbc26b80c104ee067c24d8491052a007c7628a530d36186479a419f898e00c40cf82c3205d0c3623184a3061a128c26394c1033d0c365328dbb0512183c529427796ea09da177cef91d521a6c1448f010c1a294a14bc25f011a021c14b85f50bfa52bc060830d05de135c99c86910d1e195c32982951e6a129c3b2875d04c64aac8b68568861b135c77c8f010ec62fcc34582f78e92194c2654297810e097c046829705de128c26b80c106ee126c77c839d0eb10a5e26b93390616030433a805d04ee067e01884c700a64d1c57d888110fe220c3ed8f570faa2d6405c8f6b266a04cc20b8283033d09de6d282951b75097e046808704be09dc01d81930aea17dc261806b19620dfc9ce4277810e023412f8193060617dc261803111f6071c0ed827709364c5c29385d511561f6c9ce85a484ef17dc2618031205e13941618881147238ba12fc0870076097c9158cda84bf021c046819304be48ac18188fb038e076c00f8e5d09c6064212fc0872456021c04681930606097a131c5350a7a0a1212fc03b259223ec0fe81f303b60a9c00f8e5d034a2a720c8c1a50af63e5a046cd55010e03040c8806b011a126c97a93170a6a14f482c830c848f03d42c882ce811b091c2ba85f7098609dc043819100764fd443f8855011a4fd444187d5110217dc0158d2d01760a9c737807f0012097c69d84a715c61864131425f829a219440d84d7233211a468184f9060601ac96488fb23024dc456781fb02522b741a8830f0475023603582f920ae023447d4247810e06449158d5a832701ac82c4191810e00ec0c980e904ee33bc0c88297048e131c0158d3b094602ec6ad86930ec614e430684fe848f03045b4839a8323091c69d84a3046206445aa8b5101e5091e2fb85c51a5a0a9c05d819114a6126c895861905ed064e0438277073234ec1d08cef074600ac02984c70136128c22a84d71ab6358430785390bfa2c1c74b93471102097c0e3814d10ca340c2f685eb03261db4123866a8747135c99c80c10c32356c3b18bf30a7209ac3458749228a194c7bc43a184ee0e6469d84c30bee2c1c43f8cef08aa00ac04d80530462051c5b380f287370a546ad4399810e0e2626b80c106ef4ce488a82cd23e647a407a8d52852b4d74253800f2a0509de01d8c748157131c7ab885506ed)) (q (ReplayFast.packedGroup 6 0x135c99c80c100c20214010819b0b1a00ac01d91c90c4e3ffc34580891eea19a43d08153016a003c02182b3092a0d8c2a8849b042e071c0c683b91dbe03c426186931b3502365ce801e80c3117c00f402189ae4ce400f90f10b2216340bc80850ae6030401d80ab0cde19c431686ed0e663f9c15391c90c4e3ffc347868b05b61a8c3d080f500c20084046949b1b320b046c740f580d64bd418282b30a8a154429e81b707260d8c1dd40ab85a6007a046c86b2086473c5f08bdd1b2603cc7624085803e030406a84d726720b5c878867107ce19bc3768751059602141c4822e810b19c433786ed0182454a030d339018203d48e486270d1e0b6c6d284c700a63dac3f388a31df20c8477a40218056128c23588691f021ccc1ca832109f214040db8e18803f013c00f801700423c1a01cca5714b20f5452d4021803e35340188039166e008400f8ed9058e0184042839f21e216142c1808d0156068c05387d9017736cc2da8f2281572cdc5d08ba30221023671f8d9f1d463bb40d1935716ad0216055803880c300e426b8085073e0c0c0464039803e353409a80bb007600e4153801f017e01840748ccd1db200c40af8c2f186236c475b8e4d16ae068c3ec87dd146616d43ea81c51e3a4cd4025834482bf3b640d78a3324ca071209ac01f1e3e00e401d8061054e03a400f80bf020e3b6405d84d70062028c3ec87df1f0247bc0d78a330316292c1ec8573122a19d461c8c3d1b663c8c07a8ab10442295430f8723107e23540e7408d89ae23ec34881e50111018600f80391e3e018403584d7003e39440d28ebb00760a9c05f8c25060602348534061803e30e403080bb803e0084777408da30207ec5498317152d00e6010801f0072023469c40398042007c01d8039011a32ea030c4a700c102369de84d706ed00e600f80210071018626b933901ea057c8f740399dde216478f803109ae4ce49de80a30fbe3e040c98db300a600e424d80611e3e4ce49de80f507b219ac23a84791e461ccc27c804b0b5e4f8a01cc0310146064c6d980530fba1f5426b9339277a2a4482a828b050600e4030ce51022e0a54791403981461f7c7c087d91eae1f844288c3b186e4ce418593bd01ea0f643358f230e6613445a98ed9120a07340d782211f564eb49f184070ff2316a010c01f1a9a00ec010801f1999008600f803900422cdc75d8e51273a1f647ab8061011a36ca030c01f007230f461c84d700d6018424d92f51e9230f461c81fc80c3007c01c8c3900c1008676c82c7277a008459b90890fb23d5c6d98e51011b2be41af4039803e353400f803b199a007c01d808d017e0a9c05d80e90072135c00b8f1f1d7636cc161939d00a61f843ec87dd0fbe207c7ab87d50fe63e0499a823d093606442e2853914a204d4298889b11b205cc0e7c6750d39064616180391e462be47288ed9035e0a3c51981b11c1502ee01d808d003e02fc78f8ebb058602ec24d8ed926264c5c97a8c3904c60d8205dcebb0586418c3ee88670faa1f8440f806b0072135c9b693f71cde07b427c814d0012382c11d8351234a04a2046c01f03263c7c02e8db3093602343ac8019284e007c9de805d093636cc04680bb1e5214e426b90630fbe3e040b9ced9035e1cd411b8e510af62e542d585f509f214042b4816b1c1502ee3ac806d2246194c29c860d228a1624142408d80a600e479181171ca202343f387db05bd0236791857509a24ef426b80b91ed6071c16d8691011a3ca47e385f902964074705408d89ae1a3c329869118924ce430c876508a2098c95589fd0f3a15ba00fc01f009d01861cf8b7109ae06443168ca710da1f8c84482bf0ce205cc3298f48803f00ec00b8061198a00ec0308c75003e2cdc030803b039e074c04680ba847316142c18110811b135c046849b0922007c060824683a700ec00f80610de1023600f8061007602340e78b370de202ee0188107014602ec3ec41cf8156007a05dcc83193a4d2c65b408d803e0184060803b16e2106401085850b0602340608cbf196249a48cd85e8811b007c01d80c10042018465880c105861f0c316819080c302340308306811b135c030801f0182023424d84a3092234ec7cd81de811b0234261801f166e0184015803b039e08e40e982a701d202ec52784a704a1074e04681d3003d094667491671a1508e600f8061039e2dc420c85850b0603040888d3a839f0234030801f039e074e2e28378839f02ec696848310d618b417a408d80c217fc00f4061811a007c060803b002e018424d8ab5207630a47018513073e11d4789863f0c7242ec20c8dad1ea24f9c7254061811a007c00b81d3021a018420c81ce80c3160c2c280c11dce30a4759926900c1074e0868eb3058644bc31680618d3601820e7ceb3039e36b2086c0c103a5023600f80ab0472043459b84d7011a126c251849121e20304128825f1ea22be43f387db273a3aa481d8de884bf160c2c281111c8109462c18585022236920bbce2f15f2364a046c177166e094404690f084a32dd45f181cf80a6477a046c1070b061614261802b20c6023481787d9233617ec7ab8dc115f2398a0bbc4d72672073a086c01f0156043426b83d7073e16142c18c5502ed08e626b801f01822dc405582390936091e97a8f4900d607f661290a703fa07cc5cc423996e2073c08384190b06) (q (ReplayFast.packedGroup 6 0xb6600b8f26847b1de49de820d816a013a0ffc017030e1de49de80b5031a08340ff85a90bf6013c02e849b01ce1de459382c70c2a05d452f832b047906363b78ffb121d061e0c68779277a02d476c8779030d0b2e2fc82838e6a0a0a0c6c017069e06343bc93bd016a005c2d4869501ce0b2c79785fb001a15d480e82d9049a3b5c87e8df085b33a1487e8ddc85973bdc73d8ed104eb53ac7c1822084cf134c7ab94251561095e04c8f57103219ec482424d858e2e4a0c6c779277a02d40c681ff802e0b2a0c6ced9030f061c02782c71a9903f615980fd1d75040e79085011c1902d605a9077036607c207ec6971e4d02d605a8017050a089485082d122061ca42138309071a0e3c1bd866f296e040c07e827481f709346a540b5816a46b40c682d522060ba417592bb03e206d407d81ff0896318c1c941ffa6ee02ac794418d850a02d416a80171ff60894881866f03e2040c0c6825708960ca412791f9046e07fca07425783e206d416a866f002e095c61e82d884af0b549bb82ca831b400413340b5a3760b54142818d044a42843948fd91fce095c12e938904fe01240f680b5015635446da884b19a1063616a8017050a3fec85091030e5206341278fd91fce095a0c6d0a10e52440c7ec87511fce1b94871832703190b5e79085f91e490b3e32d81bd257a1262165c6951abe3bfca578ce085671a6c34a8ec8852f19745e5425f84be395a13ec533050d00ee13e803b29ae380211bc237148a2a020bdc09f02f509e69e9827883e30b44134409d813a07c2143c4dd050d050e008814283e71e4c0f9406d80da457a084c70702110a56251911e849f0c9424042338c76089a0f8c4552259064e1088a8c82233c3472485b51b55038621081f0807709f40d294d71b91007e14a81af0075005e00f8017235d00ee0d38d0c802f007c00b811120ee19a40704017802e064c088873300761d3400f8643046618b41278f071e263b9c6a18f0f0aea00cc2fb8283835e459201dc193002e00ec14142959a6638d40d28ed2850f079c88642839e320a0c759428585a219c2141c69b1e0d0a0669283711d5d09f669f8cfd0342343213bcead1a4a0cb4757414389ea050a131ce3d03463b3212fc5592311094624d8e571569093e76c8d331da63b7c7668033064645ca0a1c1430a8109366878d4919fe3d8467642478aaa124a0f6c1ed1e51091612285f90bfa3ae2122cebf0bf63ada11eca6f0f0e2a0211bc7950f0a2a0a088c1110ce1064e00f93bd09ae4ce4943418d831a1e5c3c38a82821b043476c40b5816a3b8a01cc193007108be1688a3484474c142d78d03035a3552100c0211db107f60fe8317062a2a5a0feca93063a2a9a0f9c77b0f222c7a0f6cf010946338a0e9c0331665073e02480f7044631420dec7070d4906de02491e28327064c1ee8a62832729841f48a68832306445888b18832306441f683e1162d064658483db16150636538877f14e9061e6a683611ddd05ce11282d104b9057e67a93091c72069476d41539d8234b475482dd1b2504d6122802281e303c476c411185a2007a086c10d1a9206b467f410d835e06a470340f1a4ee061c6a440d585023532010c021196d02d670b8d05035a3562055cd6119c652bc780409585aa1904126862480774f3400f402189463b3a00fc01f0042025200fc01f01e200ea044d1510abd00ee01d8021199a013c00f810d008e02240108ed9007602ac05f82a721e2135c05a82d325de0d04059923122a219bc00c822b040a08041b180d5093612444058f4b16de14f408483bb0e5e0c0415c40d5894e0352086c01f25de022487882d30682004c5a5923103e6081c1278453022103565638adb07d22b4a044c01f25de0084044801f21e2163479180ab0366163c2c8803b017e135c1699231001e004ca3382db01aa126c24884950ca61b34912845e81ab00ac6d9805309a24cd43f28f6a8157007c9de84d705ae19c41f3866f21e202ac06a8377045d03d69ef84608043013c07a803b002e331400b80f5003e008401d810d054e3b5475982c105120a1a07ac01f004203c68788b3705a60d0400990868043013c01080f1002e00ec66240f3835a0db2078c01f018203c405584db07ae162422980210076005c0798c2924d2117a079ced5054e03ca055c4db08a60b5c99c80aa81e3008400f803b002e3b540788f0f054e03cc1698f8d2822081c78985f71d660a241608ac881e72ad42578eb305120b04a4040f18042035400f82d70d1242fa06ac01f03660352042c23101e5008600f802108a60f6426b853905a610045fd801900261264918860f01ea07cc2f640218042021400f803b01e204d487880c12386135c2538491101645b439783e724ca14641b1804705a602cc918820519620e4465b4135803e093c078c03b010a008400f80f10bd232c2078c1b321e2135c060861926720b4c22f9231266619c4376800f031a472432982b3092a1a2c2a887a1042d008600f80c1004203c422982d308022fec0099231040e07cc088d2c5015502d63f8801e8087010c0de80b481570b2c05540f1803e03c401090f105a60d0426b80190ce20f9c2c984f3094e3d2a07ac6871aa60ae2078c021049e007a055c66f1fce19c2046c1b328210226a66801e80c306b459d4021803e018401086ed1ee90086046801f21e2) (ReplayFast.packedGroup 6 0x19c415f90250d32369c77d8dfb20be390a081c74d095641c42dd857109721c4c9c3862707e5035601c80bb0956005c0818039002e12dc00b80d50d323ccc797929b1c35035690e869900662d0405087d901aa3cca05dcebb01763532081d2c3025502ee77786190956005c05d874d02b650e476c837301b712ac06d92c9169e3e2c33540bb802e3b6405d810d020604ae255806509b2036c96488e3169e4c5c0ed8b6b05f61b0492381c51d05040e00b8f271e3e074423f8073058a00cc05387df1f021f647ab845501323c8c61d8e0b1b6615342ba925b10760d5c2808f7717ea198c25285ab000e172c43b873708b21f3205dced9058a00cc25592c3243a03c405187d901763942041c0a71f120c7a01cc083007103e67588de11d5e4cb4713408381f2020c75940f9802e020c02fc6991e2d00e679480391dde3aec76c8d4d0c321d34a1c945b02ea043c16280f90936466c18d862d01b6017c5c0829109f216ec2b884b90ce2306c06740f9a89a1b1201cc61902ea00e40818ed916e6071407c8ea31a723bb471f816d1bea0b1406d90d11ebd03e60e28ed9002e03e410a81c7026a04ac75d413597523524687853f19fd04ae76c82c52755040e01c81031ddd049675188f51b3d040e30c8175002e03e404981db00be455410d80cb089e040c75d810d1db2353425c82c503a61b1427c862d0cd619bc3d582b10ad6050c0cc410389360a4497492d8812704340498ed881f3043476c80db0127353475d82c51e0e4b6c3ec8f570126074c07c88f5020503e61078db0812714bc47a8db2807318640ba809301f200e479140f996ba2e8c6038c31179e4c9483881a509f2126c76c82c503a500e60dc8093007a18640ba80171db203c409281672152402c02f82ad07d604ac10d81e503c2461414f93b10ab203e48bc92b907a61edc33480388257113c0fa80cb04de07c415240f9807a017c1f590a90c3205d410d81e503c2461414f93b10e2604ac99880f90c561b343a1866a824b00f430c81751206085410e8e830892432488d901509360494825829f04de3bbc6a68135057e3dc209ac1d30d8a13e4316888f0251049601e838d02820a9409a81248373024c06d801702cf3b64078816702db3a8c69c8ee51c7e367c16281ba82cf03c46d98d4d25b61f647ab85b51c52391c47a8e52812730f40b380f7036200f430c8175012605b474192088127059c30c81752852507c07b803d291a005c06d84e1037207ec0ec9185075a15648648393012609b401141b982ce4a1c0dc42efa6963df20bbcf5702ed0b7e76085750bee40746f44153a43a054a16ec00d1d650b5e382849685673b340d48df280e30e141c1807107d5097e30c81b1042909360068f0e84970dec1844245801a350a11bd31725fa23ea097c14d025d083695c87b6827b06a409e4143803a050a0c7c18f004507fe15894a307ad07ce77e84a319bd077625393168313005c07e8031003609240c391191db23c7c02782751a9900c600b80fd003644640c3818900363b648d68d4d009e4f9c01882c71ca2068c05387d904c202ea0c4c1dd0eaa005c3bc81891ff6061c78f8d4d0aea17e454080e7199a009c1418ed883bb061c16c41898ba2062400d93bd030e30f40ff418983e61d540c3801b002e3c7c6a685750bf20624a7d81dd1db106263bc94330cda0624592863f0f16510459141f3802e061c620801b277a07cc0ffc51326d219aa0f9c187002e353c79082d70aea19c416a8ed91d1e07760188282832b0b9c9348f14830f051434a82cd030d06260f990971639061e00d81890c2a005c0c341898036005c26185fb030e006c3bc80172866003488c80c11dc2357c78b914719c2009c0c482370bba037c163820c8313097c7e7804f058e40bc579849b06a640ec70d4187801a44642fd8ee11abe3c5c7978735228e15d40d79165004e33820a2c01701f9041ea17801d212903ce95b93fc81ab36fc2da8e608037035434b801b1d761a5406ac2d90d36035200dc2610035035600d801704c23b22059c0171dfd006e00b80d50496006c79286971d71006e00d869700361d54083824b01aa1de400b93bd1d4602d473480f303823a7c16980b314760624a19903d1bc6161c8618353015e07ec0c38af707de2c32079c2451d6e15d474f82d308be18b402180f31bc5006e083824b01aa1de400b8c3f1d7a02d4747801b038243146678ed905120b041698a3b2462062470680130b0e0d4c91d80af1589006e00b8f211db2006c3f88e0c820f0acc34b82b30eaa092c06a8779277a3a8c05a824d1d3e349c7348107179e36349de84cf002e42243ec8f57269638a40da858707ae13840ff8065032a071c0ee80bd0eea0b6ca6483d105ba507c290850f1efe051216ece9f1cd20b7c6f141958b0e06d474f8e69002e503c0ca80af1bc649c40d48353155d07fe6c68d2721121f649a58e290b0e3d5c0748cad120a07fc16d81c72992503c9388de303522902126c0d504961de49de80b51cd2349c7518eb7049a3b62159c2d90497035400b82b281ab035411ec0e50165035606a8d4d01aa005c1a741ff9eb2418a0c6c615032d061e0da858705b903560ff8f2303fe36cc3bc93bd016a061c0ff8017047a0b643aa818d0496035424d815a84973b64163824b1c160b7e0da858706a606a416ec0af155d))))) (q (q (q (ReplayFast.packedGroup 6 0x144c149904f24d1012e28f804b003a426c66c94e08023013c1638d548007000c658800305ba00440018ea8825b06c40b5910f0296085410984b90c3229aca468129001e150c12340118022005c09693ed09b216542538b4f262e4e2c29a91ef2386164c7cc872f057904b626c861709b201ac8e88b710b2a4ef42538b4f262e3e647c5827b26c614f433586c316de150c8a590af20961ee208bc35515f100460018d93000600449de8e9f022e38bc0968ec505a605b2096c1a729560d1c076812c822f1b44008c011027a054c08b8d7116f605dc3ec4117804e014c08b8e2e82a7339c68381cb15f21f9c403914324ca33da008c017002104f69de80411d8904462638110825b126c8958de880230a3476280e91a5a004474f40f3809a440c32182d1044a520c12c40118aea17dc2618027035e459414187331d9619c415f90630fb23b246c986191256095a001c011000602aa05cc1db019502ae0068cc4800702ac00881890006005c6704003a232499405c8c750cea054c561800301e631f4649928b191503ce0018ede8173499463a8cb7027a000e33a8cdb094e395c2ca82790bee3244a02802f09f24ff423a873309e218fc73c84510c320d8c8bf819080034d2c0e587d91142000c050832100020f94120404b8096435c0b8930f02590046055801101e602e40c4d47d09b20dac8a091ee81e74464079416d808e454426a91ef07be16241a08019045606f436640f381724ef4079816c82fb4724887416d859a129c5b486951ac247a4338863f0c721d0c366916d04a6059e2538cf881e702e40b380270cea054c1668d9b035e03cc6dd416781724ef4253912b059a131433a85950b5e40243ec8f57120a0b6c8ec82b90032004c7d3822b08ee11e424b81090e5219c20a9c4a717b1010625380408173098405c800d2232350a05cc00d277a02e40b38153001a13143ec8f571b5a380c48291bb05b6013c8f491d90c5a087c36d8ed482cf003428d90d70d2a30a478c8f1304d605f205cc00d098a17dc2ba80b90d2a3c646d68e031daa46ec30c92e5009e1f641638257059a267a0a9d2e51c0502e6025816b0a3622dc006912b09364fd444087db16f6392a008c0b9002103ee2fb84c30fb21f6c42a8881070208da05cd4750171032e17691130032032a05cc00d1ece3c5a008c0ab2232050400b8d5f0022003472b84a71e2d010626a84910385004602093bd0022013c1638ee08023014c26390630fb23d5c7a980b9038e00442e2815280234994253859518be054c07d8e1b0bee15d4a028bc109f21ccc0c4847708ea3cdc00882530c7e18e473c8fbd285d057677181871dbd05667308f3328f63cda0a9cc5f03863cca0a0c0171b7d04f62c684d523dd02ae05580e5026b1a04092d3d5071504662c683d6816705645fb40ab9a7632fc08c80b3024a013c76794eb0fb23d5c34a80aa82570b3415c40ab8cea00346d28ee701562ca42288619059a0b6c8ec8335003208a41158fa505520edc62c9184824b00347b38ee6823334ec65f90df1d9e06bc80481158fb23d5c6d28b29044a476a088c4c51b2900ee261803a82070d8c9d8835b074e1adca6d40fb9c3639848ff8f3281e300347894039802e03f401c40d584c6511415940bb8d3236fa053cd791ada14fc6ce407b9d423abc713870b1bc101060068f168073010400680a700f600e2053c03924f6029a049c5ab02320f8404940a780820296006801700bd024e2bd80ed22862cbc2d5811502323ee41cb88490ffa4b5a03dd27b1d65000e0d2874b00060bca020d1ab1d76353401c8041033601ec2c08ed9019a040a03dc04101e200e2020c039242e010476c82c500f6436400b8f2b1b6a0b84a1d80a480f7436490b874d26b613e430594390b0203340df943b1db20b1400b80d5017600bc5ab80170fb23d5c07d884f1701010601c81111db2005c90b927b00f6010473a8f15095a18b423b84f90126072416280a70fb23d5c09288f51b0204f46b34125839237fc09e8e7e81270724747813d1c1901ee93d8ed9058a005c90b80bb00f61f647ab809301f5044676c82c5225200e493d8017242e04448cb80fa82230b6493d92171b66103c783410d9f4e008a078c0f11f420432081c1a3035239547d08e0e81f73bc40928ee481ab394c7238d75081e38fa05dce0d1bfe359c2078df4814b3bcc7858d5107ee36d201cd1ab007100ee2638fb0807300e405d8041095a11dc27c9129283643640ba80170c3241c408184e100760294060800d0afa34fc13b8ceb19fa35046a28d0d05c23d82052d12921b2005c6768b5b1a4e353c170857d01f500ee00b84e1008212b423b84f91e2a18fc31c912905ce436406a80c1001a15f4366803b0e8619c415f80a50fb2044419b8f12820712b40ba861920e2010423b8f150c7e18e4173941b20ca019479e84970a7a151ca0b86cd0e861eec3d8824f209645fc0ae40d59872005c27091291e2a18fc31c82e70afa1b343a18671057e0c6a01cc03901773b2c00b8600807300e406a8d2d0176036e00b8bb681ab00e405d80c1095605d430c801701aa04ac3a6815b233650e406d862d020613e433882bf204a3a9c6ef8d8920be3892095cea9017604ac16f8ec4825712ac961815281ab00e405d80c1095605d430c801701aa1d340ad919b2872036c316810309f2) (ReplayFast.packedGroup 6 0x32740088c750022033c001807b002e037c028803b25b61f6409e8c83196e000466d413d99a616d464040ff81fe033c02e8c7118ca0d1c639405180223274008800300f602d42318ab50022033c001807b016a31d426a8003093601ec06f801700224b6c3ec8f570eb2320c9c58051276a476208bd2db0fbe3e0447e928d0b550446006805d18d903fe02e8c6881f331c4635853f18cd033e64c81a5034e31aa05ac0df013b017463a407b996200460088003013a04f403d8a3d0022005c04e80ff00f6000c23180b51a5e046c00d8eca816b004404e807b0006536400b80ff023634b204ec07b002202742c080170382033407e8eca813b005c006807b00220274a1d8eb48157160405a88cf145e145c0a9409d80f600340088003094650ec692860929b1021606b811080f701ec0088ec080f701ec0678011000600b42518455002e03fc07c87f1022e026c029809d015606cc83b80852332218c43688671eae051c3eb888302d223b491f933527ea099420b8151029e2f6c7c740859bce2dfc5be80851ba102ae22a8e31015638b204ec05301fe128c1188ec71bce466404e88630cf6237a08bcd910df2358a07cc00d01ae2e7459580f90223136420a88e280f701ec008811680f7004400b800308c6128c067807b022200342e2802d02b6362c5e68bc900a61fc46f0919910c621b47ab87d702d223b491f82e505c619ec0a8814f06ea205404e81d482b7004400184a3019e0a343f88e2f0e1637a203dc00d173a2cac9af807a827b056c76540cf800600440678ecb027a056e231801a827b004469680111d8200440678ecb0bfa000c0088017027a044458388810fb60dc496d413d8022000c016860f03ce3a7c2fe800d050615cc34a90e91d69045e00b8ec8819f00440678d2c820b0124881817306b2102a067c0111d3e000c0678ec1094606bc96d87db11021c0207fc4c509863b1a067c0111a5a3b040088e9f019e003400b800309464ef40d79413247a13e431680ff098a041475a40ff8006004474f81af25b61f6c44084a3247a18b4a0984fb0dbe13e43ec883b03a202642e280cf016e003400b8455277a2c1c2cb88190c3e04145e68eb51bc2199442087cd11121fe440880ff1f42389a07fc1af25b61f647a980fe820b18440f392c509ba01ac29c90670bda12643b3827b0cd64aac351856a81ff03fc0038055262245ac1df81d681ff15ec96d87dd10ce1f543ec8f5309464154965828b0209033e008800301d2033c00b8111001a128c74f80ff022e3abc6928bcd17923ac414092ce81ff363c6738d91035e03fa08bce9f0946045c0e8813d107606bc96d87db13ba22049fa8bda827b074402986191d3e00b49de8bd517a63afc09e8e2b05be04040b5812d14e650a40ec81cf066104f60e581a32489045e2518d291a5617dc2ba81171d2e018468381c7025a33da067c00d0946033c7578d251b162f345e4883b1bc227747d08b7b1c4d033e30884a308c6033c5328ce6819f0a3429c8e9f09aa005c08884a308aa014c09e93431a5a074441d92db0fb227747ab9289019e2f9209ec4551a523b0c71581a325b61f647ab9289019f19ec4764011827a0044001846301be0bb486f82cd1e8e0adc1b580cb003208ac06784b90c2a486c33985bb0a2a191a08dc4a3023504f600890cd0006128c02e813d002252e4084413d8006128c02e813c82a72c04851413d80220034a1d8d42826b005c6af40b3a332386a00fc01f000500460018011003f039423181348023005c0088003277a04f4059800d0946037c7b3947102a622043ed92db0172007a0a9c00d27ea3c4a059cf2f001a3c3c05984d900d6003460f947d06d6444c16694cf08523e9c9c584990a7a153c2a5844711f102ce26c80b2827b00440068f671a8503561bd837d0c321c5422340af809205ac10d82250835004600184a300ba357c00184a30022017412240118006128c02e80031aaa4ef40088cef094611540298d5b015715d49fa826710fd0046677828d09aa1a546b0826b08a200b425182cd00222194235862d0cda426c3a48019045208ac167401180a61f4c3f39335291623b2001c0111d52000c008800d1d664ef409e40038022000c7604011802232fc00880ab277a0044001813d19a9012e0df81f9059a012a008c0110006433488c8ef48023005c00193bd002202bc69d800d1dea0354773411589b20fc206ac0df28e20bc474d88e30896071c7d98ef91c82178c6fc40b58c0e41ea057d3bd0006004477a8d3b1b4a02bc006804f05aa045480480d523ee02d4521828d175502be006822d1dce3044a1d82cd02a63be46fc8f511c82161c0da8ecf015e0b1c55041538c2a145c0ad81bf28b62d340b590e701523f3c0cb856b1e9246f424782268023000c008824d001a3c5c00693bd0d2a30a4a298f18802306240018011049a003478b94b9001a03c634a8f18802300449de80408023000c008800d1b5a091412680f127ce003409b8e4b1ea2380a008c003277a004209ec51324ce129c0ef861504a604f20a5c70705ad0046008851324ce129c0ef8013009a094c09e861302ba0424027848729d61f647ab91db165104266ad81871ac100462538d551cae47a416686391b6e3b6c338801120c61f647ab8b2905b6476415c801900263e9c39484770212125a09ec6390c7e)) (q (ReplayFast.packedGroup 6 0x340528001007600fc2638017006a3ba475a922900660a7416a80e701064a748b88f111e3642442fe9322815f0c2c01c40a5800200e4073803b05aa0a7494e800d007e43ec0784095812a027601c8000812b0004073803b1f26000401f829d05aa0a8c8b840838076000414e82d5007e45c4848801904aa0cec04a403b813a000401c80e7001a005c05280af00763c5c79790fd24f6386c94d8f328077000401c80e7015e003405b80c100ba126c0ba808f271a518c01d808301e100ee05b803a815f00d400b8eff001a02dc01a80010d2a3b9c780927b007502960528035000200e400b83c0814b000401c80e70c2a05d405b805d09364e34a3190710149027605b80010072038c05781090077000401c861908a24e4404e811f1b8a038c07380c1002e0b3401d929d067240dc14c82eb21920e4c8c293b1038a40542ac8bf0815f000401c80e3002e357c34a800100720b3407180e701822da40b18d60814f4e34a31808380020194255814b0182005c16691d905d62394337853d0106518204ec035000200e400b809c814b000401c80e701820b348ec8325040606d4a5b409da33611446e294ed171d02461a980330122044c232800b0db5025e0da90ed1f5900d60008039006a003400080c11852021e0ca85b705d60f32042c49b011d00d60008065006a00e2041cfa7244245ea010d1891cae156c124914f254e2f5a001c1732322478a000c017001a000c0008f168007000c010406f810647ba010c0170041010626c81fe8007010406080850005001e1129103052e197412591f88007001c00182d30086005c037808d02da1a6405d8ee11e66386c12d8e60810b0214020c00700060c2c00b8041016e01bc07980db2086014c00b8027009e4e7416191df0fc21f643ee849b103e3d5c3f991171dc2499470d8353027e4fa40024041818201bc020800701b6000a020c041002e001c05d800280832dc426c91ef04720102041d0a1044a01340c78bd6808313648f78573002e001c00186991e5e3b84162939f035e1f6c44080411e6617dc9fa80fb261a126c27c9363169d01be0038003002e12da028c615037e3ecc28b816b16620124093821511ee007421180e0803f126c3ac82d3003d001e00b800700430004670401f803201bc15d9239056d00460e3812c80031a640004007800e029400840078042001c00f80510022070483b80170d363cdc00b919b0c5a02ec821829480f7428488183d7084e4782003c007003e04d202fc2891cde04bc03f40518042001c008802d0946005c00f80511b7203d46ab40518022014425180170fe2017c9ef80b280bf36746b680a70a0206b414688851b79014600381348043007c00380850269001e008800d002e001c02f400985a2428488191e302e6533c21390b8800f004400b8009000e004401082c5022a3b7c261811b002e1a6c2f34021800e0044251912f0c5a005c34d919b0bcd007e34c8010800f004400b800700131a6400482c51b3a00b425184c706220c64a7389048013128c831802d0fb23d5c3ee87d502821aa45944007802200b42518017000e1a64004801f058a3b8200fc4c3205e17dc7974009802e3cca003c06b002200b425180170b8a419c0f382db051a14e430782870bda15cc2c58d5303de1dc43bc90a10d322d047708159009e0b1480487d91ea61f8440f828923be020c004800704760f540c24001800201ec8668003002201ec000801f004206d42c38463002e033405c8ce080433d1c04e401f800201ec866801f000201ec008800308c6014400b8cb919263b7c2bf82cd004231f40e591f71dc6025c3aa8201010d01860d18c9c80a3004463a807b00a20b2413440518006007c000807b0022118c01086eb009e0b1c66d8c91193a417c641402181be032a00fc00100f64334000807b0022000ca1d841117360442000c07b003e000c008807b00a24ef40008021002e338403080170076118c05c403b859a114430c939106720ba417592ab01aa43ac10d40218002000c9de801100f6014409e80608003000c9de801100f601440108c7519aa03dc0008edf19260abc63e4001802e05ec07b803b015e327c66e8001190902be030817b01ee118c05a82cd0c32033c05781c4816b005c01d869503e6321c0008ca0815f1144a2480ae8043004463a8011277a000c03d805100c2118c0108011002e33840088003277a01ec028806108c60b3430780b5038a02e4067c451253a04c49c883390276086205ac49b02d602d405cc69503d902d630782cd04d604c452f931f058e42840274061802e02d406780b900ba31c46358c7718e617dc2ba806118ce06c40b58131029d02e605c80b4819f02d4a3780ce815f05ac2288619067a086c19c826f206e02bc15440b5816a03fc07bc4630197437c166836b0196486c1a183d2816b005c05a8c7718d203e407b814f8d2a31e207bc50d02d6183c596845104d604c410d931f03d2078c166812b21364a74174822b21721b3428e9330816b51bc02e4051802231d40a78003002201ec02880b519aa005c008815101ee33820a8c00308c606bc01040f7800601ec00880f719224a6c66d40f78d2a00cc00b8463036203dc0b58cdb03da4ff42288619033e47b4399820c829f000c008807b00a202d409ec463051a2ad2067c00d00ba0a3463640518022) (q (ReplayFast.packedGroup 6 0xa40008a4302f600740ca8033002200a40008fa1024d004603284d3004e2d643ec8f57120a0b6c7a9941d00a621bc3ed803d0cea00a400082cd03d2476400c822b18b200bc008849b22562ad201ec0f900ca134c170805d11c100ce07b8029805201440b7803901c600ca014c039007a02dc014403da2520142019c0e7277a00f4a3194be8053126c0e74011804e014c00e87d30fce18da000c029000200cc00e80b700221bac04a401181ea00440308af90fce1f6c9c181b4805300cc09380f50022009c863817a800303d4019801100ca134c04f800100c2072c0af913a800300740ca80b70002013486084a700e200a2000c0f50066004403284d300960002030c033024d012e28b910321420b4416d83bd120a1f9c3ed88070096047c96d819b00f5012e0e5857f0306068c0da400189a6007408d81cb227600040da403381ea00cc00e804b0329014600e8194809718542c38517211900ce0bd81b5003a00440d7802701421f7c7c08221006604f40cc81971d3205740f692ce806702dc04f801d0022019426981af2276071c01380a10fb23d5c88b87df1f02088401991eb039a15d402581b10329012e228802701421f743ea87d909a644ec0e38053003a067c0a6816b00f2054c09d831312b6095a019c0e9026a3b2c0b5825e80230044059801d029e05cc01981711d3204240da934b0fb246ec02580a5177e02e2019c173036a00cc084806105dd00ce0da8011016605cc019801d029e02dc02880b9288a0632028c45502e6019426981af25b61f647ab94c70cf602f2019c01d029e05ac0e381cb02123a640d8940f221e05c40cf81b5017215cc01982cb0169004604f80b7061603a400e814f02e6019402880b9010a1f647ab90d511ea2fd4084801101bd021618580b7273a0294079817103de4b6a02ec2c5036900ee37e8156805f1bf437f848b034d007600b81bb012e0b8407c80e3277a134c02e82db002e00ec029802f013602dc166812b23b2021c1de801d043e004c11587d922a23d5c7a98169038e0214a6b812701da414c25987bc810b02148e4916d0d9a47bc0b38b3d09c101760ad809700ca0b8426982db0076014c017809b016e115404380f90fb21f7402e91d922063d5c3f9821f009e05a43de81c7021e05ec0d581b5011e01dc0484097802e06ec01d84d3120a1f9c3ed8087810e056c57a81b4810f4b940bd8513036a46240f5804e810b1adc36183d1020d01b60d584f6807703dc01c803b02ea12b486c8f15277a0b3404386bf20e219c430c8fe6807700ec0ad4065802e06ea01dc0f7007202dc03680650076027c13f8085011f040404f81b503a60b1c3f087dd02f6207c3f981e0810b0a749de8463022a02740478451014e06d400d80850a7d023e04e811502ea4ef407381010486126c04780af0df617d40e2821c80db4ffc9c6406582ea4ef40738097095601949c694631786052c15090ed00da076204bc03b036a2aac9de849b02724e34a1a808f21da490c6e280f102f609d407a403b816e4ffc30a817501ce4e34a318bc320e200ec9de8096805700ac1449175047d084e144802b0faa20749f78e6e83bf4624321804d05a2089400481de841f0a2416181058cf60c7a004c049020a019c004420d807252c4a62408386a6020a101c03901ed080622a910681f703ec12d813483ff00e405941f9807205ca0f9c7e71eed07c60c591ee83df06bc0da4089808e0b4c05f82a70111001e16880068217410c085804e82330f7c08c81ee80bf00ac02f41e1835a078209fc2c7027d0766a5881d883df0b4435840318b8a00c20f4c229244107962c4827c83c7163c9b041e1806e0a3a09fc02f027d01ee03d8bfd2631077e12c919104b903ce33a80f280c71ee485787ba807b00f403141d9859a0adc910910a83ab1acc1e441d384462bc40da41cf80ba056a0e4d043253d043e07580ed2186049a000c001021d02fe00080be838700041b741bd80024d420ddc0011e4d06e60008c3a836b000476c41a78002305a0ccc0011885065e0008c44832b00047054191800230d20c7c0010c0506260008ea2830f000475e417b80023c7a0bbc0011e3905ce0008cca82e3000465d416d80023b920b1c0011dd905760008ef282b700047774159800237d20a9c001170d05460008e08829f00046464141800233fa09ec0011c1d04ee0008b82826b00046f141318002333a097c0011e5504b60008eb8824f0004728411f800238fa08dc0011b9504560008e1e82270004727411180023932084c001192d03fe0008e4681f7000471440f980023aea07bc001199903d60008f2281e3000479440e3800230f2070c0011e11037e0008cc281b7000473f40d580023c1a067c0011a79032e0008f028183000475640bb8002306205cc001199102d60008cd08167000465640b1800239da057c0011d15029e0008e90814b0004651409d80023a2204ac0011bad020e0008d1e807f0004747403580023532006cdb30003003400b8001006a00fc6df40358d32000401a803f81ba00e201ac03f001a00d46c98a6509360034000803f013e00d41998dad01ce05d4053403f8d32000401f80b1010500fe00085f1007d020e0068001007e038c6c9403f801a33ba011c2bb22de008a01dc2cd296d003600080af00760004006806509563d7404e400d812a) (ReplayFast.packedGroup 6 0x24e5a7800c81234c5c006408f87f20032046c8fb0019022e964800c811307dc0064087a3020032042cf39001901a6034800c80cf019c006408185f6003203dc04301f101e617f800c80e3010c060406b80860aaa032c043054d0186068800c80b7076c006405381860032028c4d90019012e035800c808b42ac006403f8f6a50841dd402b80860a9c01580f68073070c0bb857f022100ce7b180d48057410c519401598560612008c73d0205003e31681b680030034000947101f1000600b81bb00021a5c0784001a77a485c008802b0a7217140f387790c2215242a28547007251c405f82a700022ad428c92c509ba079400b801517121b3423c800f00264d3c9bd862a80032b945608a8915c60e94099818f116622c447587fd101e49e43c6815500022b4c5738101081a3fd456d4011a8e200ac29c80390c221de490b81e70b8a011400880bf054e12bc55a8ae515822b8c570818f116622c4475880f154a0d9c1b48000802300e4a389217017e00ac29c852703ce1844962801709ba00cc5c480f708ea126c008804b006900460c3803f00220382025c0d503023d8a022d471005614ec29c81e50072079c30892c50ef2485c26e85c50a9e1c542a980bf054e011455a804b1846162c93484748097137485a404595822a245718ae10266063c45988b10ffa203c62d800115a60d9c7eb81488057079c308801709ba17b43b3804b008a01ac47d84991f1600ac2b5808b0cd500aea38801703ce184402288fb256201ac26e84991f32195401c9217054e4fb43ac804b258a156401581612156412c1dd812329bd011602581e70c2217b43b384dd0bd6162c00b92c5242e01449a78891003201a402287150ade197c25784710c5645b2028c1e70c224b1426e804b0bda1d9c2f5858b002e485c029816100a21c5485a405383ce184496284dd00964d9406b85ed0ece17ac2c4858b002e4ac490b947100720144389808b00a615a42928b890cd5014e07b849b01aa013c02c803523be03e2028d37b0ad615bc25784710469012e0f386110bda1d9c26e92c502c9011e56c8ad707aa2b7a022d2ab208100e626e8118805f00bc01c4007800e00f600686dd0069001e01e80f5001a136400380d4804744ac8bb849b0c5a084a003c04301f2005c0dd8043007203dc02c8575013200342fa81b5058a06bc83187d91ea64fac00380450046013c8dc91df093644ac0ad402380920b4411291030192008c0934045836a0b1483187dd0faa1f8441881af00b2027c2ca81c5008a013c012c2d1004a440a022c0270512083c03c8433029a085c062821c800f0264021803901ee0b1483187d927d6198c22b854d001a12e40bc93f9237e0114003403b893e20ea003c4bf01ee016416290630fb221bc01d8457004e02640a387e3001a1364071819501de001c02781df05a209442848a5c808b12e400691bf02f212fc021803901ee016416290630fb221bc01d8457004e02640a387e3018e440c0ca80ef009e001e16290630fba1fcc3f08851103e06bc1448353000e04fa021c261001900f626e800c806f00dc14d800d006e00cc06b86e322f2300201bcb9d001900ce02391a701ae0032017c0dd001900ae36486b880532dc405d40018002075a00dc01b01e100960638a34803f0b047f4401d8e9a4da2006c0010019004602c8e6f0fa61f6c8e58034800f16742818405080e10d40ea4001805e00040038017045a02dc86681c105a648c400982b7171a0c241c7801d0022161c06680fd025d0076169923100260adc05b8017171a0c241c782db0e360094a08903d09a600442c390c3003a03340e380bd017e1fa400d87d5016a07b499a40118c2a0b4c918801325de004466c8b988003013c0008035033a001e003817a80231b0c84d400b8a6e078a003c001006a08f43f8806500660b8401c81b5000e014c0a78011035a07e49908109036641dc052907705a64d54a1092030ce5001e032803305c2005c05b80370016001c00f400b806606d4160822d05a600dc0de80651eee1f9c01c8011038600a4005811b06a60d74044811e80170b040328f770fce206c17093212636053c005802a8053004401981b5045a0b4c01b80651eee1f9c0a881f90052011c085401f803e045201bc1b320ee00cc0328f770fce206c0408039036a005c05b82d32462023400e801328ce0aec91d8b8d22fe0c241bd835b006e07e4057816302a20b0414481e0806f01947bb87ed0fce134c04d8575006e02540ac82c10402468433c8acc806f06b49aa835d016100ce0da806509a604d40ff8011035a014c096857501f606cc0568f6b0fce0b4c046835d031100a60e1806503f2044c0b1911703420d743f3401f812a00447b080ae8023007c07c801101ca00a4231812480230394008401f802e06ec01b830b002e02dc00f8043007a00a400b8032808700f488b87e710ca00a401b830b002e02dc00f9198807b0c2c1014037861600e40148017007a04c406f805b0fe2053c0f98037056a042201bc8070102228c01b85010af603b40d08093165d00f62318ab50066466443193c1037500ce01681bb039203640ca402982b600a400b81bb005e011c88c80f9036a445c3f382d3011a010c0ca8bd7021500be00080348053056c10680f6803b06cc81e86d4800f0114003401183664bdc36a400180a2)))) (q (q (ReplayFast.packedGroup 5 0x7c2029c019010d006e02580510036021c54d4041800e16b2018c00502f50076014800580821854029807b006e06d401a800f058a0a14335804f003a056c002802a803b00c407880e3277a144c00e40538e9a012602180f0800b06a459087dd0fe61f543f0881f06a60a2403a8005027e11947374041800203d201cc2b700820af2017c273076e01cc035402d80e60192015c02f01ed0046a108010803f007c03d40298012088a011c08f08e5006e0288b6e802b01449c5400f80120652006c141001300a43f8800f005e03dc0049265252a3a6403880cf0196036c07f80270586008c0d287dd014100263f88035001e035401780f70036056c0e8802d005205ac007800d00a2012c004819b0112021c0da82db00f60b1405087e10fba20c43ea886702f6005404a831f086a10e421b802b00fa01fc02b805527ba1fe40dc88388057126c0f680910ae24ef429e8715008900560148009000206c401c819b02b600ac07580148057012402582fc802b00bc07b802d01421f647a98015024d002603d816b003604a41a4800f001a02b430c8009093602442b8853d0e2a1c4c02292c08013006c0ad800900ba00bc07b802d01461f843ee881f0faa017c0274009805205ac00d812906921fc40ad800f001a012445b815f001248f200dc02f0002005c029802b0035014e27c87f1001e066c090811d00a6033c0b68ab52825014e025810d00a500ae3f8802b00690026316800880a7012c02893988057003c0068029002e1fc427c807b277a00ac30c802f01ee05ac0008099004e017405187e10fc620c40bd81bb01ea056c2679025040218b4004809500a644c40824053805e019402981fb00b6057c0fe402b80f618640b582151d064ef401487f100b6057c0da802f001e00340428059058a08bc0154059819e02040454029805200bc09b4029a1de145c00b80ab037e02a400d400f801e056c94a80a6801f118c056816b08c6000423f801710ae00bc07b849f005a029c02480590c32029425785710ad21c542938143005212144388865001e11aa052c0a7015e1fc4000847f002e215c01780f7093e00b427c851d08d2218c4379415014a066c24f80b0814b1924119802f08c61fc430c816b00922ce42579071014a057c058d413006902be05381bf2482056c0578517015102be23180ad8002006a053c0a702b600bc07b807b0fe2013c8dc8034814f029c3f88034814f01ec01780f700b244ac027849b23bd029602d817c805309c4035400d80520032012c025001902760ee800c80130024006409b83be0032020c04100190086010800c8087010c0a2409781a6003204ac043017d) (ReplayFast.packedGroup 4 0x5441787db1642020c00640158016010c00b807b063e0b6c9978097011a00640338069057a412c32f9271157a04ba009c07b006200f4009804f20c61f844188015006e0074010800b005a410c51981f504120c7c52982db000e018200ac07b01c6004c011800b005a410c5264013806e00d4005807b0132005c018800f01ea06ec0ad81ab25ca15d422a8501022e1f843ec82bf05a220c492d90430209002e01e8017000a10cc005817b002300ac024861900f6038c00080f5277a003c0ad85750a0220ec01d806d093603543998091012614f43dd861900561c5401780452206410c00d400b808603c4002817b00aa186401580e30002027c0048433009e418c3ef8f81002a002c24d8023005601ec83187dd0faa410c019400b800a01ec0048e57208600b401f8063036a00a40088715007213e423a84770c72004c00582bb0cd2011a005c08100f20d2c1588393159652dc005817e807f0014014803909f211d423b8013056e0af4334917f0f6d00e6020949d0b5500560258051094e02740378015012614f401680390d824d8c7cc804500f2151c2a486c30eee00fa027c07b01c60afc1618bb50136013a02ac00f0056186400080e3013e06ac0da83db07da0154011c02301350156002807b0012410c016801115a22a5456a81c5000e)) (q (ReplayFast.packedGroup 2 0x1c0c0c98190800b0014005807b208600b40048037002600640188a97040e2b7400391ef007a013c59087e11062071418f818b05b6014c15e4019800a00dc0144017800a00dc00b8029001b004c10881fb040a01ec821802d00622a74003800c802f00dc00f81b4801b01ec821802d001200dc0da8565152a) (q (ReplayFast.packedGroup 1 0x28410281fb04161f843ee81b51062219c162800d004a0b4400a8a8500ee003c8cc815a800700240028643009a000c8c440058026006400280170e0e) (ReplayFast.packedGroup 0 0x40158037006a004c00c800301c600c403d80270022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34205 : (runProg 6 (evenMask 217) (s34205,get4 s34205 0) p34205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3954 := (m.poolC true [50] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5939 := (m.poolC false [51] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h56 h80 h85 h94 h102 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u54 := (R u118 Z2753 118)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 Z814 80),Z4604,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨Z1523,(R Z6525 u94 94),Z1523,Z1523⟩,⟨(R (R Z2458 u16 16) u44 44),Z7259,(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩⟩,⟨⟨(R Z167 u8 8),Z3690,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z990,(R Z4888 u8 8),Z990,Z990⟩,⟨Z1773,Z6742,Z1773,Z1773⟩,⟨(R u56 Z2815 56),Z7534,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨(R u85 Z1189 85),Z5491,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2135,Z6911,Z2135,Z2135⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7765 u52 52) u116 116),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z640,Z4236,Z640,Z640⟩,⟨(R u91 Z1383 91),Z6198,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),(R Z7087 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3270⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3508,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z852 u21 21),Z4692,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1584 91),Z6581,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2497 57),Z7314,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3742,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1032,Z5089,Z1032,Z1032⟩,⟨Z1825,Z6778,Z1825,Z1825⟩,⟨(R u57 Z2915 57),Z7643,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z503,(R Z4008 u8 8),Z503,Z503⟩,⟨Z1228,Z5751,Z1228,Z1228⟩,⟨Z2162,(R (R Z6955 u52 52) u116 116),Z2162,Z2162⟩,⟨(R u57 Z3118 57),(R Z7806 u104 104),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z678,Z4348,Z678,Z678⟩,⟨(R u27 Z1402 27),(R Z6262 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2345,Z7131,Z2345,Z2345⟩,Z3294⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3578,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z908,(R Z4767 u8 8),Z908,Z908⟩,⟨(R Z1631 u16 16),(R Z6624 u104 104),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R u118 Z2585 118),(R (R Z7358 u52 52) u116 116),(R u118 Z2585 118),(R u118 Z2585 118)⟩⟩,⟨⟨Z332,Z3784,Z332,Z332⟩,⟨Z1106,Z5198,Z1106,Z1106⟩,⟨(R u37 Z1959 37),Z6847,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2938 121),(R (R Z7674 u52 52) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4080,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6013 u52 52) u116 116),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z7004,Z2222,Z2222⟩,(R Z3184 u54 54)⟩,⟨⟨(R u80 Z712 80),Z4460,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1457,(R (R Z6387 u52 52) u116 116),Z1457,Z1457⟩,⟨(R Z2380 u102 102),(R (R Z7169 u52 52) u116 116),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3620,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z936,(R Z4826 u8 8),Z936,Z936⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6698 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2646,(R (R Z7393 u52 52) u116 116),Z2646,Z2646⟩⟩,⟨⟨(R u80 Z390 80),Z3839,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1158,Z5373,Z1158,Z1158⟩,⟨(R Z2009 u104 104),(R (R Z6879 u52 52) u116 116),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u57 Z2955 57),(R (R (R Z7728 u52 52) u94 94) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4156,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1357,Z6082,Z1357,Z1357⟩,⟨(R u108 Z2267 108),(R (R Z7033 u52 52) u116 116),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3241⟩,⟨⟨(R u80 Z755 80),Z4532,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1507,(R (R Z6479 u52 52) u116 116),Z1507,Z1507⟩,⟨Z2420,Z7229,Z2420,Z2420⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3445,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u80 Z819 80),Z4624,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u27 Z1554 27),Z6548,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2464,(R Z7267 u104 104),Z2464,Z2464⟩⟩,⟨⟨Z185,Z3697,Z185,Z185⟩,⟨Z1001,Z4942,Z1001,Z1001⟩,⟨Z1789,Z6752,Z1789,Z1789⟩,⟨Z2852,(R Z7540 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z471,Z3884,Z471,Z471⟩,⟨Z1199,Z5591,Z1199,Z1199⟩,⟨(R u108 Z2144 108),(R Z6921 u94 94),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z3052,(R Z7774 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z647,Z4256,Z647,Z647⟩,⟨(R u91 Z1388 91),Z6214,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),Z7108,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4724,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1591 91),(R (R Z6588 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2529 121),(R Z7335 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z285,Z3750,Z285,Z285⟩,⟨(R Z1039 u116 116),Z5115,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1848,Z6805,Z1848,Z1848⟩,⟨(R u57 Z2923 57),(R (R Z7648 u52 52) u116 116),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z508,(R Z4020 u8 8),Z508,Z508⟩,⟨Z1235,(R (R Z5939 u52 52) u116 116),Z1235,Z1235⟩,⟨Z2181,Z6976,Z2181,Z2181⟩,⟨(R u121 Z3138 121),(R (R (R Z7814 u52 52) u104 104) u116 116),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z688,Z4380,Z688,Z688⟩,⟨(R u91 Z1422 91),(R (R Z6277 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2353 u38 38),Z7136,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3302⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3593,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z920,(R Z4786 u8 8),Z920,Z920⟩,⟨(R u80 Z1642 80),(R (R Z6657 u52 52) u116 116),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2594,Z7364,Z2594,Z2594⟩⟩,⟨⟨Z345,Z3791,Z345,Z345⟩,⟨(R u85 Z1122 85),Z5320,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1969 37),(R Z6857 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2942 121),(R (R Z7683 u52 52) u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4104,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6026,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),(R Z7010 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u118 Z3195 118)⟩,⟨⟨Z735,Z4476,Z735,Z735⟩,⟨(R Z1473 u21 21),Z6457,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2388,Z7179,Z2388,Z2388⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z951 27),(R Z4838 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R Z1734 u38 38),Z6715,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u118 Z2797 118),(R Z7504 u104 104),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z402 u104 104),Z3859,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u85 Z1175 85),Z5383,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2074 57),Z6891,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2975 121),Z7739,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u80 Z603 80),Z4172,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u27 Z1365 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2271 108),Z7047,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3251⟩,⟨⟨(R u80 Z760 80),Z4552,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨Z1511,(R Z6493 u94 94),Z1511,Z1511⟩,⟨Z2429,(R (R Z7234 u52 52) u116 116),Z2429,Z2429⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3462,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z823 80),Z4652,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u27 Z1564 27),(R (R Z6556 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u80 Z2471 80),Z7278,(R u80 Z2471 80),(R u80 Z2471 80)⟩⟩,⟨⟨Z190,Z3712,Z190,Z190⟩,⟨(R Z1013 u52 52),Z5072,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1812,(R (R Z6760 u52 52) u116 116),Z1812,Z1812⟩,⟨(R (R Z2856 u117 117) u120 120),(R Z7545 u104 104),(R (R Z2856 u117 117) u120 120),(R (R Z2856 u117 117) u120 120)⟩⟩,⟨⟨Z478,(R Z3980 u8 8),Z478,Z478⟩,⟨(R u56 Z1205 56),Z5636,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2152,Z6926,Z2152,Z2152⟩,⟨(R (R Z3077 u44 44) u52 52),Z7785,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R Z665 u69 69),Z4308,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1392 91),(R (R Z6220 u52 52) u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2322 101),Z7113,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3550,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R Z4744 u8 8),Z887,Z887⟩,⟨(R u91 Z1598 91),(R Z6608 u104 104),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2561,Z7341,Z2561,Z2561⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3758,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨(R u85 Z1070 85),Z5127,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1879 37),(R (R Z6825 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u57 Z2928 57),Z7655,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u27 Z515 27),(R Z4032 u8 8),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1244,Z5965,Z1244,Z1244⟩,⟨(R Z2195 u44 44),(R Z6982 u94 94),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R Z3155 u117 117),(R (R Z7839 u52 52) u116 116),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u80 Z698 80),Z4420,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u91 Z1426 91),(R Z6357 u94 94),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2361,(R Z7146 u104 104),Z2361,Z2361⟩,(R Z3311 u120 120)⟩⟩,⟨⟨⟨Z88,Z3603,Z88,Z88⟩,⟨Z927,(R Z4791 u8 8),Z927,Z927⟩,⟨(R u80 Z1652 80),Z6665,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R Z2619 u52 52),(R (R (R Z7373 u52 52) u104 104) u116 116),(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R Z350 u69 69),Z3809,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5340,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u37 Z1973 37),(R Z6862 u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),(R Z7695 u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z579,Z4124,Z579,Z579⟩,⟨Z1307,Z6053,Z1307,Z1307⟩,⟨(R u108 Z2258 108),(R Z7015 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z745 u16 16),Z4496,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u85 Z1493 85),Z6470,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2401,Z7203,Z2401,Z2401⟩,Z3351⟩⟩,⟨⟨⟨Z139,Z3644,Z139,Z139⟩,⟨(R u91 Z970 91),(R Z4856 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1752,Z6725,Z1752,Z1752⟩,⟨(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R Z7513 u94 94),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2803 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z417 1),Z3863,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1180,Z5432,Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z6899,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2979 121),(R Z7746 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4200,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u27 Z1372 27),(R (R Z6153 u52 52) u116 116),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2275 108),Z7056,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3259⟩,⟨⟨Z776,Z4568,Z776,Z776⟩,⟨Z1515,(R Z6497 u94 94),Z1515,Z1515⟩,⟨Z2433,(R Z7246 u94 94),Z2433,Z2433⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3479,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z827 80),Z4672,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R u27 Z1571 27),(R Z6572 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 (R u80 Z2480 80) 108),(R (R Z7283 u52 52) u116 116),(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3719,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1021,Z5078,Z1021,Z1021⟩,⟨Z1817,Z6773,Z1817,Z1817⟩,⟨(R u56 Z2869 56),(R (R Z7562 u52 52) u116 116),(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z484,(R Z3992 u8 8),Z484,Z484⟩,⟨(R u56 Z1214 56),Z5691,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u108 Z2157 108),Z6947,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨Z3105,(R (R Z7793 u52 52) u116 116),Z3105,Z3105⟩⟩,⟨⟨(R Z670 u69 69),Z4332,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1398 27),Z6245,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2332,(R Z7122 u94 94),Z2332,Z2332⟩,Z3283⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z901,(R Z4759 u8 8),Z901,Z901⟩,⟨Z1621,(R (R (R Z6614 u52 52) u104 104) u116 116),Z1621,Z1621⟩,⟨(R u118 Z2573 118),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u118 Z2573 118),(R u118 Z2573 118)⟩⟩,⟨⟨(R Z322 u8 8),Z3764,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5175,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R u101 Z1895 101),(R Z6837 u94 94),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u121 Z2932 121),(R Z7662 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4052,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1251 u120 120),Z5994,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u108 Z2201 108),(R Z6993 u104 104),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R Z3179 u54 54)⟩,⟨⟨Z704,Z4436,Z704,Z704⟩,⟨(R u91 Z1430 91),Z6377,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2374,Z7161,Z2374,Z2374⟩,(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3614,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z932,(R Z4801 u8 8),Z932,Z932⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6685,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2641 u116 116),(R (R Z7384 u52 52) u116 116),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z382,Z3829,Z382,Z382⟩,⟨(R u118 Z1140 118),Z5361,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u101 Z1997 101),Z6873,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2951 57),(R (R (R (R Z7708 u52 52) u94 94) u104 104) u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4144,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1347,Z6066,Z1347,Z1347⟩,⟨(R u108 Z2263 108),Z7026,(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3234⟩,⟨⟨(R u80 Z751 80),Z4516,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1503,Z6474,Z1503,Z1503⟩,⟨Z2411,Z7209,Z2411,Z2411⟩,Z3372⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3661,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u91 Z979 91),(R Z4863 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1761 u102 102),Z6730,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u56 Z2808 56),(R (R Z7527 u52 52) u116 116),(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,Z5443,Z1184,Z1184⟩,⟨Z2117,(R Z6906 u94 94),Z2117,Z2117⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7759 u52 52) u116 116),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z618,Z4220,Z618,Z618⟩,⟨(R u91 Z1379 91),Z6177,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2284 37),Z7066,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3264⟩,⟨⟨(R u80 Z810 80),Z4588,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1519,(R (R (R Z6517 u52 52) u94 94) u116 116),Z1519,Z1519⟩,⟨Z2438,(R (R Z7253 u52 52) u116 116),Z2438,Z2438⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3439,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 Z815 80),Z4612,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨Z1524,Z6536,Z1524,Z1524⟩,⟨(R (R Z2460 u16 16) u44 44),(R (R Z7261 u52 52) u116 116),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩⟩,⟨⟨Z177,Z3691,Z177,Z177⟩,⟨Z992,(R Z4902 u8 8),Z992,Z992⟩,⟨Z1786,(R (R Z6744 u52 52) u116 116),Z1786,Z1786⟩,⟨Z2819,(R (R Z7535 u52 52) u116 116),Z2819,Z2819⟩⟩,⟨⟨Z460,Z3880,Z460,Z460⟩,⟨(R u85 Z1190 85),Z5493,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2136,(R (R Z6913 u52 52) u116 116),Z2136,Z2136⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7770 u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z642,Z4244,Z642,Z642⟩,⟨(R u91 Z1384 91),(R Z6201 u104 104),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),Z7089,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3271⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3509,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z859 65),Z4700,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1585 91),(R (R Z6585 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2499 57),(R (R Z7316 u52 52) u116 116),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3743,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1036,Z5090,Z1036,Z1036⟩,⟨Z1831,(R Z6798 u104 104),Z1831,Z1831⟩,⟨(R u57 Z2917 57),(R Z7644 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z504,(R Z4009 u8 8),Z504,Z504⟩,⟨Z1229,Z5851,Z1229,Z1229⟩,⟨Z2163,Z6972,Z2163,Z2163⟩,⟨(R u57 Z3123 57),(R (R (R Z7808 u52 52) u104 104) u116 116),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z679,Z4360,Z679,Z679⟩,⟨(R u27 Z1403 27),(R Z6264 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z7132,Z2348,Z2348⟩,Z3296⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3579,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z909,(R Z4771 u8 8),Z909,Z909⟩,⟨(R Z1632 u16 16),(R Z6625 u104 104),(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u118 Z2586 118),Z7360,(R u118 Z2586 118),(R u118 Z2586 118)⟩⟩,⟨⟨Z334,Z3786,Z334,Z334⟩,⟨Z1107,Z5209,Z1107,Z1107⟩,⟨(R u37 Z1960 37),(R Z6848 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2939 121),Z7676,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4084,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6014 u52 52) u116 116),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2250 108),(R (R Z7005 u52 52) u116 116),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u118 Z3186 118)⟩,⟨⟨Z715,Z4464,Z715,Z715⟩,⟨(R Z1469 u21 21),(R (R Z6388 u52 52) u116 116),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2381 u102 102),Z7176,(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3632,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z938 27),(R Z4827 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1712,(R (R Z6700 u52 52) u116 116),Z1712,Z1712⟩,⟨(R u37 Z2712 37),(R (R Z7394 u52 52) u116 116),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z391,Z3841,Z391,Z391⟩,⟨Z1167,Z5375,Z1167,Z1167⟩,⟨(R u56 Z2028 56),(R (R Z6880 u52 52) u116 116),(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨(R u57 Z2956 57),(R (R (R Z7729 u52 52) u94 94) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u80 Z596 80),Z4160,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1358 u94 94),(R (R Z6085 u52 52) u116 116),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u108 Z2268 108),Z7041,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3245⟩,⟨⟨(R u80 Z757 80),Z4536,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1508,(R (R Z6480 u52 52) u116 116),Z1508,Z1508⟩,⟨Z2424,(R Z7230 u104 104),Z2424,Z2424⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3446,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z820 80),Z4632,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R u27 Z1558 27),Z6552,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u80 Z2465 80),(R (R (R Z7268 u52 52) u104 104) u116 116),(R u80 Z2465 80),(R u80 Z2465 80)⟩⟩,⟨⟨Z186,Z3706,Z186,Z186⟩,⟨Z1003,Z4988,Z1003,Z1003⟩,⟨Z1791,(R Z6753 u94 94),Z1791,Z1791⟩,⟨(R (R Z2853 u117 117) u120 120),(R Z7541 u104 104),(R (R Z2853 u117 117) u120 120),(R (R Z2853 u117 117) u120 120)⟩⟩,⟨⟨Z472,Z3954,Z472,Z472⟩,⟨Z1201,Z5601,Z1201,Z1201⟩,⟨(R u108 Z2145 108),Z6922,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R (R Z3073 u44 44) u52 52),(R Z7775 u104 104),(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z654,Z4264,Z654,Z654⟩,⟨(R u91 Z1389 91),(R (R Z6217 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),Z7109,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3539,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4728,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1592 91),Z6598,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2537 u117 117),Z7337,(R Z2537 u117 117),(R Z2537 u117 117)⟩⟩,⟨⟨Z287,Z3752,Z287,Z287⟩,⟨(R Z1040 u116 116),Z5116,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u108 Z1853 108),Z6820,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2924 57),Z7650,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z509,(R Z4023 u8 8),Z509,Z509⟩,⟨Z1238,Z5954,Z1238,Z1238⟩,⟨Z2188,Z6977,Z2188,Z2188⟩,⟨(R u121 Z3143 121),(R Z7817 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z689,Z4384,Z689,Z689⟩,⟨(R u91 Z1423 91),(R (R Z6278 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2354 u38 38),Z7139,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R Z4787 u8 8),Z922,Z922⟩,⟨(R u80 Z1649 80),(R (R Z6658 u52 52) u116 116),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2606,(R (R Z7366 u52 52) u116 116),Z2606,Z2606⟩⟩,⟨⟨(R Z347 u69 69),Z3792,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1124 85),Z5325,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1970 37),(R Z6858 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2943 121),(R (R Z7684 u52 52) u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z560,Z4112,Z560,Z560⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6028,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2254 108),(R Z7011 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3196⟩,⟨⟨Z739,Z4480,Z739,Z739⟩,⟨(R u85 Z1487 85),Z6458,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2389,(R Z7180 u104 104),Z2389,Z2389⟩,Z3340⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z954 27),(R Z4839 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1735 u38 38),(R Z6720 u94 94),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),Z7506,(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2800 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R u85 Z1176 85),Z5388,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u57 Z2076 57),Z6892,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2976 121),Z7740,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4180,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨(R u27 Z1367 27),Z6094,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u108 Z2272 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3252⟩,⟨⟨Z765,Z4556,Z765,Z765⟩,⟨Z1512,(R Z6494 u94 94),Z1512,Z1512⟩,⟨Z2430,(R Z7238 u94 94),Z2430,Z2430⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3463,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z824 80),Z4656,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨(R u27 Z1565 27),Z6564,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u108 Z2473 108),(R (R Z7279 u52 52) u116 116),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z191,Z3715,Z191,Z191⟩,⟨(R Z1014 u52 52),Z5074,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1813,(R Z6768 u94 94),Z1813,Z1813⟩,⟨(R Z2858 u117 117),(R (R Z7553 u52 52) u116 116),(R Z2858 u117 117),(R Z2858 u117 117)⟩⟩,⟨⟨Z480,(R Z3984 u8 8),Z480,Z480⟩,⟨Z1206,Z5637,Z1206,Z1206⟩,⟨(R u108 Z2154 108),Z6927,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u108 Z3090 108),(R (R Z7787 u52 52) u116 116),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z666 u69 69),Z4320,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1393 91),Z6225,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2325,(R (R Z7114 u52 52) u116 116),Z2325,Z2325⟩,(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z894,(R Z4752 u8 8),Z894,Z894⟩,⟨Z1606,(R Z6609 u104 104),Z1606,Z1606⟩,⟨(R (R Z2562 u52 52) u54 54),(R Z7343 u94 94),(R (R Z2562 u52 52) u54 54),(R (R Z2562 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z3760,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u85 Z1073 85),Z5154,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1882 37),Z6827,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u57 Z2929 57),(R (R Z7656 u52 52) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4040 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1248,(R Z5985 u94 94),Z1248,Z1248⟩,⟨(R u108 Z2197 108),(R Z6983 u94 94),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z3158,(R (R Z7844 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u80 Z699 80),Z4424,(R u80 Z699 80),(R u80 Z699 80)⟩,⟨(R u91 Z1427 91),(R Z6358 u94 94),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2362,(R (R (R Z7148 u52 52) u104 104) u116 116),Z2362,Z2362⟩,(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3604,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z929,(R Z4792 u8 8),Z929,Z929⟩,⟨(R Z1654 u94 94),(R (R Z6674 u52 52) u116 116),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2632,(R Z7375 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R Z352 u69 69),Z3823,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5342,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u37 Z1974 37),Z6869,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2948 57),(R Z7699 u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4128,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1324,Z6054,Z1324,Z1324⟩,⟨(R u108 Z2259 108),Z7022,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3211⟩,⟨⟨(R Z746 u16 16),Z4504,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1496 u94 94),Z6471,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2403,Z7205,Z2403,Z2403⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3645,Z141,Z141⟩,⟨(R u91 Z971 91),(R Z4857 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1754,Z6726,Z1754,Z1754⟩,⟨(R u118 (R (R Z2804 u102 102) u117 117) 118),(R Z7516 u94 94),(R u118 (R (R Z2804 u102 102) u117 117) 118),(R u118 (R (R Z2804 u102 102) u117 117) 118)⟩⟩,⟨⟨Z429,Z3864,Z429,Z429⟩,⟨Z1181,Z5436,Z1181,Z1181⟩,⟨(R u121 Z2102 121),Z6900,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2980 121),(R Z7747 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u80 Z608 80),Z4204,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u27 Z1376 27),(R (R Z6154 u52 52) u116 116),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2276,Z7058,Z2276,Z2276⟩,Z3260⟩,⟨⟨(R u80 Z805 80),Z4572,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1516,(R Z6498 u94 94),Z1516,Z1516⟩,⟨Z2434,Z7248,Z2434,Z2434⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z828 80),Z4676,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u27 Z1572 27),Z6577,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2488,(R (R Z7288 u52 52) u116 116),Z2488,Z2488⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3721,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1026,Z5079,Z1026,Z1026⟩,⟨Z1818,Z6774,Z1818,Z1818⟩,⟨(R u56 Z2879 56),(R (R Z7563 u52 52) u116 116),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨Z485,(R Z3996 u8 8),Z485,Z485⟩,⟨(R u56 Z1216 56),Z5735,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u108 Z2158 108),(R Z6948 u94 94),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u57 Z3106 57),Z7796,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z671,Z4336,Z671,Z671⟩,⟨(R u27 Z1399 27),(R Z6249 u94 94),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2333,(R (R (R Z7124 u52 52) u94 94) u116 116),Z2333,Z2333⟩,(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z904,(R Z4761 u8 8),Z904,Z904⟩,⟨Z1628,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1628,Z1628⟩,⟨(R u118 Z2574 118),(R Z7351 u94 94),(R u118 Z2574 118),(R u118 Z2574 118)⟩⟩,⟨⟨(R Z323 u8 8),Z3775,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5177,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u101 Z1898 101),(R Z6840 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2933 121),(R (R (R Z7663 u52 52) u104 104) u116 116),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4060,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1252 u120 120),(R Z5997 u104 104),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u108 Z2203 108),(R (R Z6997 u52 52) u116 116),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3180 u54 54)⟩,⟨⟨Z706,Z4444,Z706,Z706⟩,⟨Z1446,Z6381,Z1446,Z1446⟩,⟨(R Z2376 u102 102),(R (R Z7163 u52 52) u116 116),(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z933,(R Z4802 u8 8),Z933,Z933⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6693 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2642 u116 116),Z7386,(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u80 Z384 80),Z3830,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1148,Z5363,Z1148,Z1148⟩,⟨(R u101 Z1998 101),(R (R Z6874 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2952 57),(R (R (R Z7719 u52 52) u94 94) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4147,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1354 u94 94),(R Z6070 u104 104),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u108 Z2264 108),(R (R Z7027 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3236⟩,⟨⟨(R u80 Z752 80),Z4520,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1504,Z6475,Z1504,Z1504⟩,⟨Z2414,(R (R Z7211 u52 52) u116 116),Z2414,Z2414⟩,Z3373⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3663,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u91 Z980 91),(R Z4865 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1762,Z6736,Z1762,Z1762⟩,⟨(R u56 Z2810 56),Z7529,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3874,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1186 85),Z5452,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2122,Z6907,Z2122,Z2122⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7761,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z621,Z4224,Z621,Z621⟩,⟨(R u91 Z1380 91),Z6178,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2285 37),Z7067,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u80 Z811 80),Z4592,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1520,(R (R (R Z6518 u52 52) u94 94) u116 116),Z1520,Z1520⟩,⟨Z2443,Z7255,Z2443,Z2443⟩,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 Z817 80),Z4616,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1525,(R Z6538 u104 104),Z1525,Z1525⟩,⟨(R (R Z2461 u16 16) u44 44),Z7264,(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩⟩,⟨⟨Z180,Z3692,Z180,Z180⟩,⟨Z995,Z4906,Z995,Z995⟩,⟨Z1787,Z6746,Z1787,Z1787⟩,⟨Z2824,Z7537,Z2824,Z2824⟩⟩,⟨⟨Z463,Z3881,Z463,Z463⟩,⟨Z1193,Z5507,Z1193,Z1193⟩,⟨(R Z2140 u44 44),Z6916,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7771 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z643,Z4248,Z643,Z643⟩,⟨(R u91 Z1385 91),(R Z6202 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),(R (R Z7091 u52 52) u116 116),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u56 Z3272 56)⟩⟩,⟨⟨⟨Z35,Z3512,Z35,Z35⟩,⟨(R u85 (R u65 Z862 65) 85),Z4704,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1586 91),(R (R Z6586 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u57 Z2506 57),Z7333,(R u57 Z2506 57),(R u57 Z2506 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3746,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1037 u116 116),Z5091,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6801,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u57 Z2918 57),Z7646,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z506,(R Z4012 u8 8),Z506,Z506⟩,⟨Z1232,Z5852,Z1232,Z1232⟩,⟨Z2168,Z6973,Z2168,Z2168⟩,⟨(R u121 Z3132 121),(R Z7810 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z680,Z4364,Z680,Z680⟩,⟨(R u27 Z1404 27),Z6269,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2350 u38 38),(R (R Z7133 u52 52) u116 116),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3297⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z911,(R Z4784 u8 8),Z911,Z911⟩,⟨(R u80 Z1640 80),(R Z6627 u104 104),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2587,Z7361,Z2587,Z2587⟩⟩,⟨⟨Z335,Z3787,Z335,Z335⟩,⟨Z1109,Z5314,Z1109,Z1109⟩,⟨(R u37 Z1961 37),(R (R Z6852 u52 52) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2940 121),(R (R Z7678 u52 52) u116 116),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4088,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6015 u52 52) u116 116),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2251 108),Z7007,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3187⟩,⟨⟨(R Z722 u94 94),Z4468,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1470,(R Z6449 u94 94),Z1470,Z1470⟩,⟨Z2382,(R Z7177 u94 94),Z2382,Z2382⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3633,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z941 27),(R Z4828 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1726,Z6713,Z1726,Z1726⟩,⟨(R u37 Z2714 37),Z7502,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u80 Z393 80),Z3854,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1168,Z5379,Z1168,Z1168⟩,⟨(R (R Z2033 u8 8) u38 38),Z6883,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2973 121),(R Z7733 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4164,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨(R u27 Z1362 27),(R (R Z6086 u52 52) u116 116),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u108 Z2269 108),Z7043,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3246⟩,⟨⟨(R u80 Z758 80),Z4544,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1509,Z6487,Z1509,Z1509⟩,⟨Z2425,Z7232,Z2425,Z2425⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3449,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z821 80),Z4644,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨(R u27 Z1559 27),(R (R Z6553 u52 52) u116 116),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 Z2467 108),(R Z7270 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z188,Z3707,Z188,Z188⟩,⟨Z1006,Z5065,Z1006,Z1006⟩,⟨Z1796,(R Z6756 u104 104),Z1796,Z1796⟩,⟨(R (R Z2854 u117 117) u120 120),(R (R (R Z7542 u52 52) u104 104) u116 116),(R (R Z2854 u117 117) u120 120),(R (R Z2854 u117 117) u120 120)⟩⟩,⟨⟨Z475,(R Z3976 u8 8),Z475,Z475⟩,⟨Z1202,Z5607,Z1202,Z1202⟩,⟨(R u108 Z2147 108),Z6923,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z3074 u52 52),Z7782,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z660,Z4276,Z660,Z660⟩,⟨(R u91 Z1390 91),(R (R Z6218 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),(R Z7110 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3276⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z883,Z4732,Z883,Z883⟩,⟨(R u91 Z1596 91),(R Z6605 u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2541,Z7338,Z2541,Z2541⟩⟩,⟨⟨(R Z294 u69 69),Z3756,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1041 u116 116),Z5117,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u108 Z1859 108),(R Z6821 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z2925 57),(R Z7652 u104 104),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z510,(R Z4024 u8 8),Z510,Z510⟩,⟨Z1239,Z5956,Z1239,Z1239⟩,⟨(R Z2193 u44 44),(R (R Z6978 u52 52) u116 116),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z3144 121),(R (R Z7833 u52 52) u116 116),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z690,Z4392,Z690,Z690⟩,⟨(R u91 Z1424 91),Z6289,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2355 u38 38),(R (R Z7141 u52 52) u116 116),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3306⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3598,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z924,(R Z4788 u8 8),Z924,Z924⟩,⟨Z1650,(R (R Z6659 u52 52) u116 116),Z1650,Z1650⟩,⟨Z2613,(R Z7371 u104 104),Z2613,Z2613⟩⟩,⟨⟨(R Z348 u69 69),Z3801,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5326,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u37 Z1971 37),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2945 121),(R Z7688 u94 94),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6034,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2255 108),(R (R (R Z7012 u52 52) u104 104) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u118 Z3198 118)⟩,⟨⟨Z742,Z4488,Z742,Z742⟩,⟨(R u85 Z1488 85),Z6459,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2392,Z7182,Z2392,Z2392⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3641,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z964 91),(R Z4849 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1736,Z6722,Z1736,Z1736⟩,⟨(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R Z7508 u52 52) u116 116),(R (R u118 (R Z2801 u117 117) 118) u120 120),(R (R u118 (R Z2801 u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u85 Z1177 85),Z5401,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u57 Z2080 57),(R Z6893 u104 104),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2977 121),(R Z7743 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z605,Z4184,Z605,Z605⟩,⟨(R u27 Z1368 27),Z6098,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2273 108),Z7051,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3257⟩,⟨⟨Z768,Z4560,Z768,Z768⟩,⟨Z1513,(R Z6495 u94 94),Z1513,Z1513⟩,⟨Z2431,(R Z7242 u94 94),Z2431,Z2431⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3465,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z825 80),Z4664,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨(R u27 Z1566 27),Z6568,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z7281,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩⟩,⟨⟨Z192,Z3716,Z192,Z192⟩,⟨Z1016,Z5075,Z1016,Z1016⟩,⟨Z1814,Z6770,Z1814,Z1814⟩,⟨(R u56 Z2867 56),Z7555,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z481,(R Z3987 u8 8),Z481,Z481⟩,⟨(R u56 Z1208 56),Z5651,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u108 Z2155 108),(R (R Z6928 u52 52) u116 116),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u108 Z3097 108),Z7789,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z668 u69 69),Z4324,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z6229,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2329,Z7116,Z2329,Z2329⟩,(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3564,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z896,(R Z4753 u8 8),Z896,Z896⟩,⟨Z1608,(R Z6612 u104 104),Z1608,Z1608⟩,⟨(R (R Z2563 u52 52) u54 54),(R Z7344 u94 94),(R (R Z2563 u52 52) u54 54),(R (R Z2563 u52 52) u54 54)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3762,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5165,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6833 u94 94),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2930 121),Z7658,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4044 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1249 u120 120),(R Z5988 u94 94),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u108 Z2198 108),(R Z6986 u94 94),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z3174,(R (R Z7845 u52 52) u116 116),Z3174,Z3174⟩⟩,⟨⟨(R u80 Z701 80),Z4428,(R u80 Z701 80),(R u80 Z701 80)⟩,⟨(R u91 Z1428 91),Z6366,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2365,(R Z7151 u104 104),Z2365,Z2365⟩,Z3313⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3608,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z930,(R Z4793 u8 8),Z930,Z930⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6676 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2636,(R Z7376 u104 104),Z2636,Z2636⟩⟩,⟨⟨Z380,Z3826,Z380,Z380⟩,⟨(R u118 Z1134 118),Z5345,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u101 Z1995 101),(R (R Z6870 u52 52) u116 116),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2949 57),(R (R (R Z7701 u52 52) u94 94) u116 116),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4132,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1329,Z6055,Z1329,Z1329⟩,⟨(R u108 Z2260 108),(R (R Z7023 u52 52) u116 116),(R u108 Z2260 108),(R u108 Z2260 108)⟩,Z3219⟩,⟨⟨(R Z747 u16 16),Z4508,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1501,Z6472,Z1501,Z1501⟩,⟨Z2404,Z7206,Z2404,Z2404⟩,Z3353⟩⟩,⟨⟨⟨Z149,Z3651,Z149,Z149⟩,⟨(R u91 Z973 91),(R Z4858 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1759 u102 102),(R (R Z6727 u52 52) u116 116),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2806,(R (R (R Z7518 u52 52) u94 94) u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨(R u121 Z2106 121),Z6901,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2981 121),(R (R Z7755 u52 52) u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4212,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R u27 Z1377 27),(R (R Z6156 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2278 37),(R Z7060 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3262⟩,⟨⟨(R u80 Z806 80),Z4580,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1517,(R Z6509 u94 94),Z1517,Z1517⟩,⟨Z2435,(R Z7249 u104 104),Z2435,Z2435⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3491,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z829 80),Z4684,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1577,Z6578,Z1577,Z1577⟩,⟨(R u57 Z2490 57),(R (R Z7289 u52 52) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3722,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1027,Z5081,Z1027,Z1027⟩,⟨Z1819,(R (R Z6775 u52 52) u116 116),Z1819,Z1819⟩,⟨(R u56 (R (R Z2880 u52 52) u54 54) 56),(R Z7633 u94 94),(R u56 (R (R Z2880 u52 52) u54 54) 56),(R u56 (R (R Z2880 u52 52) u54 54) 56)⟩⟩,⟨⟨Z492,(R Z4000 u8 8),Z492,Z492⟩,⟨(R u56 Z1219 56),Z5736,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u108 Z2159 108),Z6949,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z3110 57),(R Z7803 u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z676,Z4340,Z676,Z676⟩,⟨(R u27 Z1400 27),Z6257,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2341,(R Z7126 u94 94),Z2341,Z2341⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z905,(R Z4762 u8 8),Z905,Z905⟩,⟨(R Z1629 u16 16),(R (R (R Z6616 u52 52) u104 104) u116 116),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2577,Z7353,Z2577,Z2577⟩⟩,⟨⟨(R Z324 u8 8),Z3776,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5186,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),Z6842,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u117 117)⟩,⟨(R u121 Z2934 121),(R Z7665 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4064,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1253 u120 120),Z6005,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u108 Z2205 108),(R Z7001 u104 104),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3181⟩,⟨⟨(R u80 Z708 80),Z4448,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1447,(R (R Z6385 u52 52) u116 116),Z1447,Z1447⟩,⟨(R Z2377 u102 102),Z7165,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3317⟩⟩,⟨⟨⟨Z113,Z3616,Z113,Z113⟩,⟨Z934,(R Z4803 u8 8),Z934,Z934⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6694 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2644 u116 116),(R (R Z7388 u52 52) u116 116),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z385,Z3833,Z385,Z385⟩,⟨Z1154,Z5366,Z1154,Z1154⟩,⟨(R u101 Z1999 101),Z6876,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2953 57),(R Z7721 u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z592 80),Z4148,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R Z1355 u94 94),(R Z6072 u104 104),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u108 Z2265 108),Z7029,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3239⟩,⟨⟨(R u80 Z753 80),Z4524,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨Z1505,(R (R Z6477 u52 52) u116 116),Z1505,Z1505⟩,⟨Z2416,Z7213,Z2416,Z2416⟩,Z3375⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3670,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u91 Z982 91),(R Z4867 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1763 u102 102),(R Z6737 u94 94),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2811 56),Z7530,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R u65 Z450 65),Z3875,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1187 85),Z5462,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2124,Z6908,Z2124,Z2124⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7762,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z630,Z4228,Z630,Z630⟩,⟨(R u91 Z1381 91),Z6185,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2290 37),Z7083,(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3267⟩,⟨⟨(R u80 Z812 80),Z4596,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1521,(R (R (R Z6519 u52 52) u94 94) u116 116),Z1521,Z1521⟩,⟨Z2449,Z7256,Z2449,Z2449⟩,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3443,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u80 Z818 80),Z4620,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1526,(R Z6540 u104 104),Z1526,Z1526⟩,⟨(R u108 Z2462 108),(R Z7266 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨Z184,Z3696,Z184,Z184⟩,⟨Z1000,Z4922,Z1000,Z1000⟩,⟨Z1788,Z6747,Z1788,Z1788⟩,⟨Z2850,Z7538,Z2850,Z2850⟩⟩,⟨⟨Z466,Z3883,Z466,Z466⟩,⟨Z1194,Z5587,Z1194,Z1194⟩,⟨(R Z2141 u44 44),Z6920,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7772 u52 52) u104 104) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z644,Z4252,Z644,Z644⟩,⟨(R u91 Z1387 91),(R Z6203 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z7094,(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3514,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z866 65),Z4708,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1590 91),(R (R Z6587 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2516 121),Z7334,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3749,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1038 u116 116),Z5104,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1846 108),(R (R Z6802 u52 52) u116 116),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2921 57),Z7647,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z507,(R Z4016 u8 8),Z507,Z507⟩,⟨Z1233,Z5918,Z1233,Z1233⟩,⟨Z2170,(R Z6974 u104 104),Z2170,Z2170⟩,⟨(R u121 Z3137 121),(R (R (R Z7813 u52 52) u104 104) u116 116),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z681,Z4372,Z681,Z681⟩,⟨(R u91 Z1421 91),Z6273,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2351 u38 38),Z7135,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3591,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z918,(R Z4785 u8 8),Z918,Z918⟩,⟨Z1641,Z6653,Z1641,Z1641⟩,⟨(R Z2591 u116 116),(R Z7362 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z336,Z3789,Z336,Z336⟩,⟨Z1112,Z5317,Z1112,Z1112⟩,⟨(R u37 Z1962 37),Z6855,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2941 121),Z7680,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4100,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6016 u52 52) u116 116),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z7008,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u118 Z3192 118)⟩,⟨⟨Z724,Z4472,Z724,Z724⟩,⟨(R Z1472 u21 21),(R Z6450 u94 94),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2383,Z7178,Z2383,Z2383⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3635,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u27 Z945 27),(R Z4831 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1733 u38 38),Z6714,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R (R Z2722 u21 21) u54 54),Z7503,(R (R Z2722 u21 21) u54 54),(R (R Z2722 u21 21) u54 54)⟩⟩,⟨⟨(R u80 Z396 80),Z3858,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R Z1170 u21 21),Z5380,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u57 Z2067 57),Z6889,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2974 121),(R (R Z7737 u52 52) u116 116),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u80 Z602 80),Z4168,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u27 Z1363 27),(R (R Z6087 u52 52) u116 116),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2270 108),(R Z7045 u104 104),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3247⟩,⟨⟨(R u80 Z759 80),Z4548,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1510,Z6490,Z1510,Z1510⟩,⟨Z2428,Z7233,Z2428,Z2428⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z822 80),Z4648,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u27 Z1560 27),(R (R Z6554 u52 52) u116 116),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 (R u80 Z2468 80) 108),(R Z7271 u104 104),(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩⟩,⟨⟨Z189,Z3708,Z189,Z189⟩,⟨(R Z1011 u52 52),Z5066,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1799,Z6758,Z1799,Z1799⟩,⟨(R (R Z2855 u117 117) u120 120),(R Z7544 u104 104),(R (R Z2855 u117 117) u120 120),(R (R Z2855 u117 117) u120 120)⟩⟩,⟨⟨Z477,(R Z3979 u8 8),Z477,Z477⟩,⟨Z1203,Z5635,Z1203,Z1203⟩,⟨Z2150,(R Z6924 u104 104),Z2150,Z2150⟩,⟨(R (R Z3076 u44 44) u52 52),(R (R Z7783 u52 52) u116 116),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z663,Z4304,Z663,Z663⟩,⟨(R u91 Z1391 91),(R (R Z6219 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2320 101),Z7112,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3277⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z884,(R Z4741 u8 8),Z884,Z884⟩,⟨(R u91 Z1597 91),(R Z6606 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2551,(R (R Z7339 u52 52) u116 116),Z2551,Z2551⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z3757,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u85 Z1069 85),Z5126,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6823,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2926 57),Z7654,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z511,(R Z4028 u8 8),Z511,Z511⟩,⟨Z1241,Z5961,Z1241,Z1241⟩,⟨(R Z2194 u44 44),Z6980,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z3150 121),(R (R Z7838 u52 52) u116 116),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z691,Z4404,Z691,Z691⟩,⟨(R u91 Z1425 91),Z6355,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2358,Z7144,Z2358,Z2358⟩,Z3309⟩⟩,⟨⟨⟨Z87,Z3602,Z87,Z87⟩,⟨Z925,(R Z4789 u8 8),Z925,Z925⟩,⟨(R u80 Z1651 80),(R (R Z6660 u52 52) u116 116),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R Z2616 u52 52),(R Z7372 u104 104),(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨(R Z349 u69 69),Z3805,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1127 85),Z5333,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u37 Z1972 37),(R Z6861 u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2946,(R (R (R Z7693 u52 52) u94 94) u116 116),Z2946,Z2946⟩⟩,⟨⟨Z567,Z4120,Z567,Z567⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6046,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2257 108),(R Z7014 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u118 Z3201 118)⟩,⟨⟨Z744,Z4492,Z744,Z744⟩,⟨Z1489,(R Z6464 u104 104),Z1489,Z1489⟩,⟨Z2395,(R (R Z7184 u52 52) u116 116),Z2395,Z2395⟩,Z3343⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3642,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z967 91),(R Z4852 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1737 u38 38),(R Z6723 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),(R Z7512 u94 94),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120),(R (R u118 (R (R Z2802 u102 102) u117 117) 118) u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u85 Z1178 85),Z5431,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2086,(R (R Z6897 u52 52) u116 116),Z2086,Z2086⟩,⟨(R u121 Z2978 121),(R (R (R Z7744 u52 52) u104 104) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4188,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u27 Z1369 27),Z6114,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 Z2274 108),Z7052,(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3258⟩,⟨⟨Z770,Z4564,Z770,Z770⟩,⟨Z1514,(R Z6496 u94 94),Z1514,Z1514⟩,⟨Z2432,(R (R (R Z7244 u52 52) u94 94) u116 116),Z2432,Z2432⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z826 80),Z4668,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨(R u27 Z1570 27),(R Z6571 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u80 Z2477 80),Z7282,(R u80 Z2477 80),(R u80 Z2477 80)⟩⟩,⟨⟨Z193,Z3718,Z193,Z193⟩,⟨Z1018,Z5077,Z1018,Z1018⟩,⟨Z1815,(R Z6771 u104 104),Z1815,Z1815⟩,⟨(R u56 Z2868 56),(R (R Z7557 u52 52) u116 116),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z482,(R Z3988 u8 8),Z482,Z482⟩,⟨(R u56 Z1210 56),Z5656,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u108 Z2156 108),Z6930,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R Z3100 u116 116),(R (R Z7792 u52 52) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z669 u69 69),Z4328,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1397 27),Z6237,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2330,(R Z7118 u94 94),Z2330,Z2330⟩,(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z898,(R Z4755 u8 8),Z898,Z898⟩,⟨Z1617,(R (R (R Z6613 u52 52) u104 104) u116 116),Z1617,Z1617⟩,⟨(R Z2565 u52 52),(R Z7347 u94 94),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨Z300,Z3763,Z300,Z300⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5171,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u101 Z1894 101),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u121 Z2931 121),(R Z7661 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4048 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1250 u120 120),Z5993,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u108 Z2200 108),(R (R (R Z6988 u52 52) u94 94) u116 116),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨Z3177,(R (R Z7851 u52 52) u116 116),Z3177,Z3177⟩⟩,⟨⟨Z702,Z4432,Z702,Z702⟩,⟨(R u91 Z1429 91),(R Z6369 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2367,(R (R Z7159 u52 52) u116 116),Z2367,Z2367⟩,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3613,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z931,(R Z4800 u8 8),Z931,Z931⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6684,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2639,Z7383,Z2639,Z2639⟩⟩,⟨⟨(R u80 Z381 80),Z3828,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u118 Z1137 118),Z5350,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u101 Z1996 101),Z6872,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2950 57),(R Z7703 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4140,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1330,(R Z6058 u94 94),Z1330,Z1330⟩,⟨(R u108 Z2261 108),Z7025,(R u108 Z2261 108),(R u108 Z2261 108)⟩,Z3233⟩,⟨⟨(R Z749 u16 16),Z4512,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1502,Z6473,Z1502,Z1502⟩,⟨Z2406,(R Z7207 u104 104),Z2406,Z2406⟩,Z3359⟩⟩,⟨⟨⟨Z161,Z3652,Z161,Z161⟩,⟨(R u91 Z977 91),(R Z4861 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1760 u102 102),Z6729,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u56 Z2807 56),(R Z7523 u104 104),(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,Z5442,Z1183,Z1183⟩,⟨Z2112,Z6905,Z2112,Z2112⟩,⟨(R u121 Z2982 121),Z7757,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4216,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R u91 Z1378 91),Z6169,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2281 37),(R (R Z7064 u52 52) u116 116),(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3263⟩,⟨⟨(R u80 Z807 80),Z4584,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1518,(R Z6513 u94 94),Z1518,Z1518⟩,⟨Z2437,Z7251,Z2437,Z2437⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z830,Z4688,Z830,Z830⟩,⟨(R u91 Z1580 91),Z6580,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u57 Z2493 57),(R Z7312 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨Z247,Z3724,Z247,Z247⟩,⟨Z1029,Z5086,Z1029,Z1029⟩,⟨Z1822,Z6777,Z1822,Z1822⟩,⟨(R u56 (R (R Z2881 u52 52) u54 54) 56),(R (R (R Z7639 u52 52) u94 94) u116 116),(R u56 (R (R Z2881 u52 52) u54 54) 56),(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩⟩,⟨⟨Z501,(R Z4004 u8 8),Z501,Z501⟩,⟨(R Z1222 u8 8),Z5737,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2161,(R Z6951 u104 104),Z2161,Z2161⟩,⟨(R u57 Z3112 57),(R (R (R Z7804 u52 52) u104 104) u116 116),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z677,Z4343,Z677,Z677⟩,⟨(R u27 Z1401 27),(R Z6261 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2342,(R Z7129 u104 104),Z2342,Z2342⟩,Z3293⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z906,(R Z4766 u8 8),Z906,Z906⟩,⟨(R Z1630 u16 16),(R Z6622 u104 104),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R u118 Z2584 118),(R Z7354 u104 104),(R u118 Z2584 118),(R u118 Z2584 118)⟩⟩,⟨⟨Z326,Z3780,Z326,Z326⟩,⟨Z1095,Z5191,Z1095,Z1095⟩,⟨Z1958,(R (R Z6844 u52 52) u116 116),Z1958,Z1958⟩,⟨(R u121 Z2935 121),Z7673,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4072,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1254,Z6009,Z1254,Z1254⟩,⟨Z2207,Z7003,Z2207,Z2207⟩,(R Z3182 u54 54)⟩,⟨⟨(R u80 Z710 80),Z4452,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1450,(R (R Z6386 u52 52) u116 116),Z1450,Z1450⟩,⟨(R Z2379 u102 102),(R (R Z7168 u52 52) u116 116),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3619,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z935,(R Z4806 u8 8),Z935,Z935⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6696 u52 52) u116 116),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2645 u116 116),Z7391,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u80 Z387 80),Z3835,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1156,Z5371,Z1156,Z1156⟩,⟨(R u101 Z2000 101),Z6877,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u57 Z2954 57),(R (R (R Z7723 u52 52) u94 94) u116 116),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z593,Z4152,Z593,Z593⟩,⟨(R Z1356 u94 94),Z6078,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u108 Z2266 108),(R (R Z7032 u52 52) u116 116),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3240⟩,⟨⟨(R u80 Z754 80),Z4528,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1506,(R (R Z6478 u52 52) u116 116),Z1506,Z1506⟩,⟨Z2418,Z7228,Z2418,Z2418⟩,Z3376⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3689,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z989,(R Z4886 u8 8),Z989,Z989⟩,⟨Z1765,Z6739,Z1765,Z1765⟩,⟨(R u56 Z2813 56),(R Z7531 u104 104),(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨(R u85 Z1188 85),Z5489,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2134,(R Z6909 u104 104),Z2134,Z2134⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7764 u52 52) u116 116),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z639,Z4232,Z639,Z639⟩,⟨(R u91 Z1382 91),Z6187,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2291 37),(R Z7084 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u80 Z813 80),Z4600,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1522,(R (R (R Z6520 u52 52) u94 94) u116 116),Z1522,Z1522⟩,⟨(R Z2456 u44 44),(R Z7257 u104 104),(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34205 ok34205)
