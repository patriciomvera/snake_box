import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s17543 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140746884644876) (lf 57349) (lf 57349)) (lf 97318524510375) (lf 2007251) (lf 9371981909726180720680)) (node (node (lf 83417800140907063963435012) (lf 7969786154746709934100) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 138001260044443) (lf 141304359002361) (lf 1035944470044786772)) (node (node (lf 121506840682645) (lf 10738188320) (lf 121506840682645) (lf 121506840682645)) (lf 121510599237843) (lf 3473749) (lf 5682263782215928414216)) (node (node (lf 15503532199) (lf 8707836077074692112432) (lf 15503532199) (lf 15503532199)) (lf 134705812644005) (lf 864776897878818844) (lf 76970511679500))) (node (node (node (lf 2483200005) (lf 9445777877827245113356) (lf 2483200005) (lf 2483200005)) (lf 11216124835161333661736) (lf 2040055) (lf 1144008871808598060)) (node (node (lf 14429642887) (lf 972858890755178516) (lf 14429642887) (lf 14429642887)) (lf 68723839311925) (lf 3260685) (lf 1112518859460280328)) (node (node (lf 104464343359638) (lf 93469494558756) (lf 104464343359638) (lf 104464343359638)) (lf 66526963769431) (lf 3252619) (lf 9445426594857286320136)) (node (node (lf 6789194545579406164104) (lf 14496235590) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 62129454243881) (lf 756691606333358110) (lf 84671790792716))) (node (node (node (lf 9740205152083657170950) (lf 1062942977795899406) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1098979476296319124) (lf 141304224768237) (lf 9371810779537410097204)) (node (node (lf 1269787) (lf 10335338522) (lf 1269787) (lf 1269787)) (lf 1581121) (lf 3277083) (lf 98417700093994)) (node (node (lf 10625756967207516209176) (lf 792726996932493354) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 16913244316) (lf 7084261376612771282968) (lf 7969786148149640167432)) (node (node (lf 1417261) (lf 14764851292) (lf 1417261) (lf 1417261)) (lf 136355080093924) (lf 963857188119035934) (lf 9445453618654073847820))) (node (node (node (lf 1450125) (lf 1062968266563715086) (lf 1450125) (lf 1450125)) (lf 4362543157) (lf 2105473) (lf 1035933474928508992)) (node (node (lf 33537051025421) (lf 1062934181837635610) (lf 33537051025421) (lf 33537051025421)) (lf 57730333745223) (lf 3211569) (lf 76974940848136)) (node (node (lf 88255274414894044227608610) (lf 972870985383084074) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 53332555800609) (lf 9297870667660967264284) (lf 1062924286098456584)) (node (node (lf 33538124849165) (lf 118754638544984) (lf 33538124849165) (lf 33538124849165)) (lf 1648379043718676526) (lf 1026913080728682536) (lf 792710506539778060)))) (node (node (node (node (lf 286727) (lf 76973196492812) (lf 286727) (lf 286727)) (lf 1450033) (lf 7852564565) (lf 783720897994670124)) (node (node (lf 7822122132367603810436) (lf 972858889278554132) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 9224227823600260169882) (lf 141304291885248) (lf 136347495825504)) (node (node (lf 990878240020267148) (lf 140748226822176) (lf 990878240020267148) (lf 990878240020267148)) (lf 1098997070630109332) (lf 3318163) (lf 666607515668217864)) (node (node (lf 15503515783) (lf 96764405989424) (lf 15503515783) (lf 15503515783)) (lf 1099005867797004452) (lf 963856088607408156) (lf 5682263784414951669772))) (node (node (node (lf 11074117765) (lf 972858889278226446) (lf 11074117765) (lf 11074117765)) (lf 12953460905) (lf 70926621024345) (lf 8412580084404233699374)) (node (node (lf 48929945329673) (lf 7969714100451206758426) (lf 48929945329673) (lf 48929945329673)) (lf 68723570810925) (lf 3244303) (lf 135799082041356)) (node (node (lf 35736342749213) (lf 11006345252) (lf 35736342749213) (lf 35736342749213)) (lf 136903762026649) (lf 3359103) (lf 720650711867850760)) (node (node (lf 10994520702001000833058) (lf 15838576710) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 66528037642341) (lf 7084333437505344225310) (lf 8559982881516640485388))) (node (node (node (lf 756688309476966532) (lf 4698112014) (lf 756688309476966532) (lf 756688309476966532)) (lf 1564857) (lf 141304224719069) (lf 1144013269855109172)) (node (node (lf 1270046982769172498) (lf 127553684439066) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 70922862567457) (lf 3211553) (lf 1466428)) (node (node (lf 12953329821) (lf 792726999214194730) (lf 12953329821) (lf 12953329821)) (lf 53332690001951) (lf 774702706307989528) (lf 9127297032)) (node (node (lf 59926672416811) (lf 901214) (lf 59926672416811) (lf 59926672416811)) (lf 1941613) (lf 774711499716657192) (lf 8117306059743079727116))) (node (node (node (lf 96767761809544) (lf 693635710502256660) (lf 96767761809544) (lf 96767761809544)) (lf 12416622745) (lf 70927023743073) (lf 1035944469373550664)) (node (node (lf 33537319477269) (lf 93469226123296) (lf 33537319477269) (lf 33537319477269)) (lf 893021) (lf 3522869) (lf 630578720930889736)) (node (node (lf 99517413499043) (lf 11811651632) (lf 99517413499043) (lf 99517413499043)) (lf 6913040483) (lf 756690506821730332) (lf 8707836055084459556872)) (node (node (lf 95119232770189) (lf 1153049056546455646) (lf 95119232770189) (lf 95119232770189)) (lf 62129856946281) (lf 1144006672785145896) (lf 76970512056332)))) (node (node (node (node (lf 1204359) (lf 9445705820233207054348) (lf 1204359) (lf 1204359)) (lf 35737416605737) (lf 16980549861) (lf 9297969755648862617644)) (node (node (lf 7822230220957885309060) (lf 120956211920916) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 68723839311931) (lf 3547567) (lf 1144050653250650208)) (node (node (lf 52229017165851) (lf 972865486751203360) (lf 52229017165851) (lf 52229017165851)) (lf 52232775721031) (lf 3309929) (lf 666607519023661064)) (node (node (lf 26940786647049) (lf 770108) (lf 26940786647049) (lf 26940786647049)) (lf 61029942616135) (lf 1144000075715575836) (lf 666609715362562060))) (node (node (node (lf 4764803079) (lf 972865486348091406) (lf 4764803079) (lf 4764803079)) (lf 1532083) (lf 9445854497302812229816) (lf 95665028595758)) (node (node (lf 119307817394325) (lf 738675007592628250) (lf 119307817394325) (lf 119307817394325)) (lf 12953575583) (lf 3178773) (lf 98418102239246)) (node (node (lf 53330676293663) (lf 120957285662756) (lf 53330676293663) (lf 53330676293663)) (lf 136354006220952) (lf 6420169582758764707864) (lf 7969732104954111623176)) (node (node (lf 1342104577880973346) (lf 14496284760) (lf 1342104577880973346) (lf 1342104577880973346)) (lf 66527500738601) (lf 8486285987109820284958) (lf 6493974566855176880140))) (node (node (node (lf 10537246853) (lf 14764703758) (lf 10537246853) (lf 10537246853)) (lf 1564851) (lf 2089087) (lf 1135009369001164858)) (node (node (lf 102265185853586) (lf 1062934181703106586) (lf 102265185853586) (lf 102265185853586)) (lf 1153027620231119008) (lf 3227941) (lf 630578715562180616)) (node (node (lf 2885984291) (lf 118758665027626) (lf 2885984291) (lf 2885984291)) (lf 1576312652513853470) (lf 963853889584152600) (lf 9127378952)) (node (node (lf 59927477723179) (lf 15838593132) (lf 59927477723179) (lf 59927477723179)) (lf 15906668716) (lf 810740296735686696) (lf 765688907164893196))) (node (node (node (lf 10403094675) (lf 87970862596116) (lf 10403094675) (lf 10403094675)) (lf 16711688377) (lf 70926889590849) (lf 7516979272)) (node (node (lf 33537050976269) (lf 792721501656055840) (lf 33537050976269) (lf 33537050976269)) (lf 14430150867) (lf 3375425) (lf 9445363544462503018504)) (node (node (lf 125906229436549) (lf 11811930160) (lf 125906229436549) (lf 125906229436549)) (lf 1876069) (lf 7084324429206577840156) (lf 1062924286098653192)) (node (lf 130303739076749) (lf 62129856913457) (lf 8486466136592473571368) (lf 76973196410892)))) (node (node (node (node (lf 1409359877) (lf 9445723834631716569100) (lf 1409359877) (lf 1409359877)) (lf 11215908654132681343016) (lf 16443547829) (lf 864785691287486508)) (node (node (lf 14429659287) (lf 9933013012) (lf 14429659287) (lf 14429659287)) (lf 33539064438813) (lf 3326217) (lf 1144050653250650224)) (node (node (lf 105014166282395) (lf 1153009474127773728) (lf 105014166282395) (lf 105014166282395)) (lf 1108004270019068054) (lf 3244399) (lf 84671522357256)) (node (node (lf 128104447402121) (lf 17180917820) (lf 128104447402121) (lf 128104447402121)) (lf 135255434215590) (lf 1144000075715706908) (lf 8559955859918876213260))) (node (node (node (lf 40134926082057) (lf 93462515236878) (lf 40134926082057) (lf 40134926082057)) (lf 33538661720085) (lf 17114816699) (lf 837768494254080052)) (node (node (lf 7969714099905612644488) (lf 792718203121172506) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 17114325179) (lf 3375385) (lf 1112485875318915098)) (node (node (lf 10625612834976808796184) (lf 11006754852) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 12839492374438441811996) (lf 702645111196188696) (lf 8707628889501600137224)) (node (node (lf 95669055742114) (lf 140751984918616) (lf 95669055742114) (lf 95669055742114)) (lf 62129453998121) (lf 864777996316704798) (lf 8117288045344570212364))) (node (node (node (lf 148437156880390) (lf 901134) (lf 148437156880390) (lf 148437156880390)) (lf 1564823) (lf 1153061709118619838) (lf 1116998268757999680)) (node (node (lf 33537319477275) (lf 8707854079378573721626) (lf 33537319477275) (lf 33537319477275)) (lf 1468229559387750471) (lf 3195179) (lf 6051162634893771505672)) (node (node (lf 15235113123) (lf 129753781469226) (lf 15235113123) (lf 15235113123)) (lf 53332690051105) (lf 6641539521041959993372) (lf 127552476479496)) (node (node (lf 59926672416805) (lf 1062970465587003462) (lf 59926672416805) (lf 59926672416805)) (lf 69826572574823) (lf 8486367057400671240232) (lf 792710504258076684))) (node (node (node (lf 7748434236364146507923) (lf 93468420816916) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1531963) (lf 70926621089857) (lf 1117019159478976584)) (node (node (lf 121506840682651) (lf 87968312688672) (lf 121506840682651) (lf 121506840682651)) (lf 51133264076821) (lf 3227975) (lf 9126920200)) (node (node (lf 8412526037914533249156) (lf 140749300564016) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 128108474425509) (lf 6862999529118679597084) (lf 1062924286232985608)) (node (lf 26941189349391) (lf 958547) (lf 1026913081534218280) (lf 9396011020))))) (node (node (node (node (node (lf 155653) (lf 972854491232124940) (lf 155653) (lf 155653)) (lf 96768768688294) (lf 2056439) (lf 1116985074618597416)) (node (node (lf 83418980732527781374738436) (lf 8560081965106489327636) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 855786745484361882) (lf 141304359002305) (lf 117655261151318)) (node (node (lf 121506840682637) (lf 127554087092256) (lf 121506840682637) (lf 121506840682637)) (lf 134705007239381) (lf 3539287) (lf 6051198663690790535176)) (node (node (lf 15503515811) (lf 972874283917967408) (lf 15503515811) (lf 15503515811)) (lf 134706081079461) (lf 9371810766343270563868) (lf 972854491231666188))) (node (node (node (lf 10000343173) (lf 1152998479011627020) (lf 10000343173) (lf 10000343173)) (lf 106114751783081) (lf 2089207) (lf 1035922479812231212)) (node (node (lf 1253401) (lf 1044916484390502420) (lf 1253401) (lf 1253401)) (lf 35738221912093) (lf 3293453) (lf 135799081844748)) (node (node (lf 104464276209814) (lf 7969759141945038684196) (lf 104464276209814) (lf 104464276209814)) (lf 48934106505241) (lf 3187075) (lf 6493974564656153624584)) (node (node (lf 8560081976655523119240) (lf 14764703814) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 66527500755017) (lf 6420241643651337650206) (lf 7969687071156861091852))) (node (node (node (lf 9740205152083657170948) (lf 11811553294) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 1098977826827436180) (lf 141304224768221) (lf 1035926877187407924)) (node (node (lf 10404224882845128286226) (lf 118757591285786) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 35738222010417) (lf 3293467) (lf 12013928496)) (node (node (lf 12953329823) (lf 96768432144426) (lf 12953329823) (lf 12953329823)) (lf 138553297895580) (lf 711652310450946072) (lf 792708307516522504)) (node (node (lf 26941055131685) (lf 140752253354076) (lf 26941055131685) (lf 26941055131685)) (lf 128108541542568) (lf 86868935573534) (lf 90169349013516))) (node (node (node (lf 1319049) (lf 129749620604942) (lf 1319049) (lf 1319049)) (lf 3825639465) (lf 70927023808625) (lf 1116998268758130752)) (node (node (lf 51129237069837) (lf 90170691190816) (lf 51129237069837) (lf 51129237069837)) (lf 48933166964745) (lf 3244337) (lf 630578719320277000)) (node (node (lf 88255274378863047984037892) (lf 8707854088174666743850) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 70925010313249) (lf 9371657643955939688476) (lf 8117540244724680163336)) (node (node (lf 59927477723149) (lf 8707908156658962727000) (lf 59927477723149) (lf 59927477723149)) (lf 1648386740367253550) (lf 1035920280117641256) (lf 8560081960708442816524)))) (node (node (node (node (lf 286739) (lf 1152998479011299340) (lf 286739) (lf 286739)) (lf 35737416622121) (lf 16980582645) (lf 783720899605282860)) (node (node (lf 7822230220957885309074) (lf 990873288056471572) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 35738222026805) (lf 141304291852480) (lf 138546787516512)) (node (node (lf 990879889489035404) (lf 87967239028768) (lf 990879889489035404) (lf 990879889489035404)) (lf 1098999269653364884) (lf 3342687) (lf 81372987424776)) (node (node (lf 1384489) (lf 573500) (lf 1384489) (lf 1384489)) (lf 1099008066820260004) (lf 963856089681149980) (lf 5903624713299868942348))) (node (node (node (lf 11074183301) (lf 10334978062) (lf 11074183301) (lf 11074183301)) (lf 864788446912544936) (lf 141303956185305) (lf 864786793483468846)) (node (node (lf 48930482233353) (lf 8707583863400931000346) (lf 48930482233353) (lf 48930482233353)) (lf 95509714830349899919622172) (lf 3260687) (lf 1153057303689166860)) (node (node (lf 53328528793629) (lf 972867685371576356) (lf 53328528793629) (lf 53328528793629)) (lf 136354006221012) (lf 3383707) (lf 8707583853505326350344)) (node (node (lf 1342097980676988962) (lf 901190) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 62129454227529) (lf 783713201413275678) (lf 693631315811188748))) (node (node (node (lf 1155085) (lf 118753161871374) (lf 1155085) (lf 1155085)) (lf 1515687) (lf 141304224653533) (lf 1035926877858742324)) (node (node (lf 102815008792731) (lf 129752707727386) (lf 102815008792731) (lf 102815008792731)) (lf 70922862469153) (lf 3277089) (lf 2023484)) (node (node (lf 12953329817) (lf 11408998442) (lf 12953329817) (lf 12953329817)) (lf 69825498701855) (lf 783709905562746904) (lf 972852292208787464)) (node (node (lf 33538124898341) (lf 17180917854) (lf 33538124898341) (lf 33538124898341)) (lf 13429788193594314358828) (lf 8486276985408123666472) (lf 738667311011233804))) (node (node (node (lf 1204243) (lf 84672327663636) (lf 1204243) (lf 1204243)) (lf 16711622837) (lf 70927023743041) (lf 116555749425224)) (node (node (lf 51129505521685) (lf 96767761055776) (lf 51129505521685) (lf 51129505521685)) (lf 761869) (lf 3359031) (lf 8559919828922833928200)) (node (node (lf 125906229436579) (lf 11811733552) (lf 125906229436579) (lf 125906229436579)) (lf 15504023779) (lf 9150341751067296202780) (lf 972852293685411848)) (node (node (lf 130303739125925) (lf 129749754937438) (lf 130303739125925) (lf 130303739125925)) (lf 70926084202605) (lf 8486457129393218813992) (lf 972854491232043020)))) (node (node (node (node (lf 1335443) (lf 990868890144440332) (lf 1335443) (lf 1335443)) (lf 62125695672361) (lf 16980549845) (lf 9371756731943835041836)) (node (node (lf 2080579607) (lf 9932881940) (lf 2080579607) (lf 2080579607)) (lf 33539064504365) (lf 3178761) (lf 1117018059967430756)) (node (node (lf 52229017165839) (lf 972865487824945184) (lf 52229017165839) (lf 52229017165839)) (lf 103367511432038939215151174) (lf 3195245) (lf 9445399573259522048008)) (node (node (lf 57727649128485) (lf 15570108476) (lf 57727649128485) (lf 57727649128485)) (lf 135255501365474) (lf 1035913683719208988) (lf 7969660049559096819724))) (node (node (node (lf 4764852231) (lf 1062937480237678606) (lf 4764852231) (lf 4764852231)) (lf 1466531) (lf 9187586568371679461560) (lf 1035923579323858990)) (node (node (lf 119307280490633) (lf 96767358402586) (lf 119307280490633) (lf 119307280490633)) (lf 17114341567) (lf 3195157) (lf 129754385448974)) (node (node (lf 35736342732825) (lf 11006623780) (lf 35736342732825) (lf 35736342732825)) (lf 136354006204568) (lf 6641530511643681980440) (lf 738665111987978248)) (node (node (lf 102816082665643) (lf 127557845188696) (lf 102816082665643) (lf 102816082665643)) (lf 57731139051561) (lf 783713204097630238) (lf 720652910220017676))) (node (node (node (lf 11611119757) (lf 770062) (lf 11611119757) (lf 11611119757)) (lf 1466535) (lf 70927023726687) (lf 1035933474257174592)) (node (node (lf 1286173) (lf 972862188216320026) (lf 1286173) (lf 1286173)) (lf 1153027620231053472) (lf 3260709) (lf 5460866824533992112136)) (node (node (lf 11476967587) (lf 120957688315946) (lf 11476967587) (lf 11476967587)) (lf 1576329145255452702) (lf 83570400690200) (lf 118756383326216)) (node (node (lf 59926403964941) (lf 140753327095916) (lf 59926403964941) (lf 59926403964941)) (lf 16913375404) (lf 8486313014205142695976) (lf 8560054939110678544396))) (node (node (node (lf 10403111059) (lf 720657311621971988) (lf 10403111059) (lf 10403111059)) (lf 12416524441) (lf 70926889525345) (lf 125351842578504)) (node (node (lf 51129237020685) (lf 8707655924293503942688) (lf 51129237020685) (lf 51129237020685)) (lf 14430134419) (lf 3408193) (lf 666607512983814152)) (node (node (lf 6641602578041397330052) (lf 127555160834096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 59930430971941) (lf 6641611578635998052380) (lf 74774173433864)) (node (lf 792728653582860428) (lf 70926084202545) (lf 963862686750916648) (lf 9395814412)))) (node (node (node (node (lf 2483101701) (lf 1044912086343991308) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795126824) (lf 16443416757) (lf 9298023798844391161900)) (node (node (lf 10671546515) (lf 140747421515796) (lf 10671546515) (lf 10671546515)) (lf 68723570860077) (lf 3178765) (lf 1112485874110955528)) (node (node (lf 855771900802187414) (lf 8707908125872637149216) (lf 855771900802187414) (lf 855771900802187414)) (lf 135254427492502) (lf 3285391) (lf 7969687068957837836296)) (node (node (lf 101716705222821) (lf 990910671452045372) (lf 101716705222821) (lf 101716705222821)) (lf 1908841) (lf 6420223629252828135454) (lf 666609718046916620))) (node (node (node (lf 9740061028098481635332) (lf 11408850958) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 93091568025198314593337380) (lf 2072701) (lf 9297996781644673400884)) (node (node (lf 7969822190145161576596) (lf 8560081968405024210970) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12819226783) (lf 3522841) (lf 16577200160)) (node (node (lf 10625756950164884652056) (lf 140748495257636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139103053717661) (lf 702645112269930520) (lf 9445498652451324379144)) (node (node (lf 102266259734699) (lf 14764720220) (lf 102266259734699) (lf 102266259734699)) (lf 66527500509225) (lf 8412580075608140677150) (lf 720652912501719052))) (node (node (node (lf 148437157003279) (lf 17180917774) (lf 148437157003279) (lf 148437157003279)) (lf 2023615) (lf 1153061709118619838) (lf 1135012667535917120)) (node (node (lf 51129505521691) (lf 1044919782925385754) (lf 51129505521691) (lf 51129505521691)) (lf 1468220762355195910) (lf 3244331) (lf 6272523563778688778248)) (node (node (lf 1351717) (lf 11409408042) (lf 1351717) (lf 1351717)) (lf 70925010329689) (lf 7084261378811794538524) (lf 129751499767816)) (node (node (lf 33538393350157) (lf 129749754937414) (lf 33538393350157) (lf 33538393350157)) (lf 62129856897071) (lf 864783494948585512) (lf 96766418878476))) (node (node (node (lf 1220629) (lf 8707628896098669903892) (lf 1220629) (lf 1220629)) (lf 34638710399003) (lf 70926620958785) (lf 1144040757645852744)) (node (node (lf 86322065875085) (lf 10737991712) (lf 86322065875085) (lf 86322065875085)) (lf 64327672045589) (lf 3260743) (lf 74771488423944)) (node (node (lf 8412526040113556504708) (lf 96763332050992) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 130307497681061) (lf 7084360458003596869660) (lf 9445795890026731372552)) (node (lf 61026184060971) (lf 2023669) (lf 9150611973642008690728) (lf 127552744914956))))) (node (node (node (node (node (lf 286725) (lf 990868890010042380) (lf 286725) (lf 286725)) (lf 104465417232554) (lf 2056419) (lf 1144006672785473576)) (node (node (lf 83418980840616371454885892) (lf 792714905660030996) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1126004372998078634) (lf 141304224751809) (lf 1035945569556414550)) (node (node (lf 121506572181645) (lf 129753110380576) (lf 121506572181645) (lf 121506572181645)) (lf 121510599237781) (lf 3195229) (lf 6272559592575707807752)) (node (node (lf 11745419399) (lf 8707854091473201627184) (lf 11745419399) (lf 11745419399)) (lf 1099008067021611234) (lf 85769423749148) (lf 76972122292236))) (node (node (node (lf 11074084997) (lf 765693303332175886) (lf 11074084997) (lf 11074084997)) (lf 106114751766697) (lf 2023655) (lf 810743597954924590)) (node (node (lf 18143619751945) (lf 81371243200532) (lf 18143619751945) (lf 18143619751945)) (lf 68723839311917) (lf 3162383) (lf 972854491231969292)) (node (node (lf 1318945) (lf 96768029491236) (lf 1318945) (lf 1318945)) (lf 53332287332425) (lf 3219847) (lf 720650711196762120)) (node (node (lf 8560118009301034123400) (lf 770118) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 66527500754985) (lf 7084324430306089467934) (lf 8117261023746805940236))) (node (node (node (lf 11342520453) (lf 972874282441244686) (lf 11342520453) (lf 11342520453)) (lf 93696104730989123072213014) (lf 139105067180253) (lf 98963563282484)) (node (node (lf 1270031589472165906) (lf 120956614574106) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 35738221944865) (lf 3326235) (lf 135801497960496)) (node (node (lf 10805813401) (lf 7969786166841337839658) (lf 10805813401) (lf 10805813401)) (lf 138553297895580) (lf 756688307798474776) (lf 8707655911099364409352)) (node (node (lf 33538393350187) (lf 15570108510) (lf 33538393350187) (lf 33538393350187)) (lf 136355080093864) (lf 1144001175227203614) (lf 738667309400621068))) (node (node (node (lf 1450121) (lf 1062977062656868366) (lf 1450121) (lf 1450121)) (lf 12953526453) (lf 70927023808609) (lf 1144019866925006912)) (node (node (lf 51131384569883) (lf 738678304516898848) (lf 51131384569883) (lf 51131384569883)) (lf 57729259986953) (lf 3309873) (lf 7969624018563054534664)) (node (node (lf 88255274414894044026257412) (lf 1153014971685912618) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 70925010280481) (lf 756690504137375772) (lf 972852292611670024)) (node (node (lf 97318390292645) (lf 1153040260453482584) (lf 97318390292645) (lf 97318390292645)) (lf 13503584177088541540398) (lf 92366493515816) (lf 8707655913298387664908)))) (node (node (node (node (lf 1204357) (lf 972854491634925580) (lf 1204357) (lf 1204357)) (lf 62125695688745) (lf 16712114405) (lf 6862999537914772619308)) (node (node (lf 7822230218758660702340) (lf 9932685332) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 35738222026797) (lf 141304157634752) (lf 139646433362016)) (node (node (lf 1302559) (lf 1062937480237989920) (lf 1302559) (lf 1302559)) (lf 1098999269854716052) (lf 3539297) (lf 7969660047360073564168)) (node (node (lf 26940786663461) (lf 14496235580) (lf 26940786663461) (lf 26940786663461)) (lf 1099008067021611172) (lf 9371909845535072895004) (lf 6493920523659648335884))) (node (node (node (lf 1105927) (lf 972862187813158926) (lf 1105927) (lf 1105927)) (lf 434227) (lf 9445854497302812360920) (lf 963865984212058158)) (node (node (lf 84628054252196339615170568) (lf 90170288537626) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 8523358271) (lf 3293455) (lf 98417699536910)) (node (node (lf 35736342749209) (lf 11006427172) (lf 35736342749209) (lf 35736342749209)) (lf 119311374647448) (lf 3178881) (lf 9445453616455050592264)) (node (node (lf 1342104577880981547) (lf 17180917830) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 62129454227497) (lf 7822203200455068467230) (lf 9445426597056309575692))) (node (node (node (lf 3020136461) (lf 573454) (lf 3020136461) (lf 3020136461)) (lf 1515671) (lf 139104664527069) (lf 1135006070466281524)) (node (node (lf 86871888846994) (lf 10335666202) (lf 86871888846994) (lf 86871888846994)) (lf 96718788228421268288241712) (lf 3326241) (lf 15570722920)) (node (node (lf 864779649745649816) (lf 972870983906459690) (lf 864779649745649816) (lf 864779649745649816)) (lf 69825364418591) (lf 864774697781821464) (lf 1044909887320457224)) (node (node (lf 24741897609229) (lf 129757942218856) (lf 24741897609229) (lf 24741897609229)) (lf 139104127590573) (lf 774711502401011752) (lf 6494019602851450667020))) (node (node (node (lf 1812111379) (lf 8117261028144852451348) (lf 1812111379) (lf 1812111379)) (lf 12953526441) (lf 70927023611969) (lf 125351037239368)) (node (node (lf 33537319477261) (lf 792721500045443104) (lf 33537319477261) (lf 33537319477261)) (lf 892941) (lf 3277117) (lf 8707493781512778776584)) (node (node (lf 125905424130181) (lf 118759067680816) (lf 125905424130181) (lf 125905424130181)) (lf 15504007331) (lf 6641602571436743295004) (lf 8707854069482969071624)) (node (lf 130303739125901) (lf 62129856946225) (lf 954855487496159272) (lf 990868890009960460)))) (node (node (node (node (lf 89070240841860) (lf 8560280119092047478796) (lf 89070240841860) (lf 89070240841860)) (lf 62126769446957) (lf 16980549813) (lf 7084387488397454164012)) (node (node (lf 5838675991) (lf 127553281785876) (lf 5838675991) (lf 5838675991)) (lf 33539064504349) (lf 3227913) (lf 1117019159479058534)) (node (node (lf 52228882915343) (lf 8707854082677108604960) (lf 52228882915343) (lf 52228882915343)) (lf 119311441748119) (lf 3162479) (lf 6493947543058389352456)) (node (node (lf 57727112224777) (lf 15838576700) (lf 57727112224777) (lf 57727112224777)) (lf 1108013067185963174) (lf 9150620974244193681436) (lf 8117234002149041668108))) (node (node (node (lf 91269532549255) (lf 11006148622) (lf 91269532549255) (lf 91269532549255)) (lf 1466515) (lf 17114833147) (lf 1144009971320356910)) (node (node (lf 119309428072601) (lf 7969786158045244817434) (lf 119309428072601) (lf 119309428072601)) (lf 12819325103) (lf 3227925) (lf 12013387790)) (node (node (lf 53328528777241) (lf 127554355527716) (lf 53328528777241) (lf 53328528777241)) (lf 1810525) (lf 7084252369413516525592) (lf 93467615510536)) (node (node (lf 102815948431523) (lf 129756868477016) (lf 102815948431523) (lf 102815948431523)) (lf 66528037642313) (lf 9371729702649489375262) (lf 87970325725196))) (node (node (node (lf 94568470126724) (lf 15570108430) (lf 94568470126724) (lf 94568470126724)) (lf 1466519) (lf 115457138711704186634616894) (lf 105560633049152)) (node (node (lf 18143888236565) (lf 8560262112390119358490) (lf 18143888236565) (lf 18143888236565)) (lf 1153027619828400288) (lf 3309861) (lf 5682227753418909384712)) (node (node (lf 15235063971) (lf 11409276970) (lf 15235063971) (lf 15235063971)) (lf 12913288357932668993566) (lf 1035911484695953432) (lf 120955406614536)) (node (node (lf 33538393350181) (lf 17180917870) (lf 33538393350181) (lf 33538393350181)) (lf 138554371768492) (lf 810740299420041256) (lf 765688909849247756))) (node (node (node (lf 14161207443) (lf 90169885884436) (lf 14161207443) (lf 14161207443)) (lf 16711622825) (lf 70926889525313) (lf 1117018059967332424)) (node (node (lf 51131384569877) (lf 792721502729797664) (lf 51131384569877) (lf 51131384569877)) (lf 117661972979858) (lf 3547567) (lf 765686706262360072)) (node (node (lf 8412526040113757855906) (lf 129754184122416) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13134604255219359170596) (lf 7084333436405832597532) (lf 1152996279988240392)) (node (lf 1062946280693858444) (lf 70926084153393) (lf 1035920280117837864) (lf 118756651761676)))) (node (node (node (node (lf 1409392645) (lf 76973196689420) (lf 1409392645) (lf 1409392645)) (lf 11216124835161333678124) (lf 1040503) (lf 1035922479140896812)) (node (node (lf 14429642899) (lf 1062930883168223252) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 3195149) (lf 135798813327368)) (node (node (lf 87971601793174) (lf 9445777888822361391136) (lf 87971601793174) (lf 87971601793174)) (lf 135254360342678) (lf 3309935) (lf 8707556831907562078216)) (node (node (lf 128104984289445) (lf 1044953867785797692) (lf 128104984289445) (lf 128104984289445)) (lf 66528037642343) (lf 7084306415907579953182) (lf 9445399575458545303564))) (node (node (node (lf 9740205143286557491204) (lf 93463186325518) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 101716973625493) (lf 70926889492541) (lf 864790090944610356)) (node (node (lf 7969822190145161576584) (lf 10335256602) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 17114325167) (lf 3162395) (lf 16577232932)) (node (node (lf 10625756967207516225564) (lf 972867685774458916) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 16913244372) (lf 9150287705672744402968) (lf 96766150443016)) (node (node (lf 102266125508770) (lf 127558113624156) (lf 102266125508770) (lf 102266125508770)) (lf 108807456308923179341512744) (lf 864777997390446622) (lf 8560009903114404757516))) (node (node (node (lf 1155209) (lf 129749620408334) (lf 1155209) (lf 1155209)) (lf 1368215) (lf 140754603131070) (lf 1144019866924875840)) (node (node (lf 15944730714125) (lf 84669778083866) (lf 15944730714125) (lf 15944730714125)) (lf 1468229558448218118) (lf 3309867) (lf 6493884492663606050824)) (node (node (lf 55528894308389) (lf 140748897910826) (lf 55528894308389) (lf 55528894308389)) (lf 53332690018337) (lf 7895918118056491204636) (lf 9127706632)) (node (node (lf 59927477755949) (lf 990910671586295896) (lf 59927477755949) (lf 59927477755949)) (lf 69826572574767) (lf 954855485617012776) (lf 792710504929165324))) (node (node (node (lf 29139004497941) (lf 765693307895758868) (lf 29139004497941) (lf 29139004497941)) (lf 33539064422427) (lf 70926084087873) (lf 136347495825480)) (node (node (lf 121506572230805) (lf 118757993938976) (lf 121506572230805) (lf 121506572230805)) (lf 12544200349672429731860) (lf 3293511) (lf 1062924286097997832)) (node (node (lf 8412526040113757855876) (lf 972874282844225584) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 134706081112293) (lf 7084387479601361141788) (lf 666609712007069708)) (node (lf 61026184060943) (lf 2056437) (lf 1035920280788975656) (lf 129751768203276))))) (node (node (node (node (node (lf 155655) (lf 76972122750988) (lf 155655) (lf 155655)) (lf 104465417232550) (lf 9224480056518695862450) (lf 7084333445201925619756)) (node (node (lf 6641530511650192507012) (lf 9932603412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 1126004372998078618) (lf 141304291885304) (lf 126451354222688)) (node (node (lf 720662262378037388) (lf 10738319392) (lf 720662262378037388) (lf 720662262378037388)) (lf 990910679573217428) (lf 3277151) (lf 6493920521460625080328)) (node (node (lf 15503581351) (lf 1044931877553291312) (lf 15503581351) (lf 15503581351)) (lf 1062977070778040484) (lf 1116978477548503068) (lf 1062926485121253388))) (node (node (node (lf 10000375941) (lf 9932275726) (lf 10000375941) (lf 10000375941)) (lf 12953460909) (lf 2023639) (lf 864786792409727022)) (node (node (lf 48930482233365) (lf 87971265249306) (lf 48930482233365) (lf 48930482233365)) (lf 33538661785629) (lf 3211535) (lf 972854493312647180)) (node (node (lf 18144022470681) (lf 8117360116132747804708) (lf 18144022470681) (lf 18144022470681)) (lf 136903762043093) (lf 3416479) (lf 87970057289736)) (node (node (lf 8560118009301034107016) (lf 15570108486) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 57731273269289) (lf 774706003769131038) (lf 693631314737446924))) (node (node (node (lf 11342651529) (lf 491534) (lf 11342651529) (lf 11342651529)) (lf 1515699) (lf 141304224719085) (lf 98963563479092)) (node (node (lf 1270046982769180699) (lf 10335535130) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 70922862567473) (lf 3178785) (lf 98418102747184)) (node (node (lf 106113677893785) (lf 8117360119431282688042) (lf 106113677893785) (lf 106113677893785)) (lf 69825498701911) (lf 6420241640352802766872) (lf 792708308590264328)) (node (node (lf 26941055131661) (lf 15838576734) (lf 26941055131661) (lf 26941055131661)) (lf 136355080077480) (lf 1035914783230836766) (lf 7969732107153134878732))) (node (node (node (lf 1450145) (lf 1153051255569743886) (lf 1450145) (lf 1450145)) (lf 12416622761) (lf 70927023808577) (lf 9372062987713613070400)) (node (node (lf 18143888187405) (lf 765699901610082336) (lf 18143888187405) (lf 18143888187405)) (lf 57730333745161) (lf 3391797) (lf 8117197971152999383048)) (node (node (lf 88255274414894044227608580) (lf 1062942977930657834) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 12987084341976450662432) (lf 8486258964412544385052) (lf 8560262102494514708488)) (node (node (lf 130304007577771) (lf 1062970465721352284) (lf 130304007577771) (lf 130304007577771)) (lf 1648386740300070958) (lf 1116985074618269736) (lf 9395732492)))) (node (node (node (node (lf 1335429) (lf 972854492708667404) (lf 1335429) (lf 1335429)) (lf 62126769446959) (lf 16712114357) (lf 7084360466799689891884)) (node (node (lf 7822230220957683957892) (lf 118757188632596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35738222026781) (lf 3318163) (lf 1135043453861691488)) (node (node (lf 18144022454287) (lf 8117540257918819696672) (lf 18144022454287) (lf 18144022454287)) (lf 1761367) (lf 3457381) (lf 8707529810309797806088)) (node (node (lf 31339370061861) (lf 14764703804) (lf 31339370061861) (lf 31339370061861)) (lf 1892455) (lf 85769423945756) (lf 81373255860236))) (node (node (node (lf 1006706695) (lf 10737680398) (lf 1006706695) (lf 1006706695)) (lf 1482931) (lf 9445854497302812360888) (lf 1035923578652721198)) (node (node (lf 84628054252200188107210760) (lf 7969732114849716273178) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12953575599) (lf 3326223) (lf 135801094881294)) (node (node (lf 53328528793625) (lf 118758262374436) (lf 53328528793625) (lf 53328528793625)) (lf 1117012018962530456) (lf 5829873772398985314328) (lf 90169080578056)) (node (node (lf 1342104577746755618) (lf 120960775323736) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 66527500738633) (lf 783713203023888414) (lf 6272613637970259607564))) (node (node (node (lf 1206988891270258692) (lf 14496235534) (lf 1206988891270258692) (lf 1206988891270258692)) (lf 2023609) (lf 1153060609606975708) (lf 9298023806540972556346)) (node (node (lf 102265051635858) (lf 140747824168986) (lf 102265051635858) (lf 102265051635858)) (lf 869299194036617376) (lf 3195173) (lf 16577790056)) (node (node (lf 1335331) (lf 11409080362) (lf 1335331) (lf 1335331)) (lf 1576329145255452758) (lf 954846690329395224) (lf 74774173155336)) (node (node (lf 33538124898317) (lf 140753058660456) (lf 33538124898317) (lf 33538124898317)) (lf 16913375460) (lf 783718700582027304) (lf 93467883945996))) (node (node (node (lf 1812127763) (lf 693635712783958036) (lf 1812127763) (lf 1812127763)) (lf 12953526425) (lf 70926889590897) (lf 126450683084872)) (node (node (lf 51131384602653) (lf 7969786161343779700768) (lf 51131384602653) (lf 51131384602653)) (lf 1728595) (lf 3350935) (lf 630578722004631560)) (node (node (lf 99517413499013) (lf 120958090969136) (lf 99517413499013) (lf 99517413499013)) (lf 126459139874978) (lf 6862963500321660567580) (lf 1044909887320735752)) (node (lf 130304007577765) (lf 70926084202601) (lf 963862685677174824) (lf 1044912086343712780)))) (node (node (node (node (lf 872488965) (lf 990868891218182156) (lf 872488965) (lf 872488965)) (lf 62126769446953) (lf 16443547861) (lf 9297996777246626889772)) (node (node (lf 10671562903) (lf 129752305074196) (lf 10671562903) (lf 10671562903)) (lf 68723570860085) (lf 3293449) (lf 1144040757645934694)) (node (node (lf 88521357615255) (lf 1044923081460269088) (lf 88521357615255) (lf 88521357615255)) (lf 135254427492562) (lf 3211631) (lf 693629113432489992)) (node (node (lf 57727649128457) (lf 901180) (lf 57727649128457) (lf 57727649128457)) (lf 135255501365414) (lf 1116978477548830748) (lf 666609716973174796))) (node (node (node (lf 1122313) (lf 1062939679260966926) (lf 1122313) (lf 1122313)) (lf 64325255864341) (lf 16980598971) (lf 7084387492795500675124)) (node (node (lf 6789122479188201341064) (lf 8117360110635189665818) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12819325087) (lf 3277077) (lf 1112485874916261908)) (node (node (lf 53330676293657) (lf 129753378816036) (lf 53330676293657) (lf 53330676293657)) (lf 53332555767837) (lf 7895909108658213191704) (lf 765686709752250376)) (node (node (lf 102816082649251) (lf 14496415832) (lf 102816082649251) (lf 102816082649251)) (lf 66528037642281) (lf 9371756724247253647390) (lf 720652910891106316))) (node (node (node (lf 148436083138566) (lf 15838576654) (lf 148436083138566) (lf 148436083138566)) (lf 1564839) (lf 140754603163894) (lf 105560633245760)) (node (node (lf 18143888236557) (lf 972862189290061850) (lf 18143888236557) (lf 18143888236557)) (lf 56630687899719) (lf 3162411) (lf 5903588682303826657288)) (node (node (lf 11476983971) (lf 127554758180906) (lf 11476983971) (lf 11476983971)) (lf 70925010329693) (lf 6420178592157042720796) (lf 9127575560)) (node (node (lf 26941055082509) (lf 1062968266563715142) (lf 26941055082509) (lf 26941055082509)) (lf 138554371768492) (lf 864783492264230952) (lf 9445498654650347634700))) (node (node (node (lf 14161240211) (lf 7969732111551181389844) (lf 14161240211) (lf 14161240211)) (lf 16711622809) (lf 70926621089889) (lf 126451354222664)) (node (node (lf 51131384569869) (lf 10737909792) (lf 51131384569869) (lf 51131384569869)) (lf 1744981) (lf 3162439) (lf 74770817335304)) (node (node (lf 8412490009117514285188) (lf 11812061232) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 130307766132963) (lf 783712104586002460) (lf 8707908112678497615880)) (node (lf 1433647) (lf 1007733) (lf 92366493712424) (lf 120955675049996)))) (node (node (node (node (lf 2483134469) (lf 1152998479011495948) (lf 2483134469) (lf 2483134469)) (lf 11216124835161333678120) (lf 974935) (lf 94565516771372)) (node (node (lf 10671546503) (lf 8560262109091584475156) (lf 10671546503) (lf 10671546503)) (lf 35738221977629) (lf 3244301) (lf 135798813605896)) (node (node (lf 104464343359642) (lf 1062937480372518944) (lf 104464343359642) (lf 104464343359642)) (lf 1777753) (lf 3482023) (lf 693629116787933192)) (node (node (lf 128104447385737) (lf 118754638495804) (lf 128104447385737) (lf 128104447385737)) (lf 62129454243913) (lf 756691605259616286) (lf 6493947545257412608012))) (node (node (node (lf 9740205152082650513412) (lf 972870983906312206) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1098979476296319140) (lf 70926889361469) (lf 9298023803242437673012)) (node (node (lf 7969822190145161560200) (lf 972862187813437466) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17114325151) (lf 3195163) (lf 806241101731463210)) (node (node (lf 10625756967207516225560) (lf 8707836070477622345764) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 14832795804) (lf 6346391613663047041048) (lf 792708305905909768)) (node (node (lf 102266259726498) (lf 129757136912476) (lf 102266259726498) (lf 102266259726498)) (lf 136904835899561) (lf 9371810767442782191646) (lf 720652913575460876))) (node (node (node (lf 1319053) (lf 118753564753934) (lf 1319053) (lf 1319053)) (lf 2023575) (lf 140204511772862) (lf 1026926275673751616)) (node (node (lf 33537051025429) (lf 9445777885523826507802) (lf 33537051025429) (lf 33537051025429)) (lf 1468229559387742214) (lf 3178801) (lf 630578718649188360)) (node (node (lf 88253503491431971867082756) (lf 8560262121186212380714) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 70925010329633) (lf 711654509474201628) (lf 140746616209416)) (node (node (lf 59926672416781) (lf 990910672660037720) (lf 59926672416781) (lf 59926672416781)) (lf 1648386740367253606) (lf 92365419773992) (lf 7969786150348663422988))) (node (node (node (lf 46732801155093) (lf 96766955749396) (lf 46732801155093) (lf 46732801155093)) (lf 105015911211163) (lf 116061638510497148122693696) (lf 139646433361992)) (node (node (lf 121506572230797) (lf 120957017227296) (lf 121506572230797) (lf 121506572230797)) (lf 12544308438262711230484) (lf 3342663) (lf 74774172778504)) (node (node (lf 11745435815) (lf 8560262124484747264048) (lf 11745435815) (lf 11745435815)) (lf 130307766132901) (lf 864776896805077020) (lf 9395355660)) (node (lf 61026049810447) (lf 2007267) (lf 9150620980841263448104) (lf 9396142092))))))
set_option maxRecDepth 524288 in
private def p17543 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x179c1d485e095cb0bb44e64ae380660b7256cc0cf15b20332570c45306a52b7e07c80cc8a1b0c4416dc03305b5046608c80cc89fb00c416d44bb814a0354036808306cf12c44fb8aac815f02bc1b384bb0a190ef60fd81ac860f0ef418384fc95bb10dc0de4adb857e117a55ccab9143d2b6615b828495af03e419f4ad5804e041402a4ad381f6287a568c44b06812b3e225833c959b086c02d8acb93ee137a564c11300b501260fc89f7141a280c0048abe802300440244ac7886e0a1a524c2e3149112ce08284b2958b09740904ac3895e2a3a554c0ab15512b060fe805a957f07240d54abd83fe27ea55dc4a7097e031221cc06d15410ae621c82b905052ae615b80ce956f04342774ab582260d6454b4a8780620064172851f149e2a1a559c3e1156314242564aaf803200bc543849313ee2a42556c10f09dd2aae549805a955300bc54c4aa784d20902552c0fd154701c40674a4982fa00c41888a4882d705ac00a4aa18222031254fc10f0982031254ec1ff14e22a6e4f8805a9533044c1ae8a97951e2a5609d8a93899612aa22cc02308b12a460878056951f044c02b4a8d80e2008c18280b301112a2e0ac836e951302ac01ec02f00792a1e052803c950b06e40de817f056a081a541c1f900b12a060f8802900a929fe2258430840308040dc4a7d822a016a28ec0870836022216cc39105b110a6214851c94f7021c044841b091d29e620c824294ef01b406e8a1494eb05cc0bb8383048129ce22583d294e307342904a6f86220b6a290c1510a4129b62928a43894a00ea048ca430481022e048800d011529a61c1837b14d129ae1be837714d30d0419f844509d1299e08a805694cb002416e4a6388960f3a52cc01f02a227f602789fd13fd29360fc8a59094e127426c8a4d009d298624d804e94bf27e40274a5d891a122c21a845e94b70ae421c845e91170df44454a5983f227ea52bc1ff140d29561bf83d094a7054c0de4a51856a0a1a527c4f70925293600281aa8137026c04f80148983130425580568233046406782850681292e0a881aa9493124c27b82da94230e041204525805e280a291c42b091914860ff81aa8a3f0e4416e451587c213d628484fc89df00bc02b445583f206b220fc115142a001c02b441d83fa0f8a04cc42701310c4e20f83128477107422a422d845a08ea142c231050912ee27a84ba898b13bc26244af89de12ba267c525099d143e28f850e89f3148427c44238a46145218cc2f3063108162118204941f109450849ed8842283a0c0c4250301115e2118456851308c4144445f8846117a219c421086510be210842e885b1084216445d8846117203cc23500f1090611782408a3710944f64399884a0e621c9c42507250e562128394872f10941cb4317884e0c5a18ec42706390c6e213831a877f07ac1c6436d877e0db2283c51b0a0d06d600981b5019d291e0f2838c8a3b114c34c45098a121472522c45307c5290e015817694830064054803c893313bc24c4a1d8062287251dc0ab06c205020bec031147505d60be800f02e9130e26e84c2947f10ac19944bf8a4a12fa51ec3c7078a0dac1cc449d8a4a127251dc0ab05c600f2519c2b114760482137c26f146602da143c231050d28ee12682ce9473132c09c4a37858a087251ac2f1080d12ce182833e811f009c07d8071011d125629284b28087148424a80418086000402049ef93de09bc519c259059d28c611084950a42138a250c4a10996050225ac521096912f609c84bd0a46131a266c4ef099928be162813c945b01b40404a2b82b206fa514c02903d20152142c4370509289e0a98172944b09bc1674a238052054c0f4817289db146c27644cb8a36132a26bc4d70a46137a282c5250a092886215848a943f01c40664a1d802e00fa260c51b098113960a9817688b714242724319813a0c62141c42308b508fe1188241047e0a0c0158169143701c400a4a1980ae285e01e84a5894a148c2494123849a0924091452b8a421252289c5250a2510c621084308a530934124811a89e313c42958528897312e41664275884209d42174a15822a0312509c4f90a4212a24a0c057000e0312445c377080d12de2108275096d21a621084b68f4b09cc02380b689d30c0420340f581ea1e92248c49109d1149e211843508ad144620a8510848708bc1214511845e099412044f3860a0cf208fc305011d047608e8259023d13ae43480e31115139e210840f04d610ba25cc4f30a4e139a122c24509d612e225bc40b085d123e117823e88b302cc024440d83c625021ffc2ed0eb5081621a84588407080c12b8204871b054c0dc43878a3612da1b6c421081a284a16ac42503060db41ca40bf870e0ffc1c640b9817e093405c42d385aa0924169430d8cba1a3423c8690860f123c28841a7860e1004186418183020e5a0d1c1a30496069a509c275086528461b58394941f10342164a0185ca2802506c52309ad282e019805689bb123c26e44d58a121352504c9f10355136629284d8940f00bc02c4a058066280e0fe805893e327c426c4a01806200fa4ffc1fb035510c6205843089ef148c27b44eb8a5613aa4fec4d70a46126a4fdc03300b127e624d89f78a4612924fac523097927ce25f89f18a4a129a268c52109a127be137814b017927b60c3839881330c5c18e80990665) (q (ReplayFast.packedGroup 6 0xa86119823116e50a4615082910c712dce0f681bc96e308c411a80d0940305440b2c02102c9147e07f8a508a1f01b454d43f9833a07bc1bf83f902ea0f1c226891089f706041c982d502ed0dd6287837483370fe41bf83c7033629fa1a7c0310a3d0c1e18885e708a613ec283834e832b006c0ca8a0085bb0e441f482e5032a0dcc18382dc94cb0ba44984519882a090a28bc3e10a2e146426c84f914ca06aa5b7c2e913a12cc6229835b06ab0c441aa464984721922262c4c50a1521b601080e90472020238bc71703c2073c4904717925207344a5416584720592384c39107d20f82261c4c3018519f604b8a7a89d713ac07080f710d919de1828ace874b15bc33e8677074a179206ecb310e2e03743844b6d84ba092c05d4b6b82b20e62184c07706112da618a82f495bb2b743094b67821e2d4a122c24506652d961c783c495c304545704ae393e206b2212c42508420f1224cc0e701da1c221edc9fb07b62b8a01ec49900792d6e04b80b6943300bc50c4265816204041828b5b04c907960f281bc8a1b12a427c850c86d70f1c1e2836b071513a618184e896c7035c0888b3e96c310ac1e34b3b86ba2cea132c305068905360588101068a0534132808a96bf065c500439786be0b2c09f4187830e0e5a550c0d7154102ce059830506650ef613e83bc96bb10841984b5b9632022a516c0d9014a08e45164b4b87da2d2a5acc9ff09ae2d2a25ec111097a10e2041c0e901052d5e159845c96ab036413e8b2c86df05541b74b5384fa031a5a8c2c516952d3e0fd8b14969b070456a444988920cf2272c02903d213925a5c1fb038a0872551c0fb15452cde1c88b36836309e40d84b3b86222cea51bc1dd146d2c560e28b149693004c0b94b4781b228ba5a2c1fb07c52d0e005808481130c140444b419672110c22484e90c2101ce04b807301992cfe165835f02790d0e07f8342967b071406c827d077a130c5964b3b82220d4258ac2c504fa087458a84de8ccb114c3324b3981fe0d0259bc1fb07c10ac615882ce966b03b409e4b3386c608f6164813c82d705c40b5419b833608f40ba4b3181c203c43804b2f83ce0f42596c111018d294611a8231019d184e0de8a510371123e2298612883310642474aef87222a7e1f784530d2d2a6e06d8a9e853307fc54d428f85320a3a52cc1c714b110761f6841c94df036c5374615802e18522ffc2e715dd12ee00c84ba8adf17fc2b74b2b83de295226dc1eb09b50c662138318812302440ba4a8d81fa2a32594c09702412c9e07c8340964b0abc1034b2387da0f82590c35715c10e1620c8384963f02940404b1d81fa287a58dc007099212540414ad386ba0c441a844db804a067c0a9837f02ed0ade053813a850b07b402a426989a2136a047c02f151d022656a8105004e01c4569808f019e02241a18415056e0a1413481e9091d10e606a84389587044c1ac8ac2862f0bc418b451f85ca147a54bc1d7009d13c60898a96847713c411d426584ca2c6620a848e886312141388430857b0af422e4b1781b61f6258aca0d03592a6e54d852091a7044c4694b1385d626ba168c2b105a12446135824090bf09f44c6424584d6103c24740ad848a02b2418c9111062044442f4911822a043c4884a4d838e2932588c05d0eb52c3e50280331426147a561cac306a12c36257850a9617016c23fcacb043910fe163843f08fd2c264ca81db0ff92c1e0ea8a36960b03fc02a414182a227fa049c36305960502037c06f01260312581c2eb137d2c0606b88ca95ff14940fe8afc95f3037c08782c5014a2be257ecacb04352bee2298af095f304e454984ee8a2b0e440fd851484e709cc0d04af784ba0682578caf100b12bd6019851e95e725643fe81cf13292bc6256850907c5145628a82dc87270dac1c94ac38a1612bc02b4aab85d61ff2537c10f018d294e547835f08a6044c50ac4ab0a0e0d4a500c03105ca2804527851e8fb3043c555813c822f01cc08b80cc8cf303bc517466387060dec203461b83d6294a30bc50d00662b0c27f461581da013a16ec03105b90fe61bf83d685ff01dc17a42fd85fe0fe417e446588ca198c234866688cb119423b86648c2303fc19f432b81c2107a04cc099065514ce11c8532828302940a0460d81d2225a05ec259049202f22f3c03114dd178e11382d28ae3029409c456d80da285215fc11509dd0a9e07881e1009d0a8e15f845c853f20d442b837310a90a6615182a7053218da14ac29f051e15b41458570851f0a7c14782950c1d15be33c85e7073a178a08fc22f046a047a14fc56f0c1a0a7c30a440d881a1f640e887cc852f0a5c30d86110516185a14bcaf10c2a0a5c3074af185220a84306440d83a61032577c2e3134d285e0178a1700b10e261c281eb0711107e4fa89f7083d2bb611c882695d729f41d984a700062ba624e804e8cdb00bc01986e2875b027400a43ab8cda177c1d6867087530eac1d44675916619d4036887e8b270e942c94679876e0e8433c45ff873e0ed41dc85fe95cf10ac198473f806600bc39f4693805e00fa33ac9710766210a339c06d076517ee03680df0765178610e8acb13f50ece53e83b193e628521d7c2ed13690eae1d783b107720eac2fd43b1875e180c1d98692875f0ed41dd83af0bf10ea61d485e10ce60ec433e45e1875a0edc33a43a98bca) (ReplayFast.packedGroup 6 0x1a5c32582110cc109c6337827105f60cdc0a3832d0c8a187c2f2867f0caa0846131821108da0a72196c39507421874321867b0ca6084c131832c872b17242e885d7144a17a4130832d88fa0a7614e831b855a12e411642718cd217741d0866a828f051c123c48504e1051e19983b5028e042a115c10900560dfc20881a704561084219840b049a091c2208663001a0c6c17a422b82da0dfc196410982da0dfc1158109065b0e4c1d24109888a112c1bd837f0056009401487fb0d9e27144c98759112a269c3668a5101e226cc27481088457111422580f302e200ac012816d00520dec1bf83cd08220dc421088690816091c1258a6909d2034c1ca822b02131fec42a89c50eb2273c44a89a70066042456b8903014a0d7c278422b889621a41258271045609dc1ce82d907720e9c325829d0cbd0b6616c839f0bb60a742ea42d98bb20a742e9427784ee17341cf85ca84ef0ee41d386228457112c1388869049609242058277065a0c3c06983ab073a10d4240822b0412076c10386088457120c033822b05b226944d6835f11f5120e0348ad70ce912060fb822b00d22b5c240884312e221fc39e86371165120651281db0416186222fc97716ba216221ac7ff100209d43fc439d9332264413a899685b726640ed897885b307dc1ce82d909fe12bc16d8a070eae1d7c577875c85b7214c42d8aef10b10b6616c84fd05b61bfa1cec1f716f62152102c6a90d460e4454f86aa81e705c40b6837b06fe0f34079410990aa271444a8637119103ce21a802b00520034102852715b6117c52d844b09060344281810901e60a3c1ce8992840b12044348249040928962f285c9042a175a1d5c39b0756283c337465f8cbe283c330450384ae0e5201ec5e705c600f427f414b82962892248c7af03921ec2136c4910a0508961368225059d2e8e0a481430ab914a61748768856314a4158466f8ce2177c1d0866e96b30b1c0e28b5896bb07e40fe895a8d17109c5ae44718d121a2c23886569743019c4594b9f849a09240904b9d81fe04722e2c191003617125cdc35f15c12e6616381d504392e5e07e8b1d1572048256ec1d90322103a563cadd07a52aee07d83a28d630ec415f41a582fe1ac40d249f1857e04540368aba922312fc06348ab83b623da3cac61b077e0dfc15a8ac707a91e2630d81530c2610dc1e946c787e2065c57f46bf83fa114c1f246b18492081a34ac1ed0371145e1c881fb0a2d1a4e0f88ad48b8b00bc34984a51405103e1f68afe84e309c421743ad881e2442050c0a10759165e29383d28747009c1424275873611841f784530a4e19fc34b83a3074e1a6413a8604860f0d6c1834227844e1232183c2e3060d05ee02e817a8b0f29c44f88a568b0b005c5af456b88a60d7c2e24565828213742568a04846308c436386bf0d610eee163821c876f07f457e43b5876a15ac2c383b90b2d0ed61db8565076a15a21dbc3bb076e1612301c8970ffa039c482440d881a07240ef87ce8b2b0dac05f44b193ee12c22c9c1570379163617587f88adf15bc4ca80ef01ca22aa2b7c995122a036446c40f581da038445340f381ea263c3f380f3110d158e2b189bc8acf0dfc1e341e3839e078c4ac43a58b1a0e942b783a3077617f21cec5950b26159c1ce85688b270edc2c945958ad6165c1d085948b1b0e942b78695074e180a275c7e703a21f3a07ac4eb01ea1e24072879481eb037c07a44eb81e213aa2b1c2eb0ff515762ae85630b120d342c8456386960d242c6455d8abe15741a3856296132c240ee81df0fcd05ae0b58418972b10ac1e24b938026034258dc11315322c6c15b4b91805e2b0a5c7c2ed132910b61718616881710b44f6840b079d234e0898ac0915305fc1034831906222a4469882c82cf006c01d416182ce00140b04a7783fe13d2524c8a704fa23a22dac3fd149116c60ff85b50b620f642d94a49880a0e2a0d0c25704920682117c1f91506070c117451587e214524f9c017149118de53b89f3057d153e17c854e85530aa414d86368107029404141bf850206fa31dc28d054a0a7431d4b8d85d226525c5c191032e24d20a6c305029905060e18140957301c455c41e582a6079215ec631057a1a325c4c52503fa2aca5c3c4a9032e010a2f3c2e30bcd2e161708b0e970707640b144d787e2135a5c0c2cb13312dfe13c861a96fb054c56e4a39947212aa5bdc9fb14260b6a27acaf509ea1c225bcc7f300661dfa57ecafd00b12dde0fc855715050ade1ae82b696eb03ac55a4b7382262862528c2e30062179c5278a408d830c14348c0fd067d199e1628b0a8afb07f410e457988b6087223bc3ed161511ae1f68a3688c7005c0274295852a0bce0ed81d712510a564b481e112490a3e14a828f05e615e4146857a85e70a74149857c84a7094c179865908d61a42179c46908fa199a129c47908ee118c32e423381c2076c027409d805e043c54d8003143101e6179809d00f1022e182808a845f27c4525417b84a6091c360817b06fe06920bac1ef033a0dfc0ba417b846608bc0f88a8100a205ea360c233045e00a40f881728d7f07fc35f46ad81f2294226bc9ff03f6135c10d4231846207ec0fe86ac8d6b117c243455795960862118c6b503f21b02097c0530aad04ae11982310379049e095812f024e15fa095c54d025614d231ccacb146d))) (q (q (ReplayFast.packedGroup 6 0xfb4208410b8226042c46944c581be04540368ae1098a03122f8c1db038e252a0efc1db03be2652040c23901e2020227ac1f903fa1f52161c0f914d1063e161818f043103de17084f481c7038c4c780e11189038e07b80e28bdb0acc35a412d94ba0bc409645eb91de1d0405288808bd30294055888e8bcb03b44c545dd931603c444645db81ae03d445e45998f6a03d447b458f905e211c06c882a8137026c58e458b8b1e162c1a38598813700ac07e8ab901350f1e215819f06f20f1a2ecc0d906ba131c5a34487840618c2050c33301420cc21d9c0d507650ace24682b3090d028617880a08a67092c103437383260dcc5c142ad814a0ab2252c4a5148110ce0748532816b093405a84328baf129c24a84cf004117560ee899087fb0594436430d88c21a345ab852707fa0c322e9c113011e2a4c11e45d1821a2c74237447b88da0872232c1fd005e2bc21a6c68d16ae195a152c68d0b860d34341425384a60a94232847b08da1a62232c465054917360f583d28a2f0e44319445d861622a21fec45d08ae09241fe842e87530fc459b439d83d61e22135c39b0739099e13582668393072428b4223884e0ea20bfc22302fd0dbe1bd836e8a2f0fb428b447987e62d6223ac05f173911ce1f986be88e30bac4d140a181420c72237c11110a6240408788c6822309dc41781111055119e0068b48861b11c4186868f08f2196a186c47508e611bc32c4291852219341458650854b094c186868908ce195a14bc5cd052e0a9431f82930c9d1736160863b052d03260e280c88b9702940178b748b93009c07d80548b6703c4574441f883e29822d4c11301da08f22cdc18b0075132606d810f06b2166a263c4c9098e12fc4fb89408b37107c2638b4685a32e7c1684579858a2cd22b4c1f704f206ea042c23901e202120b4cad9079d02160b48084847b0d7c11e45638762107c0018a6084ef044c13b451d806614721a8cb0d06a115560708a4c8a4303b4526451d8a1a299a28ac01d01ce297c5474503822a0eaa21ac435150513f61718a1c89d7076c1dd40b3885602ca1ccc98f151a22f20c4c1890731130e086810f163a232a260c6d30bce1e5a25ecad907a912e60f583d089070f5415a844d040e22a4125809089030c1434881228137026c090445f949e13f2058c0b1060a28fa221c60d132910d625681f90af110ce18e8ae6876300cc1d84265821e09f406c80c6829b041401382850e69048e0a6812304c9100607782c5147506c60a781b0813310041818098884b1e7c58e878c882f0bdc01041b587b625e41648968804300840ea81b4845f00cc1174165801605920dac0e90369104650281fd0c71102e0fd8abe80230034008417182e2124a1fbc1ed07a10f6e1628b80877b079c1e943b584f209f455288a68397072c29043b18762299a064c1f9019106a61a0844309d20cfa064c27d022a29f425384bf09b2032400581a88757130406341af898606ba107c0df13e1082e0e58a0082630ccc1d48330825b096418e4129825216742d4820d0b7904a6094859b041e1682094c20b042e16ca093c127026204b409485388753105c51a423f820a025c56a41b584722d0c0b2409780e2009c55180cd157204845cf80970136027c28e8087036a08fa1d0c3ed17110e7e5cf867d024106260c1818900290e761d48a0f07490e5617689748697017c47e42cf859e123219bc14111d1033e52d80ce865b092c167431b81d203644374273808e09ca133c24b04ce0b62189c1dd12090c2e10182b50c3505fe0bf8b24834305fc0d082068107006404142fb838a0ef2177c1e90f290aa61728514854b0a9415442d9884a28f216bc019163d0b3600d8a2c855b035425e429d8a3e2d0214ac0ef166509de08a88a684e310344ba8959038e1ff20f1c8eb1166035443f41d395e613ac0e981e3129509b617587da84c7117c1318b5d03fe250a131c83b03f6210a130c26112d20b2c47b4261858e0b2447542479596087a11dc7db05d625ba11bc2950fce1f6c0ea87c281c7038c45e423585d6254a116c2eb11fd08ae0ee8998842307844cc417193ee13dc1ed416f893a18520b6c017142d05a6005815e828f05a40b78014828b0dfc3fd410b952628ba03bc23500ee198a084c2eb137503ce17589c0815f0bac3aa4039821200a41bf80390ac5025617589bc807300e408480f3004a05b41bf83930eaa27044d1834f07220b9442889bb09fe19ec33784af069613ba01cc02b005200e403fc2eb0f1d00e6014858d007205b4014837f072619bc1ac82eb0efe1ffc3f987b5161e019c3ed403980561044084807f06160bbc178822b01e605c40b6837f02b60f341c9831f074a09dc14e8329048e042c1fb803907720e7c16c85d30bb218042f8823708fa0854156834704760b3201cc145074e1a5c32586610d0a1554131846d068e025401c8137015d051630285fd0be60b5c1a389a48217042c10882d90c0a17f42ed85d50be6098416b8347045a09b4189407f845604240798171005605b4014837f02b60f34208839304e209dc0a282fb053a01fc19b8146853b0a7434383a70bed0a761dc839f0be905160a283b9073e17aa0a2c681074e17b203fc10b042217b419b807e82170ee41cf82d90ba61764300826108fa085418d407f842215a42ea807f0a8a05140854211874e) (ReplayFast.packedGroup 6 0x754162810f01b2064c14c87d90e0a0d940f68a730e2505460a8821b924a24a407b88ac8393090c20a841b0685068e192860083270b140fe810f01ee2c2c05580a707da1c3a0a8c0ab014e1c0a097c0a7086502fe089810f1171010e092810f01b204bc15885748083010c05f884f017e215405f806100ba210c1f88041150203fc1ce81928083210c1f881510081064e423883b169e20aa0a8c1251452041410d815110ae07744234151945207a408280b90a9101061f8815105ce065c0558041092e124c22d84f7069e19120a8c6fb0dfa1bd417081c8817f017403080bf02a21d9c4bf899d0a4a0b1425384ad097e116c0c988d501fe28a4540895f1696278a0c9c99d15f2099444f860512bd05463ac89731326149405582c5095a116c07b88c901fe28a454089571696273207bc2c5021e03640a840bf80c2017405f875312da2634292819703fa0fc41628246817f018405f80ff14522a0413180f707e219543a4875b08921cd205fc061017e2a0406981050326195438c87490e16043c16280a702a102fe03080bf15aa07040f48263031a0fc432a87190e922c5439a418d92d222cc0c68942817f018405f8193832621fa05fc1fd07e2195438c8749017e1d6a0c9c73d056e22ca07bc97501ee25aa0a8ca39158102fe0ee810f0ccd010e030804310aa213c02e81a3106a210c1f88193076e0fa456a81c102a21be40558041092e116c11082c5017e07b441c40bf817e0a7c2fc43e9824a02e410d8544876f0b9c37c421b8156029c379404380c20174021893504361d9c4bf802f03222b7400d852513c6129c25484d90a56050401d895f014a07b456a889e843725cc32f87588087010c10d892f12da064c0a8875312a200bc00d852503da12a456a852b0bd200ea10dc92f12da086c4da4043876e0fa45c280430ea10fa639e819512d50ede492872f008702ac5c5852505ce010a1c2c1fd0322149416281d50aad0ade1738aae84f7044c4698a93056d00863fb847f04f600821b6c1ef14e509ee3bf87f504f61fcc32886170ff109ee3bf812500ca09ec1b6837f033e159c1c287db09b6080c09287f9022604a45cf8a7f079d0e161698485079d0db61db835580ca1f6a13dc77f04f61fd2191c1fd140a0af65588708831f044c0c7427b80ca19a2056c153144e0e140bb402188fe0084056418f821e1e9a0c6c0d90c1902b63bf87f5015a194437080ab00362dcc3fc40ad898219843e2406f8dd60fa4376402188fe01943bf866b0fb607f401b82bd0d4e1a943e38803101a27ec08984a7095a12ac24a84bf099e116c26587eb058a0754583818f04320fcc0c688110896298c1b8833d06820bdc069802102721e4c07e87a3165a01bc13d80ac857b0af41f988010896298c19e8341062e034c3fc811311a60d7425584cb027a04ec1608217091a0db42f783230bbd0af63e181fd06aa1224403880b06ba114c15e448983fa27ec25684ab08b6141c583899102262cc44004355889629cc0e08355100e044c58582c50fd10d564fd85e109560b04283848908a21fe4089835d06a919ae3ed83b78ffa1fcc20887e68437064c1f881d9043600041db46698cd21fca10dc19303fa0fc40ec821a8cd31f6c5c287fa8cc3185c3e5465f805e1494055801b0322290a32ac2e70a4a02ac5c34043808612a22d5caf514262af223fc42508fe23fa28ec9a30eaa0b8c2e2447f80be1fdc212c4250a390c4e393890515ba238a130c90907e607f4393890911ee1494130831308fd14763da8655105e23f402e8659020a08fc32988a7023a14740fe865f0e52242c2e2827711ca16ac51482028cbf143448046598ca6196228ec8ed0a3a23c232cc8eb10e20dcc393465580c21ed2329c8fb05c61c9a212c05f084a018c328c7f50c9f1b8417187f28c9b07f40ff87cc89831b6417187c4884b017c212421d858e0fcc10e44258efe1304031864d00ce01ec3fc84250fe614343fa44258fbe1f742f3851d09fe10942578ab68c9b1b94033864d0db9130603184c10f061df4368878514a21e02260c0670dc21fd4327852506e612a43c884f90981193e3ee878d14a21f82326c6e90dc614362868a048c970fcc52241d183fe074413e8ae300b1129640087db058e1f9a1b9c02f094a1492186c35b08a60c3210dc3b7043600241b984e088530fbc214464590922d4441e464383ee0efc131463f877e23a22e1c63311d104be09785a281a30aec06841cb83961eba1b9c4cf06e5112651b804909bd0c0e4d5803310b109a61818448841720d457688468397072c134820a89af062c10f4151832605421eac05307a50a8e2e182a30d190b5616a8201141d070e37b81fd0e9d037606e86e88123054c0f583d5089a02420a8c1510386135a31dc1fd03f2259a31cc639015602a44394639914202944894633914e0bec47b407995aa2c1403c45338a6629d2311c45308c918763f681d50f911866558805881bb1b4c36f86d501ba19ca306c27d035f043c48884a71522002400381ae81bf112c1de40dd81ba1b5406f86d2847b03a411e460992c609f446c4605820a28a2300c10f152a2ab22fec01b003221d22fbc7170a290c6613b84ee819b0c6406645f590ae2a0441a4175833a159c1d681748aeb181c02985748be710ac5b082d9079a092c12b82ce821703bc1ac810a8823)) (q (ReplayFast.packedGroup 6 0x5f401580ab02de0b9c0b681f7148d05be0b7817d02e200aa0b7c02b007a05f40d6816f05da0d0e46580d706c905be01e816f035a05f40a9802b0096086c1a1809b039b271c3018aa8835b0dfc25c416f839a05f201ec17d005600f40d68717076a161c52b892902de129a1dac94b01da2aa44aa4171932603b455489c4807b05f40d6802b0156005c1a183b503ce05c401e85e5155105c60be81ad002e00ac4c88933134a078417181710c3d0ed64ca80ed06cb2aa44e341cd805607341758aa901da263a0e6c10902f906b60d681cc834f0d8418f81a701721c2c053854e848f0bdc19c41ad82fa00ac0d6824702fa00ac0ce80df03ce165c032875f0eae1d241b2845303c21882123c0650e5d07360be8065015d06b6032872f0e6a007c54e8a71039a043408784dd0e32128c58e8499009d06760be806507fd00ae0be804b043601cc25d802b048e06b4481819d068624140f7837f165e05dc47b88e9029e073c52b81ff141106b60be8247009601cc25d821b090a13ac4748a5703fe129c26c88f7039e06b417583b511fd13ae1df81f7140e130625484f9069e23ea25dc21b048e12ec43842478436091a25dc8fb14a22402242c17d0853086c0e4434385da05f6030834282e30b8c0b8817c86870d0c214831f00421f9c077848489130d3c3f9448595521fe2214c06104361ed21a1c06500c21b8210dc21b05d60d0a1f4c7590ebe10a43ab434380ce0d0c02f83e90fb6149425484f90bce1fca219c02b0c360efc0a982b5040e061450d839c87d3017c3fc434380be018c370423b83ee07f40ff83bf1291086e092831f08fe012c11d83e900c6086c1a180670c8610cc3aa8a07095213e42f389a288670494025823b07d2190c0808ad10866112450384ad0952116c27c85e7131626b410ec1db043911263a487510ebe076c16383f30bc110ce39e896b140e284c2f343438436018c092831f08fe012c11d83e913761d5c0808ad11396019c4b886430a4a0fcc256845b09d6264210dc063024a0c7c23f821b00ce0494025823b07d2190c1a182af140e129c254849d09f2179c2ee898b084b076c23142af8e161d443a4801d140a076c15743438e7a0d0c43f421b80c61d5c449806712e2086c1b9441b83d6186c1df8153150a0ad4299441583ba1b1a1f4c06307d21d6c4e3806712ea149425484f90bce26a21f4c2e9024a0c7c176847e876f0ba423f438580ce0e521b3c975128625ac53b8972810b0784042409781f6025a100c0e116a501e60ab8200801b003403c41318d1604c2042c01d01090cb6293833c860f2cbc0f382d480e708ec039822d0f6a08ee039823b065a0bac0318306865b1f0c03186e10c9e17120c3c687030e18c2192c88b07a10c1e28e89308477019c039823a856f0ba43f2408185da26fa039c081056e0c1c039803700d101ce0408307056e0c7c21288e30e4e23ac01181d700e6129c2e88ac080e7238c00f849d009e034c2cc8071163a2ae45cf812100e629ea183c2b7063e109419288e30b0e23a4176890501be2404484830711f50c960328727056f0c7c212810100ce0c9415b832d06ce075c0c885c515fe0b8c1f98ad113590d9e4b58ad112f20c1c4b8432d924a24b4171850d12650ade18f842500ce0c9415b831f084a0e542e28add05c626a2192c063064a1cbc08080630e7a1d44568875f07e6075c0fe85e1058e1d22192c06307fd091e03287268153043458e827681030c9404080a90e1621d443f85c505c62232054c081065a02a4123829f12e20d0e528896a848f091c492432d863e109404083250e5e1cf43a88a05094e1274153874882cb0fcc5cc4081864a019c438831f084a1c9c471858711d223dc05481e1054e128c24f84d5096a02041b88b2f039102060b28080864b0c940318870864b0c7c212806500c6238c47588fb140a129c24e82a711ed0b5e0338870859b019c39342a7803e0a9a040c01f01010ade176893685632e1447d42af8b66129a0e4c2ed12090546176891a829b0bb444b40c388fe0084092812f00ba030c11f8061125e03fc0e4814d03fa05440c88525053e12b4052845b11120a2e16281d5043105460a681250e960544386414d824a02e42f5888108662632061c05d018624bc0f181fd15aa07040828125029a0644292829f095a116c10c8831023a04cc09b855e83c701844b640c3818601840f1870d11120e1444041e383c60a2c052829e8517078c0fe874b0e3617ec3b241e38e8222d44c683670599030e45788770e62043c55680a500da035425384ab092a12fc26582d7018604e4145892a82a303a411c82c50af6078c2b9412f88fe0084092805d02a208fc030812501720abc09780ab053e0ac443f412f80c20abc09280b901fe0724385812f0e910ac607f81c9025e25a2157c72f124a21d4123c37305c624b20f1cb25055e0cb20a8c05d00c2078c0a8801b01560a7c158824712d10ac603088b2848f02ac08780d914322aa410dc2e31349054602e815103c6086c0a6c1fd15aa070438c8749021e0b1414c8b0b029a0fb43ad421b80c21cf20f1c0610e5e02ac10d41a3824a22cc0f181a2832703540d1415180c205440c980ab053e091c4b4429f803600bc0c88a6c848f21fc07488b3034702ac55781a30975064e3a48193014e1cf4121c0f70e31064e383870103fa) (ReplayFast.packedGroup 6 0x265a13dc05d036104fe055835d0226023c549813e84e300ac4ca88e1033627aa121c02b01e6025a10dc02b138104de0518137026506c601589d105da025a0d3c10f022623720cec0d90ab627bc297419b821e1762099c5430b7204cc2af418d858a221a0bec0530a8d05a6029814d0baa14fa039c02b00e625da0a6c35d0226150a039c06100e502764e4875d0bfa2dca039c073012f00ac3ff407385da25d403282ed0eb626a44f989c680930c7c31c80a70e2100ae0a68049063e025c23f804b00e602740be821b00560634438801d004a22ac1bf819f09b6159c47483ad11ee05e4078814f13f90276024821b013a1c9a015c21b0092025c18f847f009601cc0a6802b086605f447f8169031b0ac4481416991d20dfc48088f70192229c03880fd02d105f610d802b009223aa0a6c049063e025c214847e825f241447d8323120503ee0e487b4812f025c024809d0436017439340978092086c17587b48103025c2e4407f820a28a4101805d15aa07044ca823f00861c72024c09d063e012403f804b029a020407d80a702fa0cd40978a8100ba03fc121874882fb086c04e804900fe01740d38754829b01fc02e809d01021d6c3a484110ea103ee02e870a8103067403fc31f043600ac040807f004203ec0a680e704f601a40be89c5170a26920bec0e702fa255452689a482fb136c4c88933054e126c4fb8a05134905360248893009203ec18f807f00420d7408988d30956132c2bc888681f700ac4b8831f00fe0084015804910fe039c0538a99006625aa03fc07f0002163203fc04900fd0206024831f01f6020419a8021029a039c13d816f85da271a040c31f03620204010400185f203ac0538b750002029c58d40bb96da081c12c8249017501260b7804b0092027418f818d00ba05f43aa418d82de063404e805d0e92042c3ab416f863e09c40108049031a00ac0b7843303360d7408988d30956132c283857915a6262a0cdc955132214844d2416f863e09c4010818d0436066c01182b7063e09c4010818d0436044c46984a709561274283816f05722b4c49642b991a612ac2838113153a2b4c4a7416f857224c4496816f167622b215cc01f03ae013c06b8ad3118205bc4d142b7934a26ec4998a05003e075c253849d09b2013c0a080d712aa05bc4634271831a0bac5bc87f3140612ac28387f902262b4a0d1c11306a2234a0bec693025d012604e81a31622068c0c6809d05d205f402e83ed03fa1d543a48105146e28a426f80490e6905f617481a3009602740be826d80ba1d520d1c18d013a00ac10d831f036200840d1826d137e130c56084ad08b6129c26c84bf03fa271c15b827112b206ac0b8800b1542232a15bc1fd01362c241da85db15d5068e01081a3004609b44df89370986007c0eb8ac1153a129c4ac849d02de2c04027426d85da00820e6c01f126106c61748aaa83470ffc370418d831a067604e802b0327017439e418d8056086c18f80fb031a00844b781930866190c4a1897112d2044c07681cf00b62bac25388b309b205c20c9c02b013a063418f80210e7a25bc10d8925003e008c4b88113153a250c0b788b3046e176c20f418d805609b207dc02b063e03ec1ca802082df2c74552807101fa09fc1cf40fb80560bac15b409b82a6026a04ec0370056086c04e8659031a086c04e802b11d6149425384d902de1ed40c98a8101f618cc21988e88327086c04e802b11d600dc47186530b89063610d809d02de0c7c23f80f785d2241204ec0ab032606740c6852506e612ac26581a303622a040f8809d07d2224407f888701ee21aa04ec0ab013a10041a1888683630b840c641a38326063429284a90a562a2400284ad08b6129c26c837303fa0674055821b034606c40e6889707da28dc44341cd83fa0d940828ad51452070411f89ff076a03dc4a541b18346064c0c68525095214ac54480050956132c256845b094e13641b981fd033a02ac01b821b063e0d8404e8401036202e444b83ed0aa506c64ca83b5081603ec17341a3857206360ce816f0056086c18f81b112de04bc0c6831f036205bc015896f025e06740c9802f10fe068c52080ff092628a44fb826300b106360828ad51452070411f818c83270b8c0ce8193039a2a040698aa913490fa62e48105131e03dc46243438b9222f20e6c1cd05c3149425584cb01560a7c0b7817d12621004494419384360c7c01b80ab05c606740e68525095a116c170834307d202e40fe802b06ca11ac1da80f70326221a235c0ff1452080c298844307da152a1f4c1fd04360d9411f83b501ee262a1dac8bd08d6232a1b2c9bf08d6263a1a1c1cd0a4a12ac265840117190b9e514894a85c3073415cc0ab053e05bc49b817d14c9073601582e312d506c6015896901de2aa44b8419d806e066e015821b00d105f618f8335025d05be01b802b043600f602580688057066c032817d005606c40be839b02de00ac01e8065063e067430d8b2f01be0ae44f683e8833b00ac0ce41b18e6a16ac3a8419b82fa00ac03282e10ea105f601580650eb200ac01e806502fa2cac1ff416f82fa0194057802b807a05f4015821b005e005c055816f14ae07fc17684a7095205b426c852b05c60bac01d818b134617fc025831f036205c41a181ef033506c61fc81cc82e3026c0d88aa482df05f401583b5007a)))) (q (q (q (ReplayFast.packedGroup 6 0x118c0e081e107a62df449c416f8eba0bac0b689c11392256c36088cd057e045425384bf0402265a0b6c0f3113103e60f0861481e703e4079817481f303cc07c81d3120605bc0b6834f05ca13fc2578a0703ee16ac0ca80f301f2072431f88e283a703cc0e980f90459077e1de88e883a705bc01b80f9009601a417681d301e605bc07c807b120a2404471858711ee23a40f08239165e079c1de80df14f2149c247890883a703cc07c807b07f224120b7c0f302de03e4393417581f2241a0b7c16d01e603e4032890701f200744758a051156129c24e804f01e209420b6c0f301f223ea079c1df02da05bc07980650eb903ce079803301ce02944e4851509e20bb40e0835f13a229cc4ea416f83be01940b6803302de02bc3ab851514a60bb40e0875f14e61d6a0b7c16d03be05bc543809500f60424175808f094e0bb424e89bf02ea263c153893082df05b4019800102de26c428a8a5305da07044dc8a73136905be0b6803303be084415b804b02de074c28a42b782da2a1c572816f03be02940b68033003a023c28a8a5309520bb40e089d30a5601e4215803b03160b62108ca87014a00cc073807b056e2cbc06f837104220fe44c989c50ba6273a108c0e7003a084402785150946127c4c8893309aa12d41fe42118422294c4c881e112650846108893a856f00cc073807b056e255c4aa81750bed0ade00e807b157a129c24e804f0e2e073c1fc899282db077c03d89ab05d6268c0328751056e253c0ff82ed0b0e05b44d4892d07f2269a15bc2eb134626ac0ef802f05da26a406f89a514a626b20efc1df08e20adc0ef82e705d625bc3aa82b914090b9e17580e7003a012c4b782ed137e28145268255094e254c4de849d09b608dc02742b785d627040efc2b705ce077c073801d134a234c253849d009e076c4c541df81ce00745028a4d04aa129c24e804f03b6075c0ef894b125206b44c941df81ce007450284a7093a077c027425583fa0fc412a430383b62632173c2b70606272428a81db132d0b0e08c8a93151d0ade15b897912ee25ac0198a5312e10ade4b58033072a112c1e981c10a2a25c2147c3eb14890a06051813084ab27ec1c88ab282db0294017801d140e05b425684a90a1214ac01d83b9074e0f8207cc2eb051e095407c89c0837f0a045c981be851f0bac07c806712dd09c60c58b6084ab0bac161411792e60d3c4b540f980ce03e419a89710586272207cc28f04e22b5c18080f9022e0c7413882b700ce25dc07c8b2705ce112c12a852712f22e8c2c584530b0611f42c842e7870a0ade138833505860ada138c33505ce09c431b8ba085cf0b0c17342b7851e09c459380f915ae045c17689d10896111422b899701e20adc24d89f709de04342ae82f386020c72173c2710c6e2332161c2e704e200bc50184a7093a0adc1768209051e265417982f90d921b2c2f8861b077e264415a845d040e18dc12588bd0586024217cc02f140612b428484a7093a07f423180d315a22664325899085e709c40178a03094e127417682b7132a0bcc23180d3125206445688aff07e62662173c271005e280c15cc4a7093a0adc4c7428f836209c415c810d09de129c24e8001131a03c423181db051d0b8600089b485730ae400088c300f62c9c56b8adf08260c2215cc271000218dc4d842b781e21092158c00112a226cc4d889b903fe0abe1f78afa851f019c4b6427d936226e44d08aef136509c6031827084f700044db427180f61d7403382af0e790956078896884a323dc031874884870c442c4421b80022774047890e82d7044c0b5808e81cb039428141cd80021d9438d874b09921d8a0d8c0011625069e00087f4833b013c17581cc8337077c2b140b5863a02d457b417d85d622420b5c359142905a64dd808f11fd05360ee83ba826f0294089808f15260e5a090c05f0e4d04660898b3e812f00041d7402b8ea6000604b8137005605a40908001127225dc0c889ab09fa124c27b85e7139100060908169029a000401589c10c8625dc0b5843312b6046446689ab0aaa265a0b5c137002e00ac44c899703b603c4027849b13ee27ec4d54119820201c408c4169800200ac02f87fe812f000402f82eb012d04de01581370eb905360a681b082a31cec39080c90ee9053602f8000828f22dc13e8946826f018c000412180ce00060158001120d03360a887bc813f0cac5304001800200ac0d388cd135627245058b0d1675027617588c4810f07140be4073824e14bc09b855a80930dfc1e68a79051d00060438081009200ac000821a809300ac04f808700e60124066809d05c626aa04ec02b01fe2a0404e409f80ba021a04dc25504a204845b840878056021c4d589c9085a1d72043c087048500064e480011131021e03982b1029a01c407e8b1d00462ae45cb8b9f1652027c0438a7b02d6026c0a384bc829b00ac04b80ed113200ac05389c906062a6209fc06112dd01ce015807316de086a066c02b0eb901ce066827b036201cc104802b063e04740d382b1058a05340828169015604fc0ce88dc82d300ac38f819b0ee505361588073019a09c401581a7023a09ec0d8831f009202e40b4814d063614ba066c27b036201cc104802b063e08fc02480b905620b1406680e9114a04fc38840cd81fe0c7c29a8a33019a2ce429c853708620c8429e42b18056) (ReplayFast.packedGroup 6 0x2bc01780d7011e2e4425484ab061e13e42838071091200143fd842b0fce0cc407780a31569038600287b481af001403387b4815f001403286e080e300140898070813f00140d34097862a0bfa04ac005100101c65908800809b00143fc403d886e113a016c2e50b55008e01986190e11005e0ff82bd1579001600b80650009007e1338b1908320f3a002c00501e6224c0028971003e00f422c802d00c6008c50184a7097e1274002890105d602bc08780d7018a26440018232807b062c00f806300460014176803d009a2a341828acf12e2272c237899103fa0fcc0ed8acc809b0014084403d800a271a011c0051391007e002800113610016000800512da007c002800100c623f200fc00504f6001404b88d3094e136425f849d03fa049400280f300020134175801f125e223c4d78023035605c40058aa11185008e000800511a6129c24e8113009a007c0fe8023007a0fc4333401f8002007c076898c809b00140ed803d80022632011c92f1366136c4a8401f803e2a5a002c063000a05d417582ed12ea03cc475811301c225bc06b84c7060a2b3c4b485a912f10016031804b000a22ac011890703fa0bac47f8a8d114e1664575402381e621c2002c06305da03cc002802303ae071c44b887510f2009420d4023802e0bb400280f302fa0014079889701e6226446984ab099612b422d81fd0226221c16285a904322c2c44d818b07e2112c44a85f307a50016089800513a2265c07682eb13822a3418288cd159e131c5b189d4800b07f446984a7093a12fc26c8023038e06ac17580050016013c55080ed0731008e175803d05d6234c25584cb094e12740fe8023009a02544a9898f01da2bac0ce88c500e2045204ac8d30956132c0fe8a8d060a176c5678aeb0232233a026c2eb03b601344c78119060a2b3c16d403d937e2a3446589a901ae066a00bc2ed02de00f400b809f0246232a01ec147002f005c04f803d02de03cc17580e1012a231c43588c500ce22f445380f50ba619dc467409581e605bc04f801705d6038401e80951126224444382d701e6023c07684a70ba6127444d8615038229ca04ac0f302de027c00b82eb01c200f40b686c100ce23fc0b484a70952127427c80f9131e18540e7823508e206b41a7809481f305bc360803d02d2129c24e88ff126203e44c740e1916621fc360896e813b297411482d8802f05b40b7803d013e02740c286c10a4a129c24e801705d6038402781db131d0386175816d02de00f404f80e1013a06143608525095a1424104802f0096034c02686c7137a06c41f989c3085601a450f8ab9028629720d8c1fd15fa0f84522818b071e2e544e1418582da05bc01e809f01c2061429284ad0a12129c24e81fd01e606c444381db08c6034c568864b113506c6079817c813b03cc4358525094e127404e8305117a076c23180d3067d061617688cb05da048c0a3c2ed01e6225a091c6c1160504561df81530616038e00a8185040d03860b7809f01c20bac05740e181e6224a057c8c70d8226ea04fc03d002e05b40578991013e14944fc8232813f02bc04f8970815f027c01e8017057e129c24e82ed015e26541198974815f05b40b7803d013e0afc25384bf093a005c1758115018203cc07180af046603844438123038217c45be84f28247005c11982f881c300f415f84a7093a005c079816f013e045425f82eb01c602bc11980c1009608dc44384630246035c2cc40af92d203840578201018e09e4492861b1285038e0608017131e038411980af018e051c5bf8926813f00f40e4809f171e0afc253849d097e045407082ed015e0804063893712b209e40f2409f807a072415f84a7097e1274175811502de06c4060816d00ce027c07188ff131e031c0578b5504f224c430d8952813f0afc25384bf093a045406080170096074c2cc88f7013e031c057820103be07045248b7d11c5074e15f84ab0a0e129c25f849d01ae118c5cd81c103a629cc4cc41d381ae118c0e08b2d04f202bc5aa81d30cee24ea0e9c61b14e625720e4c067007a072424d89f709de030423741c993220384060801705da02bc02789c71266073c1ce89548363030401e80f300ce047444980c10096041c0798887057e129c25f8115002e038404f80c705360a4c14685610ab214442ad4187869e268a0bac0f310fd02be0f080e108c500f63a883ff036212ac28384a7097e05d40b7816d0eae061c393803d015e1b0438c874917362d543af80df0e6900f601e81878eae06c425484f9095a14240ba816f02da019c39e81fd030e112405880ae830f07f4019875907220fc416f83e5068e061a0d8c03302da28143ab873d151e0b320bac0f30e1505be015809702da05d40b78001039225b40d88b2b125d06c6000816f039225b42c389510362074c0f0898c83a7079c4d880df1372165c22980670c420d7c47e41c98002005c017852503fa129c24e81c9125e075c0c8804f15fa0bac06983f3135e2b444dc41c98a4a129c26c8001035a25440e382eb08aa26bc13c8aa5131a0bec461417582da00044d9817512da0c0c3634175800205b40ba892f005e07bc0e482b10b2e0c1c13e41c9800205b40ba892f06da2c4a0bac001136606544d0416f81e60004447416d800226dc17589c10eba05b40b786c11392233415f84a7093a265c17680e113a2)) (q (ReplayFast.packedGroup 6 0x1312005c07100c20204038805b010e02f4049805d018a149425384d9001605d4007814112a9003e02d89328017024c0058071001e10ac05e808701020174062805b03da0a841fb81ad07a60ddc220813101460a7c499400f817a024c02d800f024a01c419a80db03da0fdc1e9837d01ca2aec01e899105a601240de81bb00a2004c06840e5817a036c04981ad00b6272c043808100e2003c0fe805d018a1494256845b00b60d8c16583f3162e087c0c888b081b7021c0408071001e07f402d8203024a0f6c4c882d301de15d40b481c512c9031602d8756812702f4040808703fa003c02d8071018a281425684a908b6142427c809300ba036c1f8834f07521a7c39b810913222c1c39940db80b62712049c0870102003c0628a050956132c0fe805b00e2036c4f4836305960fcc58b85e111b607042e4805d11461dbc075809281b7021c0408255018b016c4d240bd85d2016c4e3408792e2016e040800f0226021c02d84ab0a0e0d641a98451099612a427c80bd018a25e4038805d0016036c077896881b70d6409e82c1091610ac08b873c810f02f406289790d8601c402e800f06b207dc06d896901de021c34d82e90e8a07b434a81bb0e7e0f4c0ac8279086e2a3c561843b088e039420384a7061e1c5417f8505048d021e00780bd01b60d64040812500e205ac5c8845107ba0c3c17480f7010e2aec4ba4087817a01c402e808681ef047415240db810207fc05e8942818b02f4007811301022c8428584cd052a25a205ec00f02260204560810b0956141c5908999001e0d640408113158212ac283835303fa002c05e8203018a18c41608451042e0f6424585cf0c5e10ac0c040c5801e0494089808103fa0d6405e82030b5e28cc31340bd8102003c089810b03fa0d640928071017a16bc51982e90c4e26540f68631042a182a05ec00f06b202040898ac10956141c1a9845103460c3c085812500e20234174899503da0a942d38215042616e40bf859e811b0aec5628206810f003c39e85cb10fd0206040807100c225da040c081001e27241ac8113011e12ac2658679132d02060a3875c801709ec0388061001e020408780db010e0494038800105d2051c00589810e8200bc556850f15360eac253888100d609e428284bf004e26345b3894503da06ec2c983d3040e10ec12480bd163202344be82f706b20ce2005c081001e021c000800b099224f4007800b0102043c56084ad08b607f40a380c1066a0a2c0c881cc801700040388087001e020406d810f1582129c26c84bf01ee0314001800b14de09e42678147018204943a5892b032205044a683f703da06ec2c98371023a068459281630b4208542ce40f7828e0ba40008769030a2652040c157000203dc45a800f024a01c404080f702ae00040a38741001e00040ab80f71102172c4be415782ae021c0bb81850002265456e892a830b1494256845b03fa003c043800105d224fc0bec191051505de0ab800102ed055e0ab800f00e2000402e874b02161d920abc15702fa07f400780710002149414f8191095a029422d828b117e00044448abb129905f6043800f00e2000445789231576017443b87310b9624f20abc0870002055c29284a709b205044974177828e14a20abc071000201743a940878002021c461807100c200044b682e9000226d40bb800f02ae043c56084a7097e29bc13c80010c3625420bbc00f02ae043c56084a7097e29bc000885e82af01c40438061001e00044c188d7133e13244f0408785d201c40148061001e0494000898d04f625b44da81fd1502020420d805d111e254410180b90ea60294043400f801e01c4000834a801f01c402f800f02ad03de0308070801f051c393800f1206241c2608524801f03dc007815780e20184475400f920e05dc0078147030a129c26c833711c5003e0ab820900e20cd40f682a107ee0f4c1be817d08c200f40de81bb0026003c068418583fa27ec292872882fb051c0be872682af241c0fe88a7120209dc53e84a7095613642838b2102ae170c4834157841205dc0a3807103da0a841fb83d306ee05f4396844108562b1c098815704e60b620bec37702ee241c4718909053e1104215828082ef03dc038817583e229520b8c15303d200a410388a90496288c508817682df0984475416987e60b1c315414780ba01c61748070825b1ffc1c887fa80e301c400287fc80e3001403887f88247001440086230dc101c60388146816b10ac0318ae7147e0c3c17882df016a2d92038c169000a20040918071013e018c07a81fd000a19b43f387f30dc2149425684a90a1213e41a787fb085604b40d6837f0ace1f3c1e0818b038a2ddc1c783e705821144510412d800a1fcc03186e10a4a12a427c834f0ff610ac256845b03fa08dc3e18191053e086405182c115ce04b451f416d800a1b1c1a787e903aa1f120b4c0f5028e0fcc0fe835708a6048c0318169087e14b421183e282d3001423286de828f01c40a1c0050fb5048e03880050fb603d4070800502161f9a08cc2c707e6199208ac42b16c201a41e08047033201145b580a081c712342f68a33037d0346071859301a2081a071c27f036e038a084c3bf0c3607ac2e6830b07a21104143803900ee045207cc7cf02821f0a07ac0050ffd03ce1bf83ce80e300143ff800500021fd400287f9000a) (ReplayFast.packedGroup 6 0xa442f04015801a07540fe8005058e0fcc2f087b6801f050c002800f0fcd004e01688d2801f03d40fe800d000a0754162800f0026207c1f985e1100d004e002800f0016204c07a800d14c62b3c403837105ee0c1450285d70f2d003e162800d03aa03d40fe815b0016001408988d300262c2c25683f307e2116c145818b001e206440a8b610be62e54215837705b2146c0c181b8801f03d40fe800d11a612b422d828b031612a427c84a7099e125416281d502262c2c1f9815b000a005400f802505a6202c0198041006a0f3c1e1803d0a4e0e3c0ae82df001e0d1c31e403586e20f3401a40418b4a0234303403d8b760234314403589e60cf420b879c804b17cc539401581ea0b1400681d503fa044c58588d3094e133c24a83f107e600144108a630cee2b3c1b884170f31004e002820303e613d42d18a330c0d003e32082d10b6d0036009801500c200a4012805f03e22a040bd805d006a00f456a8b05083605d453982d3009200340208043001e016a020c0510d39003e01e800d03e20184539802915aa106c1018175160a017402f804100e21c1c3a187230e8e25e4007871480e300f40f8806114e6017c02e817500522b5420d8203001a0104540805f00c20b4c01481f115aa106c1018b0500ba11d42cb815104a6139c25b81730252053c13b877308f21cda020ca7305a625a43a681c313321c941fa81b50c5500360f8806102f600f402f8a7300522b5420d820302ea2c1454080d3005e0104006899909f611d44c88597058609dc47c85b111cd016e274833c801b00f40f8804900c200a40f8805d007a05d402f8a8115aa2c1420d817b14e60b4c028804309d20cf4030817b007a00a40f8805d02ea017c5408ad5160a106c53982d300a2010c274844d001a0eb45538332801b01840bd803d005207c402e817500be2a0456a8b05083629cc1698051008613a4226840700b600341248869016e0cca02dc07516d100360f8806102f600f453982830052017c5408ad5160a05d402082d30836080c08d800d096e11bc094400d807a017c0f88a8100ba2b540148b0500c2106c0bd8a7305a601440ba8043089a101c27480410406016c006818906661e9412983a50252247408788de80b70bd419787a508cd0146213825f049e096c1fd84030842090405b8289065e0cec14b40418836080c4b480410d6e1ae410786c48083010c0208049888a0f4a021c4fb06dd0106539897901a613a41e88383067a13ec0218041110622ec1078986808723d42e98988808309d41f7897b0476145a01ec061001625bc02e800b0eaa00e40058525095213e40c3800b02ea26f201cc00b138100d601a800b000226ba01ac05d03e2017c014806115aa2c1401c8a55006900e600089130ed6267c45088d715f2260a01ac00b000a010423f4025800200944eb801500c225d401a8015005201844ca803903d2054c01e8ad5160a010c02484e514460e04120824902e206e2024c1531509010e0a98043015a06940dc4043880a184a01ec00b004a276201cc0250016276401c802511a20054012805f121a00d407f80891672184456c82f700d61d8444e89db010612c4292403981820054005803912c6182402f81c5122a15bc0d740398c7600d400a806100be03041018905058a00e45a68042807303041628043038a1ce457c887a806b017400a4025802a0174012801500c21d6c4ba82e5161e2742012c01500c2002c012876d0ef21ddc3a2805f03fa1cac4ca82c500fe1c3c3bc8a050956132c25384bf00161db44ca80e9058a1a840008769006600a43b881130ada0b0c09c871d0ef6028c14e842b02aa0282012c9c7001626fc00a806100be0b844ca80250956132c4ba890502260b142598897088615c2012c08f13f623cc0fe891e802b001400a87fc802310ac012819f078e2e5416c818904ae00440a58a5c805b12b428483f303fa291200ac00b000a000400a80218042203a00ac00b000a1fdc002802d0fb600e407a81fd002a018c0168005006a080c50284a7095a12fc26c845b0a1200f43188049012a01440a283d1079e0704293857d08da18d2028c39108e60132024c44b14c603cc0a283930a2d00f6012800507e60fc40a283d114c607044cc87c10fae208413289ff033e1eb40a7856702f22a341d6403981ea001401c83f307e2202c0a28a62807303d40fe801500c600b40028035100e1edc3e88ac9095a116c5a887e8802b005400286e0805b02bc00ac0050ffe001400a8145005a00e40798a63000a05141eb81ef007900e60028015028a00b4017844b00721934101803d14aa149c0e08059095a116c40087db07e618d423d8630807b00bc00287e30fa620843f783f3058e071421a4039800a00540a281ef07a100b60f5838d0c36054c5978482802b00dc0168015006b07ac1c6861b056a081c22e824b0122054c56385cd0d8200e420d40158c36296c0a981eb0736001459780df077a01e416a8ac7088a00e4102837b03d604ac0a9807709d2198c00a8097006900b600287cf000a00b40a182a90fe500b60ff81ef005a29cc0178005100e0abc4054013802600143e1401380c224dc00589311272004c02f88e28027017449981250026249443a823f004e04144568285125203244904013924a1cbc4698137094e24ec25f844b08722ce4456400f86be))) (q (q (ReplayFast.packedGroup 6 0x19b404f805915e212b4228845b0a120144591842b14420e3c16084d7078900ce00b803301ea00143ed80050c9a0034031866d00b212b4284845b16461074228805100ae1fcc002812c80af00341f6809f14420b04206857c80a300341f68122806700143ff809f002e00341e480050c9a050c1f680510f6e124401985e106462bc416080cd08a2114c51087c080a3003400b8143000a19345648013094e12b426c8509164601a404f800501f21fcc40080110259012603683b2808700143ff81230fb500b600680050ff61b8420a87e6802f0054033809f005a00d407a800500ca19b4024809f005a007c03280f5001a00d400b80a3000a19b41e4806f0dd61b5c3718113151e0e4425684a909561b7c28484f9099603a41ef82df068e04ea00bc09f005a00d407a800500ca19b40218017009303840028a8f095213e43fd80050911005e006809f005a00d400f80f5000a019433683c900de1bac36b86e3002e008c54783910db607dc25684a9075a1b7c523850909f21b641ef82df04720d1c3234043813e0014198833306020c7412c825d14ba08a413587fa806b0194033842b008600d451f82f30661010e12c825d013900d605b87a504960b62016c0050ffe035c0028801022600341f5845306be0a8a00fc0050f1e007c030887e803f007c02f8870803f0634002878f00c2017c43f800d1132221c43881dd0226003e00681fd08ed0036006815b001e007c0168035024a018402e8051089601240da82d300ae12cc28c804303fa01c44698013095a266422d81d502fa016c3894071801a056c016801f001e014402b84b30a3200d4092806108960b4c0da804913220754449805b81d208e42bd80530c1d010e4e4800f005a007c028844b13aa00d4089800d02b600b400f800f00a2015c259851900ba0494021806108960b4c0da80490a4e1114226825306be01c431e8475023a2e7c046833f0afe147c5ad842f0c4e0c042a6832503f201f40f6887c80af00b400f800f006a0184028844b036a012402e800d02b6002c002800101861dac4f0899f13ca00bc0c885d3026e07545bb80d311420e8c4b04049801e0184016800d02b6002c00280010092030c4c14049805a007c007806112d2017439f8051006a0494259804912f206d4169852704a601cc07f805b021a023402b84ab099601d41af823d0c4e195c32e83dd110901d6007806112e101ce007801f005a01442938035024a018416981b512f2047405f80718b7e16e423485bc80b70cfc194812700e6150409a813280a30f541a0404988960f545684035801e017c01a800d001e018447d822f11d500d6007802d001a012401a801f00be01440fe872711d214940f684ad08b629cc484816511ed0146007806100be23aa024c00f0083017c483402d806a00b40058754805b002c007813f005a010404784ad08b600e4006800b03fa05f44c74041807200b4006804103fa1494256845b02fa2642020c00f007b002c09f402d8016003c010c05f11fd007e006800b003e00844c289e703fa00d43b68525095a116c01e802d122900f60be8994806b0174007402180422c440074021803e00844ba402d80be003a010c2e1001e00344e8829f0966017c44b80a51209007e030800f800a1ff400a809f001e0034002806500421b0401686ef10121e6c00d8067000a1bbc3df80a50fe203a440e801f16e600f417287fa805b003c033800f013e00b401e8005006a1fe201ec44b14e610ac1134035812a027c007806500421b04016804301360014006815b08a600d42938519008200f40698a6b165e0f440e087b5000a044c14c87ce806b00141de83d3079e0d040e0837101a60124089803505321b6a024c0050f66072c3c5404384be093c05b868a80831b5c36f86d306be192201ec0050f6a00d600285d30fcd00b600287f3001e019400680050dc200140ca87fa8043003c04f806500ce047401e8305020e00b41a08ad10a4e008401a80050f761e2c453820f0f6500f6007806700ca0474002833f067a2b3c0698527003e1ed401ac005031e02542b587f88043047400286d70dd21bc40c7856a803f0014377881d0f7e1fc42e98822801f002c0028001001e008200ac00b000a1fda007c143001e018c006815b0016001400a88170c3a1b9c363802f03220a7c292881515fe028c25483f309f2201405a8818802b050c0078063001a056c0028481002a007c01681fd01ba08dc00280630cda280c256845b001a06440fe8aff04320fcc16080950896148a016c0050059007e00a800d02b6003c2408063000a007c016c7f10dde1e6c3d5820f1039007e0a1800d02b600140fe801f0a4a12a427c802d02da1fba016c14303fa007c007800d02b6001400a848103aa1b1c3cc87a9041e206a00fc00f00c600340ad8005002a120406e4015801e050c0318005002a03d4370800d02b6001429284a909f205b43fd4015801e2b5c1808b270896111435680050ffe001400780630cda050c00681fd140612b422d80150dbe05943784015801e0014031866d0286280c256845b03fa00340c8829f01461a2c19281c1094a0862007c0f5001a056c0058005001e1ee43d887b3002a1f042258a63159e1edc182856507a61e2c53c87af15a208e4083801f07e21ef4215848d01c605fc2f9401f801a07540fe86250366) (ReplayFast.packedGroup 6 0x17402d803f0ce20d744d2405b80b6008a01fc03d0096064401c83b7005a07641f68065003600c41628a31007d019602e802280b70b8c0074059941a137c0be4007814a134c26a8387092e21b40038166800300041054057800217d2028c0010b1d013600086ae80930004416404780022112022c0011055010e00088388083000441d403d800220d201cc0010efd00de000882680670004414402f8002212a016c001108d00ae000885a804b000442c402380021be2010c0011049007e000883e8023000442a400d80020cd40328005001a0054012800100ca005419a800d00c6008c225833d003e00441ae868306222132008c00100ba1dfc009800100ca005419a800d000a018c00883c9005611842258a6307a62b3c33b8ad1003e09a4426882700420704069801d07360e4402783930946126c34386850a1227d41a48347168a0f9421c85c7107607dc41580cb14560e22015c001004b216c165845306be0d32011c00100ba00443bf401f862e0bc418e8327049a0964167401180020bb442b400d8002001400183f307da0fc4031805d001a0d0419f801f1066218c42e8787132a03b4008831710c20d74121401f80020fcc00f400d8006001403183f107da0fcc010800c8023000402e806310ce1acc432878704d20044215883706d629640228047108202845738333022a05642da822280430004001885510b6215c539844b08561234159822500490036000806307da0fcc0058013002a005c0068317067a007e225885a802f000441740158002214a009c001109d003600783110019003e000884c801b0d7400680fd023a04442e0400d800200342a880a7104d003605d80470c5a08342f7400b8002215a002c0011085000e4288001800a000c000805d0ead000e005800f03fa0034000899107da1494256845b029a28dc0ee840f03160e841c7841500be000c0008917172a2462007c0011391002e005800112e1002e030800580020132001c09f00ba09ec00b800b000a11fc0fe800d07da00040158525095a116c51b89908003000400f89b7002600540078ad50382017c054801f0006002c002800108fe00cc4c6400f803e005402f800f00060034005800113be243c10d83ed03fa12b422d8a371335007e005801f1382000c0078525095a116c00681fd003e005402f83c900160d9447f401f8026005402f800f0006082403d800d001600040828ad5060a1b0405481c1063204741a284a70876144c00f83ed03fa2b741d086c707960da401082030b5a0bf420483750a010086009801500be003c00186c10632129c2898305020a0d1421d800d15aa070400f83ed07960dc41d0838f15ba009c08f820914522a2c03786bd0351007e009801500be003c00186c1063212a42958305020a00bc00f89390322006c01d80a3048a022a00fc015002604143608a29000623344cb80c912b5005604f800f0006082401b8013001a001407a83ed03fa1494256845b002a010c3f3802d146e02c43da40038026005c00f80f50042003c017800d0792002c00287f7060a1b0403380a90f421ed404784a7095212ac25f852b09f2141c5cd88010fce074406c87f30f9e031c1d8834f04f2000c3fd842b147e026405181e50b360daa010c143003f005c00984b30079005e04f800103c5003e00b800f00c2064a00bc00f000a1b840028354801f003c04f805d0056003e00280170dc200143ff80150026018c054800d000a07f456084ad0a120a3c01180b3001e1f0200bc05f002e09dc005826d0026007c02f8ad500ba070439380330e91007e02e875c802f004c00586c104d9004e006801700ba018402080130e7a1d243a884110241004e00b8021008200e403080ff001a0f24024896b002625cc16e82e5124a28a41b34013802e008401c8061002601244b4800112da184417b80ff003e017c475808f01d2129c02884950582020c510806b019d01260208525095214ac00683a1071e007c00c802f0026008401c80170002017c02b80a5009200ec4c6818b032e2e544c9405780ba00341e4800b000a11fc35d831311ee0a740ee812f081e0de41384041802e018402e801f12ee1d744cb804100930b1407480508073005c02e801700be00e445380490e3200341e4808f095a116c46681fd0769012601c8057116500e602b80390e7a007c00b803900be01640fe80490e4d01663ae8039803e01b400b86b1041e035402f88f68027015c01c8017001a0f2402c82d300b600340da800f12f225a4229843d06be1974293865a801f044c006800f002608aa037c93b11c6004c492405b80ba05ba007c3db001d016600b805d0072007c48389770eba04dc4ea403980be005a010c0170072002c010405780c2005a01cc01700c200e4005896e807300e400683ed11a607f4256845b146e002c4c740518226029451c808e80670b140074017803e00341e4801700a203d4019805701f600340028013101610444cc4057800a1f7400287b112f2044c50584ab099608f44b4403380a2005c00a809f006609a402c805700d1016600b80050fb6014407a802383fa003400280590f6e008c3de4059801a0fb40fe800511a612b422d8509146e2c8c3f783910fd1015e04f800d079210ac00881150b2a07d41c581591509014600287ff000a005c3ed8063005a00341f681fd000a)) (q (ReplayFast.packedGroup 5 0x3c00c80130012000401c801513e600a4011400b801a0404004801515a200ac1f7839b06190026004800a8033007c00c82e9003f000c0068305003e040419f401f8006007c176801500060034360846f004a0034360811d060a002c567832d00d6005a00fc00d060a00e4082833e8037001c00140198032002a006c0070006006c006801d80ce005a00dc00d006e005c002803b0072006c005801d003e018c011802d03b6118c0128063004600b400284a308b60084321837f14c608740154021893e12d4295849b09ee128c26a8025002a003c52880130062001401e819102ce021405182f7016a0cfc196802b0292046200fc00d002e018c0068023007600e40028011004a1614007401d81e200b200dc00d0076006a006c009001600040928037001a00bc00780390046029400e80e7002a0094543801100422cac01a802d0056007c1af82c9094100be004800b000200e40068023002a004c4f9800e80130bb401c8009004900a60148063002d00a602e803905d6000c006c00d0049007e02781e10079001e00380250002007a013c45f143900860008068803f0024005401b85da00e200cc001000f0bac01c4001804a018402e8023000a007c000805f0b92001c0208017005a011459e8014800f007c000802700aa034c2e4805f000a005c01682c5000e004417783d107a62b1c01e83710876053c00d819103aa058c26984d109da138c15585690431001e000801f0b92003c0ca839d0079000600c8005003e017c00b83d106e200f40c88037005a00040ea800702c1006600f801914aa004200cc0290836001400782a916be0064010401f80be0174002801f03da07040118263005a005c02080591495007e029805700130ba40018061000a0024082810301fe01940228017005a00dc16282ad002900260308005003e0194004803d002228a402082a9001d007e00f800900c200f4002805f07da00b400b802f01d201443608036805f0184514820300520154092801f00ba15dc0fd82310086013416285810bc610ac0d484b302aa09bc050401f80ba008c025847f00060024030803d024a017401f8047005e0fb40ee806d017217a401980e90a7603fc0248b4f003e07a42a4406d805e0494082823f145201245a7801e807f049402e80ab000a00b41f681dd007e041411f8a29008a2d3c020403f824a02e401b854901d2014c29d400980c200fc001805d000a008c1f681d9001200ee02f80168013064401d84b3001101ae2b5802a801300dc052800880770884162802c8013006c0ad84e109c6133c295803b001200040af403f80c20174025847f00460014009815b07da) (ReplayFast.packedGroup 2 0x290012003c00080390032008c0018013002a27cc00e400380460024005800d001e000401c8019000e009400980050006005402d831113e6009c00b819102022b4401e802b035a190c1ad83f3090d002e00d801900220094009800b002e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17543 : (runProg 6 (evenMask 217) (s17543,get4 s17543 0) p17543).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h34 h38 h72 h94 h98 h103 h104 h112 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u100 := (R u104 (R u103 (R u72 Z2044 72) 103) 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17543 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z7000 u34 34) u98 98),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1175,(R u121 Z2933 121),Z5411⟩,⟨⟨Z480,Z7231,Z480,Z480⟩,Z1493,Z3291,(R Z5807 u120 120)⟩,⟨⟨Z710,(R (R (R Z7448 u34 34) u98 98) u111 111),Z710,Z710⟩,Z2144,Z3712,Z6748⟩,⟨⟨(R u91 Z971 91),Z7670,(R u91 Z971 91),(R u91 Z971 91)⟩,Z2582,(R Z5144 u120 120),(R (R Z6892 u71 71) u99 99)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7033,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1227 u8 8),(R u121 (R u91 Z3029 91) 121),(R Z5493 u112 112)⟩,⟨⟨(R u91 Z558 91),(R Z7276 u119 119),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1513,Z3376,Z6020⟩,⟨⟨(R (R Z775 u71 71) u111 111),(R (R Z7491 u34 34) u98 98),(R (R Z775 u71 71) u111 111),(R (R Z775 u71 71) u111 111)⟩,Z2229,Z3854,Z6778⟩,⟨⟨Z1036,(R (R (R Z7734 u34 34) u98 98) u99 99),Z1036,Z1036⟩,Z2654,(R Z5204 u120 120),(R (R Z6922 u34 34) u98 98)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z7104 u71 71),(R Z166 u8 8),(R Z166 u8 8)⟩,(R Z1356 u94 94),Z3186,Z5607⟩,⟨⟨Z618,(R (R (R Z7353 u34 34) u98 98) u99 99),Z618,Z618⟩,Z1606,Z3446,(R Z6442 u119 119)⟩,⟨⟨(R Z803 u8 8),(R Z7567 u94 94),(R Z803 u8 8),(R Z803 u8 8)⟩,(R (R (R Z2379 u102 102) u109 109) u112 112),Z4926,Z6822⟩,⟨⟨Z1095,(R (R (R Z7757 u34 34) u98 98) u119 119),Z1095,Z1095⟩,(R (R Z2694 u100 100) u120 120),(R Z5285 u112 112),Z6945⟩⟩,⟨⟨⟨(R u104 (R u72 Z395 72) 104),(R Z7155 u71 71),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,(R u27 Z1395 27),Z3264,(R Z5743 u120 120)⟩,⟨⟨Z679,(R Z7395 u119 119),Z679,Z679⟩,Z1826,Z3546,(R (R Z6721 u34 34) u98 98)⟩,⟨⟨Z905,(R Z7616 u119 119),Z905,Z905⟩,Z2448,Z5071,(R Z6853 u99 99)⟩,⟨⟨Z1112,(R (R Z7825 u111 111) u119 119),Z1112,Z1112⟩,(R (R Z2829 u39 39) u53 53),(R Z5376 u100 100),(R Z6977 u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7007 u99 99) u119 119),(R u1 Z10 1),(R u1 Z10 1)⟩,Z1201,(R u57 Z2954 57),(R Z5421 u100 100)⟩,⟨⟨Z507,(R Z7241 u94 94),Z507,Z507⟩,Z1499,(R (R Z3314 u112 112) u120 120),(R (R Z5847 u112 112) u120 120)⟩,⟨⟨(R Z722 u94 94),(R (R Z7452 u34 34) u98 98),(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z2167 u98 98),Z3756,(R Z6753 u94 94)⟩,⟨⟨(R u91 Z982 91),(R (R Z7680 u111 111) u119 119),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2591 u98 98),(R Z5165 u112 112),Z6901⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z7046 u71 71),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u72 Z1244 72),Z3069,Z5536⟩,⟨⟨Z580,Z7300,Z580,Z580⟩,Z1518,Z3385,(R Z6084 u111 111)⟩,⟨⟨Z780,(R (R (R Z7512 u34 34) u94 94) u98 98),Z780,Z780⟩,Z2265,Z3880,(R Z6784 u99 99)⟩,⟨⟨(R Z1063 u5 5),(R (R (R Z7738 u34 34) u98 98) u99 99),(R Z1063 u5 5),(R Z1063 u5 5)⟩,Z2658,Z5224,Z6928⟩⟩,⟨⟨⟨(R Z191 u100 100),(R (R (R Z7119 u71 71) u94 94) u99 99),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u91 Z1379 91),Z3196,(R Z5637 u112 112)⟩,⟨⟨(R (R Z644 u5 5) u45 45),(R (R Z7358 u34 34) u98 98),(R (R Z644 u5 5) u45 45),(R (R Z644 u5 5) u45 45)⟩,Z1622,Z3470,(R (R (R Z6494 u34 34) u94 94) u98 98)⟩,⟨⟨(R u72 Z817 72),(R Z7573 u111 111),(R u72 Z817 72),(R u72 Z817 72)⟩,Z2389,(R Z4962 u120 120),(R (R (R Z6829 u34 34) u94 94) u98 98)⟩,⟨⟨Z1099,(R (R (R (R Z7761 u34 34) u98 98) u111 111) u119 119),Z1099,Z1099⟩,Z2753,(R Z5317 u100 100),Z6953⟩⟩,⟨⟨⟨(R u72 (R Z400 u71 71) 72),(R Z7177 u94 94),(R u72 (R Z400 u71 71) 72),(R u72 (R Z400 u71 71) 72)⟩,(R u91 Z1423 91),Z3272,(R Z5756 u100 100)⟩,⟨⟨Z683,(R (R Z7413 u34 34) u98 98),Z683,Z683⟩,(R u38 (R u37 Z1913 37) 38),Z3570,(R Z6726 u111 111)⟩,⟨⟨Z914,(R (R (R Z7633 u34 34) u94 94) u98 98),Z914,Z914⟩,(R u57 Z2490 57),(R Z5084 u120 120),Z6866⟩,⟨⟨Z1127,(R Z7845 u111 111),Z1127,Z1127⟩,Z2860,(R Z5381 u100 100),(R (R Z6983 u94 94) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7021,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1212,(R u121 Z2977 121),Z5441⟩,⟨⟨Z511,(R (R Z7251 u34 34) u98 98),Z511,Z511⟩,Z1504,Z3339,(R Z5851 u112 112)⟩,⟨⟨Z728,(R Z7469 u111 111),Z728,Z728⟩,Z2175,Z3799,(R Z6762 u119 119)⟩,⟨⟨Z1001,(R (R (R (R Z7692 u34 34) u94 94) u98 98) u111 111),Z1001,Z1001⟩,Z2600,(R Z5177 u112 112),(R Z6908 u99 99)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z7075 u71 71),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 (R u91 Z1293 91) 121),Z3101,(R (R Z5568 u112 112) u120 120)⟩,⟨⟨Z604,(R Z7315 u111 111),Z604,Z604⟩,(R u91 Z1585 91),Z3412,(R Z6122 u71 71)⟩,⟨⟨Z787,(R (R Z7525 u34 34) u98 98),Z787,Z787⟩,(R (R Z2274 u100 100) u112 112),Z4907,Z6799⟩,⟨⟨(R (R Z1068 u5 5) u53 53),(R (R (R Z7749 u34 34) u98 98) u111 111),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,Z2662,Z5230,Z6934⟩⟩,⟨⟨⟨(R u72 Z284 72),(R (R (R Z7131 u34 34) u71 71) u98 98),(R u72 Z284 72),(R u72 Z284 72)⟩,(R u91 Z1383 91),Z3211,(R Z5703 u120 120)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z7367 u99 99),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,(R Z1655 u94 94),Z3491,(R Z6713 u71 71)⟩,⟨⟨(R u1 Z836 1),(R (R Z7590 u34 34) u98 98),(R u1 Z836 1),(R u1 Z836 1)⟩,(R (R Z2404 u39 39) u45 45),(R Z5029 u112 112),(R (R (R Z6839 u34 34) u98 98) u99 99)⟩,⟨⟨Z1104,(R (R (R Z7766 u34 34) u98 98) u119 119),Z1104,Z1104⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),(R Z5342 u100 100),(R Z6962 u99 99)⟩⟩,⟨⟨⟨(R u65 Z437 65),(R (R Z7192 u34 34) u98 98),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1427 91),Z3277,(R (R (R Z5770 u100 100) u112 112) u120 120)⟩,⟨⟨Z688,(R Z7429 u111 111),Z688,Z688⟩,(R u121 Z2093 121),Z3614,Z6730⟩,⟨⟨Z929,(R (R (R Z7647 u34 34) u98 98) u111 111),Z929,Z929⟩,Z2541,Z5091,(R Z6875 u111 111)⟩,⟨Z1140,Z2866,Z5392,(R (R Z6990 u94 94) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7026,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1222 u8 8),(R u121 Z2981 121),(R Z5454 u100 100)⟩,⟨⟨(R u91 Z548 91),(R (R (R Z7255 u34 34) u98 98) u119 119),(R u91 Z548 91),(R u91 Z548 91)⟩,Z1508,Z3359,(R Z5870 u120 120)⟩,⟨⟨Z753,(R Z7482 u111 111),Z753,Z753⟩,(R Z2219 u111 111),Z3821,(R (R Z6769 u34 34) u98 98)⟩,⟨⟨Z1025,(R (R (R Z7696 u34 34) u94 94) u98 98),Z1025,Z1025⟩,(R (R Z2646 u99 99) u119 119),(R Z5189 u120 120),Z6913⟩⟩,⟨⟨⟨Z161,(R (R Z7096 u71 71) u94 94),Z161,Z161⟩,Z1324,(R u121 Z3144 121),(R Z5594 u120 120)⟩,⟨⟨Z613,(R Z7338 u111 111),Z613,Z613⟩,(R u91 Z1592 91),Z3432,Z6248⟩,⟨⟨(R Z798 u8 8),(R (R (R Z7529 u34 34) u98 98) u119 119),(R Z798 u8 8),(R Z798 u8 8)⟩,(R Z2352 u45 45),(R Z4914 u112 112),Z6815⟩,⟨⟨(R (R Z1091 u69 69) u117 117),(R (R Z7753 u34 34) u98 98),(R (R Z1091 u69 69) u117 117),(R (R Z1091 u69 69) u117 117)⟩,Z2666,(R Z5261 u112 112),Z6940⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R (R Z7135 u34 34) u71 71) u98 98) u119 119),(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,(R u91 Z1388 91),(R Z3259 u119 119),(R Z5735 u112 112)⟩,⟨⟨Z674,Z7385,Z674,Z674⟩,(R (R Z1786 u33 33) u39 39),Z3519,Z6717⟩,⟨⟨(R u65 Z875 65),(R (R Z7594 u34 34) u98 98),(R u65 Z875 65),(R u65 Z875 65)⟩,Z2439,Z5060,(R (R Z6844 u34 34) u98 98)⟩,⟨⟨Z1108,(R Z7784 u99 99),Z1108,Z1108⟩,Z2811,Z5368,(R Z6971 u94 94)⟩⟩,⟨⟨⟨Z455,(R (R Z7217 u34 34) u98 98),Z455,Z455⟩,Z1447,Z3282,(R Z5780 u100 100)⟩,⟨⟨Z701,(R (R Z7442 u94 94) u119 119),Z701,Z701⟩,Z2130,Z3645,(R (R (R Z6738 u34 34) u71 71) u98 98)⟩,⟨⟨Z933,(R (R Z7651 u34 34) u98 98),Z933,Z933⟩,Z2571,Z5115,(R Z6881 u119 119)⟩,⟨Z1151,(R u57 Z2917 57),(R Z5404 u120 120),(R (R (R Z6996 u34 34) u98 98) u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7002 u99 99),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R Z1197 u71 71) u119 119),(R u121 Z2935 121),(R Z5412 u120 120)⟩,⟨⟨Z481,Z7234,Z481,Z481⟩,(R Z1494 u94 94),Z3294,(R (R Z5819 u112 112) u120 120)⟩,⟨⟨Z712,(R (R Z7449 u34 34) u98 98),Z712,Z712⟩,Z2155,Z3724,Z6750⟩,⟨⟨(R u91 Z977 91),(R Z7671 u119 119),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2585,Z5147,(R Z6894 u71 71)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7036 u119 119),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1232,(R u121 (R u91 Z3038 91) 121),(R Z5499 u120 120)⟩,⟨⟨Z565,(R Z7283 u111 111),Z565,Z565⟩,Z1514,Z3378,(R Z6068 u99 99)⟩,⟨⟨(R (R Z776 u71 71) u111 111),Z7494,(R (R Z776 u71 71) u111 111),(R (R Z776 u71 71) u111 111)⟩,Z2232,Z3866,Z6781⟩,⟨⟨Z1038,(R (R (R Z7735 u34 34) u98 98) u99 99),Z1038,Z1038⟩,Z2655,Z5208,Z6925⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z7108 u34 34) u71 71) u98 98),(R Z167 u8 8),(R Z167 u8 8)⟩,(R Z1358 u94 94),Z3187,(R Z5612 u100 100)⟩,⟨⟨(R Z639 u5 5),(R (R Z7355 u34 34) u98 98),(R Z639 u5 5),(R Z639 u5 5)⟩,Z1617,Z3447,(R (R Z6454 u34 34) u98 98)⟩,⟨⟨(R u72 Z811 72),(R (R Z7568 u34 34) u98 98),(R u72 Z811 72),(R u72 Z811 72)⟩,(R (R Z2380 u102 102) u109 109),(R Z4930 u112 112),(R Z6824 u111 111)⟩,⟨⟨Z1096,(R (R Z7758 u34 34) u98 98),Z1096,Z1096⟩,(R (R Z2696 u100 100) u120 120),(R (R Z5294 u112 112) u120 120),(R (R Z6949 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u104 (R u72 Z397 72) 104),(R (R Z7164 u71 71) u111 111),(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,(R u27 Z1396 27),Z3269,(R Z5747 u120 120)⟩,⟨⟨Z680,(R (R Z7401 u34 34) u98 98),Z680,Z680⟩,Z1827,Z3547,(R Z6722 u99 99)⟩,⟨⟨Z906,Z7620,Z906,Z906⟩,Z2451,Z5072,Z6863⟩,⟨⟨Z1115,Z7827,Z1115,Z1115⟩,(R (R Z2830 u39 39) u53 53),(R Z5377 u100 100),Z6978⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7008 u99 99),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1206,(R u121 Z2973 121),(R Z5424 u112 112)⟩,⟨⟨Z508,(R Z7242 u94 94),Z508,Z508⟩,Z1501,(R (R Z3315 u112 112) u120 120),(R (R Z5848 u112 112) u120 120)⟩,⟨⟨(R Z723 u94 94),(R (R Z7456 u99 99) u111 111),(R Z723 u94 94),(R Z723 u94 94)⟩,(R Z2168 u98 98),Z3757,(R (R Z6754 u34 34) u98 98)⟩,⟨⟨Z989,(R (R (R (R Z7688 u34 34) u94 94) u98 98) u99 99),Z989,Z989⟩,(R Z2592 u98 98),(R Z5168 u120 120),Z6902⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z7058 u34 34) u71 71) u98 98),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1249 u120 120),Z3095,(R Z5538 u120 120)⟩,⟨⟨Z583,Z7304,Z583,Z583⟩,Z1524,Z3386,Z6100⟩,⟨⟨Z781,(R Z7515 u94 94),Z781,Z781⟩,(R (R Z2270 u100 100) u112 112),Z3881,Z6790⟩,⟨⟨(R (R Z1065 u5 5) u53 53),(R (R (R (R Z7739 u34 34) u98 98) u99 99) u119 119),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,Z2659,(R Z5225 u100 100),(R Z6930 u119 119)⟩⟩,⟨⟨⟨Z247,(R (R Z7121 u71 71) u94 94),Z247,Z247⟩,(R u91 Z1380 91),Z3198,(R Z5643 u120 120)⟩,⟨⟨Z647,(R (R Z7359 u34 34) u98 98),Z647,Z647⟩,Z1626,Z3472,(R (R (R Z6496 u34 34) u94 94) u98 98)⟩,⟨⟨(R u72 Z820 72),(R (R (R Z7578 u34 34) u94 94) u98 98),(R u72 Z820 72),(R u72 Z820 72)⟩,Z2392,(R Z4975 u120 120),(R Z6832 u94 94)⟩,⟨⟨Z1100,(R (R (R Z7762 u34 34) u98 98) u111 111),Z1100,Z1100⟩,(R Z2775 u53 53),Z5322,(R Z6954 u111 111)⟩⟩,⟨⟨⟨Z406,(R (R Z7178 u34 34) u98 98),Z406,Z406⟩,(R u91 Z1424 91),Z3273,(R (R Z5757 u100 100) u120 120)⟩,⟨⟨Z684,(R (R Z7424 u34 34) u98 98),Z684,Z684⟩,(R u38 (R u37 Z1914 37) 38),Z3572,Z6727⟩,⟨⟨Z918,(R (R (R Z7643 u34 34) u98 98) u99 99),Z918,Z918⟩,(R u121 Z2516 121),Z5085,(R Z6867 u119 119)⟩,⟨⟨Z1128,(R (R Z7846 u111 111) u119 119),Z1128,Z1128⟩,Z2861,Z5385,(R Z6985 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7022 u111 111),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1214,(R u121 Z2978 121),Z5442⟩,⟨⟨(R u27 Z518 27),(R (R (R Z7252 u34 34) u98 98) u111 111),(R u27 Z518 27),(R u27 Z518 27)⟩,Z1505,Z3351,(R Z5857 u120 120)⟩,⟨⟨Z733,(R Z7472 u119 119),Z733,Z733⟩,Z2191,Z3811,Z6763⟩,⟨⟨Z1002,(R (R (R Z7693 u34 34) u94 94) u98 98),Z1002,Z1002⟩,(R (R Z2641 u99 99) u119 119),(R Z5183 u120 120),Z6910⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z7079 u71 71),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u121 (R u91 Z1295 91) 121),Z3102,(R Z5577 u120 120)⟩,⟨⟨Z606,(R (R Z7333 u34 34) u98 98),Z606,Z606⟩,(R u91 Z1586 91),Z3413,(R Z6158 u71 71)⟩,⟨⟨Z789,(R (R (R Z7526 u34 34) u98 98) u111 111),Z789,Z789⟩,(R (R Z2275 u100 100) u112 112),Z4908,(R Z6801 u111 111)⟩,⟨⟨Z1070,(R (R Z7750 u34 34) u98 98),Z1070,Z1070⟩,Z2663,(R Z5231 u120 120),(R Z6935 u94 94)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R (R (R Z7132 u34 34) u71 71) u98 98) u111 111),(R u72 Z287 72),(R u72 Z287 72)⟩,(R u91 Z1384 91),Z3219,(R Z5712 u100 100)⟩,⟨⟨Z671,(R Z7378 u111 111),Z671,Z671⟩,(R Z1656 u94 94),Z3493,Z6714⟩,⟨⟨(R u65 Z862 65),(R (R Z7591 u34 34) u98 98),(R u65 Z862 65),(R u65 Z862 65)⟩,(R (R Z2406 u39 39) u45 45),(R (R Z5038 u112 112) u120 120),(R (R Z6841 u34 34) u98 98)⟩,⟨⟨Z1105,(R (R Z7767 u34 34) u98 98),Z1105,Z1105⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z5347,Z6967⟩⟩,⟨⟨⟨(R u65 Z443 65),(R Z7200 u119 119),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1428 91),Z3278,(R (R Z5775 u100 100) u120 120)⟩,⟨⟨Z689,Z7431,Z689,Z689⟩,(R u121 Z2106 121),Z3615,(R Z6731 u71 71)⟩,⟨⟨Z930,(R (R Z7648 u34 34) u98 98),Z930,Z930⟩,Z2554,Z5102,(R (R Z6876 u111 111) u119 119)⟩,⟨(R Z1142 u94 94),Z2868,(R Z5393 u120 120),(R (R (R Z6992 u34 34) u98 98) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7027 u111 111),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1224 u8 8),(R u121 Z2982 121),Z5462⟩,⟨⟨(R u91 Z550 91),(R (R Z7256 u34 34) u98 98),(R u91 Z550 91),(R u91 Z550 91)⟩,Z1509,Z3372,Z5984⟩,⟨⟨(R Z771 u71 71),Z7483,(R Z771 u71 71),(R Z771 u71 71)⟩,(R (R Z2221 u99 99) u111 111),Z3823,Z6772⟩,⟨⟨Z1026,(R Z7712 u94 94),Z1026,Z1026⟩,Z2647,Z5194,(R Z6915 u119 119)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R Z7097 u34 34) u71 71) u98 98),(R Z162 u8 8),(R Z162 u8 8)⟩,Z1329,Z3158,Z5596⟩,⟨⟨Z614,Z7339,Z614,Z614⟩,(R u91 Z1596 91),Z3439,(R (R Z6312 u34 34) u98 98)⟩,⟨⟨(R Z799 u8 8),(R (R Z7530 u34 34) u98 98),(R Z799 u8 8),(R Z799 u8 8)⟩,Z2374,(R Z4917 u120 120),Z6817⟩,⟨⟨(R (R Z1092 u69 69) u117 117),(R (R (R Z7754 u34 34) u98 98) u111 111),(R (R Z1092 u69 69) u117 117),(R (R Z1092 u69 69) u117 117)⟩,Z2667,Z5262,(R Z6941 u111 111)⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z7136 u34 34) u71 71) u98 98),(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,(R u91 Z1389 91),(R Z3260 u111 111),(R Z5736 u112 112)⟩,⟨⟨Z675,(R Z7388 u111 111),Z675,Z675⟩,(R (R Z1787 u33 33) u39 39),Z3521,Z6718⟩,⟨⟨Z883,(R (R (R Z7595 u34 34) u98 98) u119 119),Z883,Z883⟩,Z2441,Z5062,(R (R Z6845 u34 34) u98 98)⟩,⟨⟨Z1109,(R (R Z7794 u99 99) u119 119),Z1109,Z1109⟩,Z2813,(R Z5369 u120 120),(R (R Z6972 u34 34) u98 98)⟩⟩,⟨⟨⟨Z459,Z7224,Z459,Z459⟩,Z1450,Z3283,(R Z5782 u100 100)⟩,⟨⟨Z702,(R (R (R Z7444 u34 34) u98 98) u99 99),Z702,Z702⟩,Z2136,Z3647,(R (R Z6739 u71 71) u99 99)⟩,⟨⟨Z934,(R (R Z7655 u99 99) u111 111),Z934,Z934⟩,Z2574,Z5116,Z6882⟩,⟨Z1152,(R u121 Z2930 121),Z5405,(R (R Z6997 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7003 u99 99),(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R Z1198 u71 71) u119 119),(R u121 Z2939 121),(R Z5414 u120 120)⟩,⟨⟨Z484,(R Z7236 u119 119),Z484,Z484⟩,(R Z1495 u94 94),Z3303,(R Z5828 u120 120)⟩,⟨⟨Z715,(R (R Z7450 u34 34) u98 98),Z715,Z715⟩,Z2156,Z3743,Z6751⟩,⟨⟨(R u91 Z979 91),Z7675,(R u91 Z979 91),(R u91 Z979 91)⟩,(R Z2588 u98 98),(R (R Z5153 u100 100) u120 120),(R (R Z6896 u71 71) u111 111)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7040 u71 71),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1238,(R u121 (R u91 Z3040 91) 121),(R Z5517 u120 120)⟩,⟨⟨Z576,(R (R Z7285 u111 111) u119 119),Z576,Z576⟩,Z1515,Z3382,Z6073⟩,⟨⟨Z777,(R (R Z7502 u34 34) u98 98),Z777,Z777⟩,Z2234,Z3868,(R Z6782 u94 94)⟩,⟨⟨Z1040,(R (R (R (R Z7736 u34 34) u98 98) u99 99) u111 111),Z1040,Z1040⟩,Z2656,Z5211,Z6926⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z7111 u71 71),(R u72 Z179 72),(R u72 Z179 72)⟩,(R u27 Z1377 27),Z3192,(R (R Z5613 u100 100) u120 120)⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z7356 u34 34) u98 98),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,Z1620,Z3449,(R Z6476 u111 111)⟩,⟨⟨(R u72 Z814 72),Z7571,(R u72 Z814 72),(R u72 Z814 72)⟩,(R (R Z2381 u102 102) u112 112),(R Z4948 u120 120),Z6826⟩,⟨⟨Z1097,(R (R (R Z7759 u34 34) u98 98) u111 111),Z1097,Z1097⟩,(R (R Z2698 u100 100) u120 120),(R Z5297 u112 112),(R Z6950 u99 99)⟩⟩,⟨⟨⟨(R u104 (R u72 Z398 72) 104),(R Z7167 u71 71),(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,(R u91 Z1421 91),Z3270,(R Z5749 u120 120)⟩,⟨⟨Z681,(R Z7402 u99 99),Z681,Z681⟩,Z1828,Z3550,Z6724⟩,⟨⟨Z908,(R Z7626 u111 111),Z908,Z908⟩,Z2454,(R Z5078 u100 100),(R Z6864 u111 111)⟩,⟨⟨Z1122,(R Z7832 u119 119),Z1122,Z1122⟩,(R Z2831 u39 39),(R (R Z5378 u100 100) u120 120),Z6979⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7017 u111 111),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1208,(R u121 Z2974 121),Z5431⟩,⟨⟨Z509,(R (R (R Z7248 u34 34) u98 98) u99 99),Z509,Z509⟩,Z1502,(R (R Z3316 u112 112) u120 120),(R (R Z5849 u112 112) u120 120)⟩,⟨⟨Z724,(R Z7458 u99 99),Z724,Z724⟩,(R Z2169 u98 98),Z3764,Z6757⟩,⟨⟨Z990,(R (R (R Z7690 u34 34) u94 94) u98 98),Z990,Z990⟩,(R Z2593 u98 98),Z5171,Z6905⟩⟩,⟨⟨⟨Z88,(R Z7061 u71 71),Z88,Z88⟩,(R u57 (R u27 Z1258 27) 57),Z3099,(R Z5559 u112 112)⟩,⟨⟨Z589,(R (R Z7310 u34 34) u98 98),Z589,Z589⟩,(R u27 Z1560 27),Z3388,(R Z6118 u71 71)⟩,⟨⟨Z783,(R (R (R Z7522 u34 34) u98 98) u99 99),Z783,Z783⟩,(R (R Z2271 u100 100) u112 112),Z3887,Z6792⟩,⟨⟨(R (R Z1066 u5 5) u53 53),(R (R (R Z7740 u34 34) u98 98) u99 99),(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,Z2660,Z5226,Z6931⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R (R (R Z7128 u34 34) u71 71) u98 98) u99 99),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u91 Z1381 91),Z3201,(R Z5648 u120 120)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z7360 u34 34) u98 98) u119 119),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1628,Z3475,(R (R Z6554 u34 34) u98 98)⟩,⟨⟨(R Z826 u112 112),(R Z7581 u94 94),(R Z826 u112 112),(R Z826 u112 112)⟩,Z2401,(R Z5005 u112 112),(R Z6835 u94 94)⟩,⟨⟨Z1101,(R (R Z7763 u34 34) u98 98),Z1101,Z1101⟩,Z2797,(R Z5323 u120 120),Z6959⟩⟩,⟨⟨⟨(R u1 Z411 1),Z7182,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u91 Z1425 91),Z3274,(R (R Z5768 u100 100) u112 112)⟩,⟨⟨Z685,(R Z7425 u99 99),Z685,Z685⟩,(R u38 (R u37 Z1915 37) 38),Z3602,Z6728⟩,⟨⟨Z925,(R (R Z7645 u34 34) u98 98),Z925,Z925⟩,(R u121 Z2529 121),Z5089,Z6871⟩,⟨Z1131,Z2863,(R Z5386 u120 120),(R Z6986 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z7023,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z1216,(R u121 Z2979 121),Z5443⟩,⟨⟨(R u27 Z522 27),(R (R Z7253 u34 34) u98 98),(R u27 Z522 27),(R u27 Z522 27)⟩,Z1506,Z3353,(R Z5863 u120 120)⟩,⟨⟨Z739,Z7476,Z739,Z739⟩,Z2200,Z3818,Z6767⟩,⟨⟨Z1005,(R (R (R Z7694 u34 34) u94 94) u98 98),Z1005,Z1005⟩,(R Z2642 u119 119),Z5184,Z6911⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R (R Z7085 u34 34) u71 71) u98 98),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,(R u121 (R u91 Z1296 91) 121),(R u121 Z3132 121),(R Z5583 u120 120)⟩,⟨⟨Z610,Z7336,Z610,Z610⟩,(R u91 Z1590 91),Z3415,(R (R Z6162 u71 71) u119 119)⟩,⟨⟨Z790,(R (R Z7527 u34 34) u98 98),Z790,Z790⟩,Z2329,Z4910,(R (R Z6808 u34 34) u98 98)⟩,⟨⟨Z1073,(R (R Z7751 u34 34) u98 98),Z1073,Z1073⟩,Z2664,Z5234,(R (R Z6936 u34 34) u98 98)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R (R Z7133 u34 34) u71 71) u98 98),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u91 Z1385 91),Z3234,(R (R Z5713 u100 100) u120 120)⟩,⟨⟨Z672,Z7379,Z672,Z672⟩,(R Z1658 u94 94),Z3495,Z6715⟩,⟨⟨(R u65 Z866 65),(R (R (R Z7592 u34 34) u98 98) u111 111),(R u65 Z866 65),(R u65 Z866 65)⟩,(R Z2407 u39 39),(R Z5047 u120 120),(R (R Z6842 u34 34) u98 98)⟩,⟨⟨Z1106,(R (R (R Z7768 u34 34) u98 98) u119 119),Z1106,Z1106⟩,(R (R Z2804 u102 102) u117 117),(R Z5348 u120 120),(R Z6969 u119 119)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R Z7205 u34 34) u98 98),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u91 Z1429 91),Z3279,(R Z5776 u100 100)⟩,⟨⟨Z690,(R Z7432 u119 119),Z690,Z690⟩,(R (R Z2112 u97 97) u109 109),Z3620,(R Z6735 u71 71)⟩,⟨⟨Z931,(R (R Z7649 u34 34) u98 98),Z931,Z931⟩,(R Z2565 u34 34),Z5104,(R Z6877 u111 111)⟩,⟨(R Z1147 u94 94),Z2877,(R Z5398 u112 112),(R (R Z6994 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7029 u111 111) u119 119),(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1225 u8 8),(R u57 (R u27 Z3012 27) 57),(R Z5468 u100 100)⟩,⟨⟨(R u91 Z554 91),(R Z7262 u99 99),(R u91 Z554 91),(R u91 Z554 91)⟩,Z1511,Z3373,(R Z5988 u94 94)⟩,⟨⟨(R (R Z772 u71 71) u111 111),Z7485,(R (R Z772 u71 71) u111 111),(R (R Z772 u71 71) u111 111)⟩,(R (R Z2222 u99 99) u111 111),Z3824,Z6776⟩,⟨⟨Z1028,(R Z7714 u94 94),Z1028,Z1028⟩,Z2652,Z5197,Z6916⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z7098 u71 71) u99 99),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1347,Z3173,(R Z5601 u112 112)⟩,⟨⟨Z616,(R (R (R Z7343 u34 34) u94 94) u98 98),Z616,Z616⟩,(R u91 Z1597 91),Z3441,(R (R Z6364 u34 34) u98 98)⟩,⟨⟨(R Z801 u8 8),(R Z7547 u111 111),(R Z801 u8 8),(R Z801 u8 8)⟩,(R (R (R Z2376 u102 102) u109 109) u112 112),Z4918,(R (R Z6819 u34 34) u98 98)⟩,⟨⟨(R (R Z1093 u69 69) u117 117),(R (R Z7755 u34 34) u98 98),(R (R Z1093 u69 69) u117 117),(R (R Z1093 u69 69) u117 117)⟩,Z2670,(R Z5264 u120 120),Z6942⟩⟩,⟨⟨⟨(R u104 (R u72 Z392 72) 104),(R (R Z7142 u71 71) u99 99),(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,(R u91 Z1390 91),(R (R Z3262 u111 111) u119 119),(R Z5737 u112 112)⟩,⟨⟨Z676,(R (R Z7390 u111 111) u119 119),Z676,Z676⟩,(R (R Z1788 u33 33) u39 39),Z3524,Z6719⟩,⟨⟨Z898,(R (R Z7596 u34 34) u98 98),Z898,Z898⟩,Z2442,Z5065,(R (R (R Z6846 u34 34) u98 98) u119 119)⟩,⟨⟨Z1110,(R Z7818 u111 111),Z1110,Z1110⟩,Z2815,(R Z5373 u100 100),(R Z6973 u99 99)⟩⟩,⟨⟨⟨Z471,(R Z7225 u119 119),Z471,Z471⟩,Z1455,Z3284,(R (R Z5783 u100 100) u120 120)⟩,⟨⟨Z704,(R (R Z7446 u34 34) u98 98),Z704,Z704⟩,(R Z2139 u34 34),Z3649,(R Z6745 u71 71)⟩,⟨⟨Z935,(R Z7668 u111 111),Z935,Z935⟩,Z2578,Z5127,(R Z6884 u71 71)⟩,⟨Z1158,(R u121 Z2931 121),(R Z5408 u120 120),(R (R Z6998 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7004 u99 99) u111 111),(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z1199 u71 71) u119 119),(R u121 Z2945 121),Z5420⟩,⟨⟨Z506,(R (R (R Z7238 u34 34) u94 94) u98 98),Z506,Z506⟩,(R Z1496 u94 94),(R (R Z3311 u112 112) u120 120),(R (R Z5843 u112 112) u120 120)⟩,⟨⟨(R Z718 u94 94),(R (R (R Z7451 u34 34) u98 98) u119 119),(R Z718 u94 94),(R Z718 u94 94)⟩,(R Z2165 u98 98),Z3754,Z6752⟩,⟨⟨(R u91 Z980 91),(R Z7678 u111 111),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2590 u98 98),(R Z5154 u100 100),(R Z6898 u71 71)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7043 u34 34) u71 71) u98 98),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u72 Z1241 72),(R u121 (R u91 Z3041 91) 121),(R Z5535 u112 112)⟩,⟨⟨Z578,(R (R Z7297 u34 34) u98 98),Z578,Z578⟩,Z1517,Z3384,Z6075⟩,⟨⟨Z778,Z7506,Z778,Z778⟩,Z2252,Z3875,(R (R Z6783 u34 34) u98 98)⟩,⟨⟨Z1041,(R (R (R Z7737 u34 34) u98 98) u99 99),Z1041,Z1041⟩,Z2657,(R Z5215 u112 112),(R Z6927 u111 111)⟩⟩,⟨⟨⟨(R u72 Z184 72),(R (R (R (R Z7118 u34 34) u71 71) u94 94) u98 98),(R u72 Z184 72),(R u72 Z184 72)⟩,(R u91 Z1378 91),Z3195,(R (R Z5634 u112 112) u120 120)⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R (R Z7357 u34 34) u98 98) u111 111),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,Z1621,Z3469,(R Z6486 u119 119)⟩,⟨⟨Z815,Z7572,Z815,Z815⟩,Z2388,Z4952,(R Z6827 u119 119)⟩,⟨⟨Z1098,(R (R (R Z7760 u34 34) u98 98) u111 111),Z1098,Z1098⟩,(R (R Z2699 u100 100) u120 120),(R Z5303 u120 120),Z6952⟩⟩,⟨⟨⟨(R u104 (R u72 Z399 72) 104),(R Z7171 u71 71),(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,(R u91 Z1422 91),Z3271,Z5751⟩,⟨⟨Z682,(R Z7412 u94 94),Z682,Z682⟩,Z1838,Z3564,Z6725⟩,⟨⟨Z909,(R Z7630 u119 119),Z909,Z909⟩,(R Z2460 u40 40),Z5083,Z6865⟩,⟨⟨Z1125,(R Z7840 u119 119),Z1125,Z1125⟩,(R (R Z2832 u39 39) u53 53),(R Z5379 u100 100),(R (R (R Z6982 u34 34) u94 94) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7020 u119 119),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1210,(R u121 Z2976 121),Z5432⟩,⟨⟨Z510,(R (R Z7250 u34 34) u98 98),Z510,Z510⟩,Z1503,Z3326,(R Z5850 u112 112)⟩,⟨⟨Z726,Z7468,Z726,Z726⟩,Z2170,Z3780,Z6761⟩,⟨⟨Z1000,(R (R (R Z7691 u34 34) u94 94) u98 98),Z1000,Z1000⟩,Z2594,(R (R Z5174 u112 112) u120 120),(R (R Z6907 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7072 u34 34) u71 71) u98 98),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u121 (R u91 Z1284 91) 121),Z3100,(R Z5567 u112 112)⟩,⟨⟨Z590,Z7313,Z590,Z590⟩,(R u91 Z1584 91),Z3390,(R Z6120 u71 71)⟩,⟨⟨Z784,(R (R Z7524 u34 34) u98 98),Z784,Z784⟩,(R Z2272 u112 112),Z4904,(R (R Z6796 u34 34) u98 98)⟩,⟨⟨(R (R Z1067 u5 5) u53 53),(R (R Z7748 u34 34) u98 98),(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,Z2661,(R Z5228 u112 112),Z6933⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R (R Z7130 u34 34) u71 71) u98 98),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,(R u91 Z1382 91),(R Z3207 u94 94),Z5661⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z7361 u34 34) u98 98),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,(R Z1653 u94 94),Z3489,(R (R Z6556 u34 34) u98 98)⟩,⟨⟨Z830,(R (R (R Z7588 u34 34) u98 98) u99 99),Z830,Z830⟩,(R (R Z2403 u39 39) u45 45),(R Z5022 u112 112),(R (R Z6837 u94 94) u119 119)⟩,⟨⟨Z1103,(R (R Z7765 u34 34) u98 98),Z1103,Z1103⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z5333 u112 112),(R (R Z6961 u34 34) u98 98)⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z7183 u111 111),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u91 Z1426 91),Z3275,(R (R Z5769 u100 100) u112 112)⟩,⟨⟨Z687,Z7427,Z687,Z687⟩,Z2064,Z3613,(R Z6729 u119 119)⟩,⟨⟨Z926,(R (R Z7646 u34 34) u98 98),Z926,Z926⟩,(R (R Z2537 u97 97) u117 117),Z5090,(R Z6874 u111 111)⟩,⟨Z1134,Z2864,(R Z5390 u112 112),(R Z6988 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z7025 u119 119),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1219,(R u121 Z2980 121),Z5452⟩,⟨⟨(R u91 Z544 91),(R (R Z7254 u34 34) u98 98),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1507,Z3357,(R Z5865 u120 120)⟩,⟨⟨Z751,(R Z7479 u111 111),Z751,Z751⟩,(R (R Z2217 u99 99) u111 111),Z3820,(R Z6768 u94 94)⟩,⟨⟨Z1008,(R (R (R (R Z7695 u34 34) u94 94) u98 98) u119 119),Z1008,Z1008⟩,(R (R Z2645 u99 99) u119 119),(R Z5187 u120 120),(R Z6912 u111 111)⟩⟩,⟨⟨⟨Z141,(R Z7092 u71 71),Z141,Z141⟩,Z1323,(R u121 Z3138 121),Z5587⟩,⟨⟨Z612,Z7337,Z612,Z612⟩,(R u91 Z1591 91),Z3417,Z6188⟩,⟨⟨Z796,(R (R Z7528 u34 34) u98 98),Z796,Z796⟩,Z2342,Z4913,(R Z6813 u111 111)⟩,⟨⟨Z1079,(R (R (R Z7752 u34 34) u98 98) u119 119),Z1079,Z1079⟩,Z2665,Z5246,(R Z6937 u99 99)⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z7134 u34 34) u71 71) u98 98),(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,(R u91 Z1387 91),(R (R Z3258 u111 111) u119 119),(R (R Z5734 u112 112) u120 120)⟩,⟨⟨Z673,(R Z7381 u119 119),Z673,Z673⟩,Z1773,Z3517,Z6716⟩,⟨⟨(R u65 Z868 65),(R (R Z7593 u34 34) u98 98),(R u65 Z868 65),(R u65 Z868 65)⟩,Z2438,Z5059,(R (R (R Z6843 u34 34) u98 98) u111 111)⟩,⟨⟨Z1107,(R Z7779 u99 99),Z1107,Z1107⟩,(R (R Z2805 u102 102) u120 120),(R Z5363 u100 100),Z6970⟩⟩,⟨⟨⟨(R u65 Z450 65),Z7208,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u91 Z1430 91),Z3281,(R (R Z5779 u100 100) u120 120)⟩,⟨⟨Z691,(R (R (R Z7434 u34 34) u94 94) u98 98),Z691,Z691⟩,Z2117,Z3642,(R (R Z6737 u71 71) u94 94)⟩,⟨⟨Z932,(R (R (R Z7650 u34 34) u98 98) u119 119),Z932,Z932⟩,Z2568,(R Z5111 u120 120),Z6878⟩,⟨Z1148,(R u57 Z2915 57),(R (R Z5399 u112 112) u120 120),(R (R Z6995 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7030 u111 111),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1226 u8 8),(R u57 (R u27 Z3015 27) 57),(R (R Z5469 u100 100) u120 120)⟩,⟨⟨(R u91 Z555 91),Z7274,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1512,Z3375,(R Z6012 u111 111)⟩,⟨⟨(R (R Z774 u71 71) u111 111),(R Z7486 u119 119),(R (R Z774 u71 71) u111 111),(R (R Z774 u71 71) u111 111)⟩,Z2223,Z3830,(R Z6777 u119 119)⟩,⟨⟨Z1031,(R (R Z7716 u94 94) u119 119),Z1031,Z1031⟩,Z2653,(R Z5201 u112 112),Z6920⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z7100 u71 71),(R Z164 u8 8),(R Z164 u8 8)⟩,(R Z1355 u94 94),Z3174,Z5606⟩,⟨⟨Z617,(R Z7346 u94 94),Z617,Z617⟩,(R u91 Z1598 91),Z3443,Z6402⟩,⟨⟨(R Z802 u8 8),Z7549,(R Z802 u8 8),(R Z802 u8 8)⟩,(R (R (R Z2377 u102 102) u109 109) u112 112),Z4922,(R Z6820 u99 99)⟩,⟨⟨(R (R Z1094 u69 69) u117 117),(R (R Z7756 u34 34) u98 98),(R (R Z1094 u69 69) u117 117),(R (R Z1094 u69 69) u117 117)⟩,Z2688,Z5267,(R Z6944 u119 119)⟩⟩,⟨⟨⟨(R u104 (R u72 Z394 72) 104),(R (R Z7153 u71 71) u111 111),(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,(R u91 Z1392 91),(R (R Z3263 u111 111) u119 119),(R Z5739 u120 120)⟩,⟨⟨Z677,Z7394,Z677,Z677⟩,(R (R Z1791 u33 33) u39 39),Z3545,(R Z6720 u94 94)⟩,⟨⟨Z904,Z7614,Z904,Z904⟩,Z2445,(R Z5066 u112 112),(R (R Z6847 u34 34) u98 98)⟩,⟨⟨Z1111,(R Z7821 u119 119),Z1111,Z1111⟩,(R (R Z2827 u39 39) u53 53),(R (R Z5375 u100 100) u112 112),Z6975⟩⟩,⟨⟨⟨Z475,(R (R Z7228 u34 34) u98 98),Z475,Z475⟩,Z1487,Z3288,(R (R Z5785 u100 100) u120 120)⟩,⟨⟨Z706,(R (R Z7447 u34 34) u98 98),Z706,Z706⟩,(R Z2143 u34 34),Z3651,(R (R Z6746 u71 71) u119 119)⟩,⟨⟨(R u91 Z967 91),Z7669,(R u91 Z967 91),(R u91 Z967 91)⟩,Z2580,(R Z5141 u112 112),(R (R (R Z6891 u34 34) u71 71) u98 98)⟩,⟨Z1164,(R u121 Z2932 121),Z5409,(R (R (R Z6999 u34 34) u98 98) u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17543 ok17543)
