import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s23394 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9372026958916594040896) (lf 90119) (lf 90119)) (node (lf 16711688377) (lf 8191075022739054264334) (lf 16711688377) (lf 16711688377)) (lf 15504023779) (lf 3195157)) (node (node (lf 1515673) (lf 1112485874513608718) (lf 1515673) (lf 1515673)) (node (lf 811075) (lf 5369004052) (lf 811075) (lf 811075)) (lf 110016824868412175078228012) (lf 3424599)) (node (node (lf 53330676293663) (lf 78067741605900) (lf 53330676293663) (lf 53330676293663)) (node (lf 14966972615) (lf 87965494116384) (lf 14966972615) (lf 14966972615)) (lf 2023603) (lf 9372026936926361485336)) (node (node (lf 131404458762415) (lf 1071953475719790604) (lf 131404458762415) (lf 131404458762415)) (node (lf 68725987057693) (lf 891809488611885104) (lf 68725987057693) (lf 68725987057693)) (lf 69826438225983) (lf 8855464068462118993960))) (node (node (node (lf 3020136461) (lf 8855473106447699329120) (lf 3020136461) (lf 3020136461)) (node (lf 68723839311925) (lf 7305703364793423233038) (lf 68723839311925) (lf 68723839311925)) (lf 131407143297191) (lf 3359007)) (node (node (lf 33537051025429) (lf 135800021352474) (lf 33537051025429) (lf 33537051025429)) (node (lf 126457663258823) (lf 120952453627924) (lf 126457663258823) (lf 126457663258823)) (lf 132507192090855) (lf 3211625)) (node (node (lf 29140078370853) (lf 4563566604) (lf 29140078370853) (lf 29140078370853)) (node (lf 64327672045637) (lf 999887084515360800) (lf 64327672045637) (lf 64327672045637)) (lf 16980549813) (lf 9297969746852769595420)) (node (node (lf 106114751783081) (lf 140746078846988) (lf 106114751783081) (lf 106114751783081)) (node (lf 9298167940976811344028) (lf 8781713125362212110384) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023841393) (lf 8412616112101741101100))) (node (node (node (lf 3288604685) (lf 98415820259340) (lf 3288604685) (lf 3288604685)) (node (lf 12953575583) (lf 78070694838286) (lf 12953575583) (lf 12953575583)) (lf 8121098341) (lf 3309885)) (node (node (lf 10738704538) (lf 891811144321777712) (lf 10738704538) (lf 10738704538)) (node (lf 99740291233317385855844362) (lf 7305703371390492999706) (lf 99740291233317385855844362) (lf 99740291233317385855844362)) (lf 70926084202577) (lf 3391859)) (node (node (lf 12416589993) (lf 999883785980035084) (lf 12416589993) (lf 12416589993)) (node (lf 122609976533143) (lf 1153018270220419108) (lf 122609976533143) (lf 122609976533143)) (lf 8523849851) (lf 8855446047466539712540)) (node (node (lf 33538930286613) (lf 1062971565098647564) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976598687) (lf 1071965570347876420) (lf 122609976598687) (lf 122609976598687)) (lf 116061638510494949099438144) (lf 8412580087702768582708))) (node (node (node (lf 5838675991) (lf 7986511884) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268019740704) (lf 8781641049076476379150) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 8255299691) (lf 3227975)) (node (node (lf 122606352326807) (lf 122057803939908) (lf 122606352326807) (lf 122606352326807)) (node (lf 7315628109) (lf 9445732849527552720922) (lf 7315628109) (lf 7315628109)) (lf 141303419347121) (lf 3309953)) (node (node (lf 59926403915789) (lf 4026826764) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794139) (lf 1071977664975962148) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419804) (lf 8855446048566051340318)) (node (node (lf 1564839) (lf 1152999578522517518) (lf 1564839) (lf 1564839)) (node (lf 53332555735073) (lf 999920069864292432) (lf 53332555735073) (lf 53332555735073)) (lf 3318163) (lf 9298194940028278063156)))) (node (node (node (node (lf 548883) (lf 8412724213885960978504) (lf 548883) (lf 548883)) (node (lf 1531963) (lf 792711602964299790) (lf 1531963) (lf 1531963)) (lf 7315693605) (lf 3375385)) (node (node (lf 85232590957989897477251082) (lf 98415820800014) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11953940561512800755778) (lf 891809487940616212) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 132507057823917) (lf 3277149)) (node (node (lf 106113677910173) (lf 891790796242665484) (lf 106113677910173) (lf 106113677910173)) (node (lf 14966972559) (lf 1071944679626866720) (lf 14966972559) (lf 14966972559)) (lf 1859763) (lf 8855193845887406506012)) (node (node (lf 12819226767) (lf 5369200652) (lf 12819226767) (lf 12819226767)) (node (lf 105181121531399715324264476) (lf 8781541988576371720240) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 141304358985919) (lf 9371981909726180720680))) (node (node (node (lf 81605370723245044522893318) (lf 9150621013826612281444) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 95507501207548606221221916) (lf 8707655914397899292686) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1108016365720617126) (lf 3260709)) (node (node (lf 51131384569883) (lf 135800424005664) (lf 51131384569883) (lf 51131384569883)) (node (lf 44535120453701) (lf 122052099571732) (lf 44535120453701) (lf 44535120453701)) (lf 8855513644349823500462) (lf 3178861)) (node (node (lf 10773348927599102173218) (lf 122052099080204) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14832804051) (lf 8191345248612301635616) (lf 14832804051) (lf 14832804051)) (lf 1040503) (lf 7822284264148849655836)) (node (node (lf 132503030833321) (lf 1062958370958917644) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826911) (lf 140746078847036) (lf 1826911) (lf 1826911)) (lf 70927023808609) (lf 8855464070661142249516))) (node (node (node (lf 1225005489071439884) (lf 12012650508) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 17114325179) (lf 1071934784022282254) (lf 17114325179) (lf 17114325179)) (lf 6778593321) (lf 3440961)) (node (node (lf 18144022454287) (lf 999897535378866224) (lf 18144022454287) (lf 18144022454287)) (node (lf 1794255) (lf 9445525683944693301274) (lf 1794255) (lf 1794255)) (lf 7584194641) (lf 3424633)) (node (node (lf 128655344124076) (lf 87963346403340) (lf 128655344124076) (lf 128655344124076)) (node (lf 15101255881) (lf 140746078781476) (lf 15101255881) (lf 15101255881)) (lf 17114816747) (lf 9372026939125384740892)) (node (node (lf 12349513906) (lf 1153051255569743884) (lf 12349513906) (lf 12349513906)) (node (lf 8265145767599913156766) (lf 130849266335812) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358904001) (lf 8412616116499787612212))) (node (node (node (lf 117658348617879) (lf 5369126924) (lf 117658348617879) (lf 117658348617879)) (node (lf 106115288670369) (lf 792718200033984532) (lf 106115288670369) (lf 106115288670369)) (lf 1941739) (lf 3244363)) (node (node (lf 105014032031887) (lf 130853897093188) (lf 105014032031887) (lf 105014032031887)) (node (lf 15839494349) (lf 87965493919776) (lf 15839494349) (lf 15839494349)) (lf 140753663541424) (lf 1080987063388209163)) (node (node (lf 1433647) (lf 120952453365772) (lf 1433647) (lf 1433647)) (node (lf 8255168603) (lf 990888681219260464) (lf 8255168603) (lf 8255168603)) (lf 141304224719085) (lf 9372026940224896368670)) (node (node (lf 9076653869361316282518) (lf 693632411967373326) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12987084341976316379168) (lf 1062971565098647632) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 3178765) (lf 9371900854828492554298)))) (node (node (node (node (lf 4764917767) (lf 9298194951023394340936) (lf 4764917767) (lf 4764917767)) (node (lf 16845856923) (lf 78070694576142) (lf 16845856923) (lf 16845856923)) (lf 59930162274341) (lf 3490073)) (node (node (lf 119857371906203) (lf 1112510063769780238) (lf 119857371906203) (lf 119857371906203)) (node (lf 98531217821735768226848834) (lf 1071953475719790612) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 9298240007368015970476) (lf 3211615)) (node (node (lf 1008894837821505688) (lf 1062927584632881164) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7584096337) (lf 990879885126303776) (lf 7584096337) (lf 7584096337)) (lf 8121131093) (lf 6862999529118679597084)) (node (node (lf 8781505959783715618958) (lf 130849266171916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 139103053766813) (lf 1071953475720052784) (lf 139103053766813) (lf 139103053766813)) (lf 140203773386943) (lf 7084360466799689891884))) (node (node (node (lf 13825851535) (lf 9150666050922397696102) (lf 13825851535) (lf 13825851535)) (node (lf 4362592315) (lf 891790796243042318) (lf 4362592315) (lf 4362592315)) (lf 6913040457) (lf 3211569)) (node (node (lf 33537319477261) (lf 135801497583652) (lf 33537319477261) (lf 33537319477261)) (node (lf 1646791) (lf 1062970465587003412) (lf 1646791) (lf 1646791)) (lf 1974385) (lf 3309933)) (node (node (lf 11745435815) (lf 720660604922314764) (lf 11745435815) (lf 11745435815)) (node (lf 52232641470535) (lf 96761050169380) (lf 52232641470535) (lf 52232641470535)) (lf 2023655) (lf 8412616103305648078876)) (node (node (lf 1080969475564880044) (lf 122052099571724) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332690001951) (lf 122052099571772) (lf 53332690001951) (lf 53332690001951)) (lf 70926889590897) (lf 9372026947921477763116))) (node (node (node (lf 29138736029715) (lf 135800423710732) (lf 29138736029715) (lf 29138736029715)) (node (lf 35738221944865) (lf 8781541969884674048014) (lf 35738221944865) (lf 35738221944865)) (lf 13282196226605658701896) (lf 3178821)) (node (node (lf 52228882915351) (lf 7986610236) (lf 52228882915351) (lf 52228882915351)) (node (lf 1679437) (lf 84667764604954) (lf 1679437) (lf 1679437)) (lf 62129722499121) (lf 3187075)) (node (node (lf 33538393350181) (lf 891800691847462924) (lf 33538393350181) (lf 33538393350181)) (node (lf 16711852185) (lf 108857020432420) (lf 16711852185) (lf 16711852185)) (lf 9372081034554964132026) (lf 6641611579735509680158)) (node (node (lf 93696104730989123072213014) (lf 78067741655054) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1843297) (lf 1153051255569743940) (lf 1843297) (lf 1843297)) (lf 9482770506747171700960) (lf 8412724202890844700724))) (node (node (node (lf 1261025489527685140) (lf 120958292295692) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 869299194036617376) (lf 990876586591076372) (lf 869299194036617376) (lf 869299194036617376)) (lf 2056427) (lf 3178833)) (node (node (lf 8191210140627843104918) (lf 135804584968272) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7449747535) (lf 792721499911225376) (lf 7449747535) (lf 7449747535)) (lf 111830139851395718072385586) (lf 6641602569237720039448)) (node (node (lf 61026049777679) (lf 140746078584844) (lf 61026049777679) (lf 61026049777679)) (node (lf 16846135515) (lf 1153018270220517424) (lf 16846135515) (lf 16846135515)) (lf 1153060609606975724) (lf 8264952085320225423400)) (node (node (lf 3825541145) (lf 9445426598155821203470) (lf 3825541145) (lf 3825541145)) (node (lf 17248821471) (lf 1153052355081388112) (lf 17248821471) (lf 17248821471)) (lf 3293453) (lf 9371900858127027437632)))) (node (node (node (node (lf 13423149208) (lf 8855446079352376918102) (lf 13423149208) (lf 13423149208)) (node (lf 33539064504365) (lf 1071934784022020110) (lf 33539064504365) (lf 33539064504365)) (lf 16376496357) (lf 3244315)) (node (node (lf 1286173) (lf 12013142036) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 120952453562388) (lf 127008023060679) (lf 127008023060679)) (lf 110621361578709332567834702) (lf 3408225)) (node (node (lf 1008911880453062808) (lf 87963077869580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 119861130461395) (lf 1153009474127560736) (lf 119861130461395) (lf 119861130461395)) (lf 16712114389) (lf 7896017197248293535772)) (node (node (lf 91882494649641645491191848) (lf 120952453627916) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 139103053717661) (lf 9445723854422925869104) (lf 139103053717661) (lf 139103053717661)) (lf 9445881518900173848766) (lf 8486313016404165951532))) (node (node (node (lf 5435940877) (lf 9372063014101892137072) (lf 5435940877) (lf 5435940877)) (node (lf 4228243487) (lf 1062927584633257998) (lf 4228243487) (lf 4228243487)) (lf 7584145449) (lf 3522871)) (node (node (lf 51129237020685) (lf 12013142052) (lf 51129237020685) (lf 51129237020685)) (node (lf 876623) (lf 792718200034066458) (lf 876623) (lf 876623)) (lf 62129856946225) (lf 3260783)) (node (node (lf 1384489) (lf 84666958954508) (lf 1384489) (lf 1384489)) (node (lf 14430134471) (lf 990888681219162148) (lf 14430134471) (lf 14430134471)) (lf 17249018101) (lf 8855392004271011168284)) (node (node (lf 483379) (lf 999920069864292364) (lf 483379) (lf 483379)) (node (lf 105785658228184424664121374) (lf 1062970465587003452) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926621089857) (lf 9298239972726016966702))) (node (node (node (lf 10182981046451145187346) (lf 135801497583628) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 70922862534689) (lf 1062927584633421838) (lf 70922862534689) (lf 70922862534689)) (lf 1925227) (lf 3293509)) (node (node (lf 88521357615247) (lf 5369266227) (lf 88521357615247) (lf 88521357615247)) (node (lf 5436448781) (lf 999883785980477466) (lf 5436448781) (lf 5436448781)) (lf 70926083956785) (lf 3359103)) (node (node (lf 59927477755949) (lf 1062937480237678604) (lf 59927477755949) (lf 59927477755949)) (node (lf 1117015867253227672) (lf 129749620490276) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889492573) (lf 8486313008707584557086)) (node (node (lf 1515671) (lf 78070694445070) (lf 1515671) (lf 1515671)) (node (lf 70925010329681) (lf 1071965570347958342) (lf 70925010329681) (lf 70925010329681)) (lf 9482770504547611443392) (lf 8855464075059188760628))) (node (node (node (lf 10805780631) (lf 130853897093132) (lf 10805780631) (lf 10805780631)) (node (lf 1153027619828400288) (lf 87966299193364) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 110016824881924623630630988) (lf 3293521)) (node (node (lf 1318945) (lf 140754065293392) (lf 1318945) (lf 1318945)) (node (lf 5302181903) (lf 8191147090228696973344) (lf 5302181903) (lf 5302181903)) (lf 2007251) (lf 8412616101106624823320)) (node (node (lf 16040468655) (lf 96762392346636) (lf 16040468655) (lf 16040468655)) (node (lf 14967070875) (lf 999895880608284720) (lf 14967070875) (lf 14967070875)) (lf 1153060609204256988) (lf 9297996775047603634216)) (node (node (lf 12416622745) (lf 720654010268516366) (lf 12416622745) (lf 12416622745)) (lf 15101304993) (lf 3244303) (lf 8855464081656258527296))))) (node (node (node (node (node (lf 155655) (lf 9298276011418640646208) (lf 155655) (lf 155655)) (node (lf 12416524441) (lf 8707583856803861233678) (lf 12416524441) (lf 12416524441)) (lf 128658297356515) (lf 3227925)) (node (node (lf 1269787) (lf 98415820701710) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 129749620129812) (lf 55531042054213) (lf 55531042054213)) (lf 110016824881924623227781164) (lf 3178845)) (node (node (lf 6509830169) (lf 792711602964119564) (lf 6509830169) (lf 6509830169)) (node (lf 16040714439) (lf 87966299422752) (lf 16040714439) (lf 16040714439)) (lf 2056419) (lf 6641539521041959993372)) (node (node (lf 131403519221903) (lf 1153018270220419084) (lf 131403519221903) (lf 131403519221903)) (node (lf 105180088500219139439820828) (lf 8117459201921619902512) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 115457138711704186634616894) (lf 9150611973642008690728))) (node (node (node (lf 9887797121271134789642) (lf 9298240000213807661152) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 35738221912093) (lf 792711605111881742) (lf 35738221912093) (lf 35738221912093)) (lf 1108016365720846534) (lf 3178789)) (node (node (lf 51129237069845) (lf 806241101060374560) (lf 51129237069845) (lf 51129237069845)) (node (lf 126458200129735) (lf 129749620391956) (lf 126458200129735) (lf 126458200129735)) (lf 132507192058031) (lf 3228009)) (node (node (lf 55528357437477) (lf 108856348934156) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132995510293) (lf 1062937480238071840) (lf 51132995510293) (lf 51132995510293)) (lf 16443547829) (lf 9371756723147742019612)) (node (node (lf 132503030849705) (lf 108857020432396) (lf 132503030849705) (lf 132503030849705)) (node (lf 9298167940976811278492) (lf 108856349327420) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023841377) (lf 8412724198492798189612))) (node (node (node (lf 5436088333) (lf 78073311641612) (lf 5436088333) (lf 5436088333)) (node (lf 17114341567) (lf 990869989521653774) (lf 17114341567) (lf 17114341567)) (lf 7584129065) (lf 3326269)) (node (node (lf 14765236378) (lf 98418102501424) (lf 14765236378) (lf 14765236378)) (node (lf 1695949) (lf 792718202181648410) (lf 1695949) (lf 1695949)) (lf 70926084202545) (lf 3539315)) (node (node (lf 101166882300070) (lf 1062934181702746124) (lf 101166882300070) (lf 101166882300070)) (node (lf 9076798001593970114710) (lf 4563894308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615675) (lf 8855473069064303984668)) (node (node (lf 31339638464533) (lf 1071978764487606284) (lf 31339638464533) (lf 31339638464533)) (node (lf 140202699579551) (lf 120952453726276) (lf 140202699579551) (lf 140202699579551)) (lf 116061638501487749844697152) (lf 8486367063997741006900))) (node (node (node (lf 5838725143) (lf 16576446476) (lf 5838725143) (lf 5838725143)) (node (lf 106115691323553) (lf 9445723835731228196878) (lf 106115691323553) (lf 106115691323553)) (lf 16040960235) (lf 3293511)) (node (node (lf 105014166282383) (lf 135804584968260) (lf 105014166282383) (lf 105014166282383)) (node (lf 6241755149) (lf 9445804907121590779930) (lf 6241755149) (lf 6241755149)) (lf 140753663541484) (lf 1080950779504255006)) (node (node (lf 59927477723149) (lf 4563697676) (lf 59927477723149) (lf 59927477723149)) (node (lf 6376104027) (lf 96761587138608) (lf 6376104027) (lf 6376104027)) (lf 141304224768237) (lf 8855473070163815612446)) (node (node (lf 1564823) (lf 5903651735997144842254) (lf 1564823) (lf 1564823)) (node (lf 70925010313249) (lf 1062970465587003472) (lf 70925010313249) (lf 70925010313249)) (lf 3416479) (lf 9371981916323250487348)))) (node (node (node (node (lf 548899) (lf 8486511190180933402696) (lf 548899) (lf 548899)) (node (lf 11585104751533025091634) (lf 78069352398862) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 7852564549) (lf 3408153)) (node (node (lf 85232590957988797898440714) (lf 78073312182286) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11953940565910847266882) (lf 96762392346644) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 139104396091565) (lf 3293533)) (node (node (lf 123705863954589) (lf 78070694395916) (lf 123705863954589) (lf 123705863954589)) (node (lf 16040714383) (lf 1153009474127495200) (lf 16040714383) (lf 16040714383)) (lf 9224480056518695862450) (lf 6641602571436743295004)) (node (node (lf 16040583343) (lf 120952453562380) (lf 16040583343) (lf 16040583343)) (node (lf 123709890978005) (lf 990888681219424304) (lf 123709890978005) (lf 123709890978005)) (lf 141304358887647) (lf 9150666016837537234984))) (node (node (node (lf 113811198828687) (lf 9150666049822886068324) (lf 113811198828687) (lf 113811198828687)) (node (lf 95509714816837451367415836) (lf 8781442890692871716878) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 9076870067985174806694) (lf 3309861)) (node (node (lf 18143888187405) (lf 98417028759584) (lf 18143888187405) (lf 18143888187405)) (node (lf 4899528773) (lf 129749620490260) (lf 4899528773) (lf 4899528773)) (lf 9372026984762365821102) (lf 3195245)) (node (node (lf 10773348927599370608674) (lf 129749619998732) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 16443482325) (lf 8781641058972081029152) (lf 16443482325) (lf 16443482325)) (lf 974935) (lf 8855301932278463594524)) (node (node (lf 132504104607917) (lf 1071965570347876364) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690034775) (lf 108857020432444) (lf 53332690034775) (lf 53332690034775)) (lf 70927023808577) (lf 9150611975841031946284))) (node (node (node (lf 1812111379) (lf 98416625664012) (lf 1812111379) (lf 1812111379)) (node (lf 12819226783) (lf 1152999578522910734) (lf 12819226783) (lf 12819226783)) (lf 8121098281) (lf 3506497)) (node (node (lf 52229017165851) (lf 1062947930162167856) (lf 52229017165851) (lf 52229017165851)) (node (lf 1925327) (lf 84667764539418) (lf 1925327) (lf 1925327)) (lf 7584194609) (lf 3449251)) (node (node (lf 15704998060) (lf 792721498568917004) (lf 15704998060) (lf 15704998060)) (node (lf 16711868617) (lf 5369266212) (lf 16711868617) (lf 16711868617)) (lf 17114816731) (lf 9298275991627431346204)) (node (node (lf 134152768102578) (lf 1153052355081388044) (lf 134152768102578) (lf 134152768102578)) (node (lf 9371954918371161194654) (lf 140746078945348) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224751857) (lf 8486403092794760036404))) (node (node (node (lf 1253401) (lf 12013142028) (lf 1253401) (lf 1253401)) (node (lf 141300197695665) (lf 84666422083604) (lf 141300197695665) (lf 141300197695665)) (lf 16846282987) (lf 3260747)) (node (node (lf 122606218076303) (lf 135805658841156) (lf 122606218076303) (lf 122606218076303)) (node (lf 1695823) (lf 87966299226144) (lf 1695823) (lf 1695823)) (lf 140753663525040) (lf 1144046255204073483)) (node (node (lf 61026184060967) (lf 122052099211276) (lf 61026184060967) (lf 61026184060967)) (node (lf 6376087579) (lf 999895880608219184) (lf 6376087579) (lf 6376087579)) (lf 141304224719069) (lf 8412490009113151242280)) (node (node (lf 1515577) (lf 693632412504244238) (lf 1515577) (lf 1515577)) (node (lf 15101321437) (lf 1071978764487606352) (lf 15101321437) (lf 15101321437)) (lf 3195149) (lf 8855446063959214129210)))) (node (node (node (node (lf 4765048839) (lf 9371981927318366765128) (lf 4765048839) (lf 4765048839)) (node (lf 1126004372998078618) (lf 990869989521391630) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15839568098) (lf 3522841)) (node (node (lf 981886983952629915) (lf 1062947927880466446) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 98530627489893313900199942) (lf 1153018270220419092) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9298226494919463764140) (lf 3277151)) (node (node (lf 8265006124671624773784) (lf 1071934784021839884) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 101553901350691461298487368) (lf 999887084515262496) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 8389566565) (lf 7084360458003596869660)) (node (node (lf 1450033) (lf 140746078781452) (lf 1450033) (lf 1450033)) (node (lf 139103322218709) (lf 1153018270220681264) (lf 139103322218709) (lf 139103322218709)) (lf 9445881521099734106334) (lf 7379508371979579588652))) (node (node (node (lf 113261375897743) (lf 9298240003512342544486) (lf 113261375897743) (lf 113261375897743)) (node (lf 4362592303) (lf 78070694772750) (lf 4362592303) (lf 4362592303)) (lf 6913040425) (lf 3309873)) (node (node (lf 51129505521677) (lf 12012978212) (lf 51129505521677) (lf 51129505521677)) (node (lf 647245) (lf 1153052355081388052) (lf 647245) (lf 647245)) (lf 7584211053) (lf 3342701)) (node (node (lf 15503532199) (lf 84664811470860) (lf 15503532199) (lf 15503532199)) (node (lf 52232641372183) (lf 96761587040292) (lf 52232641372183) (lf 52232641372183)) (lf 2023639) (lf 8486403079600620503068)) (node (node (lf 1080969475564880040) (lf 129749620490252) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 69825498701855) (lf 129749620490300) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881) (lf 8412526041208705155118))) (node (node (node (lf 29139004497941) (lf 12012781580) (lf 29139004497941) (lf 29139004497941)) (node (lf 70922862567473) (lf 9445624756539425865742) (lf 70922862567473) (lf 70922862567473)) (lf 13282160192310947151912) (lf 3195205)) (node (node (lf 52228882915343) (lf 16576544828) (lf 52228882915343) (lf 52228882915343)) (node (lf 5436448837) (lf 1062934181703090202) (lf 5436448837) (lf 5436448837)) (lf 8657969233) (lf 3219847)) (node (node (lf 26941055082509) (lf 87966299193356) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711950537) (lf 990900775847247908) (lf 16711950537) (lf 16711950537)) (lf 2072701) (lf 7896017198347805163550)) (node (node (lf 1515699) (lf 792711602964168718) (lf 1515699) (lf 1515699)) (node (lf 53332690051153) (lf 990900775847329862) (lf 53332690051153) (lf 53332690051153)) (lf 9482770506747171700928) (lf 8486511179185817124916))) (node (node (node (lf 10330428900450345598996) (lf 135804450734092) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1153027620231119024) (lf 792721498568917012) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1941613) (lf 3211601)) (node (node (lf 8191210140627843104910) (lf 129754385449040) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5436465167) (lf 7305703374689027883040) (lf 5436465167) (lf 5436465167)) (lf 2023669) (lf 8412490000317058220056)) (node (node (lf 11879702695) (lf 96761050169356) (lf 11879702695) (lf 11879702695)) (node (lf 14832853147) (lf 891809487940780080) (lf 14832853147) (lf 14832853147)) (lf 1153060609606975708) (lf 8486313014205142695976)) (node (node (lf 8120639513) (lf 720654008121032718) (lf 8120639513) (lf 8120639513)) (node (lf 15101321377) (lf 9445732885811436437596) (lf 15101321377) (lf 15101321377)) (lf 3326221) (lf 8412724209487914467392)))) (node (node (node (node (lf 106507) (lf 8855464099248444571744) (lf 106507) (lf 106507)) (node (lf 68723570860085) (lf 1152999578522648590) (lf 68723570860085) (lf 68723570860085)) (lf 1892455) (lf 3277083)) (node (node (lf 18143888236565) (lf 16576544788) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 129749620326420) (lf 127008023109831) (lf 127008023109831)) (lf 110620845065368920025317422) (lf 3440993)) (node (node (lf 6644080675) (lf 2416082956) (lf 6644080675) (lf 6644080675)) (node (lf 1744981) (lf 891800692518862880) (lf 1744981) (lf 1744981)) (lf 16712114357) (lf 8264952078723155656732)) (node (node (lf 97318524526761) (lf 122052099473420) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103053652125) (lf 8707863098672456384560) (lf 139103053652125) (lf 139103053652125)) (lf 9408965512754617893054) (lf 9371756731943835041836))) (node (node (node (lf 3288604687) (lf 9372081028500401651824) (lf 3288604687) (lf 3288604687)) (node (lf 8523341855) (lf 1071934784022216718) (lf 8523341855) (lf 8523341855)) (lf 8121016393) (lf 3391803)) (node (node (lf 51131384569877) (lf 98418102337584) (lf 51131384569877) (lf 51131384569877)) (node (lf 647179) (lf 84667764342810) (lf 647179) (lf 647179)) (lf 8657969263) (lf 3285391)) (node (node (lf 3288670245) (lf 891797393312530444) (lf 3288670245) (lf 3288670245)) (node (lf 14967038151) (lf 999895880608120868) (lf 14967038151) (lf 14967038151)) (lf 17249018041) (lf 9150539909450900865052)) (node (node (lf 1482931) (lf 1062970465587003404) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424395685918) (lf 1153043558988234812) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 70926620958785) (lf 9372026949020989390894))) (node (node (node (lf 10182981059645553156114) (lf 12012978188) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 70922862469153) (lf 1071934784022380558) (lf 70922862469153) (lf 70922862469153)) (lf 7449976939) (lf 3342661)) (node (node (lf 105014166282395) (lf 12013142084) (lf 105014166282395) (lf 105014166282395)) (node (lf 6241755205) (lf 1062934181703188506) (lf 6241755205) (lf 6241755205)) (lf 141303419363565) (lf 3383707)) (node (node (lf 59926672416781) (lf 1071944679626637324) (lf 59926672416781) (lf 59926672416781)) (node (lf 1117010369560772760) (lf 130849266335780) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889492541) (lf 9371756724247253647390)) (node (node (lf 1564851) (lf 999877188910219278) (lf 1564851) (lf 1564851)) (node (lf 53332689952801) (lf 1153030364848586822) (lf 53332689952801) (lf 53332689952801)) (lf 9482761497348356702400) (lf 9298185932829023305780))) (node (node (node (lf 1253527) (lf 135805658841100) (lf 1253527) (lf 1253527)) (node (lf 565315) (lf 990879885126008852) (lf 565315) (lf 565315)) (lf 110016824881924623630630956) (lf 3342675)) (node (node (lf 53328528793625) (lf 78066667864076) (lf 53328528793625) (lf 53328528793625)) (node (lf 7449862223) (lf 8707655924293503942688) (lf 7449862223) (lf 7449862223)) (lf 2007219) (lf 8412724187497681911832)) (node (node (lf 97318524477583) (lf 990888681219162124) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698569883) (lf 1062946276330995760) (lf 14698569883) (lf 14698569883)) (lf 2089087) (lf 8486367057400671240232)) (node (node (lf 16711622837) (lf 7305631307199385174030) (lf 16711622837) (lf 16711622837)) (lf 141302345474209) (lf 3408145) (lf 8855473088855513284672))))) (node (node (node (node (node (lf 286727) (lf 9372062987713613070400) (lf 286727) (lf 286727)) (node (lf 16711622825) (lf 8781370833098833657870) (lf 16711622825) (lf 16711622825)) (lf 1876069) (lf 3277077)) (node (node (lf 85231410240267290920763402) (lf 135799216046094) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 97926681115943860034904130) (lf 96761050169364) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 139104396091627) (lf 3195229)) (node (node (lf 6510092321) (lf 78069352218636) (lf 6510092321) (lf 6510092321)) (node (lf 13893165199) (lf 990879885126238240) (lf 13893165199) (lf 13893165199)) (lf 2056403) (lf 8855148809891132719132)) (node (node (lf 11745419407) (lf 4563894284) (lf 11745419407) (lf 11745419407)) (node (lf 105181121531399715726917660) (lf 8191246178216592326704) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 141304358985967) (lf 8855473075661373751336))) (node (node (node (lf 1171471) (lf 9372026976508780085344) (lf 1171471) (lf 1171471)) (node (lf 68723839311901) (lf 8117360104038119899150) (lf 68723839311901) (lf 68723839311901)) (lf 1108016365720846502) (lf 3195173)) (node (node (lf 33537051025421) (lf 1112485875721568288) (lf 33537051025421) (lf 33537051025421)) (node (lf 126458200178887) (lf 108857020432404) (lf 126458200178887) (lf 126458200178887)) (lf 9372026984762366017742) (lf 3309929)) (node (node (lf 10773132750418941878306) (lf 5368872972) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 64327135043605) (lf 1071944679627030560) (lf 64327135043605) (lf 64327135043605)) (lf 16443416757) (lf 7084387479601361141788)) (node (node (lf 132504104607919) (lf 990900775847247884) (lf 132504104607919) (lf 132504104607919)) (node (lf 9298154428528259072156) (lf 5369266236) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841345) (lf 8486511174787770613804))) (node (node (node (lf 5436219405) (lf 135799215603724) (lf 5436219405) (lf 5436219405)) (node (lf 12819325103) (lf 999877188910612494) (lf 12819325103) (lf 12819325103)) (lf 8121000009) (lf 3350935)) (node (node (lf 14765260957) (lf 135801497845808) (lf 14765260957) (lf 14765260957)) (node (lf 1794253) (lf 8117360110635189665818) (lf 1794253) (lf 1794253)) (lf 62129856716849) (lf 3252619)) (node (node (lf 12550791341) (lf 1071941381091704844) (lf 12550791341) (lf 12550791341)) (node (lf 15101255893) (lf 5369200676) (lf 15101255893) (lf 15101255893)) (lf 17114833147) (lf 9150666010240467468316)) (node (node (lf 33538661720085) (lf 1153043558988234764) (lf 33538661720085) (lf 33538661720085)) (node (lf 140202699514015) (lf 122052099571780) (lf 140202699514015) (lf 140202699514015)) (lf 141304358969585) (lf 8855301945472603127860))) (node (node (node (lf 10671562903) (lf 108856349188108) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744817) (lf 8781650056275731136526) (lf 141300197744817) (lf 141300197744817)) (lf 15906726115) (lf 3162443)) (node (node (lf 122606352326799) (lf 129754385449028) (lf 122606352326799) (lf 122606352326799)) (node (lf 7315496973) (lf 792721498568949792) (lf 7315496973) (lf 7315496973)) (lf 132507124990128) (lf 1144008871808360492)) (node (node (lf 15906250925) (lf 108856349065228) (lf 15906250925) (lf 15906250925)) (node (lf 6241869851) (lf 891809487940714544) (lf 6241869851) (lf 6241869851)) (lf 141304224768221) (lf 9371981904228622581790)) (node (node (lf 1368215) (lf 693632410356760590) (lf 1368215) (lf 1368215)) (node (lf 70925010214945) (lf 1071977664975962192) (lf 70925010214945) (lf 70925010214945)) (lf 3514795) (lf 9372026952319524274228)))) (node (node (node (node (lf 9518817198302440800262) (lf 8855446071655795523656) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 94905178124558541550665754) (lf 78069889269774) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7852564517) (lf 3424537)) (node (node (lf 102815008792731) (lf 135799216144398) (lf 102815008792731) (lf 102815008792731)) (node (lf 11953940565911115702338) (lf 990888681219162132) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 9298240007368016167116) (lf 3342685)) (node (node (lf 123708011454621) (lf 990869989521211404) (lf 123708011454621) (lf 123708011454621)) (node (lf 1071978770998018190) (lf 891800691847757856) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 8389599349) (lf 7822194192156302082076)) (node (node (lf 16040452239) (lf 122052099407884) (lf 16040452239) (lf 16040452239)) (node (lf 139103053766869) (lf 999895880608383024) (lf 139103053766869) (lf 139103053766869)) (lf 141304358887615) (lf 9372026945722454507560))) (node (node (node (lf 11678236815) (lf 9298240002412830916708) (lf 11678236815) (lf 11678236815)) (node (lf 95509714830349899516968988) (lf 9445525677347623534606) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 7584145509) (lf 3326245)) (node (node (lf 33537319477269) (lf 135800424103968) (lf 33537319477269) (lf 33537319477269)) (node (lf 5436416071) (lf 130849266335764) (lf 5436416071) (lf 5436416071)) (lf 9372026984762097385646) (lf 3244397)) (node (node (lf 10773348927599370633253) (lf 130849265844236) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 134155184283858) (lf 9445723845626832846880) (lf 134155184283858) (lf 134155184283858)) (lf 2040055) (lf 9298023790048298139676)) (node (node (lf 132504104607913) (lf 1153030364848504844) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825498701915) (lf 1153030364848504892) (lf 69825498701915) (lf 69825498701915)) (lf 70927023743041) (lf 8855473077860397006892))) (node (node (node (lf 5570207763) (lf 135800021008396) (lf 5570207763) (lf 5570207763)) (node (lf 17114325167) (lf 891790796914212878) (lf 17114325167) (lf 17114325167)) (lf 7583899689) (lf 3522881)) (node (node (lf 52229017165847) (lf 5369200691) (lf 52229017165847) (lf 52229017165847)) (node (lf 1925339) (lf 990876586591354906) (lf 1925339) (lf 1925339)) (lf 70926084186193) (lf 3506553)) (node (node (lf 15704998062) (lf 87964957016076) (lf 15704998062) (lf 15704998062)) (node (lf 15101239497) (lf 120952453627940) (lf 15101239497) (lf 15101239497)) (lf 17114816699) (lf 9372080982320913285148)) (node (node (lf 16376045746) (lf 693632409685622798) (lf 16376045746) (lf 16376045746)) (node (lf 9371954918371161129118) (lf 1062971565098647620) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224751809) (lf 8412670159695316156468))) (node (node (node (lf 18143619768341) (lf 7986610188) (lf 18143619768341) (lf 18143619768341)) (node (lf 141300197695649) (lf 84666958954516) (lf 141300197695649) (lf 141300197695649)) (lf 1958123) (lf 3293515)) (node (node (lf 7010483411371519295630) (lf 108863664291910) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 5436465223) (lf 1062937480237711392) (lf 5436465223) (lf 5436465223)) (lf 958547) (lf 7379400274593406222360)) (node (node (lf 61027123601455) (lf 129749620129804) (lf 61027123601455) (lf 61027123601455)) (node (lf 14967087323) (lf 1062946276330930224) (lf 14967087323) (lf 14967087323)) (lf 141304224653533) (lf 6862999535715749363752)) (node (node (lf 3825639449) (lf 693632413309550606) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490653) (lf 1153043558988234832) (lf 141302345490653) (lf 141302345490653)) (lf 3244301) (lf 8412616123096857378880)))) (node (node (node (node (lf 1646761) (lf 9372026963314640552008) (lf 1646761) (lf 1646761)) (node (lf 35738222026805) (lf 999877188910350350) (lf 35738222026805) (lf 35738222026805)) (lf 16376439010) (lf 3162395)) (node (node (lf 119859250954395) (lf 98418102239252) (lf 119859250954395) (lf 119859250954395)) (node (lf 98531217785703672605851654) (lf 4563894292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1957999) (lf 3318163)) (node (node (lf 1008911880453079196) (lf 1152999578522468364) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5839167571) (lf 1062937480237973536) (lf 5839167571) (lf 5839167571)) (lf 7852433461) (lf 7379508363183486566428)) (node (node (lf 3288719401) (lf 108856349327372) (lf 3288719401) (lf 3288719401)) (node (lf 123709890928797) (lf 8191345257408394657840) (lf 123709890928797) (lf 123709890928797)) (lf 9445881521099734106302) (lf 8264952087519248678956))) (node (node (node (lf 2214715405) (lf 9372026979807314968678) (lf 2214715405) (lf 2214715405)) (node (lf 4362592287) (lf 990869989521588238) (lf 4362592287) (lf 4362592287)) (lf 8121098343) (lf 3391797)) (node (node (lf 51131384602653) (lf 12013043748) (lf 51131384602653) (lf 51131384602653)) (node (lf 876621) (lf 6493974574551758274586) (lf 876621) (lf 876621)) (lf 70926084202605) (lf 3162479)) (node (node (lf 15503581351) (lf 792718200033984524) (lf 15503581351) (lf 15503581351)) (node (lf 12618104422856248672278) (lf 891809487940616228) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2039929) (lf 8855337961075482624028)) (node (node (lf 1080969475564863656) (lf 130849266335756) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 105785658228184424664186958) (lf 130849266335804) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889590849) (lf 8855446057362144362542))) (node (node (node (lf 46732801155093) (lf 16576184332) (lf 46732801155093) (lf 46732801155093)) (node (lf 70922862567457) (lf 990869989521752078) (lf 70922862567457) (lf 70922862567457)) (lf 13282196226605658472488) (lf 3227973)) (node (node (lf 86441664369572614550765582) (lf 108863664209988) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 6241787981) (lf 891797393983979546) (lf 6241787981) (lf 6241787981)) (lf 8657969201) (lf 3391869)) (node (node (lf 59926672416805) (lf 990879885126008844) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711950489) (lf 120952453726244) (lf 16711950489) (lf 16711950489)) (lf 68727732019293) (lf 8264952079822667284510)) (node (node (lf 1564857) (lf 78069352267790) (lf 1564857) (lf 1564857)) (node (lf 70925010329693) (lf 999907975236288582) (lf 70925010329693) (lf 70925010329693)) (lf 9482770506747171569856) (lf 8855446060660679245876))) (node (node (node (lf 1261038684137005078) (lf 122057803939852) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 1153027620231119008) (lf 87964957016084) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 68727060930667) (lf 3244369)) (node (node (lf 8191210140627843072142) (lf 130853897093200) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6375989319) (lf 792721500716531744) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 8486313005409049673752)) (node (node (lf 12819243183) (lf 96761587040268) (lf 12819243183) (lf 12819243183)) (node (lf 14967070931) (lf 96762392510512) (lf 14967070931) (lf 14967070931)) (lf 1153060609606910172) (lf 9297969753449839362088)) (node (node (lf 12953526453) (lf 6493974567954688507918) (lf 12953526453) (lf 12953526453)) (node (lf 141302345490593) (lf 9445804944504986124382) (lf 141302345490593) (lf 141302345490593)) (lf 3162383) (lf 8855446067257749012544)))) (node (node (node (node (lf 122891) (lf 9298185957018279116896) (lf 122891) (lf 122891)) (node (lf 35738221977645) (lf 792711603769704462) (lf 35738221977645) (lf 35738221977645)) (lf 7449927751) (lf 3293467)) (node (node (lf 33537319477275) (lf 806241100657721370) (lf 33537319477275) (lf 33537319477275)) (node (lf 1035945575865450695) (lf 140746078781460) (lf 1035945575865450695) (lf 1035945575865450695)) (lf 110621361578709332567638062) (lf 3490145)) (node (node (lf 24741763391523) (lf 96760244633612) (lf 24741763391523) (lf 24741763391523)) (node (lf 51132995624981) (lf 8781541979780278698016) (lf 51132995624981) (lf 51132995624981)) (lf 16980549861) (lf 8486313007608072929308)) (node (node (lf 106114751783085) (lf 129749620391948) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298167940976811344076) (lf 8781650074967428808752) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 2105473) (lf 8412580083304722071596))) (node (node (node (lf 5436088335) (lf 9372081032898448162936) (lf 5436088335) (lf 5436088335)) (node (lf 12953575611) (lf 1152999578522845198) (lf 12953575611) (lf 12953575611)) (lf 8121016361) (lf 3195197)) (node (node (lf 51131384569869) (lf 98418102403120) (lf 51131384569869) (lf 51131384569869)) (node (lf 876611) (lf 792718200839471130) (lf 876611) (lf 876611)) (lf 7584211025) (lf 3309935)) (node (node (lf 10920724719606218145828) (lf 84667764260876) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 14967038103) (lf 1062946276330831908) (lf 14967038103) (lf 14967038103)) (lf 1153058410315284664) (lf 9298113862040845713436)) (node (node (lf 1532083) (lf 1071977664975962124) (lf 1532083) (lf 1532083)) (node (lf 105785658223678075989245982) (lf 108857020432452) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 116061638510497148659695712) (lf 8855274923874838855732))) (node (node (node (lf 10182981059645553180693) (lf 4563820556) (lf 10182981059645553180693) (lf 10182981059645553180693)) (node (lf 96718788228421268288241696) (lf 1152999578523009038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7315742819) (lf 3162439)) (node (node (lf 122606352326811) (lf 7986610244) (lf 122606352326811) (lf 122606352326811)) (node (lf 7315497029) (lf 1071941381092147226) (lf 7315497029) (lf 7315497029)) (lf 132507192107185) (lf 3211649)) (node (node (lf 33538124849165) (lf 1153009474127265804) (lf 33538124849165) (lf 33538124849165)) (node (lf 1117015867253129368) (lf 140746078945316) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 70926889361469) (lf 8855301933377975222302)) (node (node (lf 1466535) (lf 1062927584632930318) (lf 1466535) (lf 1466535)) (node (lf 70925010329633) (lf 8191345269503022563398) (lf 70925010329633) (lf 70925010329633)) (lf 3162371) (lf 9371972909123995729972))) (node (node (node (lf 12416458905) (lf 806232303759261710) (lf 12416458905) (lf 12416458905)) (node (lf 581699) (lf 1062937480237678612) (lf 581699) (lf 581699)) (lf 110016382146554406048989228) (lf 3424597)) (node (node (lf 4362346527) (lf 693632409685573644) (lf 4362346527) (lf 4362346527)) (node (lf 6375989263) (lf 8781442900588476366880) (lf 6375989263) (lf 6375989263)) (lf 2056439) (lf 8855446045267516456984)) (node (node (lf 131403519221927) (lf 999895880608120844) (lf 131403519221927) (lf 131403519221927)) (node (lf 1810525) (lf 1071953475719954480) (lf 1810525) (lf 1810525)) (lf 70927023726687) (lf 9298023796645367906344)) (node (node (lf 12953526441) (lf 720654011073822734) (lf 12953526441) (lf 12953526441)) (lf 17248821409) (lf 3440913) (lf 9150666030031676768320))))) (node (node (node (node (node (lf 286739) (lf 9372081002112122585152) (lf 286739) (lf 286739)) (node (lf 9150449853405299277976) (lf 9445453619753585475598) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 7315693637) (lf 3293461)) (node (node (lf 85232590831888008332066826) (lf 78070694699022) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11953868503918762827842) (lf 96761587040276) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 139104396091621) (lf 3244381)) (node (node (lf 88521357631641) (lf 78069889089548) (lf 88521357631641) (lf 88521357631641)) (node (lf 16040845519) (lf 1062937480237908000) (lf 16040845519) (lf 16040845519)) (lf 1859795) (lf 6641584557038233780252)) (node (node (lf 16040452263) (lf 108856349261836) (lf 16040452263) (lf 16040452263)) (node (lf 105181121517887267174711324) (lf 8707755012281399296048) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 141304358985951) (lf 9150620980841263448104))) (node (node (node (lf 3154370575) (lf 8855473108646722584676) (lf 3154370575) (lf 3154370575)) (node (lf 68723570810925) (lf 8191147080333092323342) (lf 68723570810925) (lf 68723570810925)) (lf 1108012517094375590) (lf 3227941)) (node (node (lf 51129237069837) (lf 98417028661280) (lf 51129237069837) (lf 51129237069837)) (node (lf 1646665) (lf 120952453726228) (lf 1646665) (lf 1646665)) (lf 9372026984762366017710) (lf 3342697)) (node (node (lf 10773348923201055662114) (lf 120952453234700) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12544308438262509879364) (lf 1153009474127659040) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 991351) (lf 9297996768450533867548)) (node (node (lf 106114751766697) (lf 999907975236206604) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298167940976408625308) (lf 129749620391996) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023808625) (lf 8486529189186280128556))) (node (node (node (lf 5436219425) (lf 3422715916) (lf 5436219425) (lf 5436219425)) (node (lf 12819325087) (lf 1062927584633323534) (lf 12819325087) (lf 12819325087)) (lf 8120999977) (lf 3408193)) (node (node (lf 1302559) (lf 1112510066051481648) (lf 1302559) (lf 1302559)) (node (lf 1925325) (lf 8191147086930162090010) (lf 1925325) (lf 1925325)) (lf 8657969261) (lf 3408249)) (node (node (lf 15704899756) (lf 1153006175592333324) (lf 15704899756) (lf 15704899756)) (node (lf 14430150857) (lf 129749620326436) (lf 14430150857) (lf 14430150857)) (lf 16980598971) (lf 9298239962830412316700)) (node (node (lf 93091568007182266614972436) (lf 1071986461069115404) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9371954918371161194702) (lf 129749620490308) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969537) (lf 9371810779537410097204))) (node (node (node (lf 14429708439) (lf 108863664209932) (lf 14429708439) (lf 14429708439)) (node (lf 141300197744801) (lf 9445732842930482954254) (lf 141300197744801) (lf 141300197744801)) (lf 16846266603) (lf 3195211)) (node (node (lf 122608365609119) (lf 135805524607044) (lf 122608365609119) (lf 122608365609119)) (node (lf 15906611405) (lf 87964957048864) (lf 15906611405) (lf 15906611405)) (lf 1153054011731837104) (lf 1080969471201927232)) (node (node (lf 15839133869) (lf 5369004044) (lf 15839133869) (lf 15839133869)) (node (lf 6376087635) (lf 96762392444976) (lf 6376087635) (lf 6376087635)) (lf 139105067180253) (lf 9298239963929923944478)) (node (node (lf 2023575) (lf 6493947546356924235790) (lf 2023575) (lf 2023575)) (node (lf 12987084341976450695200) (lf 1153042459476590672) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3547567) (lf 8855301948771138011194)))) (node (node (node (node (lf 4764852231) (lf 8855464086054305038408) (lf 4764852231) (lf 4764852231)) (node (lf 12819325083) (lf 891790796242845710) (lf 12819325083) (lf 12819325083)) (lf 6778560549) (lf 3473689)) (node (node (lf 120409073901723) (lf 990890333842407438) (lf 120409073901723) (lf 120409073901723)) (node (lf 1630279) (lf 999895880608120852) (lf 1630279) (lf 1630279)) (lf 8855504637150434525356) (lf 3162463)) (node (node (lf 864779649745649816) (lf 999877188910170124) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 6510223433) (lf 87966299488288) (lf 6510223433) (lf 6510223433)) (lf 8121131109) (lf 8412490002516081475612)) (node (node (lf 131403384938639) (lf 129749620326412) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733455517) (lf 1062946276331094064) (lf 121510733455517) (lf 121510733455517)) (lf 140204578824415) (lf 8412499018511429255212))) (node (node (node (lf 13825720463) (lf 9372026978707803340900) (lf 13825720463) (lf 13825720463)) (node (lf 1564735) (lf 78069889466382) (lf 1564735) (lf 1564735)) (lf 8121016421) (lf 3457321)) (node (node (lf 51129505521685) (lf 98418102239268) (lf 51129505521685) (lf 51129505521685)) (node (lf 5436416069) (lf 140746078945300) (lf 5436416069) (lf 5436416069)) (lf 9372022478413690945710) (lf 3260781)) (node (node (lf 6912598055) (lf 140746078453772) (lf 6912598055) (lf 6912598055)) (node (lf 1761367) (lf 9445732852826087604256) (lf 1761367) (lf 1761367)) (lf 2089207) (lf 9371810766343270563868)) (node (node (lf 1080961229026328744) (lf 120952453726220) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 69825498701911) (lf 120952453726268) (lf 69825498701911) (lf 69825498701911)) (lf 70927023611969) (lf 9298239971626505338924))) (node (node (node (lf 1812127763) (lf 98417028366348) (lf 1812127763) (lf 1812127763)) (node (lf 17114325151) (lf 8117459183229922230286) (lf 17114325151) (lf 17114325151)) (lf 8120770601) (lf 3547567)) (node (node (lf 52229017165839) (lf 12013142076) (lf 52229017165839) (lf 52229017165839)) (node (lf 128657491869900) (lf 1153006175592611866) (lf 128657491869900) (lf 128657491869900)) (lf 70926084186161) (lf 3539321)) (node (node (lf 1417261) (lf 87965493886988) (lf 1417261) (lf 1417261)) (node (lf 16711852233) (lf 129749620391972) (lf 16711852233) (lf 16711852233)) (lf 16846119099) (lf 6641602572536254922782)) (node (node (lf 466967) (lf 720654007852498958) (lf 466967) (lf 466967)) (node (lf 9371954918370892693662) (lf 1071978764487606340) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141303956250817) (lf 8412679166894570913844))) (node (node (node (lf 31338296188949) (lf 16576544780) (lf 31338296188949) (lf 31338296188949)) (node (lf 141300197630113) (lf 84667764260884) (lf 141300197630113) (lf 141300197630113)) (lf 1925347) (lf 3342667)) (node (node (lf 8191075032088930599054) (lf 120958292295760) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 6376005711) (lf 792721499374354464) (lf 6376005711) (lf 6376005711)) (lf 1007699) (lf 8855139800492854706200)) (node (node (lf 61026184060943) (lf 130849265975308) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832853203) (lf 1071953475719888944) (lf 14832853203) (lf 14832853203)) (lf 139104664527069) (lf 7084360464600666636328)) (node (node (lf 4362543129) (lf 8117261024846317568014) (lf 4362543129) (lf 4362543129)) (node (lf 123710025212065) (lf 1071986461069115472) (lf 123710025212065) (lf 123710025212065)) (lf 3260685) (lf 8486403099391829803072)))) (node (node (node (node (lf 13490266265) (lf 9372026969911710318676) (lf 13490266265) (lf 13490266265)) (node (lf 68723839311931) (lf 1062927584633061390) (lf 68723839311931) (lf 68723839311931)) (lf 134156258156770) (lf 3195163)) (node (node (lf 119859250970779) (lf 12013043732) (lf 119859250970779) (lf 119859250970779)) (node (lf 98531217821735768159698950) (lf 5369200660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438291503) (lf 3375457)) (node (node (lf 1008911880453079192) (lf 84664140333068) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 102157552558725185994768402) (lf 1071944679626932256) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980582645) (lf 7822230220953321111580)) (node (node (lf 3288703017) (lf 5369266188) (lf 3288703017) (lf 3288703017)) (node (lf 139103322218653) (lf 8781641067768174051376) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099733975230) (lf 8412526040109193527340))) (node (node (node (lf 3288457229) (lf 9298276037806919712880) (lf 3288457229) (lf 3288457229)) (node (lf 8523358271) (lf 999877188910546958) (lf 8523358271) (lf 8523358271)) (lf 7584145481) (lf 3408183)) (node (node (lf 33537050976269) (lf 16576446500) (lf 33537050976269) (lf 33537050976269)) (node (lf 745551) (lf 720660608143589402) (lf 745551) (lf 745551)) (lf 62129856946257) (lf 3211631)) (node (node (lf 126455515512999) (lf 84666422083596) (lf 126455515512999) (lf 126455515512999)) (node (lf 14967038163) (lf 96762392346660) (lf 14967038163) (lf 14967038163)) (lf 13872528070710259515448) (lf 8412670146501176623132)) (node (node (lf 434227) (lf 140746078945292) (lf 434227) (lf 434227)) (node (lf 105784551419033653416149022) (lf 140746078945340) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889525313) (lf 9371981913024715604014))) (node (node (node (lf 10182836931263069331474) (lf 98418102239244) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 70922862534705) (lf 999877188910710798) (lf 70922862534705) (lf 70922862534705)) (lf 13282196226605524254760) (lf 3260741)) (node (node (lf 88521357615255) (lf 135802974158916) (lf 88521357615255) (lf 88521357615255)) (node (lf 7315529805) (lf 990876586591518746) (lf 7315529805) (lf 7315529805)) (lf 7583965233) (lf 3416479)) (node (node (lf 33538393350157) (lf 999887084514967564) (lf 33538393350157) (lf 33538393350157)) (node (lf 1008923978503880856) (lf 122052099571748) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 68727732019261) (lf 8412526032412612132894)) (node (node (lf 1515687) (lf 78069889138702) (lf 1515687) (lf 1515687)) (node (lf 53332690051105) (lf 1062958370958999622) (lf 53332690051105) (lf 53332690051105)) (lf 9482770506746634698944) (lf 8486529193584326639668))) (node (node (node (lf 1261038684137005076) (lf 129754385448972) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 1153027620231053472) (lf 87965493886996) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 68726792478821) (lf 3260753)) (node (node (lf 8191210140077751713934) (lf 140749501890640) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7449731143) (lf 8117360113933724549152) (lf 7449731143) (lf 7449731143)) (lf 2007267) (lf 9371810764144247308312)) (node (node (lf 11879702671) (lf 891809487940616204) (lf 11879702671) (lf 11879702671)) (node (lf 16846151899) (lf 990888681219326000) (lf 16846151899) (lf 16846151899)) (lf 1139548161054703836) (lf 7084387486198430908456)) (node (node (lf 12416622761) (lf 720654009731645454) (lf 12416622761) (lf 12416622761)) (lf 17248821469) (lf 3211535) (lf 9371954901322555981888)))) (node (node (node (node (lf 221195) (lf 9371972933313251541088) (lf 221195) (lf 221195)) (node (lf 35738221977629) (lf 792711604306575374) (lf 35738221977629) (lf 35738221977629)) (lf 131407143526599) (lf 3326235)) (node (node (lf 15944730714125) (lf 98416626008090) (lf 15944730714125) (lf 15944730714125)) (node (lf 117661570236615) (lf 5369266196) (lf 117661570236615) (lf 117661570236615)) (lf 110621361578709332299202606) (lf 3514795)) (node (node (lf 29140078338083) (lf 4026695692) (lf 29140078338083) (lf 29140078338083)) (node (lf 46734814781461) (lf 990879885126402080) (lf 46734814781461) (lf 46734814781461)) (lf 16980549845) (lf 8855247889082935050268)) (node (node (lf 132503030849709) (lf 130849266237452) (lf 132503030849709) (lf 132503030849709)) (node (lf 8265136760400524181660) (lf 9445732861622180626480) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841401) (lf 9371810775139363586092))) (node (node (node (lf 5436219407) (lf 78068748238860) (lf 5436219407) (lf 5436219407)) (node (lf 12953575599) (lf 891790796243107854) (lf 12953575599) (lf 12953575599)) (lf 6912811049) (lf 3277117)) (node (node (lf 121506840682651) (lf 135801497747504) (lf 121506840682651) (lf 121506840682651)) (node (lf 876635) (lf 792718201376342042) (lf 876635) (lf 876635)) (lf 7584210993) (lf 3482023)) (node (node (lf 11879653543) (lf 990876586591076364) (lf 11879653543) (lf 11879653543)) (node (lf 14430036119) (lf 1071953475719790628) (lf 14430036119) (lf 14430036119)) (lf 2056315) (lf 8855401011470265925660)) (node (node (lf 33538930286629) (lf 1153042459476590604) (lf 33538930286629) (lf 33538930286629)) (node (lf 140202833862815) (lf 1062958370958917700) (lf 140202833862815) (lf 140202833862815)) (lf 116061638510497148122693696) (lf 9371783757939645825076))) (node (node (node (lf 2080579607) (lf 12013043724) (lf 2080579607) (lf 2080579607)) (node (lf 96718788228421268288176160) (lf 8191345238716696985614) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 7449960547) (lf 3211591)) (node (node (lf 88521357582479) (lf 16576544836) (lf 88521357582479) (lf 88521357582479)) (node (lf 5167947789) (lf 1153006175592775706) (lf 5167947789) (lf 5167947789)) (lf 141303419363505) (lf 3277185)) (node (node (lf 59927477723173) (lf 96760244764684) (lf 59927477723173) (lf 59927477723173)) (node (lf 1117015867118911640) (lf 1062970465587003428) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 68726792364093) (lf 8486403080700132130846)) (node (node (lf 1466519) (lf 1071934784021889038) (lf 1466519) (lf 1466519)) (node (lf 70925010313297) (lf 8781650087062056714310) (lf 70925010313297) (lf 70925010313297)) (lf 3227907) (lf 9150620987438333214772))) (node (node (node (lf 1319065) (lf 806241099852414990) (lf 1319065) (lf 1319065)) (node (lf 680003) (lf 96760244764692) (lf 680003) (lf 680003)) (lf 110016824881924623630434348) (lf 3359063)) (node (node (lf 6509830175) (lf 720654007852449804) (lf 6509830175) (lf 6509830175)) (node (lf 7449731087) (lf 9445525687243228184608) (lf 7449731087) (lf 7449731087)) (lf 2023635) (lf 8855473066865280729112)) (node (node (lf 105015240155279) (lf 1062946276330831884) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725987057749) (lf 1153018270220582960) (lf 68725987057749) (lf 68725987057749)) (lf 69827243663455) (lf 8486529186987256873000)) (node (node (lf 12953526425) (lf 8117288046444081840142) (lf 12953526425) (lf 12953526425)) (lf 1153045214564941984) (lf 3178773) (lf 9298239982621621616704))))))
set_option maxRecDepth 524288 in
private def p23394 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc2c0c745018a021422010c021131132e61828cb582ee00c2349c6bb0d251e2e00d809f0f1530fe00d8099152e1e2e0258c3f004500860108bab16ce234c467878b01322a5c04f8cb5159532de18182ce993b0dc464e478b91a6233c3c58a970c2a32d615883f900fe00640888cb3828204fc06d8ca181ae07a230ac61515951e2e05f8acb152e185665082a7174a012c5d982e500360fe403f8019080e2d140b080230f161ac42f48117057e1b440638615010d32865d28bb3056201fc00c8407194100865b38989004228cc6598099152e027c6568aca99672ecc4c48cb5152e32b465945bb828204fc62885bb021d32d65d98989017e2a5c659cacb168a058420482e50036008c2f486d10c2a012c35882bf02ee021c063802c99630b0c164839e995b036420c4ca382f607a235ec6950d7931762be849c8cbb0c2c62e45bb98a20684016402180420fec5b3826f0cba16ec04c87a180fe046232ec65d176516ee5d2801d195a2eca010c989004a2ecc2dd8b67004219761538ca280432e945d982dd001e09f420382890ca21b4432e82950042106c20e8bb502f22e945d984070132234c46783f900fe044408c826304d21e2c09b8a9703d2027c06b8aca8f17069c0d682790f51195606381108b7716ec50e89051466195451782a9145e01fc00c8407141609e43d04655945e0a9c00d8a3305ae09f420382890caa1b142f6802302c2282a2ddc5bb196200e44c9898505ae0a9c20383f910b6003c00e827d0512195432886c50da217e433a865d06260a4c14a83d9065e10744c6899106da0c1c1e483c7018e0374014878b02d23182658c5bb13122e94153801d195932be22d849c995b0b7413e84070512195436285ed194a008a655c41d08a132a6183836d07de0f222ddc5bb194f2d9c404c03912e516ee65385bb13111fb614486a5984e11f22ddcca705ae09f41fc82ad00fe006409c8279130a264c2038289101e202432c81ad0d2a1fb435285bb08ad329e01c8ca2994b05845a24ca3974a01fc00c84070556328613c8b450f43203c0b081a90f41327e2368179028d30360e884f1181a18da0c7c18f006132761b7850a99371e2c64d4c7598ea0bd417b8bea813b3274058809c993b254c0528ab68c73074432786388a2f175c28b85d88c2f1b4c30b4c9b831a321a64cc46f0299325e1bc80eb012117ae36985ea992b06f43c546898d121aec32b4c9383fa0462634c18903d1084e0de824704250ace15c82b70566157c63444278a0611ac21384ae992306f41094c8f88e2142a646c07f022d322e08a811103fe09ca634cc6908fd322629d85d48d831b042784c8788da12aa04ec09d127931e663c850a990b01044da4c83921601044fe4c81870631fe34286728d571aac36986728c031b4c300427183c609c263ec24f0b2d180e362860298f7185436886508d031b2c3404c7988de0b3a63bc47108de142a63acbdf17b20bec5ea4bdf85e20bbc5ef4c73934600dc5264c5986f2024a2c8c3f518b10f362c883cc98e3162c25545178a2e15da637c46d059d18f6369863c8ef31de410a877498830f541c242bb85760adc620463f8d7618fa2f9c6450be531b60c68c6098d7063401846858da61a12634c6af18cf305c1c24c6586da162c1f683cc98c70bac017451f8a3e15c2630c46d0299317e299852f078d14260ee8509084930a6614828898bb060c018461b8d76186a62dc4df095531662c583cc98af0f3c3454c5584ce09b40f44c01980211fa319c6950c65314e1738469059d314606f80e303d11ac61728023180211f21e7c6950d610f2e1e782c90795192629782490c91165e2978596989f07640ea80f68cdf19bc1604c4d8ca619ca625c31b0739312636986aa841b06e410640ed83b2075407646d98db61b62623c9030086288a622c36b01a6021a621c10d04ed310602580868ca71b4c3294c3f810e30142f44c3d8be6191432d4c3b80722e4a61cc68f0da219c261bc9d3151600e448e4c3593f230ce01c8b0e9863029c536453d8a5a14f241bc52d106d30be19d83c88a3b0ca428540f38a3a03ca49fc0bb127d30b629785450b251afe4a8894f0552254a2f1c5e30c76082a317c6bf0c5d29ae0fa82728d931b2c36446cd8a3a15ca2f2c5e50d9907360dd81cc81e7121c2b840ef81de078c079464d94d6029c54c45e78bce193231ac60b0dae18d2324c54d0b2d183630686cb0c9120de28b853c8c2301a40f445e58bca18420e5c1bb0395082e0dc820a8cff1b6c33f47fd8a8a1652302c0590af3195c2bac6bb0c0910661b98090839306ec0e444138af213d42ba4279882613dc20c427784f2075413b426b8ffa20dc2d2883884cb09ac13281e898570cec14f4c298cb2114c2f0c5e10d49309e3568c258d8a1952611c1e104e504ce0998428984304d42008424983f05e42544c1d85ba101c23e4c1b870a30662f78c178d761a2260ac27b05ba10441444c1384f60a240958c118cb218ae34a862a981f0de41674c0d8dae1b02605c6d10cb9302625c847c8beb1b442fa4c0780f207a2602c6d10c29300e30b86d30bed300635886950be12ffe2f686278d8a189a34fc40908f91a7634f869c97fb0c5419a4bfb860e12b25fcc531026607a23c5c2490a9a084a221c30b006510b6216883108861e1a216c42d08661e2a5fbc1330849) (q (ReplayFast.packedGroup 6 0x17bc60b843718ca11d415f82e5070a191c5d8830708b212c426384cb176e2d9c2c581790955191e1e883d5176e01fc14a855584de045a21bc5e90c2a2ecc0108baf05ca006c2aa8437175632fc1b0836317620fcc617443780362ecc1728021175e18542f4823504fa177c5ef84368aab0c1c18185548c2b2ecc30a8235846a28cc36182eb18521b0c17582350dbd097612e863b0c8d1b0e5d98235146632940108baf05ca1b0c06380e501b22ec45658363014e002436ac5e9004500260108baf014e2ecc172801b180a0024044845b041231b45da46c3846a28cc0108baf17660b9400d802f06120c2c182802d17622ed45d5816906c6116c13e86370d7a107424d455597622eac1b186d4846b00845d78bb3046a0ae417f82fd176a2ec43688ca505ca09fc23f86b30be6144a13fc55904fe0fd45db423597661b0c65282e5046a179c01085548bcf2a5c2f485ef182e2ecc0108baf0da20b946528c3f0172031c00d88cf11a6330415f878b159605e406e80d717621b842c88bb70ab231022c8c26f09be06ca11acbb3004208d41728ca50aab2ebc289ca97063b02e40114235846a1b4218bc3790b210a06191828c809b0c74198804d062d08d63618021175e2ecc632823484ff154c2ac8bb704de137c12fc58b0bad08d600d82e5175e329411a8179168a0afc2f78c170be20f3c12f827f090610445d2427f919e234c2a98559176e09bc26f85d7022e06cc2c680790dc1097e1e886d7070908d60c985f1079e17cc07c88cd11a211f423f85130ab215545db826f09be2f7c337828104fe1b8c37384f1046a179c12f4bdf86c20d8c2c88bb08d8700845d78bb3176a1b0c6328cc517bd3306063800919822b2a662c0c708b60b9400d85e919822b2c0538008998303746604009980a0d940048086998705cc0f446c38da22ecc5da8021175e1b0c6618c6517bf0b945ef4cc388b60b9400d85f10bd20f3c652847f0ab22edc1fa8cc197620d8c65fc5df04f62e92004c0090bbd32f61b2808b8096022a65dc41d038d326e0e3849b18eb1af433146d78ab20ff45db46c38dae2ecc172809917be2ed45d9845b00422ebc17285f1079e1b0c23f8559176e09bc6464c6581722a5a5efcca500450a562658b66804300841758bdf052a28cc614c0e517620bec6358bb4852b1b0c5d982e500420adc5ef80c7031f0bf45d880dd15961e2c54b402187f22f7c01082951766233c4698c2916ce133c25c8bb7176a00dc51980df031e314462a8c4580fa0462614cbdf00420a545d98c29004218545d94c2989620b946528c2904de10da614c8cf11a60464032807d152e30fc3708c28987f031c07380db17622b2c615c36b0f1530a60f4817d0365110e181829e8307060c221402197660b94361802114662f7c610c0d915961b2c54b4bfd8596051a5efc3f9052a1b5e03f811085770c140194021806e008214acbb305ca02fc56582bb052a0adc17586d7099e056c25c8bb7187e2ed4063864f17620bf436fc02f14651b5e15b84b1017e2b2c54b82e5119e234c5b386d714660bfc17e8bb517622f7c06380e7021203843c586e1029e06d236bcacb05ca318c65286ca852b0aec25880bf17660a5425c8bb50dae233c1858c9b18d90a565d982e5152e329405f8acb16ce0a5436f4bdf8c9e10de2638bb6852b026405f8acb17660b9454b82bb194a008c2f48c0500961aec5d8836d07de2d9c25888cf11a60a5421b80e70212038437081b302f21852370c13f028207a221bc6e107910a5604c80bf15962ecc1728a970576329401185e9180a012c35d8bb118160cbc14a833b17550a560078293086e0a52370cbb3060e185236fca330d961b4a36dc305005d1b4e0bb802c8c2b12cc5da42bb952e02fc565809917660b9436180230bd2301430a8b670da60bac15d80c7005e1b5e01b8a328da702645d982e5152e1b0c01185e9017e2b2c00d86d314661b2c017830906160c145d88bb517560dac22d86d584fa177a369c6150da300dc5b346cb818e03943c586c586d62ec230ac09917660b9454b86c3004617a460280bf1596064c01082bb018e318c51982f90c2a2eaa361cca517651b0613d8c28884f13f421346b180361ac22c8c3070b210f3618383cc8d77007c62246b5860230aa143c27b050d0a2e13d828a851b09ec146428584f60a12144c27b05110cd629583348b0714ac5fe45378a4e14da14bc5290b050a5613e8296810b007c042408b803e022a044c01f01110a4613e8290838f09f414a4087803e021a0dbc1b7038d00a600e8028852709f414940238036008a33ecc7505da2f7a327c30718c9184e32786128c8b1b2c33e46438c8a190a316c6450c59187e322861e8ccb1b4c33246258da61892351c6d70d811a5636b86d48c771b5c31d46218db61882347c6950dc1190634a86408cf71aec36f400d8d8a0032336c6c50d45198636286608bbf1b442ef45dd8da21772335c6d10d6919a6368868e89e31b0c27843178cf60c5a160c66b0581199e33482c08ccb199c16046378cda0b022efc6650581074631b81d0801b177c00645dd8bba00323f6c2dd0fd91ff629787fc97ef14c461041338a6204ca2c9c52f0b25166e297859a8b2b14bc2ca45998a5e1662215c5310855108e29884228a1314c45fb44258a621092214c53108510d0e2998342831f) (ReplayFast.packedGroup 6 0x1a3230fc61f0d19342e07381169a1332546304d07850e1a241c14d0581b200ba681c2d3050d0ade15b828c886f0dac21b430b861600c2680c26f07fa1e82212c4a3026a109267fc131028533f611e8c9080e701540394621811a084a06ac03900ea0354310860898730bbc1898c39076933ee23184908b2f15142cb4c4186c6310267cc36d060e0b3a54bc27d152d33de1e9831297f7162c5fd4cf58a8e052a679c24f0b3533c61ef84c1062533be1fb8c6899db04dc6284ceb817e32b2674c0bf06e60e7a673c3ed0c8d3396194832b1991338e06e81108c8f0c1c3234ce181b2044266fc26f0231333e13781b49977177c3384ca38c5a1aca54bc5bb08b62a5a634c56d0739198618986610ce9177602585dc8a47148c0e54c09919a0a22603c37708e20b3a5a2c3cf0c6d1dee20e877a960710441464a978cc2199a4c4c33f053d1fb615886b48daf0b6c1918c210d121bb2368c4070fd9165602586d08a9b153412485948cdf185c36b451388222e92004c98900122c0c2898a330cde0c145a2466f93120024581866f01562a5a5d7c3eb07392eae2f980228cdf26240048b030cde2d165a28bae974b116c6044b458a2632d4519466f974a262416f82cb17562d143378b678bda309464b407b810201ec0f4466f9312144c51980091606008c020814f0cde2d9a5d7c04116cd2b2e17d85de8e2b00bc38a803091a7101c467cccf00451cde0c28c688e2b092c65146ed87ae301a368c0cb0d970dac04346c587ee0e722ddc2f71975144e4c48009006a2c0a284c04b00b1141e19b8318848b051c0a58131048a06421a0c463196d060e069878a801301fc004818313120d0446788d300322d145d28a9705be16ec5b381530a0e00b4087813103fa050a283c0d90d962b2a004c07f0011047e0b981468013262451986d1174a060c00c8b45081e05044c482df00360d040048a970392144c5d780b905020c8c32886570cb615d42f9831d029e11a436282c3023e2eac1508c9f028e14245fb850709ee0cb439b411f84f60aac00786ed0e2a014408f46c5801211a40c180190682233c4698147029605d40d181a10dc2124408780d70a33151c109451383060d0446788d3003205041fc81110232098c13786e100ce0d741ab85190a79060e03f8989174a1b145d78513054e2a5c1a0818305c602e419182870ca2195c6028c1707060f4408880c701b2179c56540e581ca0c240174cdd86d630fa66dc3f9022133661fd83a28d8b144c5a28989152e0a9c5d282df081e0a243288c0507f201fc1a08cad02222b2c06380e50d8a30fa66bc2f7083a0a42289c9891466144c3684ccf987a0a22664c46708ca142a5dac2e71991144e15885128dc7148c0e64513854e2e944c482df199e2d1420782890cb617cc5d78a3317560be400786e3176a334c2894ccf93122e9416f8a330562333a66ac04b013e1aea669c14f193d3346270856d0921333e5d282a7068200245d582f9001e01fc1fc81110232031c131826f199e2d143718c97176a194423184dd0bea302c01481c702d2106c2544ccf801e0be400482e706820b2416583a3073e159c18d82870ca217d46058029038e05a420d841d176a13741838597094d33362908492999732742858467059d332624784930ada13a2663c2f70dc533161b88373192133062348165028d32962b3850a987f027c21b4c2185b630fa36bc691076d0d061a086d714650d064c48ba505be0d046528c210db532fe18280308daf0d0404c8989174a0b7c01185e9180a329436b8baf168a17b4612840f05022a5a652cbab174a262416f83410132008c2f68c25168a325e1558c628ad315a42854c6585ce15b42464c63881e0a2261fc323050d30be2ed85d9185315142cd4c0f849215342cd4bdf880210925d8c2c30596123a160c61b05810d061a08a331312053c0048b4502a62d9c234866f82ee051a2eec36b0cde187c04343419312053c1a08b4502a6327c5b3434193122d140a98b67029e2e944c482df176a2d144688bab001211a404c88cf11a6103c0a3814b152e05cc0ba8bdf175e030c1408323011a195c60b8c030bba0684370811706820f445d88c0786c60e0a601c07d180d1776158801886830d04034411f80b6047c2ee4bdf85ce02fc64884f50a06151c20a84928daf026400480bf152e2b2c02586bb0dad2ece0ba81e891a30bfc00786e3881e0aac37148cd98161942373c33f00d11b8e144841d0ca2302c0e346df848a324203cc26f07ea06c40da81750dc201e407085548247115409184508daf2ec4361c36d0602314a323c58b078d18561858c6a8bcf012c051808688ef153c10944378096021a175c13903650ade23b8386852b0c1c607427f9922326211acc030051063e03f801883070d941b18acb192e2ec2010c47d184e0a02004c98917660024175802103062ed40c78c6b1465063e65280c7056e0b940c7418385f60bfc5d880e5146500860108baf17660b946528513176608d40048437176a00845d7827f1466060c14a427f886e2ed415c82fd1762132c13f8b6688eb0b34252427f8be20f3c65282e504fe12042038ba4886f0bfc6318a32801300845d78bb305ca32942898615086e031c0108baf0bd2179c51980e501b22ec45658363001110de5d98021175e329417285130c2a2ecc0108baf046a))) (q (ReplayFast.packedGroup 6 0x3616299806703d1317617d8c5c9b070abc5674d8185560a226bec41d097615f441a402185c200820c1c36b0305349616b8d2499e30bc4678404d84fa01325a3c15b168d044e1fd81128b4b081467f451385ba144a1d3c2370b490be617c83a6911b0b7c4464b0385ba2c0a283c3750a0d0c76171831c862f037418b46a585ba1a94144440388de100a68dc2cb09212eee15585ba976f31341444bad807200225d4c373017e0e8a5b8c46909212d261ea8d1a8a2705542894b0b86da2eba567c2d305e212f464b8a9d989a0c4a36bc0af0dad28f65db89939326011401c8b71147a32e44c98039147a01145b88ba91afa2c2c0728bbb05b22eb40bb802d018e0364567836b1692264c64b8651180a30fc54e4d7f883a1b026bec04313250c0618082ce8b2b0aa460a409b813616526bdc46d0291142604d850885eb09f41b182f50bbd11de2348146811f023c23b4acb86c62b2a368c27b0da135e615685ba895b116c259847c884f109c64844a7895a0b2c25340f780ce03da6bbc039143935ce29081ca841b150c1064d71849a16622d2c5a50a820a5a306c60d00e135ae5ff812a8a37090413a41fb83f6146c0e5463f8c7e17ba333cc250ccd1c5638a8b7b1ac72f1c66ec04513392f36129855d0b7d2efe5d3815713392a8e19f842103d10ede18286db053e031c19783b683f307e40e4471595462f1c38a82ad177d1c565e68aa3054e35ac47288e7060a0a7c19f801901021c525e8c6791ac61af415f8498979b291c55182a7178e35ac00c807f007a2c52551caa31339199616a8664969f003c2dd4ad398fe0e12551cbc7154600e45234aa3978e2a8c0218b1495472f1c16c84b1169e0f440728bcd05de0c4c33986170da603945e680c701b22b4c66e8aa2969f2f1c16c80e5179a35cc1ec8bd104de01fc08c8d7101322d3c30d8ba70bde35d60ae80229ae72f1c0728bcd05de0b6425883130ce6185c03f8d7181ca2f345518d71018e036466e8ad29ae3045c0d2802c997732ec1894d6f8802108a6b5cbc71ad62c540d188e511ce35a45238039133935b603583d1022d35ae5e38043133935a60a0813f1acf314401640d78006021a048c0d7012135960fb81c89ac70c1433c86710d7a19a41dc83b5018e0cbc01982a502d2106c24f410b82161b6a5e7c2f105de2f3a6b0c2f105a630846268cf0827b07c409e4d5f865e0d5a6aec2df050d34861978d209ab705fc0bd8c0318a2045a6acc1a51806045a677c36d18d30b9c67741cf85ce31a203bc36d18a501ce0f6807280e301dc0e780709aaf099c07a4b07816e02ac5834d55860a0a7a6a9c1a707f2046268ac2f91a2935461df824f0b3134de69b8a0d080e285a69bc40f0812291a446c2dd05a626ca384c2df05b2236a2e6c7090b99120e64a84aa88f711ec15a8482908b2234422803f10dd223601b80451119044e03f811290ff352443f470982b61c22698c13b19fb07140964cfb838a275a635c2dd080e0abc1444a3389b633ea310c98f007228e2089c2c9059a0dcc0898c6b072202641b683610c4231840bc8cfd029634dc0a78405146634c44ba8979120625f448e893505a60abc069804b0512353e63d80869a6334c45118a1f05b20abc4674d3180722a2c5c68ac31a622dd243fc8c310fe00e442b4a3386e60db41b08a329a93353c01b8045111128ce2028a331a4e35246a64d4f90d600fc4204d4d932e00fc4834d499a9200fc0048967136224f40e280d3009604ec043812d1a97189c30c4d49920a242c48082d3055e351e0e28d458276350e1448d41982204b2519c405006e01145088a3313b2071409d8a41025a0b7c31585f1004534f62998d338a5a0d6267ec2cd0c42052c630817902cd18861b98371022607963108cfd022d044e08981e49a4f23ec01f8924945328a44bf8911007e26ca514cd27171e00e45144d27808a2db601b8a58968f058c0b08b308e131c245b6815d16791c260ab8153168d173669c898f02a225b2133c24b048e31820f2c11103ca0e842b58d2706b2173408c41e78db21a5a0f2c119065604441b88373059a33f46938c6102960b241b6837304ce03dc0f381df193a34f40a7816903ca0b14137826d071a0c6c0638361059a059c0a184db091a006420282a71a661c246a08d43007e2b044bb82d90f15350e01f8a888e131c2447d804513a51c2638482d90f1601144f34709920223f448289030276028426b87089a8334fc2fb86170ca60a2c01c89211272012c61f808701422612699cd331a8219441458b75148200dc4cb4d418bea301469f89ed13b230fc4854d3f801e0be40144d3d883e0a9269dc037148134e60ad815502b2258269bc2cd058a136c2464d3585e62882699cad513462a945de8bd5149a34c616f81829a5f0b341648d2d8a6214bc2524d2b82be257a694c21b0fb10a661a1829906bd349e299837306da019c07b847703b6092c64c8c9c82270dc41b9818d022611dc6304113822633f46364d2588b60bc42ef4c5b8b16316a691c0c7065e0eea690c0c70791347e3298c208ccb0d8c17786649a3b09bc3d043a7801e071a1d0c3a1058a0e9a68dc57d077130061728c010045346607086e09a2f02fc20c4d15801e0a4a689c37901ba0f2265eccbd00b6086c1c34d118abe0e1a2f3c3650bcd343e234814a9a1b1a241c3468d8c86) (q (ReplayFast.packedGroup 6 0x45263ec45b0966115c23c85350aa6176a1a8c3510bb5224622d84b708f912062088480911f223c4488cc2856f32dc2558cf906e231f2010c0b90646008415b831c991f0e7428ec32b0a390ade15f85ef182e17b461282dd056d2e861ce83a3063602646d04adb829a326464746d5989a363a185c04315c90a5e04f8df70da90636185829715b62e3c6d8829715b62a2c0c68dfd052e2b6c5c7830b060a0b7c5d082a70d6a00bc5c680c701b236fe6158ac29743101c16f82890cb636fc5d5418d852e2b6c5c7830b1bfe0a5c56d8a8b15b60a5c57a830b05be02ac0118b8f0be20f3c700818d174138065c88c1d88b612cc60e4dfd95b60a5c1858b8f1bfa37fe0b08b369bfb2b6c14b830b166e37ee5458b8105be325c32d85f31bb2008a6fcc0bd0011376605b80089b7f365404f8b8b19d62b0a6d8c1630011360601185ed184a0b7c2038d809a230ff42eb4b9b817e36c259ec32306c6344253dc0bf06e629ea56dc30b05be0a5c59e80e517361b6c06380d915b6056c13c861509ca101c5f4c4cb09712b6e5f48aab16b22b6c0a98c2a9b5f008c2f8862b1b6e04b25cdcb9b0c2a132c272830b02b62fbe13c840709712e961558aa497370a5c30a8bee967b0c2c14b8b9b1646056c59e87ed16420ac418282a108360b7c20384cb0c2a2c9422d82fb1b5e2e925d0c46d1b7d2cf614b830b167a2e6c5d08b1a9b5336a40044ba182b6101c26582ab0d4a116c30a8b24973701041854b8785562f6259ec29706160104591436988c20da42ef4b1d826a10a2228c003038d01a619e8068852f0abc22841e7852e079c1f34081810236124c7c1f503d11146228830b0c2a263a464c4f309fe14b4196835a912b232444e8c2b1129263e13c840709ca13245a384b982ce1ea2228c4b908a20ac459e861509ca09e45d0840f097a203a228c45101ca12e418582df0c2a2e8459e8b8717360bbc2728279081e318c567841d097a209c32884290846302c0f085030522166c1d7882e8a27309463144518616114418282b10542106c25c85130086185465f8afd02d212dc178845b09361adc57286531829114618582df0972144c30a804315e62c7457e845b096e13942038c6b083a196461283cf0d7a178433a8479093211446c785530af616a429a83d11bb11b4626486d08a27010c57d44b9808a0c2e4c7830b111a26cc30a8979136a144c49e84b908b6036449289671a2e10440aa8021135d144e22d827b12ce144c3548df701ca26c26fbc2fb1b190f361f7836d079937d66a782868c3f37bc30f85e698af315c23d4dcf896e373a6f9cc210d1237ba6f8c0c70db537be1b2832301460e0a355c6ab062537b65c1841d172d37ae299852f0795263e157898e9b971074229498f931e25fc30a8981096e263c4bf86151302116c4af897f0822372a67bc2ef19ed37a654e8c209bcf1aac23d498f931e059c69c898f09a209e42038dcd0f5137966c28de38a5a0d724c7c16712da263c0a8892b038a09e409d840f0f2e35943b54c2785ba0a2461384809bc3094c5934ddf88b60bdc2ef4ddd87ee0e8a6edc2430b3137662e88afe9baf032c1b583b89bab15ac1ce4baf86360db42a98bae894315dc2e9430b861612844bc4db582be0022250c30b12ce37542508c150cb20f3c2898db49bab0c2c4d94bef97de2d645eb827909ca04ec20784bf083a209c09987809ba731ac32c8651184a1af4605867509320a441d783128bbb19641e7847a803f007c2ee4197832e1b026e8ca9d1829373e2088dc89b9b18542724dbd87c22e52185c30b1b79372e352815f12e536b603281e886170c2c2648dad12ee0bb44a584a11b9605a40c6898108b6371620e849b1b8a1ada6e5c4c905a600c4184897d1b8f370c3398dc58ca631aa185cdad05a6128426884070616011c4a889491b8e063420e895a8617128420384d105a6011c4a889491b8e1074185895a9b5b36f42508dad1296257c60a8c250cea0b4c2648dc49b5b128402384d1129210440aa86a508b636b44ad4dc988b61a926e3c13b0d8137166e187ed12f9370e17783db062537061828b049b7f059c0a34dbd92b2011c4bf4dbb855623b2321c6430d6536e6003805a9b6f07140044db58c2a26d2160c01f06d60b0404d463b8c760742376c0af0dd936ce2be88008ddb0c8c3764db186e6024a6c6c01f1b1936be354866b093605a465f44a189420c146d544a19b560abc15382a1136625e420384cb12ce055413c8167094136b60c68cbe89431ea427284a1031a051a6d5c2af0556268a6d4c0b1016e29e26d3c2c905860e941a683a29b4b306401140a786ca029c1c24b2b858a0b342484b058a6214cc1524a7b81b2024a53aca7b017a02e453a4a7b960a02dc53d4b09961202f45954da38562367a6d0c023187a0a1a6cfc07f1b2536760bf8d9b81c600b26c9cd93003136666108c7b0bcd365e1378a3c9b2b308461e831c891f11a40b2848e963b0bc41768b1c877f0efc1e18358965f0f4c1ef8b2e9b2732fc0bf86db060a19740a0801505420a7c280806717f1332e1738cca9b230b9c24682cd0739346e1618d1a9b1f0bc425e83129b1b0dac2ef4d8b86ca0d8c56c4bf388d205dc0a4463f87b60f945f94229804618fc11446df82961b7c0a34033861200ca6c4c2c30596124a20ac4f50a0610526c3cc51005d) (ReplayFast.packedGroup 6 0xc8c6cc804b1bde031c6b68058987b05740044c27807200d453c4c1f815602dc4fb4bb9816e2ee2558ca9b017a2ac2600ccf50dbd2fd605980bd13ed2c2616f8ae7817a3694469c55d18810e262ae83888573005c16f8ae71802197415c800911a62fd215cc04318021974573801705be101c4168c6b09921b4432c865b184a0ae41e785f30cea05dc23d8023062600c42a9809916120f4416182c90745300657382df1802307c00488d38162234a60fc04318032b9c00b82df1802101c144865b0be636a40114c0195ce005c16f84070512196c01c8bf90be6008c05b89ce95cf05840b180090086005c5734bfd807228125fcc043007227da4c7c17b02fe01ea0bec17d131d2fd64168b2495c702ac0114ab388da307a4c7c18103d106be0bc81ae8f9b00e44f9469d8376263a1aec17918c10d6e0bc8c8686af156c12a822c802f005c1ab82a70f9a32fc6ce802d01be128403f818f0dc214cc27984ff0a5a0d6c1ae83f9065912861578dba86af005c3e6802d01be00c41658d9d08e60d5c137869d036609bc4c986e10a5a0e041fd84a08d3b0d5c00b87cd00620b2c10381a9028d081e137802d01be036401882cb197e367432e814d042613f42818207084604da103c99303d2300c29d820686af1a7400b87cd005a0364063865d01ca0d5c16f8407105a0a245fa8ae30ca20dac6028c3f1565081e0a68207042613d40e644a189e613f429784a0932706f40a6488f817a029456b482d88b6101c25986a48f9b05dc00b43578b3a005c23987cd0d3a0d5c15380e50cba367427184c704f2101c2cc87a9105e367c5c38dbb031e15f409f8141033623c46b343578d3a1f3400b865d080e0d5c5ad84c713261e3a3e6c2af099a167400b847305be1a74072865d1b463674271867d0b3209e42038289105e196461283cf0cea11ec2d183128d3b005c2efc14f196a05dc5fe43518822309a1a2c3d90625091e16f831d187a0a0210fc41108f9008617e85de802f087c1238351054e005c23982df195e09e4203882d00422d7447b8a5d055601fc0a08bdb06061fb414f82a117da2abc19f818317f22b7c13180db022e345c00481c9068a2f9c0e283230f9900864168139195e101c10f824705be01fc00480210d3a1ab435986270be604b401181c5013202f45538d53193d00864168141027e32bc203847304f2087c12383510042131c0d381ad0f51008603f8407054e0b7c50882ab098e2d4418187ed053e2a0463e8021022e0fe45aa482d86a20896153818e843f091c00b82df195e002410f8bf116b6156c20884c708f6223c359421f980232bc004801706a2091c153847305be116c203807f09c609e4259801908fa069c0a086b30ff217cc011821f044a1f646b9882c995f0abc1a84c01848e0d4400b847309c609e415784070f5212cc2638bf0848f058c12383508bbb177414445d388b612d423c4351802e174c16f83510072101c144865b0be6008c32c83cf001202dc55784c7175b156c23d469d898e264c23d45d38d3a0b7c2398d37051219641e780170ba62eb42638a5c975b11ec52e89938ab6002234ec2df08e634dc1448c250cea196c2f98659079e005c26485d30d3a008c3ce899313aa02641e883d9013e28dc4f4807f19c51e7623e82b906251bce25a845b0de51e3e20885dd18290cf619e80e107951bce2ad80b718011a7616f865b0be6008c32c83cf016e27444f089d90822156c266847a8c9713341894357896a3722119c0b70045005e00b823302c6091e15780088467005c153826f0b3a03e40c9847305be2eb412384b1080e0abc1fe807f003204640d481a3013209e43c7879d0de61e8c011823303de09842f885ed0c960f3c612869d08f60a341bf83e8848f0a9c13782df080e0abc15583fd00fe0e0400c81190aaa04e409f81410132008c2f885e90bda18ac6028c25051a0c6c1af83570a72091c5a88dbb024e361400380e701b62f5435d8ad4848f01fc16f828d06360d5c00c8141027e04e43f6833918fa04b46db88991b0a05d41238ada98fb22e45ab8a811b0a060c06d8aba975b005c13784731a6e2eb425884df055e296c22d83fd00fe046404c86b0975b11cc00b82a71a6e09e45d682af0556222452683fd00fe00642aa813f0282066c12587a91b0a12cc14f830314b52eb613782df036604e41578a1107fa01fc08c89d9013236ba1c0c52d0a5e176200bc0170962137c1c0835105be00e420382890d4a196c22d888f8be6008c00487a1816e2ab21c0c3810ba705840b18a0a87030b7c2398d370512309433a865b0be6005c26f84b104de1a9401182b908b6026452d831307a21e821a8c163175901966018118802f09bc16f801700ca053c0b081b5036204e40b48039080e0a240bc865916b60f3c35e85e108b60bfc2598caf08f2115c2bd85530a6a174a032c3fd05be101c144865b0be6008c04c8d1c802f09bc23982df1a6e0a2432c8c25079e178433a8017029e05840da81b1142204e40bc8a191b1e0f4463e401785be11cc69b82890cb617cc01180171bb2276200bc2df08e634dc144865b0be6008c04c8c250cea19641e7827904de1324368847b101e0ae42a9831307a20e0408c811500ca175c00b807d06a2093c44781b295470c0c2ed85d70a76163414f8aa305410196032811886a30d441d0406580ca)))) (q (q (ReplayFast.packedGroup 6 0x264a45bc1bd11c921f60de8c6c909f06f4687472d8e5a011c022884e8f7b088410b87bc8e5b1cb443e8039007a213a396c0810e5921f643e804310810d760de835c914706f40b28d0e86830b9c1a0472d9146010c42b47258e5a086c39248b585c60b7c5e148a997ce0f5c5f648a785ba29da18cc339063109961328c2e91430aa415c489f85920e9244cc2df1469199616a86650ce633da36acacd0bd91ace16983e10daa308232ec3f70ada0b9c6c88ce50919190e16a8cf08a43032c04d836b1961081e05681c502be156c103435791320e82165cbab0d65081e1ab864308f505de29081cc8103020432e820711d6081c04088630596081c0408dc111ae237c07288e3116e05dc01680d911420dac44f883711cd227e16c801b04fa05842048ddf0d522242165c207010222a443182070102010c46f42078102197416588e9040e0b2c040865d19722f0244bcca308f919be1b5866f187d1a9e1848076840f197404082cb133e197404082cb051e2f240218207162d0b2e04082cb0d4e32e446a46a7810222d444b885f0102236c38486a711c2039402188a68d4f09f40de80810d4e227c02188a711cb036401782c9012d1a9e0de8a7d0d4e239253ec45b02c20a5a353c16517e518b60528d74896f114c31686a6859712dc6d182079b3a197465a8177059600b46b480d9040e20dc0a684e3192206cc2818269084633b253bc2e505ae265a2efc0c7185512de2ef84b7010229f22efca770102177c53b8081169529de53b815d01022b540218b0095ab30f453b4ab198562b5253bccb9096e020453b8a7d906e267253bcab1010212dc0bb8ae9097a00c418482d905e20204156804314ee2c545898b0d0bd619cc67b834516222c640b28a7c961b008c05b8b0095d3010c5864ab1810212dc41b8bc694fb0b2c1618cd091930ab46e544b7810212dc4648ab1010229f2558c08102c2057c4c244b7997202044648cc305ae12dc448840914fb177c4b144b7896e0b5c17886a9079e302c33c8a7d1562253c586801b04fa0ab46928d8f083a0eac1484ab19b860ab4021899494fb266c0218b128a8f10242a3498f8a0a15c2464c997161e2d2c54f8409015623223d5c0ad038a015a2efc04315d10e7e0e2812a82ff02dc0e28d6b00450206040839f02fe2ee221bc2af05562d421cfc2a7073e214c42a8a7d197e263c6c9417f82fe02041cf896701ca0e7c4b582fb106e25b422d82dd096e368c4b2841d1ba5068635b8653051105fe040839f12ce20dc446817f096e0bc422d8081073e25240d08169086e25ac3f68dc512c910de25b8dc683430e7c4a484b700620c246e3896a82ff20dc040839f12d905ee15782ab17ad02061cf865d034224b4040839f0cba05ec1538d9f156105ee32e839f01ca270c41b89c7182a19446028177005a031c06c894506d6012c04380a1132102061cf865d034221e44da8437054e2ac418286db197e0a7c6c9817b02fe020221bc65d073e06844ad8837138e0b7460a8c250cea13246e18cc31385068641b888d086e06843d544378f5603941cf827b086e116c60a865102ee00b406c85df136237dc49e44378f56039441b839f136624ac4e082f118c612f43288c25180a19d45fa8cf7139226ec2aa807f19d629c40638943013210da671c7ed1b551eae3d5839f197236aa3d5c7ab19870c2465a47ab906e0e7c3d589b31b6a20b23d5c837073e1eac2efc5df1b9d1eae4ac87ab138132de0e287dc909b213442581e89963185c34883b8990f103c6bf4bb9873e19744b74adb8ce6194c6314acd984a0a32314c5750c512ac64da82a9135529f64b382a912c928e61f083d312ad28d616982db135d1eae63184bd184a19d46e147a785e20bbc4e1476b89a6272a0fcc1f90031151e3d3876b087a1eaa28fcc63081e350227ec09f15990e7e2ef839f106e28d415c82df1472318c32d85f31562008a1cfc5df14fa0fe403f8da3106e039451a82df0cba32d40bb82c305920b2c0168ba11326037c1cf8119073213f410384e3036513f6016807f1b3a050409f8d691b0a34ca1cfc2cb13260b0c1fc826f02120e7c28f832b065213f42a38ada95632ac405c8bb897eb134c1a2483782ee33021cfc3f904d2042441b839f06b20dbc1a1455580fe0ff42aa4aed8afa13041ec8a9b87f22092538c26f07f60462326c64d014a02f453843ed86da0b9c16f83ed17e9175e1fb856d0bad2a0e164802b012d29f62ef8177146a0ae416f8cc114fa2a6c541802315da302628985ec97eb15b45d04a8385be02ac01185ed184a010c5414a7d9556010c53e4b5f8272006251ac17705560abc0d0865d197e2e1c58d8b51081e2a9405588c919822f5a464c16108b612cc358463f87c218fa1f1c3e317c1147e16482c31962147c1d1489986e60302369c247113106866ce82a71b3e128403f818f028204fc36983f9034200b46f28d688343068408b8de51ab51b4e0c7813f028201fc6ce86d318a236144644a1797ea27fc0588a3493bb277450b82b905be00e40048aab016e008c2f68c251507318c5ac4a39950636545af49dd857228e450b82df13ba17b46128d370511277601180b713b9285e50b8039190d2c1e6048b4e942f0ae451c815d142d2a6e5838a7d01622a6a18cc329063132be13781b0990f30f415c8b5898fb308432b8c170aea) (q (ReplayFast.packedGroup 6 0x114546423b808208ea3c1c043008a00e44fa423b80862e2a0f3c541076608ec0f3477f87ae0f4c57a474d86e60e723a5c2c3113d193654289ae8b4f28f44c683d90011167e2d385b10b3e1d2227ec913007a256a21ac4350ba2193405c84fc8ba310d443b452f97f22c0204ec09d001114b6296852f0ba1169e3a3874b0b4e1d32224c0351865110601e8906886b10d422089170152249a220c0a1127d10d605b864c886310d42188449088a1e1a21ac435087610fc3c144358efe113c414442d886a10b4415844110512b3e2af8826957b01140044a8592f600fc486497392e628766a680451a7525ce4ba8b750072287a404cbbf0e7b05640ad89848cdf157c05d83230e79178e2f181d08b4300244b98b6915de16840728d768b432da4577898d0cde329c50e8a8500fe006415382b1001216845b2466f92e600246bb866f10120ac45b248098cde0a9c004898d150a16864b98aff0b4119be5b48aef150a25cc00482d9131a0bbc598813916c62b3c5b28809143a1b6c4248d55018e036420d832f157a19bc187840f06221b02567c973001235dc4b9898d00122da45778a8516c60aa416c8615159e0f6451e8aff165d2b3e598800916c60aa45678b6e95270d8c1e98a9296d3002402189729127156462045a185da0b644498a3d00862bbc0728b63131a36540c68bf516d219cc1fc82e70bd6194c01185a1013e0c6c6748abc91270b644498b2f87fa03945b1898d1b2a06345b4856d05ce2e841648373005e177c55e4aff85de0b6457f8a3d17ea19cc3298b63192e2cc257fc14f15fe0f6c1e98aef16d22d8c0c6886708d22ed420a8ceb0dbd2bfe0218aef16c6063457f886716de2b3c5984aff80722874072898d16d20d8c1e98b63152702e416c82a90646341a538c2df051122be16d8766904f00244138985010200e451748278012209c2648a9305da0b5c2038aff18d6309433a831307a2194460586590bc20ae423988e1120a2d3c68a82f913220cbc20d817908da22bc2c88a3d07be0d144c5898d06da0c1c1e38d13192a0532457c32f07a204e422b853500fe0d64457898d07b2145451e898b09be09bc53883990bb522be23683071a2622ba57fc009104e0ae4239894d11c22bfa580c94d15ff00f44824a9397460ae44c34827855a0abc5d147b982f235ea2a4c5490b251e0617282cb18391d9e0518c7c874315b41d0406980fe063c0a0813f00d2039c0708d851bc61b82034c18f00fe37ac08b826300d21b820a4c4690291153e2a786de86a30b7460a83510cae0afc633444b89ea140c20b44478f72009c3b3444188721e0a21ac43508821e0421787848883111c21e8826886b112c21a84410efd260e4c18a9295930904139498393062dfa516c8cd05151816025809f0c0a35724c1caff16022e645978ac9017e260c6568a2c968301fc66d49839876260a597cb93055e2e4c4c1809f05a6260c51e8b41163330246ba4b0193062bfc58080e5187628b2580cb9f06c6260c05c832305be2c041578b929603341c1e98b9295ff2e4c57f8043130516961958b0a8337066c2d241f783ee35ca2d5c24d185109ae2bd826b0b56200254cc0b301562a6230fc2db0c3d29f61fe8b008b430b4c53e457b8af6168236ac2df0da9232e17388ca962f0aac4164b1585b637ba448c2d711212c4e16d8df28a2b0b5467b437b87c22cba026c363009906de28a81b686330dec18c48b585b222d21e6c0e707990a0616d828091571cb445548f383be23ca06ac05f01a92c3617d8bd0952f0bdc54b462180122e9c470862088eb106c197858b0c8e0c1c23a4b0184da3112574c30718b52b5655e808113d128de1378d10931b00244c68ad516d6020401c8a3695ab0024022898c959b096c51e4a7d85520a1a53bc0b918360c7251ac0dd018520f65a78c7510790b1616282c31a7e348468a483d8966107422d82f70935200e20489628b730aac6ca45b78b5609ac2dac5ab0b6916862d0826b0b5628d22d0c5a70b5a168440145b58b6e20f22d5c5b90b5616d251ac5a70b3e1ffa2dac5b5107528ce4ca800f120d1b5636a8022939b05840ad8b3291d7101c207896c91cf068c67f46ed85b61bb2465c56d19b123062b68ddc8a47148c24646b182c602dc35844af993a31a2254c307095e12a42c584ea86f3031462c430186f20c0245dc415091922de06e8d1684bf0fd412f40a785c6029a457c179156612bc0d48c951af506de0f68055036d227644e815702a62d0a44ecb6302ba2cca44ac0a5016e2732449c04315dd220e004803f12e521de4c5891f014624da43ac031049600ba433c2e70ada28ca42bc31b00b5212e0ef872d002e21320efc1df0072212c47388929097220c0ef804505a61cb404088cb01ca22dc46b884b005e031c44a484b91060b4c04081df008a22bc39688b7113a22ec31685ed184a0c1464b88c090930c1415041df90921cb4475884101ca21d40ef82ef116e212c441804b10b6028442b82a7061e0aa443386db076e031c3488617010d215e42d888311d62104040885710ee0b4c4278853029e264e0e2813b0a3d23ae43b802511cf228c43f4883910622f4022885e91070204438c85f109b00e444141df83ba076c0e981df037a0d8c1b5887114f62132472c30718e1238e23182e719f12386040818c91af053c42748d588d2) (ReplayFast.packedGroup 6 0x103c4674b0792b613144294b01929e0114578469f8f06252c01f88fe86a30b5c264869e8623157c0af835106221e3a44bc13902590af61b683eb1802312a093c2a91625002e00582bd112e049a1c1c3230705153e2a7814a870b0d8c1e983848ef711a43bd4aff82c2057c4a64af794722552503ca0107b2281a355c36d19cd11fe2af82d708fe0acc35545698ac615a255ec469029920ae3018db88c6b0b3431a40a3814620aa55bcb79031a289a2a2cab70a8a011401b8b0f031a27f22a2cab715ea15145784ab7806a010c0208a2311c22dd255ac953129e252c01f88e111fd2a8e04f802295430b942564a2186060ac414f48c58072288245cc08116e522063be8b3302b22d0a3bec15f0ef9171e0af8dce84eb090c10085c704e909c60ec8270908b077c45c46cf831a265a33fc8451102216401c88c484bb2a345bd4231831a25d2105c23104ba082a304c18d178d13b601d803712a50cd64bc803515e9018603086090c2619fc367833509da14de0f985368417150c118821704152a6650f82a914452a5601e8a0894ef26142af899894eb25542af894c947b2f0c01c8a428b6b02ec51e41d389be074a2d6c5ad0b69107e181841e88430c0c21042b786060ada536c38115451e7616b879c81ab010c06a417f82ba05fa535c2db1a0d28f61708b3c8b6b12c42da4a0385c629da464c4bd11911ace15786b28de7058c379436985f60da24fac2af170d27be0a88d3093d3034c3184191931e0642452c23d14d501ce039809f130a028449c4073952a29b4052892080bf017c039450d8a1a22924f1c045129d1ff612787fc931f075c611493183be236a44ec89d130a25d40a88962924f00e45244203883a080a47bc1650921142647a89b681f72c5428480fb0bcd23d647a8a3d0102260c023804512b923d601c803d12b923b60e28d4291d314940e648d5800e0492461c03f1229223601b8a5c9053028416d882a8e4f0b7c5d04715911a229c38a4725935e25544148047010225ea10ac725042a088439348bd816e35d21a0c373068113e627c898e836f05e40db438987be0e22459c3f90739216e0078bba868b0bbc1a2464785de2fd2306c4d31305143642d8c311541129628684a50b6702c405a80ad124d09861558b0683df07bc306826085ef11a424640ed81da146a101c2f7193504c610181308a1b29d4252891901762552252c4a51532191c4c544a594ea25320fec50d0b6614da0d3c1fd034e09ca09ac4a5026a12aa449c41519e522263f689948c8f02bc05a891e8697162c26f86470696176243ccc0718f1109e2998de2836f318464a8426826304c40db441f8562107c150409f816e002404f80b710be020401c89e890e3166c2ea485f816e01142d0485b8172027c56b8045158a020401c89ee90a704ec643484d881e1b0214ec5330a620a72425c1d903aa03d2418c28f083a35bc41844798cae305c32c83cf0176157c1c382bf08f121060c284769057012c1b283231842194432b8c050aea305c65e480785c2156462b889280d30fcc034477d82aa16823bdcc0109211de662389f48eef00fc501470982ae2af2078c87501e118c63188ab68843108415046d185aa320418946318c6224c231ac40518c918c63188045156918c604089e3156e00e449842c582d20b122e7c649029915ce15582b88ae30b7c6634545831a1e0a010c01d0041079e2d181e6849b09342a285970ffa15cc47185708a7b080429e45118a5e002218ac511062a1a8a0dbc24b1b5901ce0db863500e514861ca83fe89cf018403a435d8a9230b4248425f85e60bc448941d384de097a0ddc35d03b6228c47984e70102173c290886b0376074a290c8f3002e14822e7c889109621022dbc2df11a1139e2db885e86bb076c273835d11ea23a40ef801710f10d761ae81da8b6f076c040884d11b5139e0ed872d09cd148601a88aa8a2f162c28b44e786ba23d2218c57d0a41076e46181df08e6076a0eec57b0b6e201a0edc8bd10fd050e0a1814f109e23cc0a181bb837605840b188b28377214c0af885a8287050c04081bb10d606ec4448143114623cc0a180351156005c46d41bb8376050c43881d383be116c39680170da106f60078d78837720ac47a81df08e6050c0c98af7109621e20a1c1bb03ba074c0a141bb837a06ec4158aff09c906f641581bc837720ac0dd81bd837a230a0ddc82b037606f60ef847309c906ee41584e5105623d427384b103ba076c28088d5109e00240b481910916122445c81bb033206f415384311092173c3bd88ec837b18c4329886b0e12318c46d41bb837a06ec3bc81bd0376085c110876c89cf20ac273847303be23dc46181db03a606f40dd884f04e6002424582530ede1ddc10d877c95ff11cc0ef813b117121f61968298905720ac43e8af706ba21fa368c85f055e1b4257bc081117921f66a4887d008a2bda415c4dd10552bde47088da917b238445e487d91c2217a415c87d10fd0906120882a8eff2be43bf8af695df00f448149cf95de246461389ce95df2bbc47d803d12492bbe613804313b128f652e89150086281a452c9391332028c4904241947a229402288ac847f090411f802c951b06345144a3d8082010c462493f808627e244fc03d120121de069861e9057214442c804710dd20a64aa89af007a24323c3c927154e))) (q (ReplayFast.packedGroup 6 0xce420f833f08420c0c14e83f905ce118c26e818f02821b840be8263056e3232323c901120e243c48a860d881e0b4c1578bb70c8d136e4b982af008a09242d08a0911c6279a089c129021e0c0c5df811300fe0ac4150841b007225cc2b482af05a600fc00c895f02722132089c11318a506060b482090291043e26d8129030200e4306889508e6077c23184dd060634b403f82b10032110c0618141067e1b840be82630956093c087418189b604a43068039030222565018249055e2252124cba71416055c50441818562110c19f8303053a01fc16c847303be118c26e818f02821b840be82630302036c255814f191a043c12483d10132025c01183610bda17bc6128c1713a20e0c2848a1293a314244e84a03808a289244acd9513a222544ea47b9816e2fca306c4db08e6077c09487ed0562107c221833f0672108401c8a43141a28bc52289d7149605741e983630aba280a2b4c4d70c19136e23981df02520c0c5988bbf0562107c150844308360cfc19c842112e61ee426d8903055e304226dc2af17f51086181829d0842136c1fe8c550ad229b2608c40f0276302626b86c08f731ee44804bfb85e6318c01f8c2512f6260c33a828a97f300fc48747b9807e257a1adc4dd02ca1ee4324835a977f04a4181846309ba34b423981df0562063c2218141067e05f4660412982522bfc46248d5838a02dc46a4ba782ba054c2d048c5918a31cc5c048c5918a242401f8976918b011446241298c2a04a41478ba715fe2efa5f3cbe712cd2fce0ae86c4977f0cd45df4be7942200d45754ba782520a3c0d78047007a010c57f89028303060413181b0974331343234a6b864629aa368c36301761b425cfc36b1a9d04a630a812891c7029436248cf84a61afa44ac0bd0d8904a657f8128910736ac4cb482b838a22f40bf882b0bd9215e04f889513a91b16207862985be233a21cc1c513de18a402d438985aa1574569828a825304a44b9428b87be134c189412985162e7c15482d310ae00fc44186c512be25ec61b81c50176103c2848323105219643288657184a24d43158c0b0aea305c33a82f900b60e24003898302520c5c21c851512f9215e480890311f62fcc48246c5973e0aa401f888312be30dc0e288e305a6257c2848c250cea195c2ba840f05ce25f432389830ada219c0a78c130226001c46086c50132215a5cfc2d3007201144e98a09192e196c2f988bd0b410a2e1458973001222641478b9f12f2259c6d58bf312490a2e4718009174e00244b9828f173e25e44b38dab051624925cfc2df173e288c50889d902760aac5f34b9f85be00dc5d08b9f166e02dc20782ab119d2e9e4b98ba712f22fd64858967127a26c4492840f0142012c4f78d4b0d752e9e15582df174e288c50889d917e704ec5f3c151038a147a5d3cba7173d2f5e19181c511ab235402d4bd18082265a5e0c631008224f25dfc77919062ee602381ae95af2a9c56b8c2b17c12eae01b8966889311244cb433589da0cd2346c0bb04a61574620868d0d7d2e9e5d08ba3806e2e340c18ac2974300dc0ae8b36973f249401b8a8a9733057416f8182972702a449e452585ce0734292856f07490a2e20782e707f233a418d800905162e1e60889ee96ff27bc49249e9819e27a2537c09f014a29ba351c15700110c7e18f83250d452dee1ea89b696df27bc4b14b6b80121cb46f08af48d9b10543664b6986460aac16d8d0d18412d961868c5296c70fd41bb4b4399de0db42d283090652332416745298aca1b12205c5290a5630e2190c40b06420a1259ec0bf189d2cc616982d513312cbe68f865e965b05b42c0849e9633241c072899a962b12f426b8980962702044894b07810228ea580c3fd19bd0e861fb83a094c302045304aff82ca327a2b1c5870ac628da579c04b0142016a308cc030c212ba60408a1495cb0204509420b842e082a0c4c1891b352b8605f8c8a959b02f44694ab584122af228bc3d916f10dde1bb851687c30f840d74ab38102274253ac46d02f22ba24f8c9f101ca2b823b3c8291b2e1d9a1bbc30706ed11ae20d84df17f50dde1bb846b059d29ce2b6852d0cb91cb6396898304aa1682523c36d06120b3a2d2c56f0b4927ee0fa81c892bb28344a8c08116652286523808116f52146003839e8f9b0c1c6978c5e8e5b094456646bf82a207142ae822c8a130abc63141af835e25442848081007227ea284c1af12a20114579435182c20d420d7c1af0a121afc4508b148d7f11cc2a24509835e1afc3e6894d0a12253c23988e111fe214416b872d1292165457f8651184a302c33a817905f2106c5398ab3094e0b0c164830712ae09e4264864708061e3c4ae855314ea161428e86c494e712c426f878f0ab625723e6c94f12b62524288caff1b9d14262398ab4894b0dec59641af94e62cbc53982d3055206bc3e680390102273c2888c1f163106be15482d312b2252404088ff001e06bc6318cc7184a256c33a816510ce23d432388e312ad06be4a4894d1232071415482d3094a25541918c210cb2195c3158575182e016c1c480070a121384572895b081e304c094814f027206ba572c08111a223fa539cb01160e2b9415482d3008a1684539815d016e2c4a572c04515c92c1e34f86151296252415482d3160d07e66b281f8965f253c58ac08118691f3604087cc9627) (q (ReplayFast.packedGroup 6 0x63c40a81390b52115a217c99b133e0f64260899b133e15f42174447844e06d44b583d9021e25bc2be84c1085f0b9c2ce821d1535089e2de842f0012089c0ae84470d0e1b1405b8aa88d0f103c0ae82df054e063c3438aa8888f16740da842f021e00242de82270d160574173821d088d1b3605f8373038a02dc2928722888f15f425d84468d170574087868b0f421b12345c40f02ba0b7c153818f155a1a1e09c848f838a22f45ff812c844f043c2ce81b505ce08742de842f16b62d5c508857d0976089c40a82b1021e2d6c5a88d7d1ade123a113c2df00120a9c03f8a8103f21c0405b87e50e92015405f881715760e640c18227107516f60da842f00120b9c5a5815d178a043c5e4857d0b3a0874501844782ca1ec221dc1c50fc910be08781b505ce167410e843b085e2634223815d055e1b1401c80b713b5111e01c8a14885f0b6450b83d909a610bc01c8a18887710ec01c8a4488771674173821d07b2249c260842f8afa2a6a10ec5490b2630b445d41b5836a08744cb89b1021e26d42be89af0b3a259c20784bb001215740b2856910761b34417421d836a08745ab8be1178a103c004815d048e2aa210ec1b50af60874223857d001210bc5aa815d0b3a043c20784bb02ca1ea437787b0885f0bec2be836307aa1c14418855d14221a2c34186870d7a1a3c3348c250772009c25d85bd093e10ec2178288888f08740da810f17ca2d6c1c4c705001108760da857b17862d2c39c8008836b043c10e81b51386266c4b58899137106d610e857b036a0e2450b8968871306d4087857b043a0e2450b84468ad3303c6b88148888f0abc6b0891a836b043c2ce857b043a0e242be84c107b2266448389850aba06d42cc824f185a35c422341b5930a209441d8165036a04343a481f7817624820dac7b1036a07dc4004389933e285c4b7421d821e00e410e8a4515d2299444c8a5e843b00e42bd8193021e08742b483891426285e1578ba10a110e2617783d906c60e2444cc2af0a1231343214389941602f415783888ad300e42bd8569147a28bc39cc15d15cd08765248a1914c21c1458341f7843a07dc3f2471f91322f92382c15d16111bbe20a85928ad3257401c896289ab15a426a405f8dde1c1439c805f0e3d1d163a285a90e91280e25d8bc891332c245f5457b916a22642bd89968b3f167c3a249d1936a238e01b8a5a89ab12ec26a8b908b2f238c5e983d517a9090e121859686830abc1a0428b85aa0a2a4e7c2fb1659158e270856293130b9c3bd48ef87ee29ca460c2df1b4120c61718acc8a530dc4294432185b60c82284c2d30a11153e166854e8b4b0b9c46044ed807e13b21a4c3050691125617385a487e31254418434b87e20d2a23cc2e108f112a608784a88a4f043c5da43158a4e0c522cfc5350b3d238e1ef83d917b9235e0d78b1a8b4f169c129821b0ffe19242d188009153269c4d189a506c630e210dc25304351296022898287c722344db437b894a0dec46b83e316410a7614e8720894b12944548b2691af0f741ea8b1e86f70f941bd83d9165122565e183d517891f9e1e989c48eff1dfc1ed8dbc8e4326240f447118a76314231fc63f0011086e3f387c504361ffa10ac2150e221c8410b8712911f0444564811890cf0ac4150484d930600fc02289149097201400445178a2e260a402c5a1007e01144824335866a1a7e34f8783008e2bba1e1cd8501ee0f0c09a45b18b620022125c24f049612aa31fc63f135e02ec492463f817a02dc55345b1911e2e4c4d745ad935e2dec4d8457b85b22cc2135c58b07ea17620eec57b03ba09ac2d685b11009129631f84a4908b2a2c0508ac28a37103c28d42b7881e0ada3bcc0bb056d0d26424834905491b4e05d8a6a870b0b541c24689983235d226dcb3b02ae26321dac32f07690d6e02181ae86830b4c2078c0881e303c4017412985622122087c61502521fb408781290682136c18183350da60d6a19ac33519061de226dc3410012043c094868906822f9c20784db109626bc05a87ed1089212e207803502ba1a32422c9b106c60f5c15b89248d130d0408784498892290228dcb8705010ade16d82b689b7043c1a08953163e2c3c5758009081e05741238a78868304a408786890682136c28d884500860b4c4f986310a12196c2f9862d13ed211626d81290d12043c3f688ff0c8e219c02381650ef11b4e0b288668d1304a43f6851b09b6043c3448043021e136c28d8689121a243c15786d7139d1a2616989f311fe142432d85f3142e35d44fb451b89b6043c49f890689b700f426d44dd98c625aa26dc10f15fe1a7a0bec84b0a35044e01e80431211043e094810f0fda044c1a0817d001225cc1c18bf505be10865378157004617c43158421088700dc5084421881e27bc20fc03713b10e0e59b8a2312f22e345458b99158505f60c981bb02f90ade14086890705044e09482b108860ce419f841f0fda043c004811312e6226415b842109b613745aa8b5d166e2d5c0ab8b0889bb1fb40ae84dd081e057401b868d94aa091c4ec44dd93062e2c5848b8c89b71fb44b38979135e26dc4d884638d1a249215bc47311de21ac42288d7081e1b4a089c2b108860ce419f8303083e1fb40c981bb08420d6a087c1130252043c1a0847303be1fb4158841f08860cfc19c84210c8e136c0bec2b10886) (ReplayFast.packedGroup 6 0x266c02280e2814f018c02780a7178a2f8456c8d8b13622f844c680a90aba0b6c41b8b8d02ae008c2f78c17070e0c8c55440a780c6013c08780a71372029c4cd83df1282049c49440a7808a263407181a70396029c41b8b94839720dc56340a78aba0f7c0538c170cee0abc32141a7906e2e72093c1270c3e37c44d3416b95d22cea071c08116f1034608780811739018e2ce810f01a2018c0b584c30012086c087859d01a215f40b584c300c6038c0d3800904a60b7c0e58b4b001220040ea8a9e81c7038c17380d102d6130c0c980630afa013c2ce810f017e036453d854d0e9200241298801114a08f413987e503fe08fc3808053124908fe004810f02ae06d40a2802c834f03440b584c300c6167408781a70012086e0e580d10afa018c0b584c30012094c400800912ce24940eac1c513f61f920d3c0e305ce03440b584c300c615f4027859d021e00240ab81b50396002412984c305f615f42ce880114de00240ab80230be21af411f8193034e09cc3c68201032a20e421e849e832330b40ea85230435038e2bd816b00c6002407180d1098615f42ce89af0b5a2f3436e86850c7e234a071c0d102d6130c031857d009e167408788b50322002407181cb01b200240ab87b11a0a00b40a28a8281c700240ab8b0904a6130c2be859d01c5072e2cc8c0f1bb6164c61681d509ea072c10d40e3821e16c40718bd30012055c01185ed184a325c5aa40e381c61d2440081090db50646068816b0986018c2be8bc3112a00245e688310d0a1b720b5c06302da25e4031816d032205ac068857d009e1674087800904ae02fc53d8a8b0a9a02dc3a4425782da018c02780d102d606445ba825705be00245c08ac3166e2d9c316425785ce15f42ce810f060a00242348c53166e0dc41b98593158602943a48a8b07220714223848c844f0ec4615419180c605b44bc806302da2dd45c580090e0a2cda0b5c16b009d038e2cc8d7101c60aea0b5c59d021e20dc26a406381a215f4027859d021e0f64260819102d6089c2cc8c0f0b2635c40f1822f01c6141429f82bb06860fe4031422785aa05aa0e8c30509820f6417d857d0cf219c458686bd0cd2106c62e82a5057e0ed20b5c04f0b3a043c0df81d080c716743d087eb0f6a1d8440c825304ae06e40b5852b00c6178a0e8c22705a6064406884c107b215f4027810f104a074414f84c10afa0b4c17d82a9068a19e435e8d7d083a04cc24f81950f190a7e260857d008a0f64412807f0e020b4c0e886eb04f603e443289a51b5620544548d610cca0d4c1a6807108be118441c8817062a182a0e8c2fb060a0d240e8803108360c4c0b482a7093e1b6c14f86b9018e0cbc34983ba844f013c2ce810f037e089c16acaed01a1089e027859d021e06fc0c880d107b215f402780450982209416a81931332089c4ca868f0cf20ab432142d5860a042c682850d0e9106460c8860d01a213041ec857d009e167408782d5037e2a6a16ac191009e20dc5bb82d512ea08742d086891061087605c8a8683a32c3420d8348832303441ec857d009e16740878191037e130454d41b586ba1ec20c8c191009e034441b8b39036a29fa0dfc5991ae2366a0dac2af1ac106464a8804e81a3013c08780d103222f245ad89b500120544129810f0e3e0b9c0048aad05be02dc45e81c50be217b411486410c0608241168a7b0aa62b74615804b018e016c017831b059222ca0c8c0d1021e0644022860d133d0646022896e81a3013c08780d1106e2e42068c04f021e064430680d08323043c59f816d8102013a068c08116f9013e0da8457009e025652b8b8d006e26c2027c457036a1674087868b0afa0e24261842f08c61b3410e890b05be054c0048253032205a40b6816b032a013c4f680bf06e618cc04a80db0a9a1ec440081a70f19013e00482df0c5a02942f485ed0c06013c0df8ab50451013e00d827b05be0da460282fb014a363422f81d101a2013c36541d1910e222c0e889d903330714025831f00b506462be84c30012094c485859d021e06644f6863301b616643dd8191100118ce1b980bf0012043c5cd89d90a4a1e9a0ccc4c304a6054c31685f10c6604ec0cc421d8712115c231803704391e9e2a6843a88c710bc1c484570af61e9c004846314aa1c144854463806e118c4d747a78712115c366cbab14210e26345857d08ae06d42ce810f16ea25e41c487a90f4e036c2cc86cc8f530e0c2d046cd8b422cdc3668a8a8f4f0dcc05f85a1166e043c5cd85251516153405b81c50e450e260da8457166e25e45ba838917151a2e22b81b5021e27445c84457836a115c3458bf9036a115c022868b8dde289a343c5af0b4608b222bc68b0b3a06d408783d908ae13042be86871096094c1fc87a1904a376c3fa46878d0e06d43d0860d12e91e8634381b505b200e450b8a1e8d1706d434587a1144e011448747a1807e1bbe01c897c8d1715ec3438a17085d1a1e0da8687141201144804687836a00fc2dec03912bd115e22b8a2b008a244a22bc039007e2602217c1b512e5089e4cc8985179a25d20dac227085e06d410ec2e70012259c49281c51362043c4da857d132e167410e840f097620bc223c6e30fc910be113810f036a111c21782d30f4e0b9c2ce8647043a18344e184d3055e103c28486590ca230942f08c0b0cea06f418989a70562))))) (q (q (q (ReplayFast.packedGroup 6 0x2dca049c15b01262dd42648975168e07fc59941cb8a620a8a049c18d066a056c0e58092841b02840258c6b18f61aea0e5c1cb0b421324203895f02be07420e5cb4709922fba049c15b01260b740c6897914462d1c0e58ba31515072e4bc8b47017e101c4bc85a1151602dc0b382790e1d05b620382ab0c51024e0ad8093039613240e5818d0b420abc0b680391a5608320b6ca251206157c05e816c841b00e4326855f0f1e16f20e5c2dd0b422e2c4bc80bd168e008c2f78c170b6a2a2a0adc1cb02b6358a100c0bf06e6036404887370059056e0ad84d103961cf4022880303a1056e0e58b4b132e056c26581ff881207420e5ca8d03fe072c0c68d3909a20114480841103a107fe01f81ca83c31d0439f83af0e91072e0e58a8c83bb063419a41d5880e05640e8c2790971072e2038279014e2fa20dfc0470eed06e626b82af1019069e0c6815b034d06d630a8bc8834f00dc50884110d1906461ed8af682db145463f838482ab0b9417089ae825f09c40784127816e20aa07ec03714a9029e0aa815b12cd024e04980a70dde2ada065c32308f23082054c039144d029e0498045007e266c0c6890e812b21443d54093978a063404a406385c61ce202fc05f008600e40408a0480bf256c01e8b1280ab017c02a804f00c62c844d880411719018e02f805500c6010c023897c80c7013c02f805512ae011457c405f80aa018c02f89b1006a020452b405f80aa018c02f804300c7013c02a8957164200e40408a0080bf00f4040890e80ab02a404982e700c60f7402f804f0b3a043c093857d0196002413b872d014e25e401a8054814f167426180a680ab0024058859d0e5a09dc1b9810f144603f402a8c0f1aa2025a02ac59d04ee1cbc1cb8521151607743f8835503f6015437b40fd821e1fdc2cc8d71049e00b2071c4050da9032e027805f00c602a4093857d07ba167408782770e5a038c4bc893d0986032c3d080fd1001038e02f804f00c6024c05480e3024e04bc04e814f05f615f41ee82df004617a43348dd717822b0a097c1270afa0b9c2ce810f06ba09dc39684d51001049e087812680ab01543e340e38152018c02f8bd116e902a6040810f00be018c049804f001202a42be82550b3a12ec0b2800905ce043c1ae81b501c6033c485815d1421049e6428b908127024c031805f00120954027859d07fe0f7408781270afa1e8425d8127821e2f944da870516b5024e031805f009e16741ff810f01260f742ce8b751792130c12d857d0f4102a64da80350102296a049c0810891018e02f804f0b3a043c592857d01260b9c0318af50986002413b8b6b014f20042cc8c0f0a920642031c04f00be16740878b250afa024c031895302ca0024173810f036a057457540938b3a0ffc1bd810f164a15f403187a1104a303c61687eb1046085c0044063821e12ec592405f80be013c087804709b206bc03189e305a60114054895a80c7064c34f405f809e017c03180930b3a043c4c0894b0afa029c34f82770e5a20046b88d510059024e04080630126017c02781270b3a00f432340a787b21674053412782ca167408784fd0afa25340d782e706ba0ac44a4891903f210ea085c907007a253a07ecd510eb9038e3b4817d100103460a784908127017c1ec804f0b3a043c1ff80630126034404080e304ee1cb43fa40e385a6043c0718afc81a30f642ce808115e22df42be872d0f41029e41287a10b32093c07e876081270f642ce84fd0afa20943d08599181e164c616824f0fd6152c4118761042e03f43b089f7012627a2031c04f0b3a017c087806301021352031c4c109f9017e027810f05b2018c05380d10102017c02180e3835e02a605482af068902a6182857d05de0f6405440d180c6013c04080cd80862bc2054c67103a22c34334816908360aec69182a4814f018c027810f098202a2031c0a7009e134c03180430d3e15f4173859d0a5e00e40b2810f036a05744f940a787b2013c2ce810f07fe029c2be84c1104a1e842cc8c0f0b2630b46b881e303c208bc12787eb0a0a140c41187b50ec206e410b80d1057606bc1a1842b04b20334065881910420834295812f0c7503461ec84c10fd6208c10b857d104a093c3b0854b012627a402189f68127031404940a7809e043c05380a98102017a053c04f00c7043c0218bfc80bf010c57e404f8b3a043c07c804f00c6029c05488f1178a2fac0b68b8d0986034405f837301b229ec04889b1155208242a682df131a094c0ab80b70e5608a44c7823d04e61a7410081c503fe1d142cf805f07261d02068c9b115b22e3416f898d02ae029401185e90bda30146128b5701a2325c5ea40d1860a1b6c62980c706c230fc55440a9814e013c67580a700c6013c08780a901a213644e1899b05a625044b580e3134e0aa442940e3821e16744c684d904a606fc18286db18a60abc071892901420ac439a40e38b3a042c1c8810903ba1fd40fd85a681a3018c054816d12f902a6031804f008a263416c80e301022b1c59d862d0bda309428440a780c6013c2bd80a717c226c44c680bd106e2e341298157004617c43208aa90d7e2d5a053c04f014e018c08780a901a226e44e181271ac224a2093c0d905521b6c4d340d1809e018c05380a901a2020409340d1808a036406886db106e2e141548d61151d049e0228b948153) (q (ReplayFast.packedGroup 6 0xc1c1e18c550a7609aa0c3c46d06fa01c418382e9030e260c0ed858b11ca04d40c5822e830f01c40cd80e5060e0df41748c6f06ea301c2368295018606540c3818b03720f8c117c3f30f9a162c1bb826d067a07a20dcc00906fa13ec47988db065a15dc337419b80e20394492841f15150656236848318c1056e1e986d081b30f4c6c740a998ca2cdc202812681270f8c4c140718126260c03882b100fe02a44d089b701b2212400c8971083604e41a040d9918626da054c983008a2f2c5f68aaf05be223436d80d9018e2b7c3518c2a81270ff403882b100fe024c087847302b6077c054819512ea25f41698b15055e20341e9897b05ce15b44778ba90336168448e8405045e24d4481831b01a6012c0508b9f05190656239815b03be01fc1fe810f032a0b9c2b688ef033608bc18d897305a6101415782850cb218ac01f8d27109627bc480419582b60ff4087819512e62fe41588a8507a606e2054c09308e601c40ad81df056201fc1fe8427021e0b6412280a905ce15b44778ba903361014117831b06520cac6648491029e093c5bc8a87143e060c55f424f8daa027c61b40a9821e02a40ca8972815316840ad810f032a02a401c8c37144a02dc1e98363056e2822122c09300e201140ad422f8ada0b9c1588427073a0d7c164836f0a720a842008cca82b7056c5ba810f07fa002411782e70ada2ea40cd8382845f25e45c5819508d20ac403f8a8b044a091c0a78245003108962078b3682b7043c0ad89b1132e21ac1fe800903e20b9c2b688ef1752066c4928405127a242c02580a10d76187431589ef12cd07c64d7823f0011056e087815b03e20b9c2b6819b12e507c60ca8d3a82b70ff408782df02b60b9c2b68ba9001229bc0ab80230be218ac0cd887f006e23bc4ec840513de28420cdc2b1197e21245fb82f682b7043c0048195006e056c52a419585620c1465f86db1092355406c8875030a14046c280c314f9056e20f851b088501c603889830126056c08784d7094a26846d589cb135a0b4c429897080e3056c04983fd021e19f4038819516e625d45bc81ff16fa107416c84bd12e608bc06380d9157e0dac543889d0f15065603883fd08e6077c087867d008a26544cf82ad1336261420e84d712e608bc06380d912720dac49080730096021c30e861b0c5619dc28a899911de10145b7407188e6077c087807f01f20b4c038856d11de10146b7819503fe066c4bb8981051219643288c250bc2302c33a81f0833711cc0ef88ef1ade10141fe82e70ada2ea4169827b00fe03e453886590ca2196c61285e1181617cc33a819b03e22e145448225158107c625e841d1b1e232466b8cab10661bfc0f884e70bca07f2112cdf715461164068419b8b422a4445e8b3e832b043c23981df11de35bc20283fd05a619f40228dab0336065449189870512196431589ef12c9065626282d3032a214c4b54195898a1014169841d1042107414486c10cb219440ca86bd1816127c1d78cd6833724b44c882890cb218ac4f7896e80e30ff4087867d00fe03e40cd81ff044a25dc4c0897b12fa2c540384225833616840ff83fd021e19f403f8225170a2a245c18b89097a0f4c19186d0844b07fc169847303be043c33e8039044a231c5ca87871bda2e5c51284bd045e031c06c80df01862b1408c8c2b04ae3152117c02d02d22c74410876307660ec424f8c7519ad08962d08225045e2a3c6ca815d09b508be54983d31b0629fa112ca9115262e720cdc0451b5608944d38923130e066c4d24225821e36ac112867d098a0ff403f80f9045e01c4494898d0a3625aa117c4c505a6214c4b4407185a609ec1e983630a2a1bf43748cbb081619cc338845f08c2194c6058c21108e01c41908cd70c260cc42784225925a26444e189bd03370f4c1b186d282b7024c0ad8983179626dc16f8bcb17b6043c5f882ab097e214c5ae415b87fa08bc173856d175214b4087847303362dd44988bc9177a01cc32e841d097e25cc6b78743031210545a5859b0276175c0ad8784833700241fe82e70ada2ea40cd897917022114155824f029e2dc20cdc00907fa15b4296810f033636ac43589b51346249432e841d097e10144b389ef027612da0cdc3fd05ce15b45d4852d00fe29bc0ab824f054e128432e8259080a1b54112831b073a0d7c1648b2b033600c212cc2ab1189093e2b682e70e4e18d4314422f87fa01fc117824e84af053c420424f8af60024061824f16ea265c5e28ad1153e055c32a8c2a849f030c21a80090222031c12b824f17022e2c5618a8b0556028a12bcdab135e24f40518924849f00240ab8ad7049e2f545588aa4849f008c2f68c250556325c11ecd95150108be004822f171a2f144d88bd517c22aa40ab85b8845f0024087822f16ea2f244cb8bbd02ae12fc20e897301b2341401682c9163a025c3d6422f8c7e0ff403f810f040203646828117005a09b4117823d12f22e045c58a8b06c62da46ca8553029e346a11ec63f001208f44d7823f924a146c4b3423d8592055c31484051762025e0a28096845f33fc1124201845208044628b911716288c61b82ab043508a66d589b51346242c4d78925043730844668b4e840300240ab88c5006e29542dc89d882b709b40848cff005901f605f80d9040201f4088409382b6024c12e4217880e11ea0ffc2ad055e) (ReplayFast.packedGroup 6 0x1f9a07ec4111a850136001804d0b3a02e6275810f09d1013e053815316b101362bd8003009e043c05c8bc3132e28740888bcb021e2f245de841d04fa03945e2801b07fa237446c807f09622d2c0a9813b153e0c742f885e90be618ac35e85e118160bd41b4804d139e117c00982a7003204cc18e85ed0c0617c4315800903f2071446a87d30f320dfc24587e08027107422a845319ae16ec2878333000a004c2788125038618e205cc04f021e15ec00184b10172044407e89b5134601844b3411181ca01fc00182b1197e3554424801911ce109419c833f09d214ec27b83fd10f9043627984ff065a34f207ec04f021e000c2bd84b10d46043407e8111086e08f2088c40f00c2091c552410d97ca2d6c4fa8df90d8903f65e9806116a9038e5ad8c9717b102e60f880371422054c207868c80c30aac429404f8006139430a8009009e26bc11f8996809f28a40d38a1c800702e403080030fda013a05cc0610006013c07280b901c625cc4628061021e039415485a1186e016401c80b71412092436240e380c2000c02780e50172043c5ba8b371702288c5c8800f0ae225e205cc0610006013c07280b912e62314072803f008a038c1698061021e244c00184d9022102e603080b905ce000c02780e50b3a0024129897301fa04344f6890b014a0b7c0ab80230be217b432086031422107c0e2804b045a2ebc02d410d80c2043c001804f01ca27440b788c5001e00dc261897312ce234415a8dab040503f61f780dd1736083c57040b9817200fc022800309b2018402780e5021e15ec4b988c51202244c071885281730184001804f01ca043c2bd8973118a02e44b3890b11a226d205cc0610006013c0728037142229540a989d901720c742f88641119e0022068c2d708fe0acc15f8ad30625024617682ad012102a617982ef121d0246204809080eb0ab451f406180ea018412e4091899a15646f3828a80c301d4048897500c2000c266859d0072287c0728ab70a2e273459982790812206c1fc8b77043a201a048c0750122257c208806111c2240c1798003099a0b5c13c82af18d6285c4078651184a25f415885f5181619d41f9897705160be45a7897b083626041b6830708da0b3c16284a881270b5c17682a9153a1652048c07511c2018401c8a0902c20abc07e885f13a501d603a806119ba2a3403ac0911012018416b800309b201d44c282530ab600fc58c82ef07b2024c35783cf0cf619e42e18313088a0742049c55b100611ea048c8e101220564425409180c2000c26c8bee80eb01140304071808a2a12030c00300c22e3c004855b098e2e3c5ba82dd151625e45a380930011018603080710c122962038c06100e21b3c4854071800600242ad8159099e229c03080710fda024403a80a9031a1b6c54f8ad10bbe2f12054c55b14822764049c233012617c2048c0030b3a104c0b387ae80e3000c004855b02b2094c26788a700c21674038809114de02a45208a9f0de606d2054c8e11b022932048c3f900fe0dcc05f809119c222dc0048a5713b202dc3a3872b09f2090c1a181e080e3000c004859d082618fc2ad87ff0e8e0434411807101ca29040b68a4c80e3165c0b6889480c300945148003099e01843f6859d0012094c0ac855b006e265c49289b100e201d449e804b01a60284365861d01270f3c10b407587f20ac403f80030b3a02fc4478c93003101c6209863f0b5a1ffc3a38c43104501860128a290006133c453800902b2156c01b89971106101c2ee4003812601c4072884d00e203944b98135012602a408787ed118a000c02cc903001e26041698cc712bd000e03880e512e6024c3f688c5055219fc054847303be000c1738cef0ada12541f6832919920342001c07101ca024c01c8135144a02a40878a2b12e61fb446282a9075203e425e841d186e0c8c6108d950172196432886570bc2302c2ba85bb19ae000c008801300b2016c0f680750c1e01843178123027a115209ac0710fda01c407288c50126011401f897301c602a40878913098a0b4c088c8531201038e15487ed118902a603880e5145202a409a807101ca024c4c187ed118a25d40728903001e0bcc1fa82a918d619446058d79038e0a4c23a8980815301c40728093026a1fb4462807f0072260c1fa89731532038c06e8111013202a2071c093007201c40728a9901c504d603880e5145201c404984d101ca25cc0ea880481c7168401c80a9014a279a054cb4701f9024e038809301c6260c09a8cef06362a2c4bc800916ea0b7c23480a8826b2dd44bc8b8b0fda2e0417180e5021e2e44511822504c1038e03880e3136e024c09a80e51216265c677831b021e26d443587ed11de268c4418405145a2d3a09ac07101c6024c3f68997021e039411440e3812601c40718099030e0db400488cb0269061e31f80e3812601c4072818707c600240728cef0636055c43f897301c623ba0c3c09300e21fb408780e5040225ca09ac0b7155d03f62038628812701c43f6809301fa2e3c4bc8b9117022dd45a38b1681fb024c03887ed01ca03f44d9890b134626d40b78883107903f6049807101ca2db403880e50fda00240ab88e3006e293458b8a408127061c03880fd00e2039404940fd88da0c1c072858b062e239409a818b01fa193c0ca86aa81fb26bc07e8b8a832b21fc07083f30f9a))) (q (ReplayFast.packedGroup 6 0x3944be836b0312054c20e895f02120714092407381ca25f41e98d8312bd0066000806103fe0b4c0398013000602e42b683fd05ce2ea400085a1009a039405280b700322fcc59d40198002168400180b907fa004c2b682e71752029405b837d00fe043c02680e50f7222c459a8b3f157210741b5804b03120062052ca7f14d202945f9407380021684000806103fe0134072802500e629fc59c816b15262cd2039c0730f721e1a039c0bd17e5018600089790002168416f804d01ca2e3403083050db62cdc68280c7151605746df40138026013202cc2ed1a69013e1b988b716c90136000804f009a25d2027c04d000602e4000804f00e6043c05383fb0ada0b9c5d489350b42247402580a1055e240c169805912ee1fb44be86bb12be144c30c40a7809e000402682af00e6043c12f897b1206260400184b10b4224741918c2102b619444be8c0b0fda2d3c462407380061394027804d000225fc20382af0b420b4c13c816712be1df4236891d038a03f43cb813903f6051c251854680e307e43e4404f809a00044bc404d92e6013400085a100720abc50482490d8a02dc61b404d800602e402683fb00021684030804f09ca0b9c2b686c317520e0a027c003021e013a030c001166e2e9c6fd404d80022cdc5c5840f174e091c545403f88222eb2000c0010006050c01f80e50c2a06240268dc1197e0c140c280b9014e1392026c001000600fc30a84e5017201340c480e5096201c40308963132a227409d82ad133e265420e898510c6258c17383fb0ada2ea4239859d06fa050c03f8921026a01cc0e28125025204cc3cc86f50fc21f4c24484030fae05b420687df03e607f436386950ac214fc2a085430b3632443df4061800612c401f8615009a01c416980e3130e2644030896081c7000c2588001007e185402684e500e20b4c6d5846901c6053c0a8852712ca25bc202841d032d038e00184b1000200fc30a804d01ca139405c856d00e20b4c071807f1b560b9c1fd8ba903120df409e818710aa25944b58933083a0dac050804b0033054c084801902490426001861509ca02e40a1803180fe15b40c5826d02b2037c08487371b4e00c20c5c2e707f615b45d481170232175406f853b069e1cdc29481e51579006603f80f9003204cc39988111016204c11081e70fde04243af4187807e18540268dab000612c403882d31326038a0b6c34f0a7212ba0acc189005e00b4164818518d20d1c308415387f617242cd81170a52031c18d8df4827b264c4b740e3827a24b2038c99712ce26d44d188830012103c09d841d08a61a843128b7e809b0114038804d007e062430a80e50002000c0a180f91696237c0718cbf060a1b6c0c280b918a6037c628859d07f615b409d8371198a31540f580090b36175454f8135040a07143b7877504161db2071c0711696054c026803f0002000c05c813b05ce0fec2b68ba915a2185407281890012029400482e707f615b45d48bbd179210742ce8b4b08e60df407c807f153e07140718125026a04a409986f50fa61f8438e879907d2122434d86990fae1b243228695081a14dc2b087df0a7e13bc2a085430b8a0d3c0f283270fd104d60e681fb039207d427a887082531dcc3838423163a140c0f28c98824b07e400c81330f95038e2ce8473054e07e400c81330fa61f843cc83e909121a643eb8695088a10343ef85610b8a15043f14071808a013401f81890c2a03940008003028601c46e08cbf060a061405c80a798a6361c1fd856d06e209b42cd8c8880e300040268003017200fc004815705ce0fec2b68ba905be062430a80e5028601fc53780230bda309403882a7050e1c9c18d82c906e234f41d08031005e166c0c281090e221752038c2df175229bc01185ed184a038c2f48c0b00fe039400c8139026601c45a8843715762a0420e8cd71016089c5ab407185be2ea453780230bda180c2f8862b0d8a2e940e288d5050604b2026c013007f2874026807105a600fc480890502760abc0a8851f038a23ea038c045009b28740008003009a139405c856d07f60b9c5d480711216259c49e8925081e012c00480a113de10e4311831b180a33bc35d89b080e315b41fd82e717520b7c2108008809b2874001810f009e043c5148003021e1c5402680450b9a101c6d5803f1096349c6a38900809b043c2e680030e2a00240268967124a10440e288831a890136001810f0e2a00240268407118a00dc4ec8a1102760aac476404f82ce0c0c23682b10542128c0a3404d814e013c4d940139b9a000a000c04d026a00040228998800301c40018001197e004c0878110802713942518128800304d403880e5004a15ec0268003096218545e781251632267c4ca83d306c609f4156841d1b1e19cc33c86710c4a1af42f08c0b139e35e40008cbb06d2117c4908995133e335c198885d10c2258c09d889d002504d6038818d021e04440018071031a043c02681350af612c402289a5137a01844b4413580e206340878111024a36ac001807101ca0634087804d0af612c409a813d1842309433a851512d601844d3413d9246018448d4135938625bc28a8c4d0a110496022804c80e3287402680710af601340228d27007e011400184b1055e308461286750a2a243c092810f12261fb44848061120104962588a29080e032c425412387be) (q (ReplayFast.packedGroup 6 0x305401e8c2512ae19d418981231a020264188898c807f132401888e101a200fc01888eb04f2238402882af05ae061c60a8a17184a23d433a8dc3035e0ac440784df0a22017a028c03f006223ac13c88e1002a0abc03f80b5104e2584482891f0562305403886f90ca2014c0288c050e621aec05f8936816b0b5c06580b5176e0d12065c0f91202210c41f8647009223ec60a815f027634042fd86570d4a155c04c80bf0aea11740cc88fc816b02d40af86a508b20afc60a8651180a04ec2a985c707f201fc065892f13960714106817900e2251c0a38c61017e19246d380eb0955032e6808555013202fc0638c4f0392032c48b892d0112137c69440cb838a08343ec84df128902d648d8971041a340405f8932807f00c44708015121e06144be896b055e305432c803d079e255c4c6892902be00fc4e2826f05ae171c0af81c5138603f426f817905d501660c98001177100c60188193019500c64ba801504f2200c02c80151336258c264899914ee261401886af182e07dc1c24059900613244b18081021601fc1fc8921130a07140af805910361f443d181ab0392323459e811880b3258c040810b130a057c49081c5120e00744cd82ef05ae0c3c1ec807113420ac46808555132a02fc13e8939189e0dac0e4814900b21f62049c2ef05e62912018ca770062261202cc4df133d005600a8093016a06343f68113055e00040d7804700b200041f081af05ae132418986730ca6305454a4113800206bc023803d144903460008334816b0054000809302261fb40d780b5008e07fa05ac7ed099200041f081af110202d402385a0816b157c05a80d082270004588804716ed032e00081968063057c23d40158062020404980150e4a14bc3f681af022602d41548311113d00563f680cb0062064c0dd801500d20fcc1538827159e024c53a88eb04f2104c264881d02760f7c4b8401581f2064c00a40cb8fda03e401881930376020403482a7104e00542648407019624b42e38194806302040858093133226140ac899f111229d44b18031134105664cc87ed0102241c179801d032606ec16b8995146601a41538a9700e60d941ef8939134204de06e85548127069c09b80930fda062c04081af113e06bc040811305da0aa42ca8c250cea066c16b8158833729d447a4137812604dc0cd41a7812607740498196833707740cbc94f0d3e011c118418b8102042a09bc7ed012604da0b9c32b1ba9054e5068cfb145d04de0d780810a5e110401e805f022624040af8b1681271fb4000819301f20df400ac4c9035e00540498969012600044cc89a50b2a19641e78a75131626fc072c15f007d024e13c8093032e024c000836d060e0fbc0728827026e36ac635878f0ca2154c2ad8c0b03a624544d68d1502f231841978ca9078e344c2c78212826f0004413809308120db418383ef079a03944ca890712420ab40e2807102a626842ad847b0d521ab4605862702f2345417c812d065e106c09c8d13026e06da0a9c26f0695024e1b6830707de03944b1890112ca36ac63586510bea302c68a832f19520f1c68980c71a7e05a46844033812625a200ac1af01ca000416b80150066024e4cc89bd121a23444d24033969a2d84572818b16a500560d78001037601a40d780e5032a065c1538093002a218c416887a802b06bc0728195032e0a9c00a803281272654416817280672484416892c802b06bc07281950066000441383ef081207140a980dd002900ce12f82d70126241c039899e802b06bc0738279002a100c58e8032802b06bc211801482a709e40008c8d0aaa09a427181c90fb1005613c801502a61f640fd842c82a701fc00083ef06da0ea4271859d04de34041f386970db2066c0d3850706b20efc1e085d50736054a0d3c1fb0b8a172c3e087dd074e1f6a0cdc399069e14742c385d4832f00040af8826832b258c4b7890112ca062e63588cd037906263f68a38830f240401e8948830b13244e04127917a17b430185e9181617c431580b7038a057409388d500b610cc228417394a200e44d5416d854e01a20b5c11f17bd04a6503812907ca299a0b3c3d307be299a0adcc5300330dcc00c415987ca192a0a9c56b10f1052622d8b45112104f60af821e8277057c3c740e382ca09bc27083fd070206c40b981751806038c098cca1022d04566678b01070206c40988114826b0b9c088412987b6281a092c2e70c8e0446270856d009904264f8876713c1036606c89a681c7075c0ec83fd0a76038a078c163046503ae0d5811881c7138413240df808627ca05ec5330395029e25e8912814b12f43b54091832226e203ec2ad1b1d01ce25e81bd055a1982030c16105960d42026c46911ed00ce281827e8063057c0484019860a0cfc19d80f0802705940a4400381d60de40a280328003000400c8b7512ea0b6400184b102860134009806103fe02e41fe8a870b4222fc0728b79021e2df45b9841d00e62ddc03e8abf00fe2ccc44e81c51856049406381170b9200c2039c5a1150e0b6428a86730bd622f459940198032018602686db01be000c0a180b9060a32fc6e08013021e039403f811105620ff439b8c531aaa212429d8a7d06de0e3c14c4019800600640008143009a004c03085a103fe01fc05c83fd021e26044bb807312f6247442c807d126a012c17382d30142) (ReplayFast.packedGroup 6 0x22c06a82bf0472126a01fc01100e2357201cc0110066287c4ae80390fda0ac401f80498086017a01fc033148a2214008800b07f201cc0c78a2f02a607e4525815d00aa0f640d48794807300cc4ae800b05ce004416c82f1015201d420e804300be0fe451789d702ba049c45e831b0bd217ac6748c0b0ce627ac1488d8f044e00545224019806627fc4f980931401004605282af0032064c00084c500220b4c17880590fda00e418986730ca6318c02984dc803300440528019010200044bd894b0d66247200cc0331206029401982af0016043c0538011121a0b4c17889010126318c4878c250fda19d46c7828b07c224542aa8a351a01004601f804700220204000800b05ce06bc23482b1060a0b3c00c8d54807f004404080a505a60abc01f86730ca6318c4af403f897a0204000894b10b2002c173847303be363c6e183e512fa2d0c4c14011807e0294019800b021e240c0538011055e002c17382d305e200cc088891507ca0c4c339865318c62402008c03311fe01240198903014a17f43408033120a0abc169800b1202049463183a90fda22dc47d8651121223f40e28c0b198e018466b80110b0502960658081014a011c065808112e9032e0198906814b00044a7409182ca33040d1877a807b13846674033807a00ca01cc189012100ce01c803280f309bc08a4033806601e4005810f097a256a03cc4b10016043c03c80a5016b00041fe826f070201cc680800b08e6077c08780e3018501e600584b1021e12f443d876b00bb002c000816508e6077c03c4033816a00cc02e80250d3d02d6019805d1292253c4ab80b512aa024e16982af012502d64ab800b05ce253c1698a17022223d202ec00100ba028e158807d80fa063a029c96912360abc1e9805280fb04fc0a082b1017a002c23981df021e11a40b28cc1034605d439086e117620cfc0b582a280e70004005847303be043c03e405d801601742bd810f00e6267c4b789bd138627d4049cadb0a2901ce02e857b012636ac03980a3134a318c62680d8814715ec46840738af60bcc4b2896900e625aa049c57b05e626544cc899b00e70f4c039407d89c2197413785551126175a02ec00b021e009402bc30d0002002c0b28c5306e6153a019c7ed035e002c23981df000201a4153810f00ae0b4c02e803312ca26ac4d28c63184a19d4321846902ca26b42aa856301ba1b7a019c05d00ae0b4c005847303be000403482a705e6043c01989bd125a264402980a307be251409b89ca8067003c1698033198e246a019c00b08e6077c0008069054e0b4c012800b021e2d3c597803280bb015c005847303be000403482a700ba25944c38923038a22dc03e893a80bb002c02b847303be000403482a7021e01744b7892d1322071445b8015128a0c6c030405d80ae002c17382d308e6077c0008069054e11a40b288b700b901f6030807186360052030cd030af22bca00ac00b05ce000445b816508d2005202ecb4f0cbe194c15e828680af002c23981df000201a4153807f05e6043c4cf8863132a2d3c32f816500ae15ec4cc807307be2684270826f0aaa333c03e8d1880af002c000816508d218044c2896305ce22dc4908939038a0af4579401598022c2a005c00b002a238402b8193000206fa02bc06100860184005801511c200f44884007838a017402b8283000e05fa030c01511c201c403082af13b901f61f98d0a80e3002c3108061002a23841698959122225b403f82f304f223ac1578c630ca219a403e84b1097a134c4e389c904de0ff42aa8071018e26ec1748b6313820f4c1b186fb0fe61b4c1dc823703dd01f6005896d002a0abc1698c63184a19d43288c0b0bea238448882f306260f4403889bb051614544e489c10aaa1fb406389a91a7e2d3c17c816908d6271a038c00b12da005415782d318c6194460588eb04f2238448886211256071403882b113522d3c68a89c7065e05e403e80bf1a022d044e480dd142e270203ecc050c42250c02580a10d762704630836d060e32541e340618016000457d405385a637a200ac00b133a0114005899d00722282005c0150016014c2a2801500160abc15c4053802e0002005c00b008a0052028c0c7187e18c2005c0150016020400dc0010a89002e029805112ba06ec00a8a1f127e01443f68a4501260ac405e801502c20b5c0c782791a6e275c09c84c90016006c5248c9f035202d200dc01b05ae116c0a4829706c627ac0188a4280a70054028895d02c202a4021805f0002020413c8d3709920ab40308a4900a617c42f583cf0ce611ec3ce8001010205e403e8a4507b2292c2c884df016b054c6b287d880fb00040408a751496156c51740538002020416b805280c3000415684c901020bb40b082d708b62a8420e80610d521ab41e780990cd619b433c8d01093232ac03e85a9149502a645c8a3e80bf2bc404089f880a728bc07889d680a300e400a4031817e32cc20c40158062238400a803f8326034200ac03111c20344264803f0062238400a80a900a2014c0c88187055e0b5c6e8405380620abc00a803111c223ac01f8051037609e405482d700a63054612867506260d1428a83d1137e262c137855510e6171c09d89bd0aa605e426f8a370bb616443fc858d0b0a07ec6598c910f79014e16b8969176e1452028c0a905ae243c4b589b9055e)))) (q (q (ReplayFast.packedGroup 6 0xac401282a713ba0b9c00480b717e60b7c06680dd001e2eec32f85eb0c2e194c1198cd51aba053c0538469057900c600483f900fe005c0c78427027200c4071819905ce0242018c193037600c2071c2df01c901ce16f801b001202dc07182a7031e04e403980e5881e057424740e380362fcc0394063808201d201dc04100e1006e087801b00c6000401d4063826e059c0388063006a01c2031c13d001202a40ee80f0804f081c004401b80c6006c031802513ba009c0bd8017006a15cc46b406381ae06d4091802704f2018c16e80750196325c32c83cf14ea069c26380e280c70b7403a80cb1b56325c32c83cf00c612c426f81a701c70394004406385ba325c3288c0b05f2106c0bc846d0cb218ac2538063001206cc13785ce80c70b7464b865118160be420d8179094e1964315800902be06cc0e2827501fa04e4216402781ee009401389730fda054c09b816705ca02a40b0818301c6288419f82b102520c0c5828035027a063c3708cb3022e15540ac800900c60522013c0f7004a009c5148a21067e066420782b1032a23cc1818b05006a065c0c786e1022e061c6698246822f098c03f83f904ce045a013c0f7003603dc13c8017184e064c0dd8017080e00d4013809281ef01c413c80f701af000406b40f7836a048c20381bf00ea009e0bc846d056228843f68303160a009400481f9038a057c3cb87b3004e077c3ab818f196603dc0d4824a83bf288419f87ed056200240fc81c51aae1d5a01dc03b027907762038409015106ce0bc8075036610240af81c5112d03c60bc846d02c203c405b81c50be205343158641041204b411581390ab616440a441db86e60b3a06bc0250669002e1be82e3001606d2044cc0501ae0222003c2df000d02ee05d8bd683a70b740e941d19146074207ec2dd01f90056155801482e70fdc0b941d98752015207dc32301f5075e61685930a960e720eac0370225074e13d82ff003a116c0e941818bb216ac2ed40898bea301401481810111074e3338b0283a311a40b28477023e2eca0e5c165131103c617280f082ab04f42db88d6807700ec0c8403380660f22005c00b02a9071e005863e8387002c5b5409d801602720e0c00b1b5100260058008837f002c43541bd801621a20dcc00b136906de005886c836b002c4d941b180162c920d7c00b12a506ae005893c834f002c4db41a1801623e20cdc00b115906660058b58832f002c591419580162aaa0c8c00b16e906360058b908317002c5c54189801626ba0c3c00b17c5061600589b082ff002c590416780162f1a0adc00b177905660058bc282a7002c5e2414980162f2a09ec00b161d04ee0058a40826f002c54f41298016236a093c00b11bd04960058aac8247002c49241218016226a08ac00b14f1044e0058a8a8223002c5e4410d80162e32085c00b15e904260058b2681d7002c58f40e380162b4206fc00b13d903760058aba81b3002c56140d580162a92066c00b16a1032e00589a2816b002c5c040a980162d2a053c00b16ad02960058b368147002c5ae409380162baa045c00b16a901f60058a8080eb002c4b3407380162d6a038c00b132d0186005897880bf002c437405d8016276202cc00b14b5015e00589fc80a7002c52b404980162842023c00b14a901160058a4c8087002c485403f8016296201ec00b14b900e616e813c80671ff41e34019801600044a94015880e0b740d040118016000457a400b8022005400c808100860004005810f008a2bf200cc0330022002c0878a49055e005450c8a3b0f72277a00ac0150022006402380810002002c087895a8033005404080110016043c4c04015802200cc005810f12250046008804500721fb400c82af002200540408001097a0b64178803d0efe0c4c33986530a120c2a01ec039002a0ac46aa8305010200040ad800a8073004400a808100020d6a00cc015010200040668010802b00440228015097a004401c87ed007a00fc0218018807b00e40088033143e028c0244039802a014c0088043035e000416c803900ae0abc2848c250cea363c00080330016059401e816709c202d201ec5090cb2178420780010066002c5278a5f1192285c09c803d14c5015e0198ae5141e2acc5498a148073004402181af00fe0fcc0868001055e0bc4019803900ae1424612867500b2293c1458a5280b3004416c82af0a12309433a8d8f0ca2302c32c85e10d7a103c03f83f3021a000401c800b02ca11a41d484bd05e200cc087841d19560a441978477029605a42a6849f079616a406e810914c5015e0198ae51566358450d4053802a00440198a43143e2574054804300be275c1568033097a0b6402b8a4500a6145202bc2ad05e200cc44282d90072292c14580538ce617ac45e8a2e8073002c270805c802b12f400882f10072005401f87830fda0abc00582e705b200cc0888129062619cc3298c6301bd00fe158807d000100560058011021e010c0d78057002200e402181af07f201fc15784bd05e200cc45b8857002a103c362850917e6196432886571462275456a85e1181615d420e88c9009632ac14881210a6a0cbc02d831b06b100560088043035e000401988b710ae0ea415784bd05b20bc45058a0f13ca2acc20e804b007e196432886570cb61af460285750be6008c00a831b15e6181410c81c1010a) (q (ReplayFast.packedGroup 6 0xb9c00d81b9006e06bc1fc804d034e00340918013030a034c2be81d903560dcc05f8ba90a4a30b424380710012103c65b40138016005c0c48037035e22dc00b800d018e002c0c48037035e017c0df846902ca047c1fc81cb028e05d46ac400d802e01340d3800b031200dc0d783f905ce017c00d81b9037e016c24a81cd0012048c0e2800f08d20594361811f00ee032c13e8065116e06ac006811d0396051c0a5809118021dd40b48c950ee2168c053400d8036005c0dc82ff003a012c050800d0bf218640148013010901963a7879501c2039c1e281e90f3609a42d78790801f005c007807e80b7005c0c2800b031200dc0d783f905ce017c00d81b9037e069c2be81d908d2059408f856900b601f405f8ba919d2036c2b7832900ca022a02dc017030a06ac1b5801b0372069c2be800b031200dc0d783f905fe009423481650ad201f462780090246072402580a1038a1aec04480670e46185c2ff800f020e1a4402d80cb077a0c6c1588d5e80fb11a40b282e7024600240e280a30eb500de00d80170372009407c807d019600dc0d580c9009a069c0b28469023e02740c280ef0ad215f4214841d0ec9027600b804d034e00dc0d580c901f2002c0c4836d0012095404e80090016005c0c480250246030429281c50e2603b4381404d802e002c09a8188806f0024005801703120dcc03e80cb00be006c0dc81bf004a11a40b2813518a6047c0d3830d04aa125401b8429009a36242018ca4809b06fc02f8037083a0fac24a8135034e0594234800905ce02bc0268123039a051c0e281a50f8502be20e84bb0ace03cc04587fb1042093429e88350b520fc203ec0f90016005c0c482e700be006c0df800900fa02bc0c280cf08d2076c0b281350ad2069c12a8017030a006c0dc81a70afa00240128123038a02dc37181771b1102de3e3817d0eb502be18c82e7006a0c0203ec017001606240d586c3002e002c0c4807d026a069a03ec017030a006c0dc82ff00d2048a03cc7ed030901ce13b871280cb0694032404f802e01d200cc4c31b65004e0b482090025002e00b809f00fa061400c80d302460bfc02781b508b6002c041837d0ba202dc00f404f802e027c03e81850032020c06981230bce035c0b282ff0c2e1a4403981a706c606fc1be8079035e0f5c027407989c20ff406180788033005c00c81af00fa06141eb8363009d02a66638074809f048c03a8071015e0ada00cc01700ea027c00c816902de005c030801700fa061404f801d198206d4005845b096602a200cc017035601f40c28363013e006422d81b50002013c0d383d500e2103c00487790245029e0658429083a1edc0d187888033005c07c807d014e033400c804f88d2005c1fe805f037e006c0b2826f09c2047c027816509c232ba066c017013e06d4259809f002e06d4005807d030a0074054c0a90d522b2c05bc27b00e102a6204847d02be0022053c01700fa061404f82ff034e15f405381b5001612d42ac849d0d6e312420485d2814f005c0d3809f0976005c03e8185034e0f5404f857d06c60bfc00d837d003a127435b86b90d7a19ec004855d179a16fc03081650ad2029c372857b0c6d029e00b807d030a1a141be82230af6234a018c27b168a00c2051c1770dc6124a04fc01b002e06e2045cc77028d01f600b80710116197c03e408b802e021c19182db0ca6338c1434087802e048a03fc7ed019501f600d801703721fb442d80ca80cf051c0438169046900c60af8480802f00c400d81250062309c018813701ae022c0a0813f0062048400d8193037601f400b80d5056201fc0e881651982078c03381a3053a0a8c5ef8bb080ff00c406b807d01aa01fc00b808b02820484072408b8062063c09b82b101aa01f601885b700f9005e0188195002e0752039c363169101a61ee8430806f0ca42834035892a3322018c037003600c40398031006a042c01880690fda05540494069801200c40e0813d05be006c04580931aea17c4315806902a9022e00481c1032e058c3c0406982ca11a40bf8009038204f4158809302ba071404582e7026a04242b4857d0f3601a466681cc8117002404981c501d60314191870b11d21c32039c035036101a6202816b0dc604b43cc843f0f2500c6034810f0062044403f800100d2043c018812700e6056c15887ed031e05040b28469198207440a581a30dce303c02a80bd0a3228dc0a44073801200c403480a902ba0714000810f051e10740398b4f054e063c0fc813302ca1e62039c031083a0a3c0ae81c5016e0bfc034810f0cbe198c2f5863d0d7a22f415a88b507f204d40b284690292047c25d842909321a1c3d2406980d201cc259845b0012077435840738062059a034c03100360442027c1750302300c29d813080630004039803100d2063c15382b1009e0a9c066809f17e60022034c073019a00c400b813900d2038c0044069832606ec06e8199011601a413781ad0146002402a816d105101a604580dd00fe064c0dd88af054e01a4053887707a2030c08c40bd832606ec158818f017a32ca066c017004a002406689dd054e063c0cc80f18272038a066c07f032606ec06682b1031e02f40a08cb301cb1b9c0e840cd80120334153818f0272038c21b40cd8062071c0048bf3009f022c10d80cc8063006c0128031054e0ac44ee804f0062) (ReplayFast.packedGroup 6 0x1a005c00b002100a600581c2804f1a9c003402591c2001a011c00b017100860178006803f0c14003401d801609da00dc40f0125005e2be879e802b000c084800180160002007c309000d002e04080068007002400180070102002a001c01b01f2005c00180150181000e00380f9000a238400188e901021a9c007801d05920e341b9838b0e36007c38982150202023c381401f81f204ba007c0070102003a00bc0f9002e03e400f401780060c6c0038081002e16cc002840f0da9007e09180050312001c040851b00c1005600a801b816202b40914015800e020400288e1002a003e0e2800e802b000c19581cd0102005c1b9801d0036005200bcba702a2018200ac0030482005c00a401b86e6314c015801a803b16940e180728037023455e401786e6025c0164015909e210438583950f2a040c07f86f10e9e03a403d400f801e044a002c005002e02040c84005800a04ea001c0070102000c08788e100360642001c003000e020400080c5003a001c00180810002030403888e10d4e0dcc6348014803b007c00380810002000c0608373027a23843538c69003a0422007c0410245000e0078123000e020400081af00e2000c00480ad04a2008400683230e5201d40e289fb0e2d00860038081001e01c447086a70742005600e81a6801f0084001800902ae005400380810002070416f80230bda309430185f10c560094006800f038a02ec1918c210e2e07ec227873a801f000c00380810002003a012c007002a23842348021000600240ab80810002070416f80230bd230142f8864105ce00240ab8007010200040e08041022a071401285530ada070c11640258e960e940ed802f06c20142010c00700060204000804101250056003808100020054001401f8082000a00dc001002f00ec09e4003800e0204089800701020644470801b0d4e0034052800701020644191800111c21a9c06280610022002405882df174e005c38685e90bda17bc0018c050c06305c07d80d88037001c040818d0322004408682fb0036003437686d706c60f5c34182a70cd20edc15580b48037001c040810d0322238400d80d906e631a44c1801d8172015200dc0070102063417d819111c20044000808300d203041d08982802b010409e400f80820452005c0630149001e0688005002a010c0038047016604ec024840f0012057400786d4800f001409d8049081e010c16f8007007e043c02c8015001600240ae8d7517e61b542f885e9054e0aac18d868f180a011435a80530036037c1b9805d18d2038c01e844f089a09542be83dd0b81005e0588d74800f0014003804880170014021801d0029001e00380050086058417280150be22b8c02e40078c56001c004800500ba04ec208801716be002a003c00500ba04ec0218015015605841728ae30bda180c15c806b000e002200ec0b10011006e00280150136017200bc005008611cc15389dd027500560028049000a015c00480050086057409d82df002a196c2f9823300b9005600282df18c60a9c0c780f100b9003e002805d064604ea006c00d031600140408046801b064c00080eb04760622002c017002a027c038800d05ba005c0658005030a003c0544015800a005c03c400b82be33f2002c00d0036005c0dc84b3000a002c00b8189010e007405f8071001a000400d81b905fa2d0468080bd034e032c2be8014803b005c0d580d3001a006c00b81b908b60bf40048071114e028413d801e800b003400d80170372116c04382fd035e00140d58071114e09ec1604005802e021c00281a700e201d4006801b002e06e425a81af0822009a002c00b002e06241fb8373035e033c006801b0372116c02f81bf010e0bf41d48473003a0024056800502e601d40e681c502be0084012846f0a3a1d342a98071114e105c20880310eae1f441d68cf30fb90096005801703120dcc0b983f709da01840d780cf00be06fc00d81b9075200940ed830d0632142c0148c0f041e00dc0a280390eaa023438d403980721d6c3a883af092e1d4c14d875880730ea404680f50e460cfc1d78718806f1d3c046870a8053002c00b818907ee003400d81b91932052c0ce819f09661f5408287c48043005c03a800b03120fdc1b981af019e003400d81b9075211cc01284710aca084429481db0aa20c6c186858900e2112c20881d30fa21d5c1d580f5067e1f3a002c087002e06bc0048021002e01c416382d1001a006c0dc8075082207140af80370bee001401480950c0e0f3c2564029801a005c03a815f00e21044168801b005206e2002c00d002e01c403a8411001606241fb801b0372001409580298c4e1ab42564005819e0bf41d4800d003611cc002802902d2040c0a68c0f04f2207a01bc00d02be005c038841105a2006c0dc8c490959008600b8087001a006c0dc84b3002e01c40d78009001a006c0dc845b0042012c01b86b68043003400d8017037216042bf807104f60b4422d81bd036e05c403a84110072057c35486ad0042180c3138c2506ce0e7c04a8b03023601b403783251819012e1618017035e033c006801b0372116c17e849b0836012c2fb8d3f10ce032a025c01700e20024006801b0372116c01bcc49007201d200ac45b083a005424c4013859a11942338485191d00360278017036a003401283350002003600580170312))) (q (ReplayFast.packedGroup 3 0x122c0878001000600540038029003a005c0d84011800200b2007c003001e0004013817e801f003c1d4805507ee0fe4084400f801e00040d7400f83b2003c00c8405002a00bc0008010805f002c0048157063600c436a8001038100660ec82e7091a3644233846506520cac017850b11de0682007c56d002a00640ec8007821e15b41738003000222ac0cd817f000e0db40078337006900662b3856d021e0fac2c983f90006002c00e802902fe06c400c8108804b00940184013858e004a007c00f006500ae015800a80630004002402f800222aa005c003001500b600181ae80571c240d74011839e15b41ab4007948e) (q (ReplayFast.packedGroup 2 0xfdc011800e800f001c00080030335001e00380110002000c08a802b06e618c41b082c900620b7c3c580c70041001e00781430026009c08782e70012002c2d283a3185a001a005c01105ce00c400082cf003e000c46b802b0636026415588c08013009c08782e718d20e740eb8007801600440048157001e) (ReplayFast.packedGroup 1 0x20014000802d000600ac0038115063a17b4612801b0501001e0068025000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23394 : (runProg 6 (evenMask 217) (s23394,get4 s23394 0) p23394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h52 h66 h68 h85 h94 h104 h108 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u70 := (R u68 (R u66 (R u65 Z62 65) 66) 68)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s23394 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5749,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u91 Z1427 91),Z7077,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2516 121),Z3413⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z6124,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z7207 u74 74) u82 82) u104 104),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2778,Z3719⟩,⟨⟨Z787,(R (R Z6887 u70 70) u82 82),Z787,Z787⟩,⟨(R u101 Z1995 101),(R (R Z7434 u94 94) u98 98),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2938 121),Z5053⟩,⟨⟨Z1183,(R Z6980 u70 70),Z1183,Z1183⟩,⟨Z2345,(R Z7652 u104 104),Z2345,Z2345⟩,Z3231,Z5404⟩⟩,⟨⟨⟨(R u8 Z261 8),Z5843,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1513,Z7109,Z1513,Z1513⟩,Z2639,Z3460⟩,⟨⟨Z677,(R Z6256 u98 98),Z677,Z677⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z7251 u74 74) u98 98),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,Z2833,Z3794⟩,⟨⟨Z894,(R (R (R Z6907 u70 70) u74 74) u98 98),Z894,Z894⟩,⟨Z2134,(R Z7463 u104 104),Z2134,Z2134⟩,(R u121 Z2979 121),Z5125⟩,⟨⟨Z1232,(R (R Z7000 u70 70) u98 98),Z1232,Z1232⟩,⟨Z2378,Z7685,Z2378,Z2378⟩,Z3266,Z5467⟩⟩,⟨⟨⟨(R u8 Z367 8),(R Z6030 u70 70),(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u91 Z1585 91),(R (R Z7129 u98 98) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u52 Z2658 52),Z3603⟩,⟨⟨(R (R (R Z718 u70 70) u74 74) u94 94),Z6458,(R (R (R Z718 u70 70) u74 74) u94 94),(R (R (R Z718 u70 70) u74 74) u94 94)⟩,⟨(R u37 Z1888 37),Z7334,(R u37 Z1888 37),(R u37 Z1888 37)⟩,Z2867,Z3835⟩,⟨⟨(R u68 Z1032 68),(R Z6927 u70 70),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2214,(R Z7511 u82 82),Z2214,Z2214⟩,(R u57 Z3106 57),Z5174⟩,⟨⟨Z1319,(R Z7028 u70 70),Z1319,Z1319⟩,⟨Z2426,(R Z7739 u98 98),Z2426,Z2426⟩,Z3289,Z5602⟩⟩,⟨⟨⟨(R u27 Z522 27),(R (R Z6063 u70 70) u98 98),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1631,Z7161,Z1631,Z1631⟩,(R u37 Z2714 37),Z3645⟩,⟨⟨Z757,(R Z6550 u98 98),Z757,Z757⟩,⟨(R u37 Z1913 37),Z7391,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2900,Z3891⟩,⟨⟨Z1114,(R (R (R Z6948 u70 70) u82 82) u94 94),Z1114,Z1114⟩,⟨Z2276,(R Z7555 u82 82),Z2276,Z2276⟩,Z3179,Z5294⟩,⟨⟨(R u91 Z1387 91),(R Z7052 u74 74),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2450,(R Z7803 u104 104),Z2450,Z2450⟩,Z3326,Z5645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5768,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1447,(R Z7083 u82 82),Z1447,Z1447⟩,(R u52 Z2554 52),Z3432⟩,⟨⟨Z642,(R Z6138 u104 104),Z642,Z642⟩,⟨(R Z1735 u2 2),(R Z7229 u74 74),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2792,Z3746⟩,⟨⟨Z806,(R Z6892 u70 70),Z806,Z806⟩,⟨(R u101 Z1999 101),(R Z7442 u94 94),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u121 Z2943 121),Z5084⟩,⟨⟨(R u85 Z1188 85),(R (R (R Z6984 u70 70) u94 94) u104 104),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2355,Z7658,Z2355,Z2355⟩,Z3241,Z5411⟩⟩,⟨⟨⟨Z326,Z5854,Z326,Z326⟩,⟨Z1521,Z7115,Z1521,Z1521⟩,(R Z2645 u116 116),Z3493⟩,⟨⟨Z681,(R Z6312 u98 98),Z681,Z681⟩,⟨Z1819,(R (R Z7267 u74 74) u104 104),Z1819,Z1819⟩,Z2855,Z3810⟩,⟨⟨(R Z907 u2 2),(R (R Z6912 u70 70) u74 74),(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u108 Z2144 108),Z7474,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u57 (R u27 Z3012 27) 57),Z5139⟩,⟨⟨Z1240,(R Z7006 u70 70),Z1240,Z1240⟩,⟨Z2382,(R (R Z7696 u94 94) u98 98),Z2382,Z2382⟩,Z3270,Z5495⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),(R (R Z6034 u70 70) u74 74),(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R u91 Z1592 91),(R Z7135 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u52 Z2663 52),Z3616⟩,⟨⟨Z726,Z6474,Z726,Z726⟩,⟨(R u101 Z1895 101),Z7342,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u52 Z2871 52),Z3860⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),(R (R Z6932 u70 70) u82 82),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u108 Z2254 108),(R (R Z7521 u82 82) u94 94),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u121 Z3142 121),Z5189⟩,⟨⟨(R (R (R Z1354 u74 74) u82 82) u94 94),(R Z7035 u70 70),(R (R (R Z1354 u74 74) u82 82) u94 94),(R (R (R Z1354 u74 74) u82 82) u94 94)⟩,⟨Z2430,(R (R Z7746 u98 98) u104 104),Z2430,Z2430⟩,Z3299,Z5611⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z6069 u70 70) u104 104),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1649,(R Z7176 u74 74),Z1649,Z1649⟩,(R u101 (R u85 Z2736 85) 101),Z3665⟩,⟨⟨Z764,(R Z6562 u98 98),Z764,Z764⟩,⟨(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R Z7401 u82 82) u98 98),(R (R (R Z1957 u70 70) u98 98) u104 104),(R (R (R Z1957 u70 70) u98 98) u104 104)⟩,(R (R Z2910 u104 104) u116 116),Z4657⟩,⟨⟨Z1148,(R (R Z6953 u70 70) u82 82),Z1148,Z1148⟩,⟨(R u37 Z2290 37),(R Z7637 u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3195,Z5309⟩,⟨⟨(R u91 Z1393 91),(R Z7057 u94 94),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2461 u44 44),(R Z7809 u104 104),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3372,Z5679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z5781,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1493 85),(R (R Z7087 u82 82) u104 104),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2560,Z3437⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z6148,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1786,(R Z7236 u74 74),Z1786,Z1786⟩,Z2803,Z3752⟩,⟨⟨(R Z825 u72 72),(R Z6898 u70 70),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u8 Z2031 8),(R Z7447 u98 98),(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u57 Z2949 57),Z5115⟩,⟨⟨Z1199,(R (R Z6990 u70 70) u94 94),Z1199,Z1199⟩,⟨Z2365,(R Z7665 u104 104),Z2365,Z2365⟩,Z3257,Z5432⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z5863,(R (R (R Z349 u67 67) u69 69) u72 72),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u27 Z1554 27),(R Z7119 u94 94),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u52 Z2650 52),Z3546⟩,⟨⟨Z685,(R Z6356 u82 82),Z685,Z685⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z7280 u74 74),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,Z2859,Z3816⟩,⟨⟨(R u91 Z967 91),(R Z6917 u70 70),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z2181,(R (R Z7501 u82 82) u94 94),Z2181,Z2181⟩,(R u121 (R u91 Z3040 91) 121),Z5151⟩,⟨⟨(R Z1251 u72 72),(R (R Z7011 u70 70) u104 104),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2389,(R (R Z7707 u94 94) u104 104),Z2389,Z2389⟩,Z3275,Z5505⟩⟩,⟨⟨⟨Z462,(R Z6044 u70 70),Z462,Z462⟩,⟨Z1620,Z7143,Z1620,Z1620⟩,(R u52 Z2668 52),Z3632⟩,⟨⟨Z737,(R (R Z6503 u94 94) u104 104),Z737,Z737⟩,⟨Z1905,(R (R Z7354 u98 98) u104 104),Z1905,Z1905⟩,Z2875,Z3866⟩,⟨⟨Z1106,(R Z6937 u70 70),Z1106,Z1106⟩,⟨(R u108 Z2265 108),(R (R Z7531 u82 82) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3155,Z5222⟩,⟨⟨(R u27 Z1377 27),(R (R Z7039 u74 74) u82 82),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2435,(R Z7767 u98 98),Z2435,Z2435⟩,Z3311,Z5632⟩⟩,⟨⟨⟨(R (R Z587 u4 4) u44 44),(R Z6078 u70 70),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1653 u94 94),(R Z7182 u74 74),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R u101 (R u85 Z2746 85) 101),Z3689⟩,⟨⟨Z773,(R Z6612 u104 104),Z773,Z773⟩,⟨(R u37 Z1961 37),(R Z7424 u98 98),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u57 Z2929 57),Z4953⟩,⟨⟨Z1167,(R (R Z6958 u70 70) u82 82),Z1167,Z1167⟩,⟨(R u101 Z2310 101),(R Z7642 u94 94),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3206 u94 94),Z5345⟩,⟨⟨(R u27 Z1402 27),Z7067,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2467 108),(R Z7817 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3378,Z5724⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),Z5819,(R (R u68 (R Z192 u67 67) 68) u72 72),(R (R u68 (R Z192 u67 67) 68) u72 72)⟩,⟨Z1505,(R Z7093 u82 82),Z1505,Z1505⟩,(R (R (R Z2593 u82 82) u98 98) u116 116),Z3445⟩,⟨⟨Z671,(R (R Z6202 u74 74) u104 104),Z671,Z671⟩,⟨Z1799,(R (R Z7242 u74 74) u94 94),Z1799,Z1799⟩,Z2827,Z3759⟩,⟨⟨(R Z829 u72 72),(R (R Z6902 u70 70) u74 74),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z2112 u73 73) u97 97),(R Z7452 u98 98),(R (R Z2112 u73 73) u97 97),(R (R Z2112 u73 73) u97 97)⟩,(R u121 Z2975 121),Z5119⟩,⟨⟨Z1223,(R (R Z6995 u70 70) u98 98),Z1223,Z1223⟩,⟨Z2374,Z7677,Z2374,Z2374⟩,Z3262,Z5438⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5870,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1570 27),(R Z7125 u94 94),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u52 Z2654 52),Z3579⟩,⟨⟨Z689,(R (R Z6370 u82 82) u104 104),Z689,Z689⟩,⟨(R u37 Z1880 37),(R Z7308 u82 82),(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2863,Z3822⟩,⟨⟨Z989,(R (R Z6922 u70 70) u98 98),Z989,Z989⟩,⟨(R u108 Z2198 108),(R Z7506 u82 82),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u108 Z3090 108),Z5161⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),(R Z7022 u70 70),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2406,(R Z7720 u94 94),Z2406,Z2406⟩,Z3282,Z5582⟩⟩,⟨⟨⟨(R Z481 u2 2),(R Z6056 u70 70),(R Z481 u2 2),(R Z481 u2 2)⟩,⟨Z1625,(R Z7149 u104 104),Z1625,Z1625⟩,Z2700,Z3639⟩,⟨⟨Z752,(R (R Z6537 u98 98) u104 104),Z752,Z752⟩,⟨(R u37 Z1909 37),(R Z7372 u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2879,Z3880⟩,⟨⟨Z1110,(R Z6943 u70 70),Z1110,Z1110⟩,⟨(R u108 Z2272 108),(R (R Z7543 u82 82) u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3172,Z5242⟩,⟨⟨(R u91 Z1381 91),(R (R Z7045 u74 74) u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2443,(R Z7774 u104 104),Z2443,Z2443⟩,Z3315,Z5639⟩⟩,⟨⟨⟨(R u68 Z596 68),(R Z6094 u70 70),(R u68 Z596 68),(R u68 Z596 68)⟩,⟨(R Z1658 u94 94),(R (R Z7194 u74 74) u104 104),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2774,Z3694⟩,⟨⟨Z777,(R Z6628 u104 104),Z777,Z777⟩,⟨(R u37 Z1971 37),Z7429,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2933 121),Z5015⟩,⟨⟨(R u85 Z1178 85),(R (R Z6974 u70 70) u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u101 Z2317 101),(R Z7647 u98 98),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R Z3210 u94 94),Z5361⟩,⟨⟨(R u91 Z1423 91),(R Z7072 u98 98),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u108 Z2474 108),Z3385,Z5739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5750,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z1428 91),Z7079,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R (R Z2537 u81 81) u97 97),Z3415⟩,⟨⟨Z618,(R Z6130 u98 98),Z618,Z618⟩,⟨Z1726,(R (R Z7212 u74 74) u82 82),Z1726,Z1726⟩,Z2779,Z3742⟩,⟨⟨(R u8 Z795 8),(R Z6889 u70 70),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u101 Z1996 101),(R (R Z7436 u94 94) u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2939 121),Z5060⟩,⟨⟨Z1184,(R Z6981 u70 70),Z1184,Z1184⟩,⟨Z2351,Z7654,Z2351,Z2351⟩,Z3234,Z5405⟩⟩,⟨⟨⟨(R Z272 u2 2),Z5848,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨Z1514,(R Z7110 u104 104),Z1514,Z1514⟩,(R Z2641 u116 116),Z3488⟩,⟨⟨Z678,Z6302,Z678,Z678⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R Z7254 u74 74) u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,Z2839,Z3795⟩,⟨⟨Z896,(R (R Z6908 u70 70) u74 74),Z896,Z896⟩,⟨Z2135,(R Z7465 u104 104),Z2135,Z2135⟩,(R u121 Z2981 121),Z5126⟩,⟨⟨Z1234,(R (R Z7001 u70 70) u104 104),Z1234,Z1234⟩,⟨Z2379,(R (R Z7688 u94 94) u98 98),Z2379,Z2379⟩,Z3267,Z5488⟩⟩,⟨⟨⟨(R u8 Z368 8),(R Z6031 u70 70),(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u91 Z1586 91),(R Z7131 u98 98),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u52 Z2660 52),Z3604⟩,⟨⟨(R (R (R Z722 u70 70) u74 74) u94 94),(R Z6462 u104 104),(R (R (R Z722 u70 70) u74 74) u94 94),(R (R (R Z722 u70 70) u74 74) u94 94)⟩,⟨(R u101 Z1889 101),(R Z7335 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2868,Z3841⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R Z6929 u70 70),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z2222,(R (R (R Z7512 u82 82) u94 94) u98 98),Z2222,Z2222⟩,(R u57 Z3112 57),Z5183⟩,⟨⟨Z1321,(R Z7029 u70 70),Z1321,Z1321⟩,⟨Z2427,(R (R Z7742 u98 98) u104 104),Z2427,Z2427⟩,Z3290,Z5603⟩⟩,⟨⟨⟨(R u27 Z531 27),(R (R Z6064 u70 70) u98 98),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1640,Z7162,Z1640,Z1640⟩,(R u101 Z2729 101),Z3649⟩,⟨⟨Z758,(R Z6552 u98 98),Z758,Z758⟩,⟨(R u37 Z1914 37),Z7397,(R u37 Z1914 37),(R u37 Z1914 37)⟩,(R (R Z2906 u104 104) u116 116),Z4239⟩,⟨⟨Z1115,(R (R (R Z6949 u70 70) u82 82) u98 98),Z1115,Z1115⟩,⟨(R u37 Z2278 37),(R (R Z7633 u94 94) u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3186,Z5303⟩,⟨⟨(R u91 Z1388 91),Z7053,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2451,(R Z7805 u104 104),Z2451,Z2451⟩,Z3331,Z5646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5769,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1469 u21 21),(R (R Z7084 u82 82) u94 94),(R Z1469 u21 21),(R Z1469 u21 21)⟩,(R u52 Z2555 52),Z3433⟩,⟨⟨Z643,(R Z6139 u104 104),Z643,Z643⟩,⟨(R Z1736 u2 2),(R (R Z7230 u74 74) u104 104),(R Z1736 u2 2),(R Z1736 u2 2)⟩,Z2794,Z3747⟩,⟨⟨Z807,(R (R Z6893 u70 70) u104 104),Z807,Z807⟩,⟨(R u101 Z2000 101),(R Z7443 u94 94),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 Z2945 121),Z5089⟩,⟨⟨(R u85 Z1189 85),(R (R Z6986 u70 70) u94 94),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2356,(R Z7661 u104 104),Z2356,Z2356⟩,Z3245,Z5412⟩⟩,⟨⟨⟨Z346,Z5857,Z346,Z346⟩,⟨Z1525,Z7116,Z1525,Z1525⟩,Z2646,Z3495⟩,⟨⟨Z682,(R Z6318 u104 104),Z682,Z682⟩,⟨(R u52 Z1821 52),(R (R Z7269 u74 74) u104 104),(R u52 Z1821 52),(R u52 Z1821 52)⟩,Z2856,Z3811⟩,⟨⟨(R Z908 u2 2),(R (R Z6914 u70 70) u74 74),(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u108 Z2155 108),Z7477,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u57 (R u27 Z3015 27) 57),Z5144⟩,⟨⟨Z1242,(R Z7007 u70 70),Z1242,Z1242⟩,⟨Z2383,(R (R Z7697 u94 94) u104 104),Z2383,Z2383⟩,Z3271,Z5496⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z6038 u70 70),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1596 91),(R Z7136 u98 98),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u52 Z2665 52),Z3618⟩,⟨⟨Z728,Z6482,Z728,Z728⟩,⟨(R u101 Z1896 101),(R (R Z7345 u94 94) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u52 Z2872 52),Z3861⟩,⟨⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),(R Z6934 u70 70),(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u108 Z2257 108),(R (R (R Z7523 u82 82) u98 98) u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3143 121),Z5190⟩,⟨⟨(R (R Z1355 u82 82) u94 94),(R Z7036 u70 70),(R (R Z1355 u82 82) u94 94),(R (R Z1355 u82 82) u94 94)⟩,⟨Z2431,(R (R Z7747 u98 98) u104 104),Z2431,Z2431⟩,Z3301,Z5612⟩⟩,⟨⟨⟨Z565,(R (R Z6070 u70 70) u104 104),Z565,Z565⟩,⟨Z1650,(R (R Z7177 u74 74) u94 94),Z1650,Z1650⟩,(R u101 Z2740 101),Z3666⟩,⟨⟨Z765,(R Z6564 u98 98),Z765,Z765⟩,⟨Z1958,(R (R Z7403 u82 82) u104 104),Z1958,Z1958⟩,(R (R Z2911 u104 104) u116 116),Z4717⟩,⟨⟨Z1155,(R (R Z6954 u70 70) u82 82),Z1155,Z1155⟩,⟨(R u37 Z2291 37),(R Z7638 u94 94),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3196,Z5321⟩,⟨⟨Z1394,(R Z7058 u98 98),Z1394,Z1394⟩,⟨(R u108 Z2462 108),(R Z7810 u104 104),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3373,Z5689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z5782,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1496 u94 94),(R Z7089 u82 82),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R (R Z2590 u82 82) u98 98) u116 116),Z3439⟩,⟨⟨(R Z668 u69 69),Z6158,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1787,(R Z7237 u74 74),Z1787,Z1787⟩,Z2804,Z3754⟩,⟨⟨Z826,(R Z6899 u70 70),Z826,Z826⟩,⟨Z2032,(R Z7448 u98 98),Z2032,Z2032⟩,(R u57 Z2951 57),Z5116⟩,⟨⟨Z1201,(R (R Z6991 u70 70) u94 94),Z1201,Z1201⟩,⟨Z2367,(R Z7666 u104 104),Z2367,Z2367⟩,Z3258,Z5433⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5864,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u27 Z1558 27),(R (R Z7120 u94 94) u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u52 Z2651 52),Z3550⟩,⟨⟨Z686,(R (R Z6358 u82 82) u94 94),Z686,Z686⟩,⟨(R u37 Z1873 37),(R Z7292 u74 74),(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R u52 Z2860 52),Z3817⟩,⟨⟨(R u91 Z971 91),(R (R Z6918 u70 70) u82 82),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2188,(R (R Z7502 u82 82) u98 98),Z2188,Z2188⟩,(R u121 (R u91 Z3041 91) 121),Z5152⟩,⟨⟨(R Z1252 u72 72),(R (R Z7013 u70 70) u104 104),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2392,(R (R Z7709 u94 94) u104 104),Z2392,Z2392⟩,Z3276,Z5515⟩⟩,⟨⟨⟨Z471,(R (R Z6046 u70 70) u82 82),Z471,Z471⟩,⟨Z1621,Z7144,Z1621,Z1621⟩,(R u52 Z2670 52),Z3633⟩,⟨⟨Z739,(R (R Z6504 u94 94) u104 104),Z739,Z739⟩,⟨(R u37 Z1906 37),(R Z7359 u98 98),(R u37 Z1906 37),(R u37 Z1906 37)⟩,(R u52 Z2876 52),Z3868⟩,⟨⟨Z1107,(R (R Z6938 u70 70) u104 104),Z1107,Z1107⟩,⟨(R u108 Z2266 108),(R Z7533 u82 82),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3158,Z5239⟩,⟨⟨(R u91 Z1378 91),(R Z7041 u74 74),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2437,(R Z7770 u104 104),Z2437,Z2437⟩,Z3312,Z5633⟩⟩,⟨⟨⟨(R Z588 u44 44),(R Z6080 u70 70),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R Z1654 u94 94),(R Z7190 u74 74),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2753,Z3690⟩,⟨⟨Z774,(R Z6618 u104 104),Z774,Z774⟩,⟨(R u37 Z1962 37),Z7425,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2930 121),Z4960⟩,⟨⟨(R u85 Z1175 85),(R (R Z6971 u70 70) u94 94),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2311 101),(R Z7643 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3207 u94 94),Z5347⟩,⟨⟨(R u27 Z1404 27),(R Z7068 u82 82),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2468 108),Z7836,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3380,Z5732⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5839,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1507,(R Z7094 u82 82),Z1507,Z1507⟩,Z2594,Z3446⟩,⟨⟨Z672,(R (R Z6204 u74 74) u104 104),Z672,Z672⟩,⟨Z1808,(R (R Z7245 u74 74) u94 94),Z1808,Z1808⟩,Z2829,Z3760⟩,⟨⟨(R u1 Z840 1),(R (R (R Z6903 u70 70) u74 74) u82 82),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z2117,(R Z7453 u104 104),Z2117,Z2117⟩,(R u121 Z2976 121),Z5120⟩,⟨⟨Z1228,(R (R Z6996 u70 70) u98 98),Z1228,Z1228⟩,⟨Z2375,Z7679,Z2375,Z2375⟩,Z3263,Z5442⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5871,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u27 Z1572 27),(R Z7126 u94 94),(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R u52 Z2655 52),Z3591⟩,⟨⟨Z690,(R Z6450 u94 94),Z690,Z690⟩,⟨(R u37 Z1881 37),(R (R Z7312 u82 82) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u52 Z2864 52),Z3823⟩,⟨⟨(R u52 Z1002 52),(R Z6923 u70 70),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u108 Z2201 108),(R Z7507 u82 82),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u108 Z3097 108),Z5162⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),(R Z7024 u70 70),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2407,(R Z7726 u94 94),Z2407,Z2407⟩,Z3283,Z5583⟩⟩,⟨⟨⟨(R Z484 u2 2),(R (R Z6058 u70 70) u94 94),(R Z484 u2 2),(R Z484 u2 2)⟩,⟨Z1626,(R Z7150 u104 104),Z1626,Z1626⟩,(R u37 Z2703 37),Z3641⟩,⟨⟨Z753,(R (R Z6538 u98 98) u104 104),Z753,Z753⟩,⟨(R u37 Z1910 37),(R Z7374 u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,Z2887,Z3881⟩,⟨⟨Z1111,(R Z6944 u70 70),Z1111,Z1111⟩,⟨(R u108 Z2273 108),(R (R Z7544 u82 82) u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3173,Z5246⟩,⟨⟨(R u91 Z1383 91),(R Z7048 u74 74),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2444,(R Z7775 u104 104),Z2444,Z2444⟩,Z3316,Z5641⟩⟩,⟨⟨⟨(R u108 (R u68 Z600 68) 108),(R Z6096 u70 70),(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z7196 u74 74),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2775,Z3706⟩,⟨⟨Z784,(R (R Z6884 u70 70) u74 74),Z784,Z784⟩,⟨(R u37 Z1972 37),Z7431,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2934 121),Z5036⟩,⟨⟨Z1180,(R Z6976 u70 70),Z1180,Z1180⟩,⟨(R u101 Z2320 101),(R Z7649 u98 98),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3211,Z5368⟩,⟨⟨(R u91 Z1424 91),Z7073,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2477,Z3393,Z5743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5751,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u91 Z1429 91),Z7080,(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2541,Z3417⟩,⟨⟨Z639,(R Z6132 u98 98),Z639,Z639⟩,⟨Z1733,(R (R Z7227 u74 74) u94 94),Z1733,Z1733⟩,Z2781,Z3743⟩,⟨⟨(R u8 Z797 8),(R (R Z6890 u70 70) u94 94),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u101 Z1997 101),(R Z7438 u94 94),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u121 Z2940 121),Z5069⟩,⟨⟨(R u85 Z1186 85),(R (R (R Z6982 u70 70) u94 94) u98 98),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2353,Z7655,Z2353,Z2353⟩,Z3239,Z5408⟩⟩,⟨⟨⟨Z300,Z5849,Z300,Z300⟩,⟨Z1516,Z7112,Z1516,Z1516⟩,(R Z2642 u116 116),Z3489⟩,⟨⟨Z679,Z6304,Z679,Z679⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z7257 u74 74) u104 104),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,Z2853,Z3799⟩,⟨⟨(R Z904 u2 2),(R (R (R Z6909 u70 70) u74 74) u104 104),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z2137,(R Z7466 u104 104),Z2137,Z2137⟩,(R u121 Z2982 121),Z5127⟩,⟨⟨Z1236,(R Z7003 u70 70),Z1236,Z1236⟩,⟨Z2380,(R (R (R Z7689 u94 94) u98 98) u104 104),Z2380,Z2380⟩,Z3268,Z5489⟩⟩,⟨⟨⟨(R u8 Z369 8),(R Z6032 u70 70),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u91 Z1590 91),(R Z7132 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u52 Z2661 52),Z3613⟩,⟨⟨(R (R (R Z723 u70 70) u74 74) u94 94),(R Z6464 u104 104),(R (R (R Z723 u70 70) u74 74) u94 94),(R (R (R Z723 u70 70) u74 74) u94 94)⟩,⟨(R u101 Z1891 101),Z7337,(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2869,Z3854⟩,⟨⟨(R u85 Z1070 85),(R Z6930 u70 70),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u108 Z2250 108),(R (R (R Z7514 u82 82) u94 94) u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z3132 121),Z5187⟩,⟨⟨Z1324,(R Z7030 u70 70),Z1324,Z1324⟩,⟨Z2428,(R (R Z7743 u98 98) u104 104),Z2428,Z2428⟩,Z3295,Z5604⟩⟩,⟨⟨⟨(R u91 Z544 91),(R Z6065 u70 70),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1641,Z7165,Z1641,Z1641⟩,(R u101 Z2732 101),Z3661⟩,⟨⟨Z759,(R Z6558 u98 98),Z759,Z759⟩,⟨(R u37 Z1915 37),(R Z7399 u82 82),(R u37 Z1915 37),(R u37 Z1915 37)⟩,(R (R Z2908 u104 104) u116 116),Z4367⟩,⟨⟨(R u85 Z1125 85),(R (R Z6950 u70 70) u82 82),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u37 Z2285 37),(R Z7634 u94 94),(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3187,Z5306⟩,⟨⟨(R u91 Z1390 91),(R Z7054 u82 82),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2455,(R Z7806 u104 104),Z2455,Z2455⟩,Z3337,Z5649⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z5770,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨Z1470,(R (R Z7085 u82 82) u98 98),Z1470,Z1470⟩,(R u52 Z2556 52),Z3434⟩,⟨⟨Z647,(R Z6140 u104 104),Z647,Z647⟩,⟨(R Z1737 u2 2),(R Z7232 u74 74),(R Z1737 u2 2),(R Z1737 u2 2)⟩,Z2800,Z3749⟩,⟨⟨Z819,(R Z6895 u70 70),Z819,Z819⟩,⟨(R Z2009 u104 104),(R Z7444 u98 98),(R Z2009 u104 104),(R Z2009 u104 104)⟩,(R u57 Z2947 57),Z5093⟩,⟨⟨(R u85 Z1190 85),(R (R Z6987 u70 70) u94 94),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2361,(R Z7662 u104 104),Z2361,Z2361⟩,Z3246,Z5414⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z5858,(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z347 u67 67) u69 69) u72 72)⟩,⟨Z1526,Z7117,Z1526,Z1526⟩,(R u52 Z2648 52),Z3496⟩,⟨⟨Z683,(R Z6320 u104 104),Z683,Z683⟩,⟨(R u52 Z1824 52),(R (R Z7270 u74 74) u104 104),(R u52 Z1824 52),(R u52 Z1824 52)⟩,Z2857,Z3813⟩,⟨⟨(R Z909 u2 2),(R (R Z6915 u70 70) u74 74),(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R (R Z2168 u74 74) u98 98),Z7478,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 (R u91 Z3029 91) 121),Z5146⟩,⟨⟨Z1245,(R Z7008 u70 70),Z1245,Z1245⟩,⟨Z2385,(R Z7704 u94 94),Z2385,Z2385⟩,Z3273,Z5499⟩⟩,⟨⟨⟨(R u1 Z415 1),(R Z6040 u70 70),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1597 91),(R Z7137 u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u52 Z2666 52),Z3619⟩,⟨⟨Z731,(R (R Z6501 u94 94) u104 104),Z731,Z731⟩,⟨(R u101 Z1901 101),(R Z7347 u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2873,Z3863⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),(R (R Z6935 u70 70) u94 94),(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u108 Z2260 108),(R (R Z7525 u82 82) u98 98),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3144 121),Z5192⟩,⟨⟨(R (R (R Z1358 u74 74) u82 82) u94 94),(R Z7037 u74 74),(R (R (R Z1358 u74 74) u82 82) u94 94),(R (R (R Z1358 u74 74) u82 82) u94 94)⟩,⟨Z2432,(R Z7760 u98 98),Z2432,Z2432⟩,Z3303,Z5619⟩⟩,⟨⟨⟨Z566,(R (R Z6071 u70 70) u104 104),Z566,Z566⟩,⟨Z1651,(R (R Z7178 u74 74) u98 98),Z1651,Z1651⟩,(R u101 (R u85 Z2742 85) 101),Z3668⟩,⟨⟨Z771,(R Z6570 u104 104),Z771,Z771⟩,⟨(R u37 Z1959 37),(R Z7408 u82 82),(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u57 Z2917 57),Z4911⟩,⟨⟨Z1157,(R (R Z6956 u70 70) u82 82),Z1157,Z1157⟩,⟨(R u101 Z2304 101),(R Z7640 u94 94),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3198,Z5340⟩,⟨⟨(R u27 Z1397 27),(R Z7060 u104 104),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2464,(R Z7811 u104 104),Z2464,Z2464⟩,Z3375,Z5711⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z5785,(R u68 (R u66 Z183 66) 68),(R u68 (R u66 Z183 66) 68)⟩,⟨Z1501,(R Z7090 u82 82),Z1501,Z1501⟩,(R (R (R Z2591 u82 82) u98 98) u116 116),Z3441⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6186 u74 74),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1788,(R (R (R Z7238 u74 74) u94 94) u98 98),Z1788,Z1788⟩,Z2806,Z3756⟩,⟨⟨(R Z827 u72 72),(R Z6900 u70 70),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u57 Z2067 57),(R Z7450 u98 98),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 Z2956 57),Z5117⟩,⟨⟨(R u8 Z1207 8),(R (R Z6992 u70 70) u98 98),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2368,Z7673,Z2368,Z2368⟩,Z3259,Z5436⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5865,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u27 Z1559 27),(R Z7122 u94 94),(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u52 Z2652 52),Z3564⟩,⟨⟨Z687,(R (R Z6362 u82 82) u98 98),Z687,Z687⟩,⟨(R u37 Z1876 37),Z7295,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2861,Z3818⟩,⟨⟨(R u91 Z980 91),(R Z6920 u70 70),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z2193 u44 44),(R Z7503 u82 82),(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3052,Z5153⟩,⟨⟨(R Z1253 u72 72),(R (R Z7014 u70 70) u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2403,(R (R Z7710 u94 94) u104 104),Z2403,Z2403⟩,Z3277,Z5568⟩⟩,⟨⟨⟨Z475,(R (R Z6048 u70 70) u82 82),Z475,Z475⟩,⟨Z1622,(R Z7146 u104 104),Z1622,Z1622⟩,(R u52 Z2672 52),Z3635⟩,⟨⟨Z749,(R Z6534 u98 98),Z749,Z749⟩,⟨(R u37 Z1907 37),(R Z7362 u104 104),(R u37 Z1907 37),(R u37 Z1907 37)⟩,(R u52 Z2877 52),Z3874⟩,⟨⟨Z1108,(R Z6940 u70 70),Z1108,Z1108⟩,⟨(R u108 Z2268 108),(R (R Z7540 u82 82) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3166,Z5240⟩,⟨⟨(R u91 Z1379 91),(R (R Z7042 u74 74) u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2438,(R Z7771 u104 104),Z2438,Z2438⟩,Z3313,Z5634⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),(R Z6082 u70 70),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R Z1655 u94 94),(R (R Z7191 u74 74) u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2755,Z3691⟩,⟨⟨Z775,(R Z6622 u104 104),Z775,Z775⟩,⟨(R u37 Z1969 37),(R Z7426 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2931 121),Z4986⟩,⟨⟨(R u85 Z1176 85),(R (R Z6972 u70 70) u98 98),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u101 Z2313 101),(R (R Z7644 u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3208 u94 94),Z5350⟩,⟨⟨(R u91 Z1421 91),Z7070,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2471,Z7848,Z2471,Z2471⟩,Z3382,Z5734⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5841,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1511,(R Z7107 u94 94),Z1511,Z1511⟩,(R u52 Z2600 52),Z3447⟩,⟨⟨Z674,Z6246,Z674,Z674⟩,⟨(R Z1812 u97 97),(R (R Z7247 u74 74) u94 94),(R Z1812 u97 97),(R Z1812 u97 97)⟩,Z2830,Z3762⟩,⟨⟨Z884,(R (R Z6905 u70 70) u74 74),Z884,Z884⟩,⟨Z2124,Z7459,Z2124,Z2124⟩,(R u121 Z2977 121),Z5122⟩,⟨⟨Z1229,(R (R Z6998 u70 70) u98 98),Z1229,Z1229⟩,⟨Z2376,Z7680,Z2376,Z2376⟩,Z3264,Z5458⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5872,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1580 91),(R Z7127 u94 94),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u52 Z2656 52),Z3599⟩,⟨⟨Z691,(R Z6454 u98 98),Z691,Z691⟩,⟨(R u37 Z1883 37),(R Z7332 u94 94),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u52 Z2865 52),Z3824⟩,⟨⟨(R Z1010 u4 4),(R (R Z6924 u70 70) u104 104),(R Z1010 u4 4),(R Z1010 u4 4)⟩,⟨(R u108 Z2203 108),(R Z7509 u82 82),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3100 u116 116),Z5163⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z7025 u70 70),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2408,(R (R Z7733 u98 98) u104 104),Z2408,Z2408⟩,Z3285,Z5594⟩⟩,⟨⟨⟨(R Z485 u2 2),(R (R Z6061 u70 70) u98 98),(R Z485 u2 2),(R Z485 u2 2)⟩,⟨Z1629,(R Z7151 u104 104),Z1629,Z1629⟩,(R u37 Z2706 37),Z3642⟩,⟨⟨Z754,(R (R Z6539 u98 98) u104 104),Z754,Z754⟩,⟨(R u37 Z1911 37),(R Z7375 u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,Z2889,Z3888⟩,⟨⟨Z1112,(R Z6945 u70 70),Z1112,Z1112⟩,⟨(R u108 Z2274 108),(R (R Z7545 u82 82) u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3174,Z5264⟩,⟨⟨(R u91 Z1384 91),(R Z7050 u74 74),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2445,Z7782,Z2445,Z2445⟩,Z3317,Z5642⟩⟩,⟨⟨⟨(R u68 Z608 68),Z6110,(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z7199 u74 74),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2776,Z3710⟩,⟨⟨(R u8 Z785 8),(R Z6885 u70 70),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 Z1973 37),Z7432,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2935 121),Z5038⟩,⟨⟨Z1181,(R Z6977 u70 70),Z1181,Z1181⟩,⟨Z2329,(R Z7650 u98 98),Z2329,Z2329⟩,Z3219,Z5371⟩,⟨⟨(R u91 Z1425 91),(R Z7074 u104 104),(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u108 Z2480 108),Z3394,Z5747⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5752,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1446,Z7081,Z1446,Z1446⟩,(R u52 Z2553 52),Z3418⟩,⟨⟨Z640,(R Z6137 u104 104),Z640,Z640⟩,⟨(R Z1734 u2 2),(R (R Z7228 u74 74) u98 98),(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z2790,Z3745⟩,⟨⟨Z804,(R (R Z6891 u70 70) u98 98),Z804,Z804⟩,⟨(R u101 Z1998 101),(R Z7441 u94 94),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2942 121),Z5075⟩,⟨⟨(R u85 Z1187 85),(R (R Z6983 u70 70) u94 94),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2354,Z7657,Z2354,Z2354⟩,Z3240,Z5409⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5853,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1518,Z7113,Z1518,Z1518⟩,(R Z2644 u116 116),Z3491⟩,⟨⟨Z680,(R Z6310 u98 98),Z680,Z680⟩,⟨Z1818,(R (R Z7266 u74 74) u104 104),Z1818,Z1818⟩,Z2854,Z3800⟩,⟨⟨(R Z906 u2 2),(R (R Z6911 u70 70) u74 74),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R Z2138 u44 44),(R Z7467 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u57 (R u27 Z3003 27) 57),Z5136⟩,⟨⟨Z1238,(R Z7004 u70 70),Z1238,Z1238⟩,⟨Z2381,(R (R Z7694 u94 94) u98 98),Z2381,Z2381⟩,Z3269,Z5494⟩⟩,⟨⟨⟨(R u8 Z373 8),(R (R Z6033 u70 70) u74 74),(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1591 91),(R Z7134 u98 98),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u52 Z2662 52),Z3615⟩,⟨⟨Z724,Z6472,Z724,Z724⟩,⟨(R u101 Z1892 101),Z7338,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u52 Z2870 52),Z3859⟩,⟨⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z6931 u70 70),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u108 Z2251 108),(R (R Z7519 u82 82) u94 94),(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 Z3138 121),Z5188⟩,⟨⟨Z1331,(R Z7034 u70 70),Z1331,Z1331⟩,⟨Z2429,(R (R Z7745 u98 98) u104 104),Z2429,Z2429⟩,Z3297,Z5607⟩⟩,⟨⟨⟨(R u91 Z557 91),(R Z6066 u70 70),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1642,Z7166,Z1642,Z1642⟩,(R u101 Z2734 101),Z3663⟩,⟨⟨Z760,(R Z6560 u98 98),Z760,Z760⟩,⟨(R u101 Z1939 101),(R (R Z7400 u82 82) u94 94),(R u101 Z1939 101),(R u101 Z1939 101)⟩,(R Z2909 u104 104),Z4539⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u94 94),(R (R (R Z6951 u70 70) u82 82) u104 104),(R (R (R Z1147 u70 70) u82 82) u94 94),(R (R (R Z1147 u70 70) u82 82) u94 94)⟩,⟨(R u37 Z2287 37),(R (R Z7635 u94 94) u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3192,Z5308⟩,⟨⟨(R u91 Z1392 91),Z7056,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2458 u44 44),(R Z7807 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3339,Z5659⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5775,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1487 85),(R Z7086 u82 82),(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u52 Z2557 52),Z3436⟩,⟨⟨Z660,Z6146,Z660,Z660⟩,⟨Z1765,(R Z7233 u74 74),Z1765,Z1765⟩,Z2802,Z3750⟩,⟨⟨(R Z824 u72 72),(R Z6896 u70 70),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u8 Z2029 8),(R (R Z7445 u98 98) u104 104),(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u57 Z2948 57),Z5096⟩,⟨⟨Z1193,(R (R Z6989 u70 70) u94 94),Z1193,Z1193⟩,⟨Z2362,(R Z7664 u104 104),Z2362,Z2362⟩,Z3251,Z5425⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z5859,(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z348 u67 67) u69 69) u72 72)⟩,⟨Z1553,(R (R Z7118 u94 94) u98 98),Z1553,Z1553⟩,(R u52 Z2649 52),Z3512⟩,⟨⟨Z684,(R Z6354 u82 82),Z684,Z684⟩,⟨(R u52 Z1830 52),(R (R Z7271 u74 74) u104 104),(R u52 Z1830 52),(R u52 Z1830 52)⟩,Z2858,Z3814⟩,⟨⟨(R u27 Z954 27),(R (R Z6916 u70 70) u74 74),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z2170,Z7482,Z2170,Z2170⟩,(R u121 (R u91 Z3038 91) 121),Z5147⟩,⟨⟨(R Z1250 u72 72),(R (R Z7010 u70 70) u104 104),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2388,(R (R Z7706 u94 94) u104 104),Z2388,Z2388⟩,Z3274,Z5504⟩⟩,⟨⟨⟨(R u1 Z417 1),(R Z6042 u70 70),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1598 91),Z7139,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u52 Z2667 52),Z3620⟩,⟨⟨Z733,(R (R Z6502 u94 94) u104 104),Z733,Z733⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z7352 u94 94),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,Z2874,Z3864⟩,⟨⟨Z1095,(R (R Z6936 u70 70) u98 98),Z1095,Z1095⟩,⟨(R u108 Z2263 108),(R (R Z7528 u82 82) u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3150 121),Z5209⟩,⟨⟨(R u27 Z1365 27),(R Z7038 u74 74),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2433,(R Z7761 u98 98),Z2433,Z2433⟩,Z3308,Z5626⟩⟩,⟨⟨⟨Z577,(R (R Z6072 u70 70) u104 104),Z577,Z577⟩,⟨Z1652,(R (R Z7180 u74 74) u104 104),Z1652,Z1652⟩,(R u101 (R u85 Z2745 85) 101),Z3670⟩,⟨⟨Z772,(R Z6606 u104 104),Z772,Z772⟩,⟨(R u37 Z1960 37),(R Z7423 u94 94),(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R u57 Z2924 57),Z4917⟩,⟨⟨Z1158,(R (R Z6957 u70 70) u82 82),Z1158,Z1158⟩,⟨(R u101 Z2307 101),(R Z7641 u94 94),(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3201,Z5341⟩,⟨⟨(R u27 Z1400 27),Z7062,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2465,(R Z7815 u104 104),Z2465,Z2465⟩,Z3376,Z5712⟩⟩⟩,⟨⟨⟨⟨(R u68 Z187 68),Z5813,(R u68 Z187 68),(R u68 Z187 68)⟩,⟨Z1504,(R Z7092 u82 82),Z1504,Z1504⟩,(R (R Z2592 u82 82) u98 98),Z3443⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6194 u74 74) u98 98),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1791,(R (R (R Z7240 u74 74) u94 94) u104 104),Z1791,Z1791⟩,Z2824,Z3758⟩,⟨⟨(R Z828 u72 72),(R (R Z6901 u70 70) u74 74),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z2086,(R Z7451 u98 98),Z2086,Z2086⟩,(R u121 Z2973 121),Z5118⟩,⟨⟨(R u8 Z1213 8),(R (R (R Z6993 u70 70) u98 98) u104 104),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2371,Z7676,Z2371,Z2371⟩,Z3260,Z5437⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5869,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1560 27),(R Z7123 u94 94),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u52 Z2653 52),Z3574⟩,⟨⟨Z688,(R (R Z6364 u82 82) u98 98),Z688,Z688⟩,⟨(R u37 Z1879 37),(R Z7299 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2862,Z3820⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R (R Z6921 u70 70) u94 94),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u108 Z2197 108),(R (R Z7504 u82 82) u104 104),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R Z3075 u44 44),Z5159⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z7015 u70 70) u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2404,(R (R Z7711 u94 94) u104 104),Z2404,Z2404⟩,Z3279,Z5580⟩⟩,⟨⟨⟨(R Z480 u2 2),(R Z6054 u70 70),(R Z480 u2 2),(R Z480 u2 2)⟩,⟨Z1624,(R Z7147 u104 104),Z1624,Z1624⟩,(R u52 Z2673 52),Z3637⟩,⟨⟨Z751,(R Z6536 u98 98),Z751,Z751⟩,⟨(R u37 Z1908 37),(R Z7371 u104 104),(R u37 Z1908 37),(R u37 Z1908 37)⟩,(R u52 Z2878 52),Z3875⟩,⟨⟨Z1109,(R Z6941 u70 70),Z1109,Z1109⟩,⟨(R u108 Z2271 108),(R (R Z7541 u82 82) u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3167,Z5241⟩,⟨⟨(R u91 Z1380 91),(R (R Z7043 u74 74) u98 98),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2439,(R Z7773 u104 104),Z2439,Z2439⟩,Z3314,Z5638⟩⟩,⟨⟨⟨(R (R Z591 u4 4) u44 44),(R Z6090 u70 70),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R Z1656 u94 94),(R (R Z7192 u74 74) u98 98),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2758,Z3692⟩,⟨⟨Z776,(R Z6626 u104 104),Z776,Z776⟩,⟨(R u37 Z1970 37),Z7428,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2932 121),Z5011⟩,⟨⟨(R u85 Z1177 85),(R Z6973 u70 70),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u101 Z2316 101),(R Z7646 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3209 u94 94),Z5352⟩,⟨⟨(R u91 Z1422 91),(R Z7071 u94 94),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u108 Z2473 108),Z3384,Z5737⟩⟩⟩,⟨⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z5842,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1512,(R Z7108 u98 98),Z1512,Z1512⟩,Z2632,Z3449⟩,⟨⟨Z676,(R Z6254 u98 98),Z676,Z676⟩,⟨(R (R Z1813 u67 67) u97 97),(R (R (R Z7249 u74 74) u98 98) u104 104),(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,Z2831,Z3763⟩,⟨⟨Z888,(R (R (R Z6906 u70 70) u74 74) u94 94),Z888,Z888⟩,⟨Z2126,(R Z7462 u104 104),Z2126,Z2126⟩,(R u121 Z2978 121),Z5123⟩,⟨⟨Z1231,(R (R Z6999 u70 70) u98 98),Z1231,Z1231⟩,⟨Z2377,Z7681,Z2377,Z2377⟩,Z3265,Z5463⟩⟩,⟨⟨⟨(R u8 Z363 8),(R Z6029 u70 70),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1584 91),(R Z7128 u98 98),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u52 Z2657 52),Z3602⟩,⟨⟨Z701,(R Z6456 u98 98),Z701,Z701⟩,⟨(R u37 Z1885 37),(R Z7333 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u52 Z2866 52),Z3830⟩,⟨⟨(R u68 Z1021 68),(R Z6926 u70 70),(R u68 Z1021 68),(R u68 Z1021 68)⟩,⟨(R u108 Z2205 108),(R Z7510 u82 82),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3105,Z5168⟩,⟨⟨Z1318,(R Z7026 u70 70),Z1318,Z1318⟩,⟨Z2418,(R Z7738 u98 98),Z2418,Z2418⟩,Z3288,Z5597⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z6062 u70 70) u98 98),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1630,Z7158,Z1630,Z1630⟩,(R u37 Z2712 37),Z3644⟩,⟨⟨Z755,(R (R Z6540 u98 98) u104 104),Z755,Z755⟩,⟨(R u37 Z1912 37),(R Z7376 u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,Z2894,Z3890⟩,⟨⟨Z1113,(R (R Z6947 u70 70) u82 82),Z1113,Z1113⟩,⟨(R u108 Z2275 108),(R Z7554 u82 82),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3178,Z5272⟩,⟨⟨(R u91 Z1385 91),(R Z7051 u74 74),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2449,Z7789,Z2449,Z2449⟩,Z3321,Z5644⟩⟩,⟨⟨⟨(R u108 (R u68 Z609 68) 108),Z6122,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z7203 u74 74) u82 82),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2777,Z3716⟩,⟨⟨(R u8 Z786 8),(R Z6886 u70 70),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u37 Z1974 37),Z7433,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z2937 121),Z5047⟩,⟨⟨Z1182,(R Z6979 u70 70),Z1182,Z1182⟩,⟨Z2341,(R Z7651 u98 98),Z2341,Z2341⟩,Z3225,Z5403⟩,⟨⟨(R u91 Z1426 91),Z7076,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R Z2485 u104 104),Z3412,Z5748⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23394 ok23394)
