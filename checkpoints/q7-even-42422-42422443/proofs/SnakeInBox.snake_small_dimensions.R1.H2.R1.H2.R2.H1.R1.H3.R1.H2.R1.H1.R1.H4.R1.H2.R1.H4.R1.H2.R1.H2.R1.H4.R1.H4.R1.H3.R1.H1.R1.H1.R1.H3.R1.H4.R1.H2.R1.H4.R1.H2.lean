import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1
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
private def s31046 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277145) (lf 9445579730438756728864) (lf 57349)) (node (lf 828755251310133384) (lf 9298167906335885885470) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 806229005224329230) (lf 14966972559) (lf 14966972559)) (node (lf 1974385) (lf 891790800940285964) (lf 1974385) (lf 1974385))) (node (node (lf 1171593) (lf 1144021517937393688) (lf 1153030368875511868) (lf 1171593)) (node (lf 1482931) (lf 8486313017503677579310) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 108863664947232) (lf 6376087579) (lf 6376087579)) (node (lf 2039929) (lf 1062958373106712588) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 1035935129564659776) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107355) (lf 9150548936441364922432) (lf 12685107355) (lf 12685107355)) (node (lf 123710025212065) (lf 130855172161587) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358887647) (lf 1062958373240930318) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677910169) (lf 8855247886883911794712) (lf 106113677910169) (lf 106113677910169)) (node (lf 70922862567473) (lf 81372987678740) (lf 70922862567473) (lf 70922862567473)) (node (lf 1117020816129425576) (lf 999883788799164442) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244301) (lf 891800697484607514) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106501) (lf 3244397) (lf 1071984265401319456) (lf 106501)) (node (lf 26941055082509) (lf 9150368779262130241576) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 1153019920428040206) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1153054011731837160) (lf 8781316788803793485836) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801155093) (lf 1026927928699289640) (lf 1071977670881689692) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 8855446057362144362542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12839492374438441861204) (lf 1153009474127421472) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980599019) (lf 9445804899425009385484) (lf 16980599019) (lf 16980599019))) (node (node (lf 2214764557) (lf 1080981571400237142) (lf 2214764557) (lf 2214764557)) (node (lf 4362575925) (lf 8855401042256591503444) (lf 4362575925) (lf 4362575925)) (node (lf 15504007331) (lf 1112519965682810988) (lf 15504007331) (lf 15504007331)) (node (lf 70927023808577) (lf 9445804900524521013262) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 1351717) (lf 8265105198911463276568) (lf 1351717) (lf 1351717)) (node (lf 9445602264933595545760) (lf 16577003568) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 68726792478821) (lf 846766899026427940) (lf 68726792478821) (lf 68726792478821)) (node (lf 3211553) (lf 1062934181702926362) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 127556637720612) (lf 13355786375)) (node (lf 130303739076749) (lf 8265096200508301541416) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609976533143) (lf 1062930883168067604) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 8117288045344570212364) (lf 1859795) (lf 1859795))) (node (node (lf 2080579607) (lf 878300895061114926) (lf 2080579607) (lf 2080579607)) (node (lf 1564839) (lf 8265105214304626065460) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 1071955128611618852) (lf 69825364451359) (lf 69825364451359)) (node (lf 114852675792889672658288700) (lf 8781343811501069385742) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 34636831121423) (lf 1135033563021803622) (lf 34636831121423) (lf 34636831121423)) (node (lf 139101174472877) (lf 9150593984532266614870) (lf 139101174472877) (lf 139101174472877)) (node (lf 1062977070778040484) (lf 1152998479548645388) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 116061638510494949099438144) (lf 1044923084412551188) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 125906229436549) (lf 8264925058224903012382) (lf 125906229436549) (lf 125906229436549)) (node (lf 876623) (lf 15570722952) (lf 876623) (lf 876623)) (node (lf 132507057627309) (lf 108864268730428) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424565) (lf 1044956070164529178) (lf 3424565) (lf 3424565)))) (node (node (node (lf 122891) (lf 3473791) (lf 130855172161584) (lf 122891)) (node (lf 62125695688749) (lf 8855301941074556616748) (lf 62125695688749) (lf 62125695688749)) (node (lf 794709) (lf 999897533902471194) (lf 794709) (lf 794709)) (node (lf 16712114389) (lf 990868890009862156) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929301) (lf 1080971125033140276) (lf 88520954929301) (lf 88520954929301)) (node (lf 8120639513) (lf 9150548933142830039098) (lf 8120639513) (lf 8120639513)) (node (lf 8265145767599913156766) (lf 140754065293360) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 139104664527069) (lf 8707601871202370748430) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122608365592719) (lf 9297870665461944008728) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 9298276037806919712880) (lf 4228243487) (lf 4228243487)) (node (lf 9076870068535266394278) (lf 738671711876317204) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141303956250817) (lf 990900779605524500) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11745419399) (lf 7896071241543333707806) (lf 11745419399) (lf 11745419399)) (node (lf 1679501) (lf 806234502648332300) (lf 1679501) (lf 1679501)) (node (lf 110621361578709332299202606) (lf 1071977666720940124) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3375425) (lf 8707601881097975398432) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3277151) (lf 1062958374448889888) (lf 1204357)) (node (lf 12550774947) (lf 9150666011339979096094) (lf 12550774947) (lf 12550774947)) (node (lf 1974479) (lf 806234502782550030) (lf 1974479) (lf 1974479)) (node (lf 70926084186161) (lf 8707502790911056789516) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1319049) (lf 1008913529518686238) (lf 8781641074365243818044) (lf 1319049)) (node (lf 1482805) (lf 7822257252446690033710) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 990890335050367008) (lf 14832853147) (lf 14832853147)) (node (lf 141303956185273) (lf 1044956069225005068) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 119859250946194) (lf 1144021520621748288) (lf 119859250946194) (lf 119859250946194)) (node (lf 16845856923) (lf 9150593972437638709312) (lf 16845856923) (lf 16845856923)) (node (lf 17248821469) (lf 135805257089116) (lf 17248821469) (lf 17248821469)) (node (lf 9445881521099734106334) (lf 8707854072781503954958) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454623) (lf 8264979098121896673304) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268288241712) (lf 84671523119130) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7449976939) (lf 1153006176130039834) (lf 7449976939) (lf 7449976939)) (node (lf 3162383) (lf 8707583863400931000346) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3162479) (lf 9445804910420125663264) (lf 10000343173)) (node (lf 59926672416781) (lf 9150395800859894513704) (lf 59926672416781) (lf 59926672416781)) (node (lf 6241820693) (lf 720657312225951764) (lf 6241820693) (lf 6241820693)) (node (lf 111830139851395718072385586) (lf 693631311650439180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 117110136283283) (lf 1144021519011135528) (lf 130857454583918) (lf 117110136283283)) (node (lf 516153) (lf 9298239972726016966702) (lf 516153) (lf 516153)) (node (lf 139103322218701) (lf 846766897885577252) (lf 139103322218701) (lf 139103322218701)) (node (lf 17114816731) (lf 6936642382528994508814) (lf 17114816731) (lf 17114816731))) (node (node (lf 6241394701) (lf 1026943873429831776) (lf 6241394701) (lf 6241394701)) (node (lf 68723570810925) (lf 9298167936022699835476) (lf 68723570810925) (lf 68723570810925)) (node (lf 7852630117) (lf 666609719791747084) (lf 7852630117) (lf 7852630117)) (node (lf 70926889590897) (lf 891797398547021844) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 55528894341157) (lf 8855446045267516456984) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 13289021576) (lf 1630403) (lf 1630403)) (node (lf 68726792429613) (lf 127554355789860) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375401) (lf 8117414153830718210074) (lf 3375401) (lf 3375401)))) (node (node (node (lf 13355901063) (lf 3473785) (lf 9445723847825856102436) (lf 13355901063)) (node (lf 26941189316623) (lf 9371900844932887904296) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108007568553853078) (lf 1153002877057654804) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2007157) (lf 8781370831999322030092) (lf 2007157) (lf 2007157))) (node (node (lf 10671562903) (lf 1008913530592428078) (lf 10671562903) (lf 10671562903)) (node (lf 2023591) (lf 8265006138411358617658) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 13287972912) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224768237) (lf 6936696425724523053070) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52228882882575) (lf 1135043458626453624) (lf 52228882882575) (lf 52228882882575)) (node (lf 1135012671898730676) (lf 9150612004428334268512) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892455) (lf 738668413341433870) (lf 1892455) (lf 1892455)) (node (lf 141304359002337) (lf 738671705970737172) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8412526037914533249156) (lf 7084360459103108497438) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679555) (lf 129754385678444) (lf 1679555) (lf 1679555)) (node (lf 8855504637150434525356) (lf 1062952875280138300) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359031) (lf 1044957169676173338) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11610988677) (lf 878288798956634136) (lf 1062970465587003440) (lf 11610988677)) (node (lf 35737416605737) (lf 8486457131592242069548) (lf 35737416605737) (lf 35737416605737)) (node (lf 696345) (lf 1112518860668239898) (lf 696345) (lf 696345)) (node (lf 16980549813) (lf 1071933684510490636) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349909) (lf 878307492936286266) (lf 101715631349909) (lf 101715631349909)) (node (lf 16711622837) (lf 9298167921729048674362) (lf 16711622837) (lf 16711622837)) (node (lf 6510338141) (lf 999902477677985843) (lf 6510338141) (lf 6510338141)) (node (lf 9445872513900345131196) (lf 999877188910448654) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8191210140627843104910) (lf 8486258962213521129496) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575599) (lf 16577003571) (lf 12953575599) (lf 12953575599)) (node (lf 136904835916005) (lf 990873291009523732) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506747171700928) (lf 1153030366191157268) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 1384489) (lf 9150449838557864919070) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 846775145632071692) (lf 1695823) (lf 1695823)) (node (lf 132507192058031) (lf 1071978766232567902) (lf 132507192058031) (lf 132507192058031)) (node (lf 3547567) (lf 990879885126139936) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 1044956070567182368) (lf 1335431)) (node (lf 15772115107) (lf 9372080983420424912926) (lf 15772115107) (lf 15772115107)) (node (lf 131956429406412) (lf 846775145766289422) (lf 131956429406412) (lf 131956429406412)) (node (lf 16175194349) (lf 5903624713299868942348) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161191059) (lf 1135014319085289502) (lf 1062977068025610300) (lf 14161191059)) (node (lf 103916265447589) (lf 9150422825756193669166) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569883) (lf 127555362619424) (lf 14698569883) (lf 14698569883)) (node (lf 1121531563521933496) (lf 1044957168736649228) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 4093911067) (lf 1035944475614822484) (lf 4093911067) (lf 4093911067)) (node (lf 35738222026797) (lf 9371981922920320254016) (lf 35738222026797) (lf 35738222026797)) (node (lf 1153045214564941984) (lf 1062971569863491678) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9408965512754617893054) (lf 8707863079980758712334) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15101075617) (lf 9297996766251510611992) (lf 15101075617) (lf 15101075617)) (node (lf 141300197744829) (lf 87970058002464) (lf 141300197744829) (lf 141300197744829)) (node (lf 16846266603) (lf 108862389682208) (lf 16846266603) (lf 16846266603)) (node (lf 3293455) (lf 6936714446720102334490) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074183301) (lf 3309935) (lf 127554355068964) (lf 11074183301)) (node (lf 12684992677) (lf 8264979106917989695528) (lf 12684992677) (lf 12684992677)) (node (lf 120960574963860) (lf 98416223191060) (lf 120960574963860) (lf 120960574963860)) (node (lf 2007251) (lf 1044919785340747788) (lf 2007251) (lf 2007251))) (node (node (lf 117110136283269) (lf 954870334929666092) (lf 1153049062720667740) (lf 117110136283269)) (node (lf 1515699) (lf 8264979113515059462196) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520908) (lf 999889283538378788) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9372081034554964132026) (lf 8707529813608332689422) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 6241624085) (lf 1135030264486920288) (lf 6241624085) (lf 6241624085)) (node (lf 106115557187765) (lf 9298194957620464107604) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108474425509) (lf 76974941143052) (lf 128108474425509) (lf 128108474425509)) (node (lf 70926889525313) (lf 8781343814799604269076) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 95119098552483) (lf 9298239960631389061144) (lf 95119098552483) (lf 95119098552483)) (node (lf 178127595274244) (lf 120958292656220) (lf 178127595274244) (lf 178127595274244)) (node (lf 13429788191944845590572) (lf 103363220308016) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3522857) (lf 8781496940485470027802) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11342520455) (lf 3375485) (lf 1153049058962571300) (lf 11342520455)) (node (lf 16040452263) (lf 9298185926231953539112) (lf 16040452263) (lf 16040452263)) (node (lf 8120885333) (lf 738675004706947098) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 891802895568371724) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 1116999921649516590) (lf 14429642899) (lf 14429642899)) (node (lf 4362543157) (lf 9150449853951027707962) (lf 4362543157) (lf 4362543157)) (node (lf 123710025162911) (lf 15569674288) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180221) (lf 1044923084009897998) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 88521357615247) (lf 6641539518842936737816) (lf 88521357615247) (lf 88521357615247)) (node (lf 1564735) (lf 9372026976508780085344) (lf 1564735) (lf 1564735)) (node (lf 128108608643271) (lf 990869992474640398) (lf 128108608643271) (lf 128108608643271)) (node (lf 141304358969537) (lf 846758097833033748) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 3154452519) (lf 9297969747952281223198) (lf 3154452519) (lf 3154452519)) (node (lf 1794255) (lf 140749501956224) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 122059079352414) (lf 1957999) (lf 1957999)) (node (lf 3522871) (lf 8781713113267584204826) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9961448981879698046982) (lf 878307490654584856) (lf 129757942218800) (lf 9961448981879698046982)) (node (lf 11216124826914795126824) (lf 8412724198492798189612) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967193) (lf 738678307805233184) (lf 8120967193) (lf 8120967193)) (node (lf 991351) (lf 8191201122429109239820) (lf 991351) (lf 991351))) (node (node (lf 720660063086346376) (lf 1080971125435793466) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12416524441) (lf 9298276008120105762874) (lf 12416524441) (lf 12416524441)) (node (lf 6510338081) (lf 1071960072789655603) (lf 6510338081) (lf 6510338081)) (node (lf 9445872510601273245884) (lf 891816089842319374) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 4362346527) (lf 9150359763266782461976) (lf 4362346527) (lf 4362346527)) (node (lf 12819325087) (lf 135804450734131) (lf 12819325087) (lf 12819325087)) (node (lf 136904835915945) (lf 1071938084302340116) (lf 136904835915945) (lf 136904835915945)) (node (lf 9482761497348356702400) (lf 9445723839029763080212) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1333096279248805926) (lf 8855392005370522796062) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1695943) (lf 999897532962947084) (lf 1695943) (lf 1695943)) (node (lf 131407411994799) (lf 140753058726016) (lf 131407411994799) (lf 131407411994799)) (node (lf 3293509) (lf 1071944679626768416) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1597603) (lf 3457383) (lf 1044957170078826528) (lf 1597603)) (node (lf 128655344107682) (lf 6862972514117985091624) (lf 128655344107682) (lf 128655344107682)) (node (lf 14295916691) (lf 999897533097164814) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347177) (lf 891794099475218444) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 7748434236364146507923) (lf 878300894658461736) (lf 9445804925813288452156) (lf 7748434236364146507923)) (node (lf 103915996881045) (lf 9298023799943902789678) (lf 103915996881045) (lf 103915996881045)) (node (lf 8389369947) (lf 1112518861070893088) (lf 8389369947) (lf 8389369947)) (node (lf 8389615723) (lf 1071984264059142156) (lf 8389615723) (lf 8389615723))) (node (node (lf 6241345557) (lf 1144030866671910996) (lf 6241345557) (lf 6241345557)) (node (lf 68723570860085) (lf 9298276011418640646208) (lf 68723570860085) (lf 68723570860085)) (node (lf 15504023779) (lf 140753058660403) (lf 15504023779) (lf 15504023779)) (node (lf 70927023841377) (lf 1071984264193359886) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 15235063971) (lf 7896161310237346398232) (lf 15235063971) (lf 15235063971)) (node (lf 141300197728417) (lf 90169081258020) (lf 141300197728417) (lf 141300197728417)) (node (lf 1958123) (lf 1062937482117349408) (lf 1958123) (lf 1958123)) (node (lf 3490077) (lf 846761396367917082) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 8117414159328276348964) (lf 2617368583)) (node (lf 15906349229) (lf 8265006128515753967656) (lf 15906349229) (lf 15906349229)) (node (lf 134155184283796) (lf 108861583679508) (lf 134155184283796) (lf 134155184283796)) (node (lf 2023603) (lf 6051252709085342334988) (lf 2023603) (lf 2023603))) (node (node (lf 7822230218758660702340) (lf 1080971124496269356) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 2023609) (lf 8265006135112823734324) (lf 2023609) (lf 2023609)) (node (lf 69825498701911) (lf 127554355650596) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926889492573) (lf 693632411162066958) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1302559) (lf 1117018065000661092) (lf 1302559) (lf 1302559)) (node (lf 139100906021045) (lf 9298276022413756923988) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705812644005) (lf 999876092217769996) (lf 134705812644005) (lf 134705812644005)) (node (lf 70926620958785) (lf 6936696429023057936404) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 95119098552453) (lf 9150341752166807830558) (lf 95119098552453) (lf 95119098552453)) (node (lf 1035941177349128326) (lf 122057804283998) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 15570370608) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309873) (lf 1062958374046236698) (lf 3309873) (lf 3309873)))) (node (node (node (lf 92919001325701) (lf 3539325) (lf 1153024867290284080) (lf 92919001325701)) (node (lf 131404458745999) (lf 8264925065921484406828) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510272537) (lf 135800021188634) (lf 6510272537) (lf 6510272537)) (node (lf 7852564533) (lf 8707601870102859120652) (lf 7852564533) (lf 7852564533))) (node (node (lf 7895918115861830975622) (lf 954870335466537012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362543145) (lf 8855392020763685584954) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 130849266098224) (lf 122610245099679) (lf 122610245099679)) (node (lf 141304224719037) (lf 891802895702589454) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014032031887) (lf 8412426949922274918424) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523358271) (lf 9372081021903331885156) (lf 8523358271) (lf 8523358271)) (node (lf 128108608413863) (lf 1071934785767456782) (lf 128108608413863) (lf 128108608413863)) (node (lf 141304224751841) (lf 1153002877057630228) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 11745435815) (lf 8412553054010376405022) (lf 11745435815) (lf 11745435815)) (node (lf 1925339) (lf 806229005090111500) (lf 1925339) (lf 1925339)) (node (lf 69826438291503) (lf 140750777024640) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506491) (lf 6936714450018637217824) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11745353871) (lf 1026927927625547800) (lf 990900782289879100) (lf 11745353871)) (node (lf 434227) (lf 9298185928430976794668) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 846764694902824992) (lf 6376104027) (lf 6376104027)) (node (lf 2040055) (lf 9445579719443640451084) (lf 2040055) (lf 2040055))) (node (node (lf 828750302635262088) (lf 954870336271843392) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 94905178124558541550665754) (lf 9298113881832055013440) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313249) (lf 15570878515) (lf 70925010313249) (lf 70925010313249)) (node (lf 115457138711704186634616894) (lf 9445579720543152078862) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6509830169) (lf 7896017195049270280216) (lf 6509830169) (lf 6509830169)) (node (lf 17114325151) (lf 135799082385420) (lf 17114325151) (lf 17114325151)) (node (lf 136905372803241) (lf 84671522537498) (lf 136905372803241) (lf 136905372803241)) (node (lf 3547567) (lf 9445804903823055896596) (lf 3547567) (lf 3547567))) (node (node (lf 101716168319113) (lf 8412724190796216795166) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972615) (lf 1112518859728715788) (lf 14966972615) (lf 14966972615)) (node (lf 9372026984762366017742) (lf 5903597691702104670220) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3244363) (lf 8191201133424225517600) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286727) (lf 3277149) (lf 990900780410830880) (lf 286727)) (node (lf 1044936279962468516) (lf 9150611968144450551838) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16040714383) (lf 720654009127665678) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202605) (lf 8117206980551277395980) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1319055) (lf 878307491057238046) (lf 8191345264005464424508) (lf 1319055)) (node (lf 1532083) (lf 9150395804158429397038) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 108862389542944) (lf 14967087323) (lf 14967087323)) (node (lf 13872528070710259515448) (lf 1071965572361469964) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 102265185853586) (lf 1080971125838446656) (lf 102265185853586) (lf 102265185853586)) (node (lf 16845873339) (lf 9371909865326282195008) (lf 16845873339) (lf 16845873339)) (node (lf 17248821471) (lf 140750776959027) (lf 17248821471) (lf 17248821471)) (node (lf 141304358756543) (lf 1071965572495687694) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863954585) (lf 9150395792063801491480) (lf 123705863954585) (lf 123705863954585)) (node (lf 70922862567457) (lf 81372988235796) (lf 70922862567457) (lf 70922862567457)) (node (lf 1117024664621465768) (lf 127553684701210) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260685) (lf 8117288053041151606810) (lf 3260685) (lf 3260685)))) (node (node (node (lf 172037) (lf 3260781) (lf 1153049058694135840) (lf 172037)) (node (lf 59926672416805) (lf 9297942731852075089960) (lf 59926672416805) (lf 59926672416805)) (node (lf 1744981) (lf 1153057303823384590) (lf 1744981) (lf 1744981)) (node (lf 1007733) (lf 9445399575458545303564) (lf 1007733) (lf 1007733))) (node (node (lf 5704687637) (lf 1080971124227833896) (lf 127558248611934) (lf 5704687637)) (node (lf 9002857885867424759956) (lf 9150620984139798331438) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709890978005) (lf 90163376422948) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 5682263785514463297550) (lf 16980599003) (lf 16980599003))) (node (node (lf 4093911061) (lf 1117010368419266646) (lf 4093911061) (lf 4093911061)) (node (lf 68723839311925) (lf 9150548947436481200212) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 1153051258992459884) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743073) (lf 5903651739295679725588) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 29140078370853) (lf 8412679151501408124952) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151776) (lf 103363220308019) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 68727060930661) (lf 108862658117668) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277089) (lf 1071941381091885082) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10134610055) (lf 3408249) (lf 1071965573972082724) (lf 10134610055)) (node (lf 130304812884109) (lf 8486457129393218813992) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553951430) (lf 1062947928283119636) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1859763) (lf 8191075021639542636556) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 5838675991) (lf 5838675991)) (node (lf 1564823) (lf 9150593965840568942644) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 103358119960624) (lf 69825364418591) (lf 69825364418591)) (node (lf 114852675792889672121417788) (lf 9445426598155821203470) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52229017165839) (lf 1117024662070427760) (lf 52229017165839) (lf 52229017165839)) (node (lf 139100905971885) (lf 8855464093750886432854) (lf 139100905971885) (lf 139100905971885)) (node (lf 1099005867797004452) (lf 666610819303374862) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 116061638501487749844697152) (lf 8707583860102396117012) (lf 116061638501487749844697152) (lf 116061638501487749844697152))) (node (node (lf 6641602578041397330052) (lf 9150368773764572102686) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 876635) (lf 15570370679) (lf 876635) (lf 876635)) (node (lf 139104127590573) (lf 990895281242079292) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473717) (lf 8707854079378573721626) (lf 3473717) (lf 3473717)))) (node (node (node (lf 221195) (lf 3506559) (lf 140750776959024) (lf 221195)) (node (lf 35737416622121) (lf 9298023798844391161900) (lf 35737416622121) (lf 35737416622121)) (node (lf 8120967253) (lf 127553684004890) (lf 8120967253) (lf 8120967253)) (node (lf 16712114357) (lf 999876089398820876) (lf 16712114357) (lf 16712114357))) (node (node (lf 84122774184073) (lf 1116999922052169780) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953526453) (lf 8412724206189379584058) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 108864268107827) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 139104664527037) (lf 9445471634152094990350) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 7010483411371519295630) (lf 6641584554839210524696) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 8523341871) (lf 9372063014101892137072) (lf 8523341871) (lf 8523341871)) (node (lf 9076843046387410583718) (lf 81372987654164) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 141303956119745) (lf 999907978860281876) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 15503581351) (lf 8265006123018195828766) (lf 15503581351) (lf 15503581351)) (node (lf 15906611405) (lf 1112479277309526028) (lf 15906611405) (lf 15906611405)) (node (lf 132507192090855) (lf 1153042460013756508) (lf 132507192090855) (lf 132507192090855)) (node (lf 3408193) (lf 8781388857392947822624) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 1071965573703647264) (lf 1335429)) (node (lf 15772000419) (lf 9298239963929923944478) (lf 15772000419) (lf 15772000419)) (node (lf 1843405) (lf 78068748517390) (lf 1843405) (lf 1843405)) (node (lf 1657395039200722992) (lf 8781289767206029213708) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 87970460827784) (lf 1026927928028200990) (lf 9445723861019995635772) (lf 87970460827784)) (node (lf 93091568025198314593337380) (lf 8264979110216524578862) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14967070931) (lf 990879886938439712) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284712) (lf 8707854071681992327180) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 981886983952621714) (lf 963886881576763476) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9224227824150620029082) (lf 9298167925027583557696) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304993) (lf 1062970470351863900) (lf 15101304993) (lf 15101304993)) (node (lf 9445881521099734106302) (lf 8781641049076476379150) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12953329817) (lf 8412553050711841521688) (lf 12953329817) (lf 12953329817)) (node (lf 96718788228421268288241696) (lf 135800021909530) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255299691) (lf 738678308946083872) (lf 8255299691) (lf 8255299691)) (node (lf 3211535) (lf 8781370839695903424538) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3211631) (lf 846766893926055972) (lf 11074084997)) (node (lf 33538124849165) (lf 9297969753449839362088) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330785941) (lf 1112477078823108628) (lf 121510330785941) (lf 121510330785941)) (node (lf 2023669) (lf 6936669403027247153164) (lf 2023669) (lf 2023669))) (node (node (lf 99516071190661) (lf 878300894926897196) (lf 1071986466974711916) (lf 99516071190661)) (node (lf 516135) (lf 9298276001523035996206) (lf 516135) (lf 516135)) (node (lf 9298167940976811344076) (lf 108862657421348) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816699) (lf 891794099609436174) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241624097) (lf 1035951072684589152) (lf 6241624097) (lf 6241624097)) (node (lf 8389107765) (lf 9298185950421209350228) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 693631317556019212) (lf 7315693605) (lf 7315693605)) (node (lf 70926889590881) (lf 8117261028144852451348) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88253503491431971867082756) (lf 9150593950447406153752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 13288669303) (lf 1728707) (lf 1728707)) (node (lf 13429788193594314408036) (lf 1062939681140604964) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3408169) (lf 8191201130125690634266) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13356032135) (lf 3539321) (lf 1044957170347261988) (lf 13356032135)) (node (lf 61026184060967) (lf 8486511172588747358248) (lf 61026184060967) (lf 61026184060967)) (node (lf 9076798001593970114710) (lf 1153019920830693396) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389599349) (lf 9445453618654073847820) (lf 8389599349) (lf 8389599349))) (node (node (lf 10268893319) (lf 1026927929101942830) (lf 10268893319) (lf 10268893319)) (node (lf 2023575) (lf 8412580091001303466042) (lf 2023575) (lf 2023575)) (node (lf 123710025195735) (lf 13289021488) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224768221) (lf 891800696679301134) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86441664369572614550798358) (lf 1144050657881211000) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135012671898730668) (lf 9298185957018279116896) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 13208400242012121219110) (lf 78074452770830) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 141304359002305) (lf 6936714443421567451156) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8412526040113556504708) (lf 8264952079822667284510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794253) (lf 130851011412019) (lf 1794253) (lf 1794253)) (node (lf 9298240007368015970476) (lf 1071960074534895676) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3424567) (lf 8781650062872800903194) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13758734477) (lf 878296495538143256) (lf 1071977664975962160) (lf 13758734477)) (node (lf 62125695672361) (lf 9150539918246993887276) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120868889) (lf 1071941381091909658) (lf 8120868889) (lf 8120868889)) (node (lf 16443547861) (lf 1152998479011119116) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715094446217) (lf 954870335869190202) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526441) (lf 9150611983537613340730) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 999902483382517820) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445872513900345000124) (lf 127552878673934) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8191210140627843072142) (lf 9150341748868272947224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575583) (lf 135800021213210) (lf 12953575583) (lf 12953575583)) (node (lf 128108608659625) (lf 999880490264281108) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482770506747171569856) (lf 1044956069761875988) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 26940786663461) (lf 9298023791147809767454) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 108863664783372) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735759) (lf 1153043559525384286) (lf 140203907735759) (lf 140203907735759)) (node (lf 3178821) (lf 999887084515098656) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3457381) (lf 8707854082677108604960) (lf 1597575)) (node (lf 102266259734690) (lf 7822194198753371848744) (lf 102266259734690) (lf 102266259734690)) (node (lf 1728595) (lf 135802974748686) (lf 1728595) (lf 1728595)) (node (lf 141303419363561) (lf 6051198665889813790732) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403111059) (lf 1144021518340046878) (lf 1153049060573184060) (lf 10403111059)) (node (lf 103916265447573) (lf 9297996778346138517550) (lf 103916265447573) (lf 103916265447573)) (node (lf 16846119067) (lf 127554087215136) (lf 16846119067) (lf 16846119067)) (node (lf 1153058410315186360) (lf 8707863078881247084556) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6241394715) (lf 1080980471888609364) (lf 6241394715) (lf 6241394715)) (node (lf 68723839311931) (lf 9150666030031676768320) (lf 68723839311931) (lf 68723839311931)) (node (lf 6913040483) (lf 1071978764487606323) (lf 6913040483) (lf 6913040483)) (node (lf 2105473) (lf 8781650056275731136526) (lf 2105473) (lf 2105473))) (node (node (lf 1008911880453079192) (lf 7822284261949826400280) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 141300197744801) (lf 135800424562720) (lf 141300197744801) (lf 141300197744801)) (node (lf 1941739) (lf 990879888079290400) (lf 1941739) (lf 1941739)) (node (lf 3326223) (lf 8117306067439661121562) (lf 3326223) (lf 3326223)))) (node (node (node (lf 738671712145571973) (lf 3342703) (lf 1062939679261065252) (lf 738671712145571973)) (node (lf 11611185293) (lf 8486340035802906968104) (lf 11611185293) (lf 11611185293)) (node (lf 1098999269653364884) (lf 135799618535444) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007219) (lf 8707556834106585333772) (lf 2007219) (lf 2007219))) (node (node (lf 810731505810817156) (lf 963877534184423468) (lf 9445795936206219739228) (lf 810731505810817156)) (node (lf 1564857) (lf 9150422829054728552500) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703500) (lf 999889285216452644) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 2072701) (lf 8781316789903305113614) (lf 2072701) (lf 2072701))) (node (node (lf 6241624077) (lf 1144037463741677664) (lf 6241624077) (lf 6241624077)) (node (lf 106115557187757) (lf 9150666041026793046100) (lf 106115557187757) (lf 106115557187757)) (node (lf 130307497681061) (lf 846753704886894604) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926889394241) (lf 9445426601454356086804) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 99517145063587) (lf 9372026936926361485336) (lf 99517145063587) (lf 99517145063587)) (node (lf 127008023044231) (lf 120955406835804) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788193594314358828) (lf 13288669232) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178801) (lf 990900780008177690) (lf 3178801) (lf 3178801)))) (node (node (node (lf 92919001325703) (lf 3391869) (lf 108864268107824) (lf 92919001325703)) (node (lf 12819226767) (lf 9150620980841263448104) (lf 12819226767) (lf 12819226767)) (node (lf 5839167513) (lf 806234503587856410) (lf 5839167513) (lf 5839167513)) (node (lf 8389566565) (lf 8117306059743079727116) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 10671546503) (lf 10671546503)) (node (lf 3825639465) (lf 9371810782835944980538) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862863) (lf 15570722864) (lf 140202833862863) (lf 140202833862863)) (node (lf 139105067049149) (lf 8707583856803861233678) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 105014166282395) (lf 6862900447727854010392) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 9298276029010826690656) (lf 4362592315) (lf 4362592315)) (node (lf 128108608643239) (lf 999877191729397774) (lf 128108608643239) (lf 128108608643239)) (node (lf 141304358904001) (lf 108861583654932) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6912548903) (lf 7084387480700872769566) (lf 6912548903) (lf 6912548903)) (node (lf 1925327) (lf 806222408020246540) (lf 1925327) (lf 1925327)) (node (lf 69826572574827) (lf 15570878600) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359035) (lf 9445795899922336022554) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9961593097067773902854) (lf 954870333587488792) (lf 130857453862960) (lf 9961593097067773902854)) (node (lf 11216124835161333678124) (lf 9150593961442522431532) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 991257) (lf 1112479278651703328) (lf 991257) (lf 991257)) (node (lf 1040503) (lf 1044938477038698508) (lf 1040503) (lf 1040503))) (node (node (lf 828750302635278484) (lf 1116999922454822970) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 16711622825) (lf 8265096213702441074752) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 1071960077420576828) (lf 70925010329633) (lf 70925010329633)) (node (lf 2089087) (lf 8117414147233648443406) (lf 2089087) (lf 2089087))) (node (node (lf 6509830175) (lf 6862972505321892069400) (lf 6509830175) (lf 6509830175)) (node (lf 17114325179) (lf 16577790003) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803301) (lf 1153002877595156500) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162371) (lf 1062977065341255700) (lf 3162371) (lf 3162371))) (node (node (lf 92919941079177) (lf 9298113863140357341214) (lf 92919941079177) (lf 92919941079177)) (node (lf 1827023) (lf 1112511163147206668) (lf 1827023) (lf 1827023)) (node (lf 140203773485231) (lf 1071986462813962348) (lf 140203773485231) (lf 140203773485231)) (node (lf 3342661) (lf 1153009474127396896) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 873787397950718084) (lf 3539303) (lf 8707863089876363362336) (lf 873787397950718084)) (node (lf 128655344124066) (lf 7084333443002902364200) (lf 128655344124066) (lf 128655344124066)) (node (lf 14698602707) (lf 1062947927880466446) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 8117234002149041668108) (lf 16175177961) (lf 16175177961))) (node (node (lf 1220629) (lf 878307491728326696) (lf 999920076843630684) (lf 1220629)) (node (lf 134702859460773) (lf 8265096203806836424750) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510321749) (lf 1071944679626792992) (lf 6510321749) (lf 6510321749)) (node (lf 8389615675) (lf 1153049057351958540) (lf 8389615675) (lf 8389615675))) (node (node (lf 4093861901) (lf 1008923977362178134) (lf 4093861901) (lf 4093861901)) (node (lf 68723570860077) (lf 9372062987713613070400) (lf 68723570860077) (lf 68723570860077)) (node (lf 15772459235) (lf 140753059078272) (lf 15772459235) (lf 15772459235)) (node (lf 70927023841345) (lf 1153049057486176270) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1368227) (lf 8265096191712208519192) (lf 1368227) (lf 1368227)) (node (lf 141300197695649) (lf 135800692998180) (lf 141300197695649) (lf 141300197695649)) (node (lf 1925347) (lf 1071944681372106784) (lf 1925347) (lf 1925347)) (node (lf 3359007) (lf 108861986308122) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3359091) (lf 1044938478649311268) (lf 9597689991)) (node (lf 15906218125) (lf 9150449844055423057960) (lf 15906218125) (lf 15906218125)) (node (lf 1761367) (lf 990873288056397844) (lf 1761367) (lf 1761367)) (node (lf 2056419) (lf 720652909414711308) (lf 2056419) (lf 2056419))) (node (node (lf 954862087049461892) (lf 1116999921515298860) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564851) (lf 9150449850652492824628) (lf 1564851) (lf 1564851)) (node (lf 53332690001951) (lf 135805256630308) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926889492541) (lf 891797398144368654) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 18144022454287) (lf 1135032463510175844) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021037) (lf 9372062998708729348180) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079461) (lf 127552745177100) (lf 134706081079461) (lf 134706081079461)) (node (lf 70926084087873) (lf 891800697081954324) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 125905692598437) (lf 7084324430306089467934) (lf 125905692598437) (lf 125905692598437)) (node (lf 1035945575395639430) (lf 122054918463582) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057823917) (lf 129751499767856) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326257) (lf 1071965573300994074) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11342651529) (lf 3359103) (lf 120959567364144) (lf 11342651529)) (node (lf 1071961176664227982) (lf 7822257251347178405932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 991319) (lf 846761396367941658) (lf 991319) (lf 991319)) (node (lf 7852433461) (lf 9445471633052583362572) (lf 7852433461) (lf 7852433461))) (node (node (lf 1253401) (lf 1008913530995081268) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 9150539925943575281722) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612319) (lf 130853897093168) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304224653533) (lf 8117306060842591354894) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606218076303) (lf 8486213926217247342616) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341807) (lf 9150666050922397696102) (lf 4228341807) (lf 4228341807)) (node (lf 131407143526599) (lf 1152999579060273166) (lf 131407143526599) (lf 131407143526599)) (node (lf 141304224751809) (lf 8117414150532183326740) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15503532199) (lf 8486340030305348829214) (lf 15503532199) (lf 15503532199)) (node (lf 1053962173398220994) (lf 1112473779751305228) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 110621361578709332567834702) (lf 999920072682881116) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3522875) (lf 891802896910549024) (lf 3522875) (lf 3522875)))) (node (node (node (lf 113811198828687) (lf 1080971123154092056) (lf 999907981544636476) (lf 113811198828687)) (node (lf 483379) (lf 9372026947921477763116) (lf 483379) (lf 483379)) (node (lf 6241869851) (lf 846764698862321696) (lf 6241869851) (lf 6241869851)) (node (lf 2089207) (lf 990900779068653580) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 963877535526600768) (lf 1269787) (lf 1269787)) (node (lf 12819341499) (lf 9371900858127027437632) (lf 12819341499) (lf 12819341499)) (node (lf 8657838113) (lf 15570878643) (lf 8657838113) (lf 8657838113)) (node (lf 115457101795695841518534718) (lf 990900779202871310) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6510092321) (lf 8264952076524132401176) (lf 6510092321) (lf 6510092321)) (node (lf 1581121) (lf 78074452795406) (lf 1581121) (lf 1581121)) (node (lf 1117024664621465828) (lf 846761401468289050) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3383707) (lf 6051252716781923729434) (lf 3383707) (lf 3383707))) (node (node (lf 128105521160357) (lf 8486511167091189219358) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714439) (lf 1071933684510515212) (lf 16040714439) (lf 16040714439)) (node (lf 8855513644349823500462) (lf 6051171644292049518604) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260747) (lf 1044938478380875808) (lf 3260747) (lf 3260747)))))) (node (node (node (node (node (lf 9518673074317735018500) (lf 3162463) (lf 999907979665588256) (lf 9518673074317735018500)) (node (lf 1044936279962468488) (lf 9150620975343705309214) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16175079631) (lf 806232303759261710) (lf 16175079631) (lf 16175079631)) (node (lf 62129856946225) (lf 8190993956846249820172) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1155209) (lf 954870333990141982) (lf 1044956072446230588) (lf 1155209)) (node (lf 1466531) (lf 9297969756748374245422) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 135802974896160) (lf 14832853203) (lf 14832853203)) (node (lf 141303956283625) (lf 1153030365654286348) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 119857371898002) (lf 1116999922857476160) (lf 119857371898002) (lf 119857371898002)) (node (lf 138001394393243) (lf 8412724209487914467392) (lf 138001394393243) (lf 138001394393243)) (node (lf 15101321377) (lf 999920075568562268) (lf 15101321377) (lf 15101321377)) (node (lf 140204578824415) (lf 1153030365788504078) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12953329823) (lf 7822257240352062128152) (lf 12953329823) (lf 12953329823)) (node (lf 70922862469153) (lf 84671522562074) (lf 70922862469153) (lf 70922862469153)) (node (lf 1117024664621449384) (lf 1062934183582466074) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3293453) (lf 8191075029336124031002) (lf 3293453) (lf 3293453)))) (node (node (node (lf 303109) (lf 3309933) (lf 8781713116566119088160) (lf 303109)) (node (lf 33538393350157) (lf 6862999535715749363752) (lf 33538393350157) (lf 33538393350157)) (node (lf 761941) (lf 693635709898276884) (lf 761941) (lf 761941)) (node (lf 1007715) (lf 5903651734897633214476) (lf 1007715) (lf 1007715))) (node (node (lf 99516071190675) (lf 1116999921246863400) (lf 1062971571138560094) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 9298194936729743179822) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218715) (lf 98417296932900) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 5903624714399380570126) (lf 16980598971) (lf 16980598971))) (node (node (lf 6241394709) (lf 1135024766928781398) (lf 6241394709) (lf 6241394709)) (node (lf 68723839311917) (lf 8412724220483030745172) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1153052358504087662) (lf 1876069) (lf 1876069)) (node (lf 70927023743041) (lf 693635709696950292) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 55528357437477) (lf 8855401009271242670104) (lf 55528357437477) (lf 55528357437477)) (node (lf 1153027620231119008) (lf 103366106611772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129722662957) (lf 990882087102545956) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227941) (lf 1153006175592513562) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 1044956070835617828) (lf 11208351879)) (node (lf 1062952877763625100) (lf 8855392010868080934952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108007568553951382) (lf 1071938082557026324) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1728691) (lf 1044923083875680268) (lf 1728691) (lf 1728691))) (node (node (lf 5838725143) (lf 878307492130979886) (lf 5838725143) (lf 5838725143)) (node (lf 2023615) (lf 9298167918430513791028) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 103366105989168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 114852565098911132447113276) (lf 6051252710184853962766) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 52228882915351) (lf 1135039060579942512) (lf 52228882915351) (lf 52228882915351)) (node (lf 864795044787683500) (lf 9150666042126304673878) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1099008066820260004) (lf 693632417067646990) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304359002361) (lf 8781370836397368541204) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412526040113757855906) (lf 9297942726354516951070) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1486246157188972554) (lf 16577790088) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 9298240007368016167116) (lf 999902480496836668) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506485) (lf 8781641055673546145818) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1155085) (lf 3539327) (lf 999920069864292400) (lf 1155085)) (node (lf 62125695688745) (lf 8265096202707324796972) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510256153) (lf 1062934181702950938) (lf 6510256153) (lf 6510256153)) (node (lf 16980549861) (lf 127552744456204) (lf 16980549861) (lf 16980549861))) (node (node (lf 88520954929289) (lf 1135014320561684532) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622761) (lf 8486511182484352008250) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 990895278289027123) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 139104664395965) (lf 108861181001742) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191075032088930599054) (lf 6862945483724127797272) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341855) (lf 9372081028500401651824) (lf 8523341855) (lf 8523341855)) (node (lf 9076870067985174806694) (lf 846758102933405716) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 141303419248833) (lf 1062958373643583508) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 15503515783) (lf 8412580075608140677150) (lf 15503515783) (lf 15503515783)) (node (lf 14832738445) (lf 98415686320140) (lf 14832738445) (lf 14832738445)) (node (lf 140203907735787) (lf 127558248104030) (lf 140203907735787) (lf 140203907735787)) (node (lf 3440961) (lf 846764694902800416) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597573) (lf 3342687) (lf 1153030366996463648) (lf 1597573)) (node (lf 15772115117) (lf 9372026940224896368670) (lf 15772115117) (lf 15772115117)) (node (lf 1974477) (lf 135799215882254) (lf 1974477) (lf 1974477)) (node (lf 132507192107241) (lf 9445372553860781031436) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10134659219) (lf 1080971123556745246) (lf 8707863105269526151228) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8412553062806469427246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16846151899) (lf 1112510064977739808) (lf 16846151899) (lf 16846151899)) (node (lf 9445854497302812360888) (lf 8781641047976964751372) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 2214813717) (lf 1008922877850550356) (lf 2214813717) (lf 2214813717)) (node (lf 1548349) (lf 9371954901322555981888) (lf 1548349) (lf 1548349)) (node (lf 141302345474209) (lf 1112518865097424988) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099733975230) (lf 9445723835731228196878) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15100813465) (lf 8486340027006813945880) (lf 15100813465) (lf 15100813465)) (node (lf 96718788228421268019740704) (lf 87970057445408) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040960235) (lf 87970057420832) (lf 16040960235) (lf 16040960235)) (node (lf 3244303) (lf 9445453626350655242266) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10000375941) (lf 3260783) (lf 108862657396772) (lf 10000375941)) (node (lf 59926403915789) (lf 7084387486198430908456) (lf 59926403915789) (lf 59926403915789)) (node (lf 134705007206549) (lf 738671706172063764) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056437) (lf 891797398010150924) (lf 2056437) (lf 2056437))) (node (node (lf 117108257235077) (lf 878304193461829676) (lf 8707863122861712195676) (lf 117108257235077)) (node (lf 319511) (lf 7084387492795500675124) (lf 319511) (lf 319511)) (node (lf 1008927827197329612) (lf 990882084149420068) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16846250171) (lf 8191020979543525720078) (lf 16846250171) (lf 16846250171))) (node (node (lf 4093812749) (lf 1080987068958376032) (lf 4093812749) (lf 4093812749)) (node (lf 8389107757) (lf 8855473099850629562452) (lf 8389107757) (lf 8389107757)) (node (lf 13134604257418382426148) (lf 720652915320291340) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 70926889590849) (lf 1044919785877618708) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 88255274378863047984037892) (lf 8855464059666025971736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1859779) (lf 16577511560) (lf 1859779) (lf 1859779)) (node (lf 13429734148749317144620) (lf 1071946880395362340) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3424553) (lf 1044938477978222618) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 1062977066414997540) (lf 7305658333200028598407)) (node (lf 61026184060943) (lf 9150593959243499175976) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510272597) (lf 720660606197432346) (lf 6510272597) (lf 6510272597)) (node (lf 8121131109) (lf 738667307924226060) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429659287) (lf 1035935128356700206) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361316282518) (lf 8486367067296275890234) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862875) (lf 120952453488688) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768189) (lf 8117288046444081840142) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 86441664369572614550765582) (lf 1144052856904466556) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135011022429913260) (lf 9150666047623862812768) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1612353544697692198) (lf 846754804398522382) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 141304358969585) (lf 1044925283435839508) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8412526040113757855876) (lf 8412526032412612132894) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925325) (lf 130853897306222) (lf 1925325) (lf 1925325)) (node (lf 9298226494919463764140) (lf 1153024867827712060) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3473719) (lf 1062977065743908890) (lf 3473719) (lf 3473719)))) (node (node (node (lf 112161729912964) (lf 878300893584719896) (lf 1153042459476590640) (lf 112161729912964)) (node (lf 62126769446957) (lf 9298113870836938735660) (lf 62126769446957) (lf 62126769446957)) (node (lf 991329) (lf 738678303241830432) (lf 991329) (lf 991329)) (node (lf 16443547829) (lf 891816089708101644) (lf 16443547829) (lf 16443547829))) (node (node (lf 101715631349897) (lf 1008913531397734458) (lf 101715631349897) (lf 101715631349897)) (node (lf 12953526425) (lf 9150620990736868098106) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 1112511166368432188) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513899808129212) (lf 1062927584633159694) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1318945) (lf 7822194189957278826520) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 135800423866400) (lf 17114341567) (lf 17114341567)) (node (lf 136905372803303) (lf 127553282048020) (lf 136905372803303) (lf 136905372803303)) (node (lf 9482770506746634698944) (lf 8707854076080038838292) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 31339370061861) (lf 9371810767442782191646) (lf 31339370061861) (lf 31339370061861)) (node (lf 6375989263) (lf 990890333708189708) (lf 6375989263) (lf 6375989263)) (node (lf 140203907735727) (lf 129757942448236) (lf 140203907735727) (lf 140203907735727)) (node (lf 3227973) (lf 127554086633504) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 8781641058972081029152) (lf 1335443)) (node (lf 128654538801314) (lf 8264916056523206393896) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430150867) (lf 990869989521514510) (lf 14430150867) (lf 14430150867)) (node (lf 16175194345) (lf 666609713886167052) (lf 16175194345) (lf 16175194345))) (node (node (lf 14161207443) (lf 878296496611885096) (lf 8781713131959281877052) (lf 14161207443)) (node (lf 101716973625493) (lf 8265006131814288850990) (lf 101716973625493) (lf 101716973625493)) (node (lf 9224371956933029675162) (lf 135805256597536) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 8781650055176219508748) (lf 2056315) (lf 2056315))) (node (node (lf 1812111373) (lf 1117009268907638868) (lf 1812111373) (lf 1812111373)) (node (lf 33539064504365) (lf 9298239982621621616704) (lf 33539064504365) (lf 33539064504365)) (node (lf 7181492323) (lf 129757942800492) (lf 7181492323) (lf 7181492323)) (node (lf 70927023841401) (lf 9445732842930482954254) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 11208532131) (lf 8265006119719660945432) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171361) (lf 90169080700964) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040943843) (lf 999887087334047776) (lf 16040943843) (lf 16040943843)) (node (lf 3490073) (lf 1044925283838492698) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1105927) (lf 3441009) (lf 1071946878650023972) (lf 1105927)) (node (lf 15906218149) (lf 9150422822457658785832) (lf 15906218149) (lf 15906218149)) (node (lf 134154714497172) (lf 846758097833058324) (lf 134154714497172) (lf 134154714497172)) (node (lf 2023651) (lf 8781343810401557757964) (lf 2023651) (lf 2023651))) (node (node (lf 954846693886673028) (lf 1008913530458210348) (lf 1153051262549229676) (lf 954846693886673028)) (node (lf 1515687) (lf 9297996781644673400884) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471756) (lf 127554355093540) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70926889607277) (lf 9445399576558056931342) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 10478164998020239933460) (lf 1035953271707844708) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 139101174472891) (lf 9298239993616737894484) (lf 139101174472891) (lf 139101174472891)) (node (lf 134706081112293) (lf 108861047504908) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926621089889) (lf 6051252713483388846100) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 125906229436579) (lf 6862945487022662680606) (lf 125906229436579) (lf 125906229436579)) (node (lf 1035945575865442498) (lf 135804451094620) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 139104396091627) (lf 120955406614576) (lf 139104396091627) (lf 139104396091627)) (node (lf 3211569) (lf 999907979262935066) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10268778629) (lf 3416479) (lf 990895278289027120) (lf 10268778629)) (node (lf 16040583343) (lf 9298194933431208296488) (lf 16040583343) (lf 16040583343)) (node (lf 794711) (lf 738675009270349850) (lf 794711) (lf 794711)) (node (lf 8389566549) (lf 8191093036038052151308) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708439) (lf 878304193998700596) (lf 14429708439) (lf 14429708439)) (node (lf 3825639449) (lf 8412670162993851039802) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 129754385449008) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719085) (lf 8781370833098833657870) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 122606352326811) (lf 7822131139562495524888) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 9372063005305799114848) (lf 4362592303) (lf 4362592303)) (node (lf 131407277777095) (lf 127552879394830) (lf 131407277777095) (lf 131407277777095)) (node (lf 141304358772929) (lf 990873288056373268) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 6912598055) (lf 7822257243650597011486) (lf 6912598055) (lf 6912598055)) (node (lf 1794243) (lf 1112467182681440268) (lf 1794243) (lf 1794243)) (node (lf 69826572574823) (lf 129755660746860) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391803) (lf 9445804907121590779930) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9961593105863866925062) (lf 963877532842246168) (lf 140753058660400) (lf 9961593105863866925062)) (node (lf 11216124835161333661736) (lf 9298167914032467279916) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 12691900407449786155032) (lf 87964353167392) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 974951) (lf 8707709956493916209164) (lf 974951) (lf 974951))) (node (node (lf 828746454143238280) (lf 1135014320964337722) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622809) (lf 8855392024062220468288) (lf 16711622809) (lf 16711622809)) (node (lf 8657838173) (lf 120959567364147) (lf 8657838173) (lf 8657838173)) (node (lf 70927023726687) (lf 1044938477172916238) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 53330676293663) (lf 6862999526919656341528) (lf 53330676293663) (lf 53330676293663)) (node (lf 12819226783) (lf 135805658841139) (lf 12819226783) (lf 12819226783)) (node (lf 132506789388457) (lf 720660611901685786) (lf 132506789388457) (lf 132506789388457)) (node (lf 3227907) (lf 8781713109969049321492) (lf 3227907) (lf 3227907))) (node (node (lf 128104447402149) (lf 8265105202209998159902) (lf 128104447402149) (lf 128104447402149)) (node (lf 1958095) (lf 127555362455564) (lf 1958095) (lf 1958095)) (node (lf 140203773452463) (lf 1153051256106778732) (lf 140203773452463) (lf 140203773452463)) (node (lf 3162443) (lf 891816091050278944) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1409392645) (lf 3178861) (lf 8781650066171335786528) (lf 1409392645)) (node (lf 1417261) (lf 7822203205952626606120) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 1112518859862933518) (lf 14430134419) (lf 14430134419)) (node (lf 17248952557) (lf 1044916486805815308) (lf 17248952557) (lf 17248952557))) (node (node (lf 3556974613) (lf 954870334661230632) (lf 127558114394204) (lf 3556974613)) (node (lf 134702859460757) (lf 8855392014166615818286) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389402717) (lf 1071955128343183392) (lf 8389402717) (lf 8389402717)) (node (lf 8523833403) (lf 8781713105571002810380) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241345549) (lf 1026938375871692886) (lf 6241345549) (lf 6241345549)) (node (lf 8389107771) (lf 9372081002112122585152) (lf 8389107771) (lf 8389107771)) (node (lf 15369789603) (lf 1071986461069115443) (lf 15369789603) (lf 15369789603)) (node (lf 70927023808625) (lf 8781713106670514438158) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 15235080355) (lf 8855392002071987912728) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305118368) (lf 9127223344) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2056427) (lf 1153009474664923168) (lf 2056427) (lf 2056427)) (node (lf 3440927) (lf 990876586591256602) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10134560903) (lf 3473779) (lf 8707709969688055742500) (lf 10134560903)) (node (lf 103915460010125) (lf 9298023796645367906344) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609976631495) (lf 990890334245060628) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 6936696424625011425292) (lf 2056403) (lf 2056403))) (node (node (lf 954862087250813060) (lf 1135014320024813612) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1466535) (lf 9371810779537410097204) (lf 1466535) (lf 1466535)) (node (lf 69825498701903) (lf 1062947929356861476) (lf 69825498701903) (lf 69825498701903)) (node (lf 68726792364093) (lf 1044919785474965518) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52229017165851) (lf 1144039662764933220) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 9372081013107238862932) (lf 106115557138605) (lf 106115557138605)) (node (lf 1099008067021611234) (lf 1062926487001071628) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 116061638510497148659695680) (lf 8117288049742616723476) (lf 116061638510497148659695680) (lf 116061638510497148659695680))) (node (node (lf 125906229469349) (lf 8264916051025648255006) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 135804585312350) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091597) (lf 130851011412016) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375413) (lf 1153030366593810458) (lf 3375413) (lf 3375413)))) (node (node (node (lf 756688309476966532) (lf 3383707) (lf 15570878512) (lf 756688309476966532)) (node (lf 26941189365801) (lf 8412553061706957799468) (lf 26941189365801) (lf 26941189365801)) (node (lf 712729) (lf 846775146571595802) (lf 712729) (lf 712729)) (node (lf 16980582645) (lf 846753699786522636) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214797333) (lf 1026927929504596020) (lf 2214797333) (lf 2214797333)) (node (lf 8120705081) (lf 9298113878533520130106) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 135805658841136) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304224653501) (lf 8191093037137563779086) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 122608365592731) (lf 8855148807692109463576) (lf 122608365592731) (lf 122608365592731)) (node (lf 4228341791) (lf 9298240003512342544486) (lf 4228341791) (lf 4228341791)) (node (lf 131407143297191) (lf 693635715602530324) (lf 131407143297191) (lf 131407143297191)) (node (lf 141304224555201) (lf 8707709960891962720276) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 11745419427) (lf 9150422816960100646942) (lf 11745419427) (lf 11745419427)) (node (lf 1810637) (lf 806232303625043980) (lf 1810637) (lf 1810637)) (node (lf 110620845065368920025317422) (lf 127558113886300) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3309885) (lf 8117306070738196004896) (lf 3309885) (lf 3309885)))) (node (node (node (lf 927837191354310790) (lf 1116999920173121560) (lf 1062958376327938108) (lf 927837191354310790)) (node (lf 417827) (lf 6862999539014284247086) (lf 417827) (lf 417827)) (node (lf 6376087635) (lf 1112492472791433248) (lf 6376087635) (lf 6376087635)) (node (lf 2023655) (lf 999907978323410956) (lf 2023655) (lf 2023655))) (node (node (lf 3959676955) (lf 1008913531800387648) (lf 3959676955) (lf 3959676955)) (node (lf 105016045559963) (lf 8265105220901695832128) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101321437) (lf 15570878583) (lf 15101321437) (lf 15101321437)) (node (lf 141304358985967) (lf 999907978457628686) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10625756967207516225560) (lf 8412526029114077249560) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 70922862583857) (lf 98415821258766) (lf 70922862583857) (lf 70922862583857)) (node (lf 9150666052579048063144) (lf 108861987029018) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3178765) (lf 720660605996105754) (lf 3178765) (lf 3178765))) (node (node (lf 128104447385737) (lf 8855446048566051340318) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893165199) (lf 1071955127001006092) (lf 13893165199) (lf 13893165199)) (node (lf 9372026984762365821102) (lf 639588116121894924) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3293515) (lf 8707709967489032486944) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 1106053) (lf 3211615) (lf 127556637687840) (lf 1106053)) (node (lf 12550791341) (lf 9298194927933650157598) (lf 12550791341) (lf 12550791341)) (node (lf 1843407) (lf 1112477078420455438) (lf 1843407) (lf 1843407)) (node (lf 70926084202545) (lf 1044913188270882828) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1319053) (lf 963877533244899358) (lf 8707854098070271393852) (lf 1319053)) (node (lf 1466515) (lf 7084387489496965791790) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 990879885126164512) (lf 16846135515) (lf 16846135515)) (node (lf 136905641238713) (lf 8191345237617185357836) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 119859250970779) (lf 1135014321366990912) (lf 119859250970779) (lf 119859250970779)) (node (lf 12819325083) (lf 8855446067257749012544) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490593) (lf 127558113525811) (lf 141302345490593) (lf 141302345490593)) (node (lf 140203773386943) (lf 1044956069359222798) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813471) (lf 7896044216647034552344) (lf 15100813471) (lf 15100813471)) (node (lf 96716463925156082222497824) (lf 98416626565146) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1925227) (lf 1071941382837223450) (lf 1925227) (lf 1925227)) (node (lf 3326221) (lf 1044923084815204378) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3342701) (lf 9445795903220870905888) (lf 9463472261)) (node (lf 59927477755949) (lf 7084360464600666636328) (lf 59927477755949) (lf 59927477755949)) (node (lf 696341) (lf 720657307662549012) (lf 696341) (lf 696341)) (node (lf 1007667) (lf 6051225687487578062860) (lf 1007667) (lf 1007667))) (node (node (lf 117108257235091) (lf 1135014319756378152) (lf 129757942956140) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 9150666020136072118318) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103322218709) (lf 846766893926080548) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114816747) (lf 666610813397794830) (lf 17114816747) (lf 17114816747))) (node (node (lf 4093911053) (lf 1144031966183538774) (lf 4093911053) (lf 4093911053)) (node (lf 8389140541) (lf 9150593983432754987092) (lf 8389140541) (lf 8389140541)) (node (lf 7315693667) (lf 639588122027474956) (lf 7315693667) (lf 7315693667)) (node (lf 70927023611969) (lf 6936669407425293664276) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894308389) (lf 9150548914451132366872) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620096901280) (lf 13288669235) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 68727060930605) (lf 999889286357303332) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309861) (lf 891816090647625754) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 8707854084876131860516) (lf 13355835527)) (node (lf 1433647) (lf 9298113868637915480104) (lf 1433647) (lf 1433647)) (node (lf 1108003719927611542) (lf 1112519959777230868) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 8707583855704349605900) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893331) (lf 954870335063883822) (lf 10268893331) (lf 10268893331)) (node (lf 1368215) (lf 9150620987438333214772) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 135802302988336) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 114852675792886373586534460) (lf 720654008926339086) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 52228882915343) (lf 1144046259834699888) (lf 52228882915343) (lf 52228882915343)) (node (lf 9298023808194401697964) (lf 9372081014206750490710) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611172) (lf 720654014831919118) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 141304359002353) (lf 9445453623052120358932) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412490009117514285188) (lf 6862999530218191224862) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1695949) (lf 129751499767859) (lf 1695949) (lf 1695949)) (node (lf 9298240007368016167084) (lf 127555966402620) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3522869) (lf 9445723842328297963546) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1206988890263601156) (lf 3277185) (lf 127558113525808) (lf 1206988890263601156)) (node (lf 62126769446959) (lf 8412670155297269645356) (lf 62126769446959) (lf 62126769446959)) (node (lf 991317) (lf 1062947928685772826) (lf 991317) (lf 991317)) (node (lf 16980549845) (lf 1062926485121531916) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954912905) (lf 1144021519816441908) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416622745) (lf 9150593969139103825978) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 990895284127760444) (lf 1843297) (lf 1843297)) (node (lf 139104127525053) (lf 990869989521489934) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8191210140627843104918) (lf 8264898033328603856920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 9372081032898448162936) (lf 12953575611) (lf 12953575611)) (node (lf 132506789404901) (lf 108861584375828) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171700960) (lf 1071965572898340884) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 8486285992611741450374) (lf 8855301933377975222302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15906480269) (lf 135799081664524) (lf 15906480269) (lf 15906480269)) (node (lf 140203907735783) (lf 1062971566977810526) (lf 140203907735783) (lf 140203907735783)) (node (lf 3522881) (lf 108862388961312) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 8191345248612301635616) (lf 1204359)) (node (lf 15772115119) (lf 9298275992726942973982) (lf 15772115119) (lf 15772115119)) (node (lf 1974497) (lf 846754799298174990) (lf 1974497) (lf 1974497)) (node (lf 141303419363565) (lf 5682263784414951669772) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403094675) (lf 1116999920575774750) (lf 9445732868219250393148) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 8486340039101441851438) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967070875) (lf 127554086658080) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 9445723834631716569100) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214813709) (lf 1026937276360065108) (lf 2214813709) (lf 2214813709)) (node (lf 35738222026805) (lf 9298194946625347829824) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248821409) (lf 1071977664975962163) (lf 17248821409) (lf 17248821409)) (node (lf 9445881518900173848766) (lf 1044957168870866958) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123708011454617) (lf 9150422813661565763608) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421857) (lf 98417029218336) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906726115) (lf 846764700003172384) (lf 15906726115) (lf 15906726115)) (node (lf 3260687) (lf 738675004505620506) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 990882084149395492) (lf 11074117765)) (node (lf 59927477723149) (lf 7822257249148155150376) (lf 59927477723149) (lf 59927477723149)) (node (lf 134155184283858) (lf 81367283400724) (lf 134155184283858) (lf 134155184283858)) (node (lf 2007267) (lf 8117261023746805940236) (lf 2007267) (lf 2007267))) (node (node (lf 117110136316053) (lf 878307491996762156) (lf 1062977070173093980) (lf 117110136316053)) (node (lf 93696104730989123072213014) (lf 7822257255745224917044) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1135030266232520916) (lf 990890335318802468) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846119099) (lf 1044916486940033038) (lf 16846119099) (lf 16846119099))) (node (node (lf 6241296397) (lf 1117015865977405536) (lf 6241296397) (lf 6241296397)) (node (lf 95509714830349899919687724) (lf 9150621005030519259220) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 130307766132963) (lf 738667313829806092) (lf 130307766132963) (lf 130307766132963)) (node (lf 70926889525345) (lf 8707556838504631844884) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 88255274414894044026257412) (lf 9150666008041444212760) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 827477) (lf 120955406614579) (lf 827477) (lf 827477)) (node (lf 13429788193594314407980) (lf 1153011673688178724) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3457321) (lf 8707709964190497603610) (lf 3457321) (lf 3457321)))) (node (node (node (lf 10268778631) (lf 3219847) (lf 1071984265669754916) (lf 10268778631)) (node (lf 11745419407) (lf 9298167911833444024360) (lf 11745419407) (lf 11745419407)) (node (lf 712789) (lf 806232304564568090) (lf 712789) (lf 712789)) (node (lf 8121131093) (lf 6936714439023520940044) (lf 8121131093) (lf 8121131093))) (node (node (lf 10671546515) (lf 1080971124630487086) (lf 10671546515) (lf 10671546515)) (node (lf 1515577) (lf 8855301948771138011194) (lf 1515577) (lf 1515577)) (node (lf 140202833862871) (lf 135804450734128) (lf 140202833862871) (lf 140202833862871)) (node (lf 139105067180253) (lf 8191075022739054264334) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357615255) (lf 6198817661073102192664) (lf 88521357615255) (lf 88521357615255)) (node (lf 1135012671898681516) (lf 9298240000213807661152) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 131407277777123) (lf 108861181722638) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358969569) (lf 8707601874500905631764) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 1368103) (lf 9150395795362336374814) (lf 1368103) (lf 1368103)) (node (lf 1695939) (lf 135805659054190) (lf 1695939) (lf 1695939)) (node (lf 9298240007367613317292) (lf 120959567724636) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3506487) (lf 1071984264998666266) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1171471) (lf 878304192119652376) (lf 1153043558988234800) (lf 1171471)) (node (lf 62126769446953) (lf 9371900847131911159852) (lf 62126769446953) (lf 62126769446953)) (node (lf 794649) (lf 806234503990509600) (lf 794649) (lf 794649)) (node (lf 16443416757) (lf 8117414146134136815628) (lf 16443416757) (lf 16443416757))) (node (node (lf 6789122479188201341064) (lf 1026927929907249210) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16711688377) (lf 9298239979323086733370) (lf 16711688377) (lf 16711688377)) (node (lf 8657838175) (lf 127555965780019) (lf 8657838175) (lf 8657838175)) (node (lf 9335178535360133824700) (lf 1071934784022118414) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214846489) (lf 8264916047727113371672) (lf 2214846489) (lf 2214846489)) (node (lf 12819325103) (lf 135802302988339) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404841) (lf 1062930885047582740) (lf 132506789404841) (lf 132506789404841)) (node (lf 9482770504547611443392) (lf 8781641052375011262484) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1333096278779019300) (lf 8265096195010743402526) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 7449731087) (lf 1112510063635562508) (lf 7449731087) (lf 7449731087)) (node (lf 140203773485287) (lf 130857454076014) (lf 140203773485287) (lf 140203773485287)) (node (lf 3260741) (lf 1062937480237809696) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597587) (lf 3408231) (lf 9445723845626832846880) (lf 1597587)) (node (lf 128655344124076) (lf 6641611585233067819048) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698586323) (lf 990890333842407438) (lf 14698586323) (lf 14698586323)) (node (lf 17248952559) (lf 6936642381429482881036) (lf 17248952559) (lf 17248952559))) (node (node (lf 14161240211) (lf 878297596123529256) (lf 9445795918614033694780) (lf 14161240211)) (node (lf 134702591025317) (lf 8486367060699206123566) (lf 134702591025317) (lf 134702591025317)) (node (lf 1810525) (lf 1062947929088426016) (lf 1810525) (lf 1810525)) (node (lf 8523849851) (lf 1062977064804384780) (lf 8523849851) (lf 8523849851))) (node (node (lf 4093861909) (lf 1135023667417153620) (lf 4093861909) (lf 4093861909)) (node (lf 4094124085) (lf 9372026958916594040896) (lf 4094124085) (lf 4094124085)) (node (lf 13060772241828668530722) (lf 130857453862963) (lf 13060772241828668530722) (lf 13060772241828668530722)) (node (lf 70927023841393) (lf 1062977064938602510) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 1351843) (lf 8855301930079440338968) (lf 1351843) (lf 1351843)) (node (lf 141300197728441) (lf 98417297653796) (lf 141300197728441) (lf 141300197728441)) (node (lf 16846282987) (lf 127554087354400) (lf 16846282987) (lf 16846282987)) (node (lf 3244315) (lf 8707601877799440515098) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1543626759) (lf 3457393) (lf 891816091318714404) (lf 1543626759)) (node (lf 12684992653) (lf 9297996775047603634216) (lf 12684992653) (lf 12684992653)) (node (lf 1098999269653364884) (lf 846775146168942612) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023635) (lf 9445426597056309575692) (lf 2023635) (lf 2023635))) (node (node (lf 954862087250813074) (lf 1026927928967725100) (lf 9445804952201567518828) (lf 954862087250813074)) (node (lf 1515671) (lf 7822284277342989189172) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 127555362652196) (lf 1826911) (lf 1826911)) (node (lf 70926889558109) (lf 5903651735997144842254) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10478164998020239933452) (lf 1080989267981631588) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 103916399665325) (lf 9372026969911710318676) (lf 103916399665325) (lf 103916399665325)) (node (lf 130307766132901) (lf 990868892963012620) (lf 130307766132901) (lf 130307766132901)) (node (lf 70926621089857) (lf 720657307461222420) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 99517413531813) (lf 8264898036627138740254) (lf 99517413531813) (lf 99517413531813)) (node (lf 963883583311200390) (lf 122054918258739) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 139104127639725) (lf 122054918258736) (lf 139104127639725) (lf 139104127639725)) (node (lf 3260721) (lf 127556637638682) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11342520453) (lf 3441021) (lf 1062952873400696880) (lf 11342520453)) (node (lf 16040452239) (lf 9298239969427482083368) (lf 16040452239) (lf 16040452239)) (node (lf 8120967255) (lf 84665818284058) (lf 8120967255) (lf 8120967255)) (node (lf 8389566517) (lf 1044925282898968588) (lf 8389566517) (lf 8389566517))) (node (node (lf 14429642887) (lf 878307492533633076) (lf 14429642887) (lf 14429642887)) (node (lf 8120639541) (lf 8486457139288823463994) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 135805524607024) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224719069) (lf 9445453619753585475598) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 87421577519247) (lf 8264852997332330070040) (lf 87421577519247) (lf 87421577519247)) (node (lf 4362592287) (lf 9150666049822886068324) (lf 4362592287) (lf 4362592287)) (node (lf 131407277777063) (lf 1062927586512699406) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304224751857) (lf 1071938082557001748) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11342766243) (lf 8264979101420431556638) (lf 11342766243) (lf 11342766243)) (node (lf 1925315) (lf 1112470481216372748) (lf 1925315) (lf 1925315)) (node (lf 69826572574767) (lf 130855172374638) (lf 69826572574767) (lf 69826572574767)) (node (lf 3440955) (lf 738678303040503840) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9961593105864873598986) (lf 1008913529116033048) (lf 1071986461069115440) (lf 9961593105864873598986)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 135800423841824) (lf 1794139) (lf 1794139)) (node (lf 974935) (lf 8781496932788888633356) (lf 974935) (lf 974935))) (node (node (lf 828750302635278472) (lf 1144021520219095098) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11585104751533025091634) (lf 9150539929242110165056) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 6510321697) (lf 120959567585372) (lf 6510321697) (lf 6510321697)) (node (lf 115457138711704186634747966) (lf 8707709957593427836942) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4362346521) (lf 7084360455804573614104) (lf 4362346521) (lf 4362346521)) (node (lf 17114325167) (lf 98415687041036) (lf 17114325167) (lf 17114325167)) (node (lf 136904835899561) (lf 738675010411200538) (lf 136904835899561) (lf 136904835899561)) (node (lf 3514795) (lf 9445795896623801139220) (lf 3514795) (lf 3514795))) (node (node (lf 128104447402121) (lf 8855401012569777553438) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695887) (lf 1062947927746248716) (lf 1695887) (lf 1695887)) (node (lf 140203773255855) (lf 1153052355618406510) (lf 140203773255855) (lf 140203773255855)) (node (lf 3195211) (lf 8117414157129253093408) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 2483134469) (lf 3195245) (lf 1062977066146562080) (lf 2483134469)) (node (lf 33538393350181) (lf 8264925063722461151272) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698569875) (lf 1071955127135223822) (lf 14698569875) (lf 14698569875)) (node (lf 17248952553) (lf 8707529812508821061644) (lf 17248952553) (lf 17248952553))) (node (node (lf 5704458261) (lf 963877533915988008) (lf 1062970471626932316) (lf 5704458261)) (node (lf 6936804533563976614036) (lf 9150539919346505515054) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8389369941) (lf 1112519960582537248) (lf 8389369941) (lf 8389369941)) (node (lf 17114833147) (lf 9445795892225754628108) (lf 17114833147) (lf 17114833147))) (node (node (lf 6241624091) (lf 1035945575126450262) (lf 6241624091) (lf 6241624091)) (node (lf 35738221977645) (lf 8265105231896812109908) (lf 35738221977645) (lf 35738221977645)) (node (lf 15772475619) (lf 1071986465699643500) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808609) (lf 9445795893325266255886) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 1859747) (lf 9150539907251877609496) (lf 1859747) (lf 1859747)) (node (lf 1153027620231151800) (lf 12013600816) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1941613) (lf 90169080676388) (lf 1941613) (lf 1941613)) (node (lf 3490079) (lf 127553683980314) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 9445579732637779984420) (lf 11208302727)) (node (lf 130304812884133) (lf 9371810772940340330536) (lf 130304812884133) (lf 130304812884133)) (node (lf 118211661586583) (lf 127553281351700) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056371) (lf 891800696545083404) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1144021519279570988) (lf 1237015) (lf 1237015)) (node (lf 1466519) (lf 8265096207105371308084) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 1071946878650048548) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672658419772) (lf 8707556835206096961550) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 18144022421519) (lf 1117019164512288870) (lf 18144022421519) (lf 18144022421519)) (node (lf 139101174472885) (lf 8855446079352376918102) (lf 139101174472885) (lf 139101174472885)) (node (lf 9003074085041039229092) (lf 1071933686255829004) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 116061638510497148122693696) (lf 8191075026037589147668) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 125906229502117) (lf 8412490003615593103390) (lf 125906229502117) (lf 125906229502117)) (node (lf 745551) (lf 15570370611) (lf 745551) (lf 745551)) (node (lf 139104396091565) (lf 140746616209456) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391797) (lf 8191345245313766752282) (lf 3391797) (lf 3391797)))) (node (node (node (lf 106507) (lf 3408255) (lf 129755660517424) (lf 106507)) (node (lf 35737416622125) (lf 8265006130714777223212) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120885273) (lf 990876586591281178) (lf 8120885273) (lf 8120885273)) (node (lf 16712114405) (lf 108861046784012) (lf 16712114405) (lf 16712114405))) (node (node (lf 10330428900450345598996) (lf 1035935128759353396) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639529) (lf 8265105217603160948794) (lf 8120639529) (lf 8120639529)) (node (lf 9371954918371161194702) (lf 140749501890608) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304224522429) (lf 1044925283033186318) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 122606218043535) (lf 9150296712871999160344) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341883) (lf 9298276032309361573990) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394310) (lf 720657313366802452) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 141303956250849) (lf 8781496937186935144468) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 15503515811) (lf 7822284265248361283614) (lf 15503515811) (lf 15503515811)) (node (lf 1941709) (lf 1112477078286237708) (lf 1941709) (lf 1941709)) (node (lf 110621361578709332567638062) (lf 1062970467466182748) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3350935) (lf 1044925284241145888) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1171597) (lf 1135014318682636312) (lf 1071965575582695484) (lf 1171597)) (node (lf 417811) (lf 7084360467899201519662) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 108862388985888) (lf 8255168603) (lf 8255168603)) (node (lf 2023639) (lf 127556637523980) (lf 2023639) (lf 2023639))) (node (node (lf 85232590957989897410068490) (lf 1026927930309902400) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 138001528627387) (lf 8855401031261475225664) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490653) (lf 16577790150) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358985951) (lf 127556637540366) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 10805829785) (lf 8486313005409049673752) (lf 10805829785) (lf 10805829785)) (node (lf 35738221944865) (lf 135799216603150) (lf 35738221944865) (lf 35738221944865)) (node (lf 1080992019110461608) (lf 990876589544407066) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195149) (lf 6936696432321592819738) (lf 3195149) (lf 3195149))) (node (node (lf 128105521160329) (lf 9150593953745941037086) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040845519) (lf 693632411363393550) (lf 16040845519) (lf 16040845519)) (node (lf 9372022478413690945710) (lf 6936615359831718608908) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3342667) (lf 8781496943784004911136) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p31046 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a47d44f7f9fee04747bf477f909e1dfa915c3ab07b5431614190c4a45323f4484871f1209489e24184aca44b17b48e452238d521c32910c6bd0b5d43ae8758272a43f14940e4521d84a60b32903c4b1095a1a943339206a4270dac909816a86170a0c1b8830aa43348640938111025638ba90dc2572185486690c8133023e389290cce4102363e0a90bc2830615485612b85990429484e15b839c888f19fc22351e98c8e47a41d683daa4230dfc139520f8b3a191a8e2c197043146fe8e291be8f771f7c3dd520d8c621ba2905c24504ae16648d05209811e02ea8f3c00f0215473e12b859923cd1e7e407879e903f207c42791cea40f10ac902d1f10c8d480e00983daa403056c8db51ff85860e728fec3dd082147ee30b8410a3f3185420851f789be47d633f80d5088d47ce0cb81c8a3e30eb42cd83daa3df16748f6c59b0c8d47ae30f8410a397095c8e55149890645228b3c67f22cd47a62cb85950c8d479e10d801100f90e4e1c982cd0d121dc28f2c48f020d467e0cf821a8a0f141c8cf51e38d4a086a8f0c7010bf9477e32e86eea3a300bc8e851dd875a191a8edc483238d47660428d90946f065c0e14a2b946e0c3c51551d785da0e728eac0090211474e247810a8f0f1f7c3c351d1846601b23d1c82f0f45473e3da8272a39b16648d1c21b2346085a8e5c5990bf947262cc821b00320f6a8e3c59907b54716241870109fe138a8e1c2572383166488e51bf8a020f9424184e3095a12c438291bd8cce1ba28ddc08f0de146e62cc821aa36f023c8dac48f020946ce1e0839aa36319fc33d84e4a35f19fc33d84dea35b065c00d51ab857a190c2b051a983f201728d3c6870c8d46961808106a347065c12251a1832e086a8cfc70109c51b6636686d90c8d467602083b8a3370f341e386130aaa17e28ccc231032e071a8cac22907374654033439387260e6c1665197850e0a1400d51958f4a16ba8c9c55507711ee640587b8a3230f9c036518fa31a07dc166518d83fe03ac02e518b87c6439a8c4c1d3037120964058824a30f0bc407b518587a60f6427051838bd617941ed518181a21112898c67b06e644c2386c67b0e1945fe34b86730e2e175c37b517d9c7604747f451498a0212c23ffc7ff07891a4e33c869290b7452442d517b8f1645e6427881ea1ab19e486a517785ea43528b5c57922d545d61b68753074945ce0948f9c85f309ec07e82f8a2e309ec17c516f8fc245b642e885aa2d719e4179868ca2d30b0c1d25165a2ca019a8b3c415088d45963c387df0fe5458e16381628f83211c3e040a181420a323e9c85d0fa545862b7915ca2bf04746ba515d83b6158a8adc10f1e6145662978646a2af05a414651558cf215dc346479d84f60d7407e867105c203043ce51538cf20bcc32e85790d19454631e86eaa29f0ddc2fd513f8cca44fa8a6c2eb220b0db41cf479d82960abc882879c8f8f04c471747798ef21f1a146c2790519452e33d869f0e11452642e8840a28345040f847af90721eba8a3c0a3093603f479551458fca21164238844a07740c481d82251cad450e33286ea854f0a0415351418f5e20e4424513f8b721ba20b4c7bf108505960b282c302d144f608c8e248f431dfc42787a0a2773c9c08e8f5aa27319a437547e78ef21f9a89bcfc11d12043c80848199072206289ac6790cbe44cc15a868c907719e433182e90d191dee3bd883b0c5144ce28c85628f7f21543df51318d561c323e4c77b0f920aba3d6c8470f59205642e8814906f20e441b4f2382523c8a897c66d054944b60e185448f2b04740878f3c8eef1ddc3ca512b850619ec3558646a25319d4289854c85430a0415042a585020a92893c35b224b1a6c17bc27b05ed448e40a885d0f51448634f870aa23f164c88ec197042925c64b8846312d9446e20a84348de31224082429f85020a7a376c6f10c5a1bb288cc67f019a105422250f98cf2197c87b45478cf244622a0c67921f10e9e33e81df0a42158207cc5410c5e151a078c0f9056e03c21d1c3a705660e8a88cc2f30cc21a4288bcb0d16a21cdc5aa511596262d8438d8b62a2270554888c08f0209443e335853ca21b1d541b6870ca2170bc4102510990421fb641f87eca20f0bbc3495105908e1f2a1dcc3a9077143fe33c82f30d2510e687f82c30e1d10c621886310871440e316863d085d440606680f6a1ff19ec222863d0e1143de1798690889b43dc4cf89a7089a26aa87ec0af086943ee17a8692a1f30bd434850f7a1ea2684228899aa1eb115c2318998a1e7078c28c8560a1e3197c34550ef803e088403390ed84e243ae3bf884f0f69200e4178802a1d3077c0ee85faa1cf164c1ed50e58b1a0f6a871c23b0b911e9e40587a6a1c3122c32350df85fa054c08150dd8c2216342e450db849a01d286cc48f07b506b600f81ad00cd084610883da80cf017c03350d78c36172286ac65d0d1d01d60308074a1a70bcc10050d185da0e92867c6050b59433600c80110aaa0ee2864c3790d3e4322865c77d0f1321343c440e581ca0b323d2c82510161e120d6c1ad0f0220fc3d250c98cf613543a4870ca18f19f40ed82cca18b0dcc355830aa187100c03e50c185da062c07b45f58cf617d485fc1e30ac942f60ed8560a1770b4413c81a9063e0a2a85cc0cd088906e6289854a83630f5c0d881b90035) (ReplayFast.packedGroup 6 0x4ca600f822d00cd4c9e1bc8710a64b12b425a84770d664c8e3e6881d0b5d46161e9918509be0de438553218f5e1f0a972d2e522214c7e1ec85c8a63b1224256531b87b212b298cc02d00d94c5e35984b0a4cf0ffc93343c5878a200c2505315800a1e02989c6db0a1a12c4988c3d90b894c3e3d28066a61b0074033530b82e209ca984c7890f6546a607591a8a60f15641665305801e0172981c48f02d54c062c685fca5eb19b497a52898b324a22903d2070f9d4bfe3fa84c6a5fb088c2c492fb25ad4b7e24692dea5f720943e752f98fa2212a97bc0250a560ec297ac1bf05414bce263843b076d4bc61268076a1b70fbc86d52ef85ae1a0a3d6c7ad03e14bb625884ad0cce1a8432352eb8d564ba61b9870aa5cf12240b592e586e20422971c8050d7d4b863c59179219d4b7e2ce83daa5bb04ec1f780770bba4b6e4188790a5b30ed421e8646a5af14ac86752d587c61722969c0d50891433e2c490cea45f07dc91752d18a92176a967c48323154b361f587cca5970b9c15152c9875e23fa941c42b253148760cb9282849f093c90e415f82be058416652c7883a111a50ac26314294b160478108a587164c91552c1890612aa95fc1b5003501161d383bc8087010c02282cca467056491952bd8f921ea40f852878036122404781090de20dc495b83a923164a1c0cf83f90c8e05ac215843f084148ee1d4923aa577012c16652b987da050c03952b787c61b8421684b2a1b3163486c52b585ce03da959c59921b14ac610a821903b24abe1b7825aa55b0f9c956424187ce0904017806ca55b08ec03652ab8442019a954c58704354a9e0cf8522a50b198c94252a585d6080a951c3ed028e01da950c08f016606ce0d9801aa53f02cc33780b4a53b1434258529b8f161dfc03352998b22163c3235297816602d494ac66f05410a9e33682a6a527067c2a152918386071c29d82a2a51f1b6c2e5528da462191c2c883daa5170b0c890528984ae086a3fac7f5100d4a1e24983090211464e2c683fb0c1a464a942c2e90d1d48ee2c69244817b48ec15140b7817a002405b5283846a071a940c4870912485a93fc21d00cd49f62488646a4f7095c87c522b87c6171437086cf246248ac3235279846a172293bc6d50c8d49d61f192738db61712938c41b09ae1112937c6b30b89456629a9158a4db1d1437547cb90321f2a935c415088903b62c6860d0b91039607680e4a4d30dbc90b519b8e02466a92bc02324ad499e38084dea4a30094295925086171abc1855265859a033e06780d30035498e35985b0a4c31ae430485b2a4bf19042a2525d8aaa0ed286cc3ff21b1496e020801aa4b31ae430485aea37f0ffc8df52578b5a442492452558aaa15fa8c4c1992311494e31e8446a4a310941d8524f8a920ee2926c4790ffd21960ca801a8fb71f6c432524b884a1282283c48f0a0d492621483b0a48f00c49235207906217728e7c4790fe9472e2cc91ab87f6464e2aa85faa31f08a4429518d81c203a416651898a62153c29150fd87fa011c03e50f5811e02d2433c3fb076d21762ab81e690ab1e2c3bf88538042019a427c589049a177a426c0470fbd211e02083a9248520fe40b88050d8120f620191ce90730a0c903482f8052463a3cec16f0f3920a6014918c8a0f0ffc28348138cea46223cac1150f29204633790fc887319ec21c480f88e243d20dcc6750371153633a854c8a9719d42a546838ce21a0a37cc6730df11bee33986fa8def19cc37b40ff80c603fa03bc06100ed0a2e13c828a851f09e4147407180c201c2039c06100e51fa620191ca8fbf0fec8c947db8fd21f6a3d8c7e90f611dd642387748f271f7c3c947f5909e1fd23ccc80f0f31202e41c8812900b215442947d590aa1f523cdc85d0f351f7640587dc900320bc43347fd905e200228bc83f0a2d001641f80048f9b21343e64773909a1dca3fdc84d10511fe642688048c5320f431445179022145a1e2c7fb07891fde3fc83c48feb1fdc1e247cf8ffa0f123e6c7f507890abe3e782ae8f971f3415747758f960aba002c77500091dce3b98004a2ef19e48bb517f86c645fa8aec67d22b9458633e9160a30310748c051218cf644828aac2f322a944d62b49134a26719f4899514d8ea64532886c67b221943ee33c90faa1e319e487851078cf2441a87bc67921ed43ce33e90f2877b0ea41de43b587520ed2384c67b0e111c4633d87108e1719ec385442187561082348c6790d211a3633c868c8d1719e4345470f8cf61c3a04cc28701311a3e33c868e85470a0415145638cfa158a85fc67d217d159633e85648abf19f42af50bb8cb242ea85ec67d2179158633e856087770ea41dd43b787520eda291c3ad0a4543361fd90cca17319fc85c44438cfe110a225c67f0895111633f8444889319fc22451538c7246aa88fc75722a543e611a911e8aef15dc87c482d905a20264178808841300541048108a48f0b340748295016549161fd83daa463121c9185243805646b2920c51d003548fe1e383d1095920c64058830a47b1bd42ef523b8062071a91cc6a5043148de01e803f059907360fd82cc838b073400581c4a46b1994377523382ae0b32918c4850c8d48be0ff82cc8fa30abc3f487d0a3bf1db48ef876ea33f166c8cf522d8b0a160c28c85649eff3dfc71e8e2b022639ba7bfcf7f021e)) (q (ReplayFast.packedGroup 6 0x4fae11e806ca7d3076410253e785e208029f2c43b098d4f8e1638200853f0b9c14f53e18b3217fa8d4c02b23514f5e9eb8074a7bf0f5c00d53dd86e20b3209fc037027e01ca9edc08f2222124437893d9a53e10bc05a53d78f2220c42ef53d580220e9c1dc53d387e246729e8c80d0f2601ca9e7d1310bfd4f36049814f02094f2e14c81c2a79308c488e53c783e606540e153c5847e164c90453c38a7614cc323531f87964c7a9e0c2d7051d4efe13d835d0fa14ef617380af01e94eee0e99128a77300c414c81c9002a0a140ca9246a76f0d0437653b38602085a9d4c411099e49729c1c23523894bce0e381c503320a6c32352bb88f21fe43c484ed2572050c01a92f2a413065c1808218a36708a403350f3878208b42d6508d845246ca7d7c4fd0906446c33384b096071a9c99b4af781aa1112567c56721e52b36116916525ed2b2e1ef8503158718742084ac18d66139c2504abfa70605aa55bc04925752ab69dc8ab694e7016c17880ee93ff1bd42ed499f93de1b5e2338461161105160a29209275219a437086670dae1b9432e8427133e27d47fe8ab709f60e8c57949f5811237224cfc9f5084e0e8c0c5899f157e02744cd499f88da11bc4cf49f5884e27bc9dc8381011236ea4f7caf308da2bda190c12d02423ff20a2c6e1028a0c840448d6e864305143338669016e05fc318865d0dca1b849d4920906420f7404184ad1dee120c24490b9211a3ebc277814713dd0c860a286670cd202dc07080e703161b849d4920913fe27d419049ff89de379c4fac3dd244d0c8633486670cba18c422289f506422b0c55f8451158127d65848af308a22bf24f7c9ef13fe11444fa49e994e611ac53249c9832e072a1a8d1f30489051690493a90cd21b8433386650dae1b949d983dd095a120c24481451ffa423427983a3156e0d420a2c6690cce19940a289c927720e8c55c49c986420e8c1a8caf3075e2c120a2c6690cba05141a883a3157605ec9db435186420c5c1d18ad1061644c44f48b1b02e612fc80d41458cd2199431887390e3e1cd44e48279062e0b5c1d1814515a60c2c4f690b902e62c0c25d901a828b19c4998913122960d441bb8379159e2b2c54389d30ba2179c0b98acd20363e240ea81b9028a1f2a4e4c3a3157a4cc48988379155a272407e81731f114ee61c193b6a76b4c8414753b3816e4ecc7a18f5d0912044479753b387ba12b2904d3a90cd21b8433386d70dca48249d993b5277202dc7a18f5d024e021470f53b9874625dc55b8123276f0e047f74ab79ffa0e1482b497792ee027c55b53b581124ece333866924121b84372850b27652ade04e8ab6a48b0ea492253b3816e35bc6cc81231b9125de4bb80a313254eae02383fd076d49761fd925ca4131b9432e86650cce1b843349209275637b42078584a7630bb41d053af819a111a9d6c2c3056603da9d5c18d0cba1b9433286670dc219a490480f105e2461c16380c7017600c41005209831a016c904840f0b0a407a904c05524124eac0428e74a413049c0888123010a387c9048e32a75704840878f5d24123eba9d4c6d70dc237d49d486e50dc21b5c9d58f77275a039c8138127212d4eae37286d70dc24eac9d6c0851d3d4eae0969096a7531b8436b93a9011237d29d4c6e50dc21b5c84b86690cce409c05b81231eed4e9e00a81c8a74b13541bc870ea7470f9403653a185820e92056c67105c203043ba40a7815a029c00d5397888a11329c0d39727014e7e86285fca71302bc9c4539d846e0d3a065c0cb018e006a9cdc25104aa0b329ccc6df095d4e5e1149032a72b0f2c8fd524387aa490a9c9c60f26654e462979230a71f034400d538d850a067c918538b832e00ac0e453898cde0a92815c22f045a40aa819d38920ae08ac8195389844a088481e5381a70239d410f8e58a70f395c2958e96a70b1b5c33584aea7070dd41b891b89357198434849a793564e0c4d0846d134d4e0e239846f168126ae22a845b08ba26aa9c0c2290446089c72752ef8ca24bba41ac84510694dfe3e9885092d311c44b4537d87b20f449bdc67d0cf617e29bcc3d9079601b40058218a6ef01241dc5375806202ca593c08d01652c8e1ea82bf009a465a58fc4891b05203e22280d707711136226880f163e11642298b26963f2c8c2328b40901f11ac407845f163d4dce91b805ca6e34a8c6c151fb87ea47ea9b7c3e11cae0f749b6d04526d204a47ef536b845218142d75369811236a23d9c041076d12d6302824d0bb912be25783cb096901c613987b50f661dfc3c48067000201c296ec24d25b94d9e37a84c8a6cb08ec9b1c59304314d860758293852602ca9afc7850f22019c0008072a6bb0f341e5830126b704249acc01504314d5e0479355860204229a9c1c3038e15cc41d45cf8e1e1c24159862d0d1d171e2e383cd0b9d4d460f18560a21b133c886863d21711a8e00d919703ba0b32350c6a10d460f6a9a7c2f501ed4d360bf807902d54d2e003801103954d2602087dea68f1a748b8521786ce485a32ac655093e1b029a2c6970ded4d0e3a383770bda44829a0c6690d4a485c159836f21f20a8299fc71b06b20e2a99ec62d0c62133c22282c30e194cee2f3870ea6730d5c1c55337a3061c2a99ac62b0c6e10d2999c58d0b954cc634f870ca65f186c996c3df08214cae24183ff07b5) (ReplayFast.packedGroup 6 0x18c434744b5988212d41148c2e896b2e043f9833b18760084030827f04fa019c3c2877d10621dcc01a8c39185a211c1d483dd07e230bc9e983b70a92034420e80990912471c1ed80730b0e0fbc25a4b698c0a17723f9c0210fe63104295822d286631123f9cc2f0fe630d41158593067630ec1f18b81004209ec13e827925561e143dc87a70fba06bc2928c3f18724d24039824d16ea171435986db16d20cba5bac6010c3209cc5b4c38118911fce2c9833b18760f8c01086e7047217342928c2f0f1b4aac11087850f4e4b5a1dfc5930b950cee1df833b023a04bc61287f30f0e00840998c350f1a46cc9558c41278a30b23c6c3bf025e30ba1dfc11d077e315c19d811d0fe61e1c09983bf18b62da4014802100ce08745fd806f23664aac6328c510b260a6488e9383278e4aba1dfcb6900520cec09981290fd604743c48bfb00e60fbc1df824d00ee04e43c680e727b50efe5b481330252125c63a808f0052039c1df929f085e105c084830119852da619d87f30f0e04cc0948021023a09dc5c28ba716d22e345d1808f21be31ac5ca92ab17391e5e23c84c686770cec08e81290f2e0224626479786761e5c09480290112323c63f8b7510520fc49e983b70ab22db4047849704ee04cc21f8c79059a0bf4084848f178f1244222482f87520fc41ef90e6800b018413f827d00091e5e097833b011204a461341d786024d64081414f8052444c07393db00ba054c0a78029011e006c0eb882f0f2e05aa3c6cc4d27f231e2002c0050f1a436a19dcba7084a2efc01083b10a4a0fc45b48277025e04745c08b85011e04cc0948ba3171a437c6358b9525ee2f1c1ef861b265e061c888943d07b24c7c19d85c498d700c498a4c45845a4b5a5fdcc4517f510fe066843f27b131160948c45269202246474c45811231fa5fdc11d025e09dc5d38b69170a2e045df808f0fbe001c025813302522e8c5c68bfb21be51125fdc00f04ee2e9c5b48b8517462e3486f8ab6979719b429e4b75808204a463f47978052023c073805d01660b949508202877f00a407390f481ff453c2fc4073a12e2fec010908b00c209fc13e9465188a2dd43b980050efa1e3403380ff18d60efc09c807307da344c0aa8c9b0252049c6878cf107ba13f465f43bfa8ca311407f8c6b011e425c5fd86f1287a343c099830119e103fe84b8bfb0042018413f827d28ca31145ba80050f2e1e3408e810f0236343c64d8cf107ba03fc0a38d1322921b9c68e908f19b103fe13f827b077e03fa5bad09717f62dd413b80351a022f2c1f893d328b6343ca338c6b021e424aa33c3b700520ea404784890de2042400d80d506e24f540ef88290599519684b8bfb0242326c0448bca997f122425886e71a3a12b45ba8277045a32fc904859b06024bb420c8108a8b704a48495445a31a0a4a9fcc08f27f11406241850109594f2e01893caa62b0a64432918d26e94b5e13e8279003e06ba84cc61d0b95422e8459097810a2f2a845cbcb17f608748458cbf046233c409390938112326a847c27f04fa4c548d9508b9a02007c5ba827704fa09e41d4804107e20ee41db80670f0a1e9c0d781ab0a4a14ac0f48d171a3a15441ef85930c364cbc04483db245617142c284cb0eb21442840c22325ad416624484b2a07f05548da50018b260bec10b483987ba0fcc27e88389b9b37348494ef98fda39e621392f69b9b373473c80811df139e681f90591b9a516c73c90972116008403387850efa20c43c4908100820fc49a483b9213215241f7824d2002180430d94450bb940061ee90591b9a423c80050979b9a4004a2d81291cf140060449000a07f4164a2d8e791b9a08741148221212e40fca31c02b03fa065c29b81c6a8c30934877545f8c5e197c2b2857ea8bb0bd4347545b810a3732a2cc0190429515e1fc83daa8ab029400d5453894a0f6a96ac59325a951469428584a89f0f6c8eec3ab23b947e61fa91f8a89b1984345544b89aa1c32889c48f222551262c98214a5770fb495d544787e2462a185c3e526390406080830aa88b162484b53d182860fb4276847927a1423e1f7824d00ee42040a183f1211e510e27e8410a883105422152cd88f24b32a1fc477238d50b61af869d05ee1f6c37b4169a85a05a4977543d811e040a432c3a9009621922fbc12f025a370a2f9c5f30bee0f6aa1dc69b0d81486608a81191d153dfe90c8f7ea87319bc05792caa86f0b7c3415435865206a414554338f4e1e1403351258fa64492a18c64b0d0550be32b828ca1ff15e487f542d8ca20a2aa15c669054150a63ad82ef21a9509e8b69344a84b1a6c8b8542386ee1c3aa10c71b283f1a5c37c541d8d82201442153d787de4f5a566c0211599506e36f84b0a8331a7437c54178cc60ba434843bf877e01caa0ac6dd0b95504e37385ca8fef1fb43fb541187520eac9d7540f8e8a4352a06c2ef0ea244123d9c3f10f65502e3308540a813078c12d482d8bc220b426253d1a7a2131a406c79310194c2603b930904e50a46015829103f2070aa03c27105b209caa02c2372745500e10f9210a803007c95553ff89124d529fec6e50c8d4fd624183f327e9469624491a4a7f70b3412782fb04254fe61808102a7ef0a440fd81c2a7eb13f427153cfa79e46e29f9d30904e14fae01793eaa7e30f9401693ef846e01b29f6c3d70bfd))) (q (q (ReplayFast.packedGroup 6 0x4c1c1dc4d19805607e468c49c984622722800c299016d096612c90fc985b0ff46164ff7844e48827c1c5890c0a4c8a79ec3e523a121760cd885c9e47065c79141cd83ea0732791c3010462084a68cc2950385343e09e8481098d33c611b830126ba4de48ea806c99d345e43da4ce58dea2c5a666c08f26e913b623c84ed25fd2db60318b6c9987123c68c4ca18a72191a63ac52b044616b2631d2ed07b5316e13e8846989b122496247958f2a3134090812f1f0531363ca8f231e5530f60e092be986b056c8f390c2985f0f2c1ec85ca985b19f433f80470779305660a8133025e3ce260acff7025a3cf2607cfff02664052605c415085d300e08d812d1ab92ffe212842718792e8e1f1928c81db0f1c0764b6d89021f325b5c287050604220d5cfdd023a3dea002cb6b000a06ac5b68c0283572dac0d58005024e08e46074b9d8b0e49ba5bdc5930b892dae0418b6b211e049c0408ba296df186c2e24b6b847206ae00281ab16d62db60448b7a96d700140d58c0316d6043c5ff4b6b800a06ac6018c0b024e303c5b58c150dce30b48004b6b800a06ac0948c02861312249ab42f5832e40aa13bc66b086906ae04182f516d62db45ce8525035630bc13b8c6d0a6e323a13bc52503560f7c1fb8277024e04845b78593194e316c61a853b0912023c1ed8109061247725cec2f516d64b5430e83a316da0fdc6178b9d189a31e46508489044a0e04457918a973b0bd46178b6b25aa18741d1861116da0f7c1fb81270242316c61a85931b9a33c424492010b9a0e141ed8ce922961bd44844b6d85ea330c0938c7496d70bd467281331a1e31e217ac3f72116318c5ce8525035630b466685330a7609dc17a810f16da48c43b9918b06060eac9e142f58a6614ec13b8b6b24621dcc8c5830307560bd2666cc6d021e3142616c525035612249e28c6d02424d5c6164b9d81022e72631d08b0a4a33340d58c630b264ecc03c81d6999b333463a508ba1161b9c8005093811e00c414c80baa117422c094908f81022e32845c081175d40061ef9000999b04a46664cad892649f2631cc63023a32b2631cc510a6e318a815c21924d208520ebc59303ad40062c985cc99cb33940938c86939300c414c89c882a7054c43292469a3b003400c81c29a33023c08542a18cda0a8268bc62d0c76150a689c67f01aa0b32687c12702523392683c59304321dcc9494d0387d648f2656ccad0a6e341a680c0c901e510fe068843e99df0fc49d44ce380624a8266cc3e32625213e302884e82d30b5c0b44cd18ca650d2664c729286132fe114902a995700a49b04b23857a2c8a651c50d2729326e1ba934c8047008c9244c65846a518a62fc2392001315e01593c698930d64a104c4586be5062620c65127812b2e1f98aca987f08c49044c3b86724d025b9c0cd269d2dc61af93468a0f055428347dd87ca4c623c6c3e527d51dce2c993828833166c953433b85ce4e22197c0cd22cd09fe2ca918884fb19fc8c0414f8cbe4552076c3d30b950016002814f177d00160a780050472164c07683e30dce17342928537173a06ac5ca40ed81da053e00282390b2601bc13b814f04fa0f8c37385cb0b9a149466881ab04fe0104197833b21f24e0c423853b0a660c0c17d825b05924f0c918841909650cee0a7827d000a08e42c986e707c617342928cd1035632d2197c3e30b2609dc1fd9245090a121c65a90f9278617a433f83bc85eb09dc6288b6b278509fe0a78cf884fb30fc0a7c0050472164c0a783e30dce186c2e541ab80421e320a7c33b029e043c0448c86829f0cec00282390b2601bc62f8301276608640ee8cf52692096c17a83752879039e1f19412800b00140738bbe800b039c0028cf90082049c61d8c6316e6053c64740e796e230ec0738ba707522e142449446817b02f40e240e78b262dc40028c3b00420184037827f04fa09e40d5821d046a019c3c2877d0f4e1f743b98035024e039c10e8cc9195631fc96b85250c360f8c13d82790b8a4c4c19741aba8c6164c5b883e3000a30ec010806100de09fc13e8279024e310403387850efa1e9c3ee8773006a3114073c2f5005220a462480e700ba4a5c0f4808f03563142624c3a904ee2db4626808f250d3116620827b04f2332465592d70a4a17242e68619065f1acc6818381065d3106112822b19452dc60028c3b06760084030827f04fa2dc462f8ccd044a019c3be8773024e00d46438cf5175e053e1d4806f04ee053c17a4c3f8676341a076c33b175d00166778cc3000a03b45d140058042018413f827d0ee600143be927e81db0cec6728c3b18b612245b7806f04ee00d467183a923160bd41fc808f005220a488888470212053c94b837100e703240b54005867633941f1802100c209fc13e8773000a1df403992ab01da14dc6534c3b985e046c0448ba2985f043c08d8c78984b0fe41d492ce8fe7122425844b58d6612ca17ac2f5067612d40448121190d12d604484b5024231d225ac08927a6008413e8279096a4aac11087850f721e9c0d785250fe6180430d86110c3a323c68b8d19049a2fee1c282728fe719f41f882770242323c2a892c2896b02240908c6d025a045463c93c518990bd619d8c3b17021fcc61684b5187201041f883b705ea30fa5bac36904b50bd601581fd0a6e186c997805d0b0a13f428490b905ea) (ReplayFast.packedGroup 6 0x542e9b795071dbe0fbc82783ed2096542c822904107524acc0898f94aa1b140c8fd4ce999d2162aa85d5071dbe41041d483ef209e0fb482583e926de476aa84c5250472171aa83c0811b5114860ef85210ac5093e0cb824eaa0b0a3409a87990f89310604e8c40a9230bbc32f87630d1d475639691d4a6430a2c99081eea35b10c404790f52922540c881802b246e46b405780e3059a07e40ca81c9003619ac8ee51ad8862023ca48950322064a7c8ee91aca92318aca4855038c8a18cc2174b55aa065414584872516a95416391873b1635540e39b87350e3a2c32a80c0310532072a715ce6f1c2e046471540f5858e0ad407a54ff82523872269c4d3099a0f6aa7ec02b038e0b940fc9237231153ee20e80d1013153e6330868ea9ef0db41b386b0a9eb011c1fe83b8a407100c90190c2a9e718cc3228281050e10bc05d51e187fe478268fc58d07c64caa62ec247049a3172673c28505064a2262ec285050646e468f405980b2014c00d4c539592314a61bc283025204840878ce7186e313462e54f1843a4d8aa77c23926c70a141419362a9db07f429e54eb8b8615129b2c2bd05760a1414182130432166412d534d850a0a0c9b251d385060a1c9a64d1185060a1c63391d31a2153a6013925aa6070aec15f8283050e040c9818b6aa9cf091c8dc4c4f825e04546448ac9189d496e14282870752496aa72c3a9050a0a1c014925aa9c703dc0594ae984864642564c48916d52b1614182811592538c574830f1589538e141828106260c8c5584ac985060a0455c8ac906322c2aa70c0b505ce02eaa6fc10121f92e8e29a8ba2a9bb043c7d94f93821e3e4a182c08f060a0422a6dc0d521f95366359839aa9af08bc92254d5a4d612ca2b0c51f0ac1534e3368646852f0a5c29c81c4a11f423c69553918a6a4e42a68c3d10965084600c82108e7f1aec922873f1002208aa5cc3e32971533e20092ce916f22ac0d388b6a99b18f437454cb819a1122a64c4251c35531e73981111c89531608a8fa8a93704a4a4d54c3825206aaa60c10f1f894a5e06492969a43347c69082cca2a318c48a8513ba276046c0998f2aa97f325c64c82cca97b106c2224347a25e0d1aa5dc0c902cd52e637387f2a96f1b7c3f953fd8da64ff2a5ac2ed01e5528ea518ecd024e3bcaa59c42b012202d28afd15f0252043c6bf4c03980635ec08a8d64a96319ac21786410a853d76981810886430c847a181271eb952bea5781270266404aa57cffd210f04a4843549da6ba52742e454ad858e0ad407954ab812e0422a54c6a303c20b32a53c139234947b624483010696042436986e5002a025c8f68218a93b164ca4e54a5a47240aaa51c12902663b22a50c3d90965527e0cd821aa93b0c042e586e31a0d489e27e9226a937043c7e15499a02604747c45497891e4d5a98fd31f09224562a4ac6c90c8d524e37383e30b99524631b842ea2bf457c6c9536787de12040a39366a91f4a14347865f039152361b685fca9170dc40b54ea98242049c754534f850e4d3aa44c67d0cf2160aa43c281050a070aa42c3091f29520e09081271ac9520609481211ad151fe09381291b8551f69f0868f0b0951ee86a868f0cc212ca98ac2812629510e1f994428df345b437c54798e2a05a2a3bc283050a086a922c6bb248951d61608564a61f4c3c2d954738aaa49749bb85f901fe111431e870ca8e31ae49225209a4121e12a37c5450b0151b61238f22a8d714c45e25469867208625e2c55108312f065e28bc1059916ae2c486030b55519e28583dd09615196140828306893dc609681331ee1518e1e184a0a48f023c9235287a50e4f2aa2dc0210735511e2929198a48b180c922415389124f3401884892222023c0a9415582aa0c048f2530f80424c3aa1ac6f30ed9126602f87f10fd620943e684990b6150ce656810aa86350843328584a84316142c185190a8950661ee850923f5504e33986750bb5333614c8ccca7c30f7428491eaa41f086c8cf920ea5830f7427e92c0a7b314940fe9198978f2f1c22253c7a69240d29e0d0c51079343e1f58d0ea75307f40158847014a01729cac525139130d62478c34a713209c3c391b2a70748cc87e5379904e1e1ca00536189e60e140be534f850202e25fdc3010489162e3048bfa88ff162c23f87cca69b122408545d38ba613129a3c415089543b687691b2a683470c6cf532382a24afa98ac2e305994c4e08781151e854c1e1f58b6ca5ff0244217457d8c8e14e42be52d7904a433a961c3eb25f94afe61f830107b2041a8d3c589240d2f1e20a80b4901710fc5e3457d859a07348d3857c8a5b202c29652ab8e964482953c34f040e0d22950c6b3095d4a4e335842ea51b0c0c3235287802a4dd293fc2270d7a3e0a937c36d0e1d49262ae83bca20309f405d80b505ce4402291c1990a4549162c485ae8b431684250510ba21602ca91ec81910914886201867b0cfa095c9f0521180c6484287ac0eb21e9484624087f51a1d482641285b2a3cf14ac7ef51d5864605a28c4c0930035460614082850391455614082850c66190c29e81c884d300a4071808d016907e60fc81f30599097e134825f143d453e3e487a903dd452e06482cca1eb0a549ba50e7844e484284bc197212d093e00d808d049d0366071808d01b1425e11893caa11f48cc8dd508b9052)) (q (ReplayFast.packedGroup 6 0x414c9e98e6b00820edc28f843d15714a6e010929b25714c6e2c982350ee6065c2e485cb0a7614cca5286a523ba191c24883daa5f7122473550f1811204a47f2468b8d1643c432e85c4a5e7050c8a74c3b8d4a30ec37452f18c9a1a0a976c6a70e114b9614c8c56a5c7186483a509987be4262969c1d904b5439620190e4a5330f3498d51e785de51ea8aec65125de455e9718842a22b164c10b5075a0ea4a6436a85350b8d41d62e485cb0a6a14bca4a506f8d5e40aa836c4d125a5418e320863b09293fce8f3901e942318b431d8544938b282c4e285d714213f260648fa589aa059a735c3a91cd53d660a1813b1f9120d641a86829cd70fc41ed48618ae24572305c5d50c150ece13e801b0766035c22448378bae182e37b860b106e21826dfc1a7027d338616082b30401337e1d483f10c2a15542cc8dc5238d1ab66df80850d5a02046df45b58d9e16d4370944e8d5b455c04586ad20de39ac83683dd09fa120c2588f590d5a41bc1f98e6b20da0f7427e848319be338483183a927a610f41ed851f15713d66356906f07e639ac83683dd09fa120c27084df06f244848fc90749cd739ac356906f222a3d640948ff3023a444c7d252cb8bfa17e40f185628d5b1ab483691571fe636fc04281291cd531ae04790df18d51ab635691571fe54b1e8dd8c4d211a522a94ed3ad297548363fc93e48d5b48346708cdf222a3d6425b906302da1ab40878fa48d5b0c24356525587e61042928c667223548369068e6aa22b4454906c0851b7d445688a9157811236fa88ace6b02423fca17ac59305e9425600a810aa1230f9c1219318906b20d430546c78d361afc9bf91708d8718ec31e844b058e1592311c6c30c461b1a843c36b031205aa83ec1910739415e1fb8410a0a319448ab92ee996b2c5488a8cb5162d4116020805ca07b14ac09f4ffd825204847ad4b158de62c52322c7210c8909c61f1827090bb185492a425184a221720ebc23903ad213e1f7884e9def023c9724c37824e30da627c121189d39d61f39050852f07ec14b40d9807a03626e4c6611815332616f8cc89937032464d4cbf81aa4112068c0d1258d20e62418838905b0fac4164b05a3024bca55cc3d925d92ab635383da93eb2a84a118b5086a3199496043219b920c840408ef6864337240428e7513ea3ff419083dd210d0c861a8905720fa37249e990910aaa425412689f5010a39d401083f1008210441908aad043a32fc0fe8197108e01740e381c30a7202949654aada7a6155484a83ef010a39d47fe80670efa1e2403b814319d613f490643219b92021473a89f506410d464fa8dc9010a39d41a8832180520c821a8c9f51ffa424430f8dcd09f62ab41d1907d1b924f4c2b6856f0ace0214020805d081e2c144cf943906a22ae49c58a5f035240f28d6c08f25ca46b2906d4af1ce9471625d8ceaa1170fb403087cca10701048454cc382ba0c1c6614ba38a5e2e8a83dc58925f6433a6e2c5f901fe488a675d07b19d63712827c50f23f5412e1c28dcc9ff31624a2d4fab8b124daa675cfab19d604a48414fab81123fe2738c7810fda4942675cceb20963fe2675d04f1ce233ac0878faaa29f0fbc978507b9ce2413e0428dc4959f17a45674ceb99d641ea676c0d5021533ae6758ced20961ab61ee83a909120fc41ed914f02121ab4827514f87e242340078097088a0eda827c3f1211a0f741d4848907b647148a783b90a3e413c256841525d9413e1f883a907ba1424827514f801e011c8a751c5a11a4eac1db800f229f522c378504f8912462c827508d8092024c1db80d50de1413e9358445241a12ca826c3b526ee49aa825c0891b89411e1ee83a907e21a849f0932f0dd14116268926a95f726742398b3295f3411457c8afb0e622cf257cc7170e4a2be2822cb3515ea1c6c59b50418462471281dc6091d0140ce94280b2a063007c0334b4188c2113c2338b409fbf17b41bb870a997f32fc8194f95844208a48234f4d8892269a76fc427299136a61b78218997732d488a8cb7996a32da58accbb222a32d458a4cbb8e3a1c9438b8b1899730dd412d4cb78e622d9a65ac7370e4232d258ac71d0e2a2c5265ac72d16c9191638a871f161517c615f864508890fa69f98074827f42349b680211b52022409f904b2a0e3b7c7ef814300ca40c46d4904109e20ea41f88041076e10ec1f4877f0242019c7a6810f290a40ea1f4c13f20960fa49b7878b100e4bc4263943f209d15862f881e30ac10c16249830484e31b6c94e414184764cca09fd031211a41146d480891fbe020476f83f3196e413411483e926de32d465c8cbb00ce1e143be87b90f1241041d484110c0204fc126904f2566043c7ca413f827e01d403b8271280e00e40a0914ea08b36a40448fdf09fa04a482252cf8c224cb272bc48f0752515a65dccbb0042395a8edc02d255932de65b908d9cae32ee0428da8996f32dc8228129211932de1f9936f197632dc24184fd095a12c433386cf23ba4b3a7fbc5890c0a3fda846d08d1fbd056e0ad84e2a11b04740978f9522263d32828c2430dba4e4a1f4d03126d2542c9b795071dbe0fb482583ef209e41041f4808b00820edc828904d0c221044265923aa0a3541c76f904107de413ca858e5726de0fb4825950d20a20ea41f486090042423435c91db2089542ea8580871fbd) (ReplayFast.packedGroup 6 0x386c0868e4081cb1aa4870405381de4ef404c833d01de0cec057866f00a60b9c14081b301e60e3c0728637086506ce01581b281df515c4df87c701320a6407793ed067a0cfc173828114ba13e45928a41053e3a5c74d8e65027e1ae41118a7894832c941c8876320aa399474b813f044629c424f8a6689f34fb407780990f8e0a64055818b14ea29cc17380a514ba26fc9c38a41053e14ac19e833f149e16a45f18e5b09f20ebc5944be3867a0cc45acc391210529069f680990f8e0a64077938705ce29744df833d067e3964520829f881e0a7c5ac4a41949e06945204b59881e514253ace470a5638e2539cbf90a562f8a4dfc18b14e602643e38299014a03bc02993ed067a0cc453a808126d250f40428e411c0638bc730813b1f2a26fa53ac0ef00a629d453bc07f1a6d29d60c59457011529ce3e380ab01320a64077805327da0cf45958e8b0a56394a538ca6d075e29e210bc217227a384210bc1250226383a077c2e7031603cc02993ed01320cf419882e7014a2974077818b042e526ca4c4a5d83163d42077c099053203bc0c5913b00a64fb419e8331067e0b9c5398a750b0a45d4207861f074a0daca1e8a5d0a563e4c0d54a5d94ba29dc5388b59137e03f47e34a7581320a7405280ab00ca0cc417382811a1244dca1e83051bba0dac0ce4a73949e04a40c5802100ce1e043f6840f0b0a04fc7f992f7093e29e2077c18b00ca014c9f6809905ce4d6493e8229045a03bc14c92b481df062c53980ef00aa29d29acc18b27da4dbc0c5805327da026419e8331014a0a649ac8217a87a4b149b483d900f2085a9b7c129025e3cdc1148f42a6b304a4a61822d2931415682a8b04a4fb014c9f680990662404c93e810f02420dac7e1943d1ed94ad67ca902ea4fb014c9f68099067a0cc46869013262a04847b68fe581563f9289dd13b218148667b692191f8544ee0c5866301320b9ca0b868f01e60e443b0875100b6013c0e3857ea107299498a4fe5814a299253ad069045a46648174a65a106066c0f08212949f293c7f28a74949f127c24e8a649483293c24e8a40949f291c24d8a4e9f2b3e5474582231ca50c16962830524f9420e0cd93df04313f9624d8a6c838f026414e80a501560cc419f82810cfa4c540ef805927be1ac48ee8fe480b30f5400d405381320b9c14081c7031e513c029913b053a4dbc02c876507222c162c290c70af5016617381c7031e513c95a913b01320a749b780a5160a0f54029833d067e4dfc198908300b20e94162938ca2770b9c89d81c6a10716048788216960b026419f81c7031e513c1ee84b28843026414e80a501560cc419f82e70502067484194cb0841014e04c833d038e063ca27833f26fe0cc49ac81c701320cfc02984fd07ba42e420d94d480a74ad4029867d27a633fa029c1c7031e014c1b682e70eaa0e92029c099038e063c1738053053a03ca029c099067e071c0c7944f256a4dfc19e833105ce0a04a2d8053054a02ac0ce8369042d06761d68281262a48dc0ce801a80a718ec1d686410056014c58252b5838e063c95a545ba46210820e3c099067e12bc19d833f0662071c25883cd2081071e1ec9040836707cc0e340538056014c0d953ed8132062c19f833d0b8e0b9c30e943ea26f44dc9f68e3102523e1aa27c2e7015e03ca9f6d3ed226d50fe1d2836918bd4fb6089811d1c8946861e483d70b9941560c787650749026617380990582415217cc35d05f13f061e793ec9f33515492a4f5180b603da5a5c2df03a207ba595c3e100d90a7e3b18584836f005410d40999ea20daca278f99013250f4083829f07b2468204ccb2b031e0e8c3ae8765289e3e64a1c82e701322d2c7e083d7079a06dc0368007001650faa15c3e70b893f067cc944f042e06de17394391f32513c595818f07461d943ae8b4b0ec61424a1582e725ea2cac0c783a30eca1d8c0db8fc0a8570b9c97a8fc1010a08025a5cf7f26fe468c93a92f507c6172a1e3c3c729a12cae7a8836b289e3e64a1c82e703161f1ca1e94571efe12bc94c942a964b2c9424d849d16552c96592849f1695515e0c582e7010a03da7e0c5851f811f1e0c587c69483290424f8a4ea7c70c749f15455878e0f2c271542ba34250aaa27c2e706d24152a1fc2e71b62006c14f802b01dd4fce0c0836b02cd026617380a501314da60c09368a493012c1fd9248a7cb3f9495c53e38e56373289dc18f01e5071e0ca81c69c570f241ea84ac85470a8c715913b025e5312715c2a31c554dfe1e694a0a6df1a3ca148763095d4db69b694c71c614db69b68fad024e3e1a9b6c11b021e3fea9b5c6790cf61d9a7e0cfc11ff63eb408990849f833f047c3811f20213f0609581111f814da61b58f5c884310843588646a57319ec1b6931496b31c7c3958b58a1e30da433e81e326293d7608181628f8f0b9c07942a385461f1c707811f1c351f1e08b87c6854704b489d4099854618c404c41039eba040a7f2c1df1fc941560c5839ca0a7127c24e890c9fcb07946d84f9986ce3d460c582e70739397661e82a09b6302aca2a4cb983b201e465c4cc785e229cc02d93e2998b36c466280851cb93316662905521e236c2661c041076e11046619082998b331472e80851b6133166d880890102414c7f28cc507e2043c0908f99258e3d42662c3dd198e331424184fd07e6)))) (q (q (q (ReplayFast.packedGroup 6 0x213a16fcbc917a218fc31982bb05622e941cf86e907d1015e02893d300ae33ec30d861f0c8618cca37863305621a3a02bc0510a3a00ac3d794870b76015c8aa81a1057a0aec12d863f0c660ac414182810c3e15cc1cf86e905be18dc50d8a7f150e2a5c54c82d30cae1f6a31bc283050218dc16c8645150a2a4c5558aa5061e19443d8464585b20a0c140864515462a4454181d30626195c990464585060a0439691d51b9a0c4c53e4637942e28848ea8a2285bf0b7c131863719e6093460842df857618fc38582830502191458d8abd163a2b4c5888a3f05be192c3edc3190f63074c99046458fb61ec45878b19081e17643228d248f63074414182810f622aec56882d30cae0c6499047b18c962d2c38a87b1109650da3edc2830502289c5168a3b147a0c64a3c405780a200ac118948680a3147402882b1057a08143ed93d319f5014628e863f0c660af415d82b1057e15e430f861b0e16014402b8d2119b63494424839f0dd233cc1c086bb081e2c743228b18909308c49b243e987021aec54c40578a3a01440fe8b9f0c0214743ed85750af2187c30d80510502015c1f883b9269600d415d863f0e1607a415881b1081e08c41cf8c21183618fc31986e918220e0435d8ac5163a1c7c58c41b1849a0fbc1f440578a3a01440fe82bd0576096c15f804d050a0a0c14393650362086a028c2bb057a096c1588285050e080402b805127be51da3edc56f22a51f568408c088f8f42045f047af80564602363d0811df2208231bc283050228ac141828106260c8c512451d8c2a13e4042861519a6185430886170a3a3454044828505062fd48c787850f72346c64894e70b1518d662e838500e204e409d81431a21147630a84f9857a0aec15882bf17811086017918083831e142eb882508464a842d9419d86c203043e4403b80764302055c4d7244502666da80539a6204bc6b1403b8316026417381c1013210841c8819d09f2014c336833d06620cfc17382810a3a02ac008803f007648dc95c86350ece150c309825b042514761d683d70a86151430c84fe8157014c173912f014a02ac00d851d084219b452e85430c6e18642a24637833a13e404c833f0ece4f942c145d7804245941d8442185ce026421081c1853203ca0dac3ab079212c421b4059838206d43368281187a4f7c02c826088430b9c0e380530cda02642eb851d08420e922ebc2e701320cc419e81c70425098635891dc833b18dc0ce42038582080a0cec40f05ce063c0798099053206740c780530cda0b9c1d2836904c214642a282e7033a063ca1f80988a7f508407c44ff8792172c2a2442198be1512130c18f289e13e40298099067a0cc419f82e70b0603cc336829904c210848cf853e884330bc9629137078f4dfc0734261a12203e20e3c369074906760c7944f09f2026419e83310e261d943aa819d09fe071c24f8637078e19f41308a1314de29ac52d8a6919920d7c2ea94271081098624f833d06620cfc18685a704c231dc66b85d7024a30bc62c92c518650f1e31b819d038e127c27f875501320e44389818f289e13e419e8331061a4c540e784210b4e09842eb83c7145e2b6c327ccc905be45021e3c64f0c962cec1e38b71165e1f54878885f22fe2a7a327c69b0d7e1b1c42b835f108a2cec6648a488baf044c08e81191c763fbc8488f3684c309ac1308a49145e2874878942d0baa290a210ca1314de29ac52d8cc905be1a5c325835f10822124421916d0f5e201437b81f10c0a1afa1e3c35f0baa2dc43ed9344838f13fc3aa809907221c4c0c7944f06620cfc18682e705020f1c56e8b3d038e291c8638b310baa50b20e3c099061a0cfc0c7944f0e260f1c1988add0eaa2cf40e387a909f22ce419e8a6d09fe0e4413582df03e2073c0e993150cfa2cc21e3c099067e0cc41e384f908ce2bc21e3c75501320e440c784f9067e0f1c5b38421262a19fc2288b4688430b9c0798099067a0cc47f243c789fe1d543b2809907221c4c1868421108250b427c8099067e175c2ea864f078e2aac8788b5e8c9f014c04c833f05ce193c5528a55037a076402d82008c9f0a0487890c7144510863e9916d084113fe0ce87550eca1c4c0c7944f09f20264198833f061a193c27f88410fa645b43e3849f16ca108457747c7966e2b6434e8b71188a0be407d84b727e627c2327cb61093e2cca27fc19d0eaa1d9404c83910e26063ca278331067e0c34173828109fe193c3e3849f148a076498a867f08b62c823e3c76508ce2cd2327c7c7093e295c5548b6515de431c3278b5c8f8f291454e8b3715b2431c596864f8bb250b227fc099067e063ca27876509fe193c3258b348c6f0b9c0c78f5089ff1c4ca1b442181320cfc186835f0d3a0be45b88c450dee03ec25b93f3138a282c87885d5140d0f1e3279436838f1a743e9916d05f22dc462289f301f612dc9f9419d831e0b9c07981c701320a643aa87650722063ca2780530cda0cf419f82e726fe13fc07b80e7033a18d42a2419d81320cfc1e3937f0532029405580530cda0b9c140819d2462108429f41c781320a6405280ab0eaa1d941c8818f09f2014c33682e701ee016c02781c70b0634240ce854289f302643e380a5015619e419e833116b24a12219d0030677537473d429f86da1c3210bcb2b011506ce1b68751074903be3ca82171c5e) (ReplayFast.packedGroup 6 0x289e23c908a944711dc2504a218452433c40e88270f121e1c86d80012365286e24491bb1dee05aa505c22319892716a5285ca8fb7164c1f383da8b3b1a6c17c451b85d60764100420587e610341ed40c7a692402204acd99011a0214723408d844208a4112809506423f84046859d005646640fe901e811b27141148095044a0c841108fe10606065c64b8c99043a023433591dd0c8e14c428d9041187e447417d8025262600c484b80c71a323662063c1d9192e32643ed94bf040a035c06c408d843a08a404a8225064208847f089c50606325c64c808d004a30fc849935d0b364dbc32390130cca4162046c197262600c414c90010176023417d821306d20d12046d097018e325c64c808d230d2716114809504423f8411283210c62190429e859d03fa425c7a1812f202612149898025060252aa2cec229012a3662046d097011a07e2181c59d060641023cac09100620a6421580ba83570fcc24583da812b08740d58225044202546398fd91b163f6c1ef93630b260fc43d993d31cd6106c28c85f30a8619942e58acf0c224f54a2445f387be186c29a89c50b95025603285f30b2644743b9836f0a76065c1ef936324f618441fa933326f64c6c04586d1052200ac9e191dd246e4e6c04a801a8be714cc3b985370b2644741ef936326a217cc6c78d9117260c0c1f88e6b076a106c9e145f38a6e14cc2c9911d26a21dcc1b7853b032e0f7c9b1802b27a63fd46428303052202049e191dd246e096c00d8c57083e0ce41ed84090b9506ae10e859314361e54110821d044a17cc50586e31fba31cc9b18593025e3cd40d583010432067c1824795843a088411285f3141627249e287949417164c7ec8a0b14370f7c2e64a0b87be065c50581cb0056363a505c5930b921dcc35291390c323fea367c3d9256e4a0a2f9c3e30b264d8c2e694930d9e1b847ec8c7d23ba065c3b994a5060e363c01594fd0395009601280851ae900967c380251efa389411082291ef63e246328d7483bb077412d4025804a3e1a2e9c3ed049a1bd42f040ab87be4372052c04b0aba0ee2012cf81004a3dec7be8d75269200ac0fe80411f1601743d980851c4a0084033878518ca065c42388251f1253ec052921f219d00965058f89004a3e2c306858d07be0fd47c083a923264d242aa884d24ba43342fc80ff011617cc05586a91cea08ec81540259f02286c75b83ef14163e242c985d31aea00940f4804107be186c1f887b3010a18fc735843b1c4a139c23b841b0996019c85c8f850efa01743fc8029098a1bd47c693e10f29287630c928e943702046ba45d39f023df45058f891aea020475b824d07de186c1ef80250f66021431f843b1c4a139c03390ef0efa181c3fc8f8d0b262b2c7358f8508ee174c8454a138aaa4132505cd75141602147124a0b9aea282c7c593491f01282e00f8f7d27124202503c0cb01e527ce00383b6938b1b44323424f8062093a254c4a928a526fe0b8933890bf0bbc346484985de1d8ca7c47ff86da488a3edc37524c91f561ba914a8f8f195c191828a8f5f1984a2e47a5998e06840b440d781ae4e3a322c659034e4ed40f74643878613a4925463f87e2104231bc5250bad1476028842e89f316241f787fe884310840a1813d182e474c60044219832341409d91d318c10fa638091de85bf096c10d405780ae2e7a142cb1519762c72028c3dd288500be028821d005e0fa466a8285194a08b42108be4850b00bc6698051043a0a0414281c503fa2e7a142c02f19a6014410e8285050215d40e1802b173d00be028821d26c60b7c0178051043a13e4111842117c113e616f8051043a2fdc210c07f26c90b7e017805104520884a788cbc805f014410e9363084201440178229179100be21082df00a20874142828109f215d401781ca89f31084028821d050a0a040e1802f805e2dda16fc051043a0af4158820505bd1086028821d0056521c0fe83e91a2a08a45fa808509f10fa6a78805085bf190c31982810a7a0712028c3e90a3a0b7c30d915329ea01421f4c2df0c3633ea16fc2df00a202045e442df80a2147416f861f22a653d416f861f19f50b7e20782b1057610841d283e90a3a0b7c02886370c7e02045c7463f825219143c280810c7e2f32322c10f206230dca32823118a632ba31fc129104a1ee47d5858b0d66091c040947717620f341ec84b08c6f01440408bd08c6b463c3d28c748843020c02843e987d201440408b7687d301fc02842df80a202045cf405180a22e7c028805799960214a728be518620224627405180ae014415e851d0c86454c2b285670c360b7c60f8c1b16fa53a43d78bd318124de43ea42df8a3a0af4321856522a6186c30f85670a92014415d825b0c020ac415f82df29d21ebc1f48d2317ee18d404494be87d31474300828505060fa45fe8cc1231e14ac3c28825255216b21f4c24d07de16242ee882b0efe45e48c787c685bf14748a9861b0c3e159c2a48051057a0aec12d8601179a2f445e4824d07de162416f85dd07d220ac5bb9179084242045cb4057857a0aec15882bf00ae18dc30f8bc087d3162442483e88c6f0aec02b82bd05620afc5e0851d16fa18dc1268bcc8c6f0a0c14282bd0576147412d821b0b0e4d9430d8601179a2f445e482df046e08c45bb83e9972e007c1cd90310f0a1ee441882730e36)) (q (ReplayFast.packedGroup 6 0x1c2c03585bf229205b42e8835b0bca479410d800b0b76074c2e884b7002a0064059918309ae16cc157814a8b830dec379875306da1b44a06914d074605b40c8818b073e0b3c7ef870b0e1a12dc0c2878123ca179c2e8835b062e01ac2e046cf8e560cac6e6414b829625f22e0c1d30bca17448f283ff096e0db43a9839f059e05b4a0686d10cf600bc10d919f239a472400a800b237e135c07280b30b660abc0a5897912f6115c4c1414b86ba09ec33a814a855f0d7413d8675055e052e060814a855f0d7413d86750b8203140a5c2af0f3e03f40a545c19342268c3359147133116ce0e986751026206c9df80c1018a16cc4bc406b80d617048e645b39026205c3df87a6862f1b3c2d98525062e03f42c08fac8d9f258c514879d142d16ce10e8601062e373466282750f6e16cc4008a4d12d61cf407e849d0d9d16ce2d98967143e1e760ea879c8b6708743008dcd198a1cac13a87b522f216cc19085bf0b7629421adc35b137226dc238894e86b725444ad895912be270c501809d06b644fc18b8a0f12c250ba4acc65112b227e44ab89c1062e44fc04e835b14020a344b0d1250f79256618b8dcd0e5611c44ac913f12c1256e4e789cb139a44fc9f189d092a3204c40b87bf0f4e25444e7847113951e9e32c81a7062e0a2a3d1c70b0bce1c348f284b71fbe1e8c3d38a0512b611c44fd47a78f4e292c4b48a528f4f1e9c18b80fd0c2a3eb23d3ca81158e25fc0e8879c8f472634576847115c91e063559131218a1c2c2cc91b5091e005c10246d185c60cf41cf46cf813a195c19595048c1b17e40f185fc8b9304940958e168a434b7c90243c78a42158c1d6801a877f163430685f8876310ac21691e8835f186436485c4835b12cc9bf819987aa2a0a001c1ad0d9e06b43d186d31aba000c0cc8d7f0d7206b43008d79004246542c487a6835b35e43698d5d000606646bf81331af606bc6c483b11b0a2a5c01081ad0a4a14ac4e48d7687631b4c6ae8003033235fc0998d7b07620efc6bc8d7704420f7c0cc8d7f0b2608e42e4852507290efe3688b8b170e00c414c823f21f2272451b853727860764048910a87630f7c3698d5d000606646bf81331af60ec411f83be876335e43698d5d000606646bf81331af635dc1109509072b10942eb41af9af2000c1ca8d850a1e06bc99643958da6357400181991afe04cc6bd802123661e043f68021084a4bdc1d893951aed06b69c4926083330e5430081991aee142c6bc8221078e12bc35981ad1b0a14ac9bc85b2878f0e540cc83c70f4706b46c243c7884635dc6bc8221069f14ac2eb41998a160d3c30083c71b0a06646bd8d79044a008402f87a328ce1acc6c186151b0e16241cd47a388ee120c6c087a30f4f361c30a8d828f470fac7c186bb0d9f362430f8d82878f06b41cac50b069f0f7420881af87e235f20ccc23117162e1c3ca81af27fa0664a8085311b0506be3ca829907ba142ca3384af069e0f441ea83d9085a0e5453989c9212e447429893e880072e2c5c386d31aba00948af81271af6000c14c81af1b0a1b9c11f834f069a0d9c1e3861d074a0bac1769286878f1b9c1e341afa72a00946bc8299006200841ee91b30452175c3c28783084620943dc87a3244e400405d90cf1b02036c0078d87283236242c59361048e04e40a190c31a89000e6ae8d7b07ba00945c58b871aee000c0d7852b1b06361430d86e70b8a145e367937e835f06bc6c2822d0a2e108c2eb4517845a0f7491385171b0635f41f893e11b12175c233844f08d21e9c3018d87135b1f7c92e800722011e9e5a189ad16e62d5a28bc22d1b0618546c38d7926f2433a0d7c3dd0dce145c9bf81ae8a2f0f745c58b870d9e06be2e281ad8c36360a001cd771af614940018a550846175c1108d78800735ec6bb85251532351401083dd17122e1402f8d8501f208b499485d70f0a1df43c0878708461e9c9138d8107da4a6c00180351afa06b40d787df07e20ee4169865b1b0e1524146858909f211fc28b87bd08fa1dea54ccd790a4a35dc11094010bae1e14211882514aa361407c90811b0e21346be4a5587ba2e2c5c386e709660f5452a8d82878f039c36783c6952f08a46bc4a87969a2d3c3968b068a1b1434a0d427184e218649c88cd8950b18349994637884618da369c12f0da604540908025011235fa369ca8502420454012809b150e300c36980831a891b4e1ee850b003a017c369914928ce360423b83ed1af246cc3be8a931b0e47e46c14a938b121f32369cb8b170e1acc37286df0da636248ee8a931b0e162430191951af12a4e5c58b8707ba0fd46bc8229236618243c28825238e16cc91885250832153c6c14a87824204540448024950b048408a802501122a1408a8d82950b0f740908115004a026c0448b8718062e2c6c286e70c36519c1ea83d9150729542e24a7f848e29e611891c094eb164c11c80e694e748c46314a718cfe19f41da4a6f8c360fc49964a6d8a6e299a534d1b32196436a533c3df21ad296e15b82b302d5295e051828c94ab12141e88ba2949f1b7411c939294930b8c17581c8948f0d9c1b4821a948b0b5c8284a43a472191a520c2070d6128fe36486d523b928f636886e323b928ee35091bc89b3136457b456f8ade42f2517c35d22e2052c516c79f0fb128ae1b5816a8d1716341ef86110d15) (ReplayFast.packedGroup 6 0x258e1e4800d27dd2586337843492bf02244adc3a91bb12566486891512a70eac1d4847108ae21cc9d7890a92a31b4c799494f91d20c7448344038502100c9468e5c90df0adc8b4437386e60ddc10d48698c625332011c02310d113ae2c983010472425410c402380463a441ef85931cae39fa011c52500461fbc401842909d60c0411c834d0cda341a436c30104724d6a434c1191c6113ae23c86b30dba12842758e9a902f044c7184813816e4bfc05946cf825e04a461543618d9e0d84093812b0246386a3dbc60d226617e23dacd3b025e35b23adc75b10bd1ec66e682250d59100e1d69240836f06dc08441b18806095c02140018c0a08a40d8824d000243b23d3c2550b32086c10a82fb04891e8e12283df16f51e76a3192588e8b016c8c346e98d3e19743a286e88f034514204473d86d2062c8eb4291832e08c414846cf982a0d8470881311c811a0635286ee8ce325c4232847114d5196670a81251cc11946469872d11a1191668c801521e917263a3912086c30d847fe85c91cdd0d8660a8e3c807b00f48c4415b891e10040ad42ad882e10ba147c2d50cb2069c14786450f8a0ab41b046278d4a30ec8dd91388c4b1d848b545eb8e6209bc1c445e58fea13222e0c5c3246916ce175839c88130d541c4433d85c60cf41ce42af819205fc7a8414b890612c209ad425026a1e643ec409f86da1d4c20c831700d61ffc26b86a90e16064430a9107134d01ae3a9806b062e0db4368830d06660d040a582af013e10342048aad266d04de09a86d3026d152e07e8a2e8087010c03e449b834e1ec2083c2d5285d027e083819106da1d4c20c8017001a0f2405984b10a9649bc385862d0d2a06d424d8877111224c4486809f01fa414c795449b896e0f24258800d002e02cc083816d0b66126c23288688937126c8a380fd10da027c79545b3910a21cc072c0fd01c9152e1e483cf24491376051809f10d90c5e035823706da1d4c1d282eb055e106420683170ffe0a7c93786a70bda460c9018013001a0174045431786da1d4c20c82af074a0adc177840d062e135c20789a6862f0c5c1eb8b02862f103c20484e1040a0eac7358446855f01ac199875306da06141d282b7055e179418b8f5d1456005c26d8204862f0abc2f6818506da1d4c1d282b7083201ac1a083330da20c5c38684db09aa30d420691830962005c00680b300fe03ba1adc659034e4c8218bc5ed0d521c142d942af830a0db43a983a505de106403583410da249bc38593a5055e136c26e862d002e003405981b50899052e3a9836d029606141d282b5062e17b403c825a862f0c5c0a5818506da1d4c1d282b7083201ac199835b0d52152c93785b382ce042400a91b88a970db43a9814b062e1064035833309aa1c1415788ed08e221ba1adc70d09aa13741ad898908ae261a1adc45f08e22b7a18bc36d0ea6052c0c283a505de10640358333131e0c5c38684d509ba2b9c22c8ae0862f01ac1b68753029606141d282ef066623cc35482af081a460a157c6a70d521d4c1ad414b80d60d04199830d06da1d4c368814b055e0c5c55989dd15e20b540b780c1013a50bc3e283618eee037a1adc20524dd0c5e157836d0ea601ac19986d105de45d40c8831706c2192431686610cbe3f7c38585d10a960d6c5588465155d0d6e1779175032201ac199830d06b616cc3de8815037207545458465151116ce16a809d05190d6e16a82790cea2b5454680a103aa0d6a2a5c66113ae11944ea43618ea60bbc347431785de1d4c1b6868f0c5a198438585e715ca119456b42af8ea601ac199836d0832052c4c782ef22ea06444c484610d1e19844c2414b86da1d4c20c806b0666052c0c8847308da26220a5c36d0ea610640a5870b0bce3f7c035834106660c3436883a5059e0bac2a5840f0ce20abc51289c7156a29f455880c10c9607441b083170e56189c97c8682855f194413c8671013a0a343de82af146626d450c81d503390abe328809d051a1ef413c8671055e276c54781d103390abe328809d051a1ef413c86710d020abc0e9819d08e22a2a2a5c5e70ba225d44c88973131a25940e8840f13120c5c395862525de48f42a54419831643420a5c40f00d60ccc1a0836d0ea61b440a5830d0d2a11c44ba89910ca21cac24e86c110ae2114977435b833a1ef218bc47112ea2644328872b093a5074341414b88e62622072c0c1145d01ae1b68753073e039435486a70c7a0e8c0c28781056e0644035926f081a102427083db0752111a035c6a90bda17ac03591c881cb0db43a986d1229a0e8c0c581850f020644a0687a306da1d4c368914d0746062c0c287811fbe1c2c035870d073e0b3c0c8940d01ca052c89f8317131e11bc5734317862e11cc4ba431788e626243678990855f27744eb847112a5052e2e8814b055e271c4ee89d912a6204c0d388170f7e3102157c1d30cea17441578aeb1566263c548881304f2030418b42af855e2ac42388974855f074c33a85d104f20abc060847115c62a2c409831786c21f2a157c1d30cea17444c5897310de204c1b091831036135c3e880c5130d052e4b28a3108e228d2072c36d0ea61b448a683a3031606143c08fdf0e1601ac2f385d10e1a479425b839f059e06440b6940d0cf61bcc017837b06b60c5c2e085bb029647748c1841901c9052e38687811fbe))) (q (q (ReplayFast.packedGroup 6 0xdec453912b12821ccc4a282d904de074c47a86751316517413d8353124a21fc06192bc8af3037c49d82e9075e245a174c00d0756005c3d7866129f20ba4507452d8ada2632289c45d12150e1e49e83af12310dee1bd83868937243c2348878870f053c2b9898686f716ec528424991960ebc46341b991160ebc4424183881e25ca09ac1350bce17b44bf81d50ca104d60e7895b075a0ea42b2897f03aa19441bb9423096e096c037814d145a0bda06fc95b0e5a0dec0068017064e037c04d851312e626844dc89d5030602cc43e929f016a29f40bb88f306a604d4447837909aa4cec0dc4135875603f409a8497085d060e4ad8513134226e44ea837b12e6026c193872d0752060c44781710a5a0d5c057832f11c6126c491827905a250bc4798677018a1ef43df86ab22621f243cd87e31fbe12dc0a6838704921942296c17101360c9c00680170176245453e849f11e60d4c07e81348a27003400b85130f5e4a1405d4513801a005c81941b992fe06e433a895b134226e44ea837b12e6026c193872d075a0eac24b842d225623cc13d8353093602bc43e82db02ee04d407e888f136a32fc2f689230ca2030c0ea87750fae449a24dc09b064e003400b88e301660b44a1787bd0fa61674447818386f2060c7e441b98cea256c4dc89a106f625cc39683ab085e440c337933d1fbe238c491865104f20b44a17835503aa1ef43e480c5111e0de4a2540df92b61cb41ea83c9075206e428980df09662a5c48a40df92b61cb421880df0936238a06fc95b134226e44ea837b12e60c9c39683ad07560ea413c82d1285e1ef406f8999065e248c21a86770c5a19ac7ef89390ca20d54544898322c20bc44bf8a8d03aa1f2206fc32705a250bc3e2877712b61cb44d089b9075605dc21a933d1246030c06f45138372206c4b092850e7610c4193895b0e620dec54c856d0af215cc54f86b90d6e127c46c8911113a243c168942f0a26069c29687c2953f3d6c9ce8e1a95330ea44898a97893e3d82548c3af12512a3e49b83af1225258640d81b91c3a02146b6481b83721cec21883a91036414c24f811d12322754794481b8e760ea47b041b983724a144ad872d09361f4421389148fa30eac337843689370f541e483ab12c106e6193895b0e5a0dec1ea83c9075a0eac1d4849b092e12c4259873b12e626e447189d504f20b4432b809d13320cbc49184350cee18b43358fdf127219441aa8a8913064584178897f03aa2a343e487d10f7a214440d87c70a561b140dc869b0ba24ba44794a8d817e03140798183111d2a261aa867705a209e40d381d104c61f1c3de87bf0f921f8c05f80c5070e223c0b683791f49126e193895b0e622a34218849b1511028e46d80a31219126e26e945d21f6192432f90ff0ada109c48788d9113a2444168849a951b1cb447180a3151710c448a44dd89ba236404e88729513244c05188e0950702ec3d780b28e770f541e483ab0966198421a47338e66251439d89308e671cc4399892c949b29349144a81846e431253ec3ad0756431414e912a93ab0f5400b810913aa04124dcc9b90e5a1c844a6496192c212ca535c667075610ba52ac3d5002e4d52529c3ad179529461d6865f0ae614f24c2c019001a26140e5497194a225c44964a518e761ce44a14a4d949a24cc390892e949b1ce4393894a94970ac486a4a359242113c489489f913a113c44f4a338aea03e2518c9290e7224e2517c44f123928a62338916944b119c47c4a1f88ce24124c5c3ab0752262a50cc66d0a89285e1d6865f0a89283e0598434940b250c4a387151289280e38f89429403199c21a49fb87aa19840da49f992b6003400b80b30176063c3d7897a93bb0f5c1e789db86d252324ecc3d728b1275e1e4800d00d9275626a9130931b0eb41d4898c93a3229c49d8dbf11c9273e49b85a912890a6e1d68019001a03e429e829b038527364ad83d70032085410c81c70bda0cd417789c693970f5c00c82390431271e4e389cb12661c5449849cb8e3e1cac4a649c79292252c38c892e916f0cc410c40e5911223b407288768bd30eb41d485e9217d069645b81a3034a23724d0c9a112921ce449849c3868651a24e0c451123526e64a5871b129126de1bc9120936b256c4d0872d0e364e944a549a3868208624c7c9a3131e229a4d1c8a305d6240a4d0c72d0e6624ba4ccc87d0e5a21c24c8c3670435263e39488a4931b179c2af498b899e110a4c4c67b0d3e47723e3c2d10f8d194632888c49307260c4534987875a006400693530cbe150a4c2c14f038525fe4bf89409307226c39688a492ff24fc396890092eb25d44a389430e42240a4bec3d707aa0bbca7b83a092e725cc4a289430e5a240a4bdc97b125e24c4394892c92f725ec4a28735129125ee397872b128525d64ba87250e6e252a4bcc9790e4a1cc44a64979928e1c6c4a2497592121c74482497392e6241c394890492e71cdc398894892e31cdc497496985d6071a4afc46d08aa248a4adc95b12be0ea4742495f875225a44af83d50242043c7b493571f79257e6e6895b12be0ea47428127201925ae0ed856492b702144ad496992be0ea4806496791ae0c64474431ba59223e2188c31b06220c4c45e431b915e0c6c483431592ce22bc18a88d692cf0c4418788aa92cb2594456832911e9259618a83191179) (ReplayFast.packedGroup 6 0x271c06d80ad07ae00641d189cd25d608620c1c0db12b6030404e89c712f602b418b40fd82de03f4012409d8182036c05680c312b60eb400680130752103c0c1836d03160e9417582ed00ba027446885f50b06374a04ec0c101b6256c061818306da02b41d282e311c60bb443e80df05d6263c16783a3061a250c13281d103e21eac3df809c8317036c4ad80c30182103c0c187290316443422d89208317256c394847310f5060e4a58729128d03960d288a1113206a444a40c181820ba406d80c301ca52441c340e5815a036c17781b28183036c17780ad0186256c07281b3018104d6548890c81cb036c17780e5026a0dec017867901b602b406183d707aa0e1c47386610662098209ac0db015a45d2072c0db05de02b41bd80c301ca108c09a40e581b60bbc056837b018603943d78135a2ea0e1a072c0db05de02b4061813501ca45d4440413586f60bbc330872d121d039606d82ef015a071c1bd802f0cf2030c42f862523ba15b44be830d026a03948ba893c826b45d445440e585aa0d6c0e881d31199036e06180df12b60eb41d5890901ca235c06d818311fa1cbc481837b0a5a04d447f890110e20b541d788f90cc244ac8b588e911360c640e9835a8307036c06f80c31212262c47d82e9089e23e206dc0df01b5060622d8904826f051c01240e581be4a1406dc90512b61cac0c188fc818b0f2400683a920f210cc57493eb142102b606f895b07aa0f240b680ad018a036c47e872f120604d4258928501c904d61bd88ff0f5e0ebc47c40e591ae256c397890310e2039423288f881cb0dec47f83ab0cc210dc8b5809b051e226a06dc0c501be02b417480c31212262c47d818d11f2114c43840c5832202b406183d507560f3c1d480c505860aec1b6836b06ce1c5c1c7893311ee224c27186630896239c49383192389031605682ef073e003400b80c501b61b4454180ad13f60dec061809f070d036e05689d706f6468406183d707aa0f2400c821902ce036c4c284b1126622fc473893d093a06a495a40c5815a0bbc1cf83d50792031425883d7003222dc1eb83c90b96275c4ad80c3018202b400b834d130a27e48988a1713f640fc072872f117224dc82985a92431039649680a31252414c2d18f6c818b02b4177839f0da227e44fd83d5079212c4199895b01860304186816d030a1064347862d053e12dc06288ed0d360392062c01707aa042439788e111e2244c8a3888c8183251c3978932815b256c062872b0186037c0c0890911fa02b489884cf11f6117c0c68870815b256c062872b01be060447e8187030203140b6801707aa042c06f888311d21a6c4a782f901fa1f5c3ec87c10f3204dc24b849f11f202b4438865111ae10c416b809b285d02b61ae827b0186037c484895b12e6030409a80ac8303256c062872b02da0f5400b8191138e25ec1b6809f030a106445a8889020a21dc196818111da09ec34d835d0b3a03943eb84b7015a49bc99d85ed12560754464418181b643120b3c36705c61c62083c497086d031606180df07ae0064482894b06da031417186d1116e0e7a062c8e30656238c062816710fa027604e810682cf037c0c5890481b70f5c00c80da818b256c06f89050186252c0c8897b06da0f5c00c87bd0fa6031443e82ed03020e7c447859d11e6036e35583331fbe0852062c0db01be24140c8892f07aa0f240068017096202cc2328a8a8187037c4ad86f3034e271c24d8a050bce1c54482818f0322256c38a869701860d9c471865707920064006801707460e94186833305d60bb445d806d114a070c43e80b30516068c04e87791e923cd47098859025208a436240c392b61c5447186970ce60f5c1ea8019002e23cc1af81090186229417581c70435030e43783190cae09e41d482d302ce23440e880c3074a0dac44782f901fa1f5c01287c10eea05bc52b80c510fa24541978922818709e415982ed10fa0274a1787bd033a030c3e4416785a60c6413c83690bd2071c49f82ed03a621f404e942f0f7a1f4c3e482f90187030c447892309a2059a145c2cf05d60a2c0d188a4831f069c06f895b0bce1c5448286f3138e0f5c00c82e3031e071c10d833185c60d9c19883a0831f0b8c4ad871502da06240c7888f10fa03042a588f306ce1c66198839e8a971a5c1d583a9063a152c25b84c30886248a02cc33100b11c5e1eb83d5058a0d9c1304651875620422f3c651122e069c2f389488d6f06441d24651834e119c4a4449b8e3a1c5c4a441a792b61adc0d3849b05d21c6439d94910ca11cee4ad81a709360ba438b86b729222a3a38cc9170e2e244a24dc49b0e2e1c64496449b928a1c8c49841a786f6069c49d86b705de0ebca7c8916834f0dec0d382e9121e126c399d411145d126e1bd82e90935069e4ad87190d6e0bbc1d781a729f224320d3c6b705de1bcc00c800d07520ba494288d90e66063c87d81c721fe523c2b68fc1118e227448885d9034e410a399c2e905de2364396c019001a004c1d490ff291e227402e81a71b451ade06f895b120e1c5c174890311f20dec96440df92b6037c379871b137225e4174837b0cef245c328c3af1275179e1d484730bce21fa0a7c4cf0b75037e0a780df129211cc22d887f282224922f3c32f0b77116c492457988e621fa0a7c0df129a256c1d683ab075215e40a7865f226a)) (q (ReplayFast.packedGroup 6 0x235c47182dd0d06212c3f381cf113209bc2f582ab0c9d073e04e871311c20b743418843100a0eb41d581cf0d362354895866b08ce23620e7c30d013a1c4c1d681810b3e169c45581bb0a8a19ac32a88d8836b0bdc46a41a9861a028c33d854b0d5605d40d441818c960b748ab868282eb027433d854b0dfa1c4c1d683a90bea11ac0c089031286233c451826302e9060604e867b0a961bf423583a9075a17d43558181118a23444618897065a33220c0c09d0cf6152c37e846b0302099c132889a83030ea41d6809d0cf6152c37e8565039e11ac37f86c30d56060404e871302ea23cc45282d906321eb43f241758c960b743c08682818b028c33d83a9129223942a586ab018a037c37f86fd02ea06a436185ba835305fc4e5862482eb19b41d6817502fe06fc97a854305ca160a0bfc66d07ae0f241d685cb09fe14f40de858282eb19ec2a580df0dfa241c35588f5128a0eb41d485f50aca234c15a826725ea0c4466240c586da028c06283c9079e059e3aa8410818b0b8c4ad86b712f5028e0518753013a0db420c80c510fe11cc4a4409f813e1d4c1eb801902ce0862062c0a3013e0f5c00c93430429028e207831702ea0c9c18b802f02ea1eac4ad874701461804062845f086e0b7423f88db02fe414c0d481b510864bba0dac3d50f7e20143e3828d0d7e14ac04d89290cd606d20d4d05305ba00bc33d83ad07561a5434d864711da19ac494868323aa29140d4884b024a22d43f3838b040e0d54464417f85ba0e344df8889071e05fa23fc17501460c5c062846d086f0f541e4802f0f56256c3a384b108be18041d4892f11c605ec24e82d1071a0e2c1aa88d1254e41e21c6c2d10fca1f8c3e0880505161f1c36086230d320d4e97b910918e90b6e47583af11dd03160628317005e05d43d5895b0e8e0f541e484b1071a24bc3de88f30ef224e40bd849d06a62454329943b015e216443e87e705b60e2a1c6c02f02ea1eac4ad8747071a0f541e484b1015e0aba062c317005e05d43d5895b0e8e19ec1ea83c90756152c37f86ab096203141c690b908da05fa057c0af0fa105fe22d891a818b005c1ea8109125e23cc0bd849d06a6031443e82db086d03161d583a92172248c062909b02fe12ec447443787161f843e9847e871b11cc2368876862f00bc0ba87ab12b61d1c21b40a3814605d647e846d1209028e01783ad07561eac4ad874702ea24bc49882dd0c96028c4948683075e210c425890d0f7e1f9c18b88ed225619bc46d832319a2102438c88b4814724bc4ad87471262192c16e802f0cf617a4341884310961efc3f3831711da1aac2a588db0646028ca174175871a05d4236874d111d1eae4d089890ce6199451883af121a1ce448a438d805e1eac497838d0bd20aba326c665131117a649782dd075a0eac339866b134224c4895864b11da1a0c8a28316871b24bc16e802f12520ebc326890d0ce626841c6868305560d5442088c9102a17a4894892a8f7b19ec1d683ab0d5644ac2a5866f0f311eae236846f12be504443e474d871e257a362c02f0e9a1b1406f479b8eb2435229fc2330a7d1e6648a8779875e24e23bbc3af10f11dd64c482b1281d1d6e0dd94ea8e770a0433486468e5b0c7c456472b8d3e19749364723875a16e42a24719840e2322231c97111fa241439a8902812b089c04a42af855e2564a08846313811c5e15c82c507391be61ea80170d4a1b2c0848f7e8da31b44391871d125d1b46501892c8d8b19744c446738cce2622331c71d0e6a24ca1e3c3ad07520f1c2af465b875619bc2174651922e168c4894625837e1672305c42f121517b688280c2820f027438983d707920eac2cf85c50a6a041c311435b86b625122f3c3d70792172c14d43c787ae003400983cf002e0ea430683c70bf116a604e87130b52168c49c816911b916a64708169128516964558169117516761d68a188a970eb41d5828129a514b6457832311550cae19589668303060447d44d98cf219ec3b4446b875a0ea44b542af92b20abc2358465125d0abe43b82af10f911663b0875305c2136422c891b08e2248a26cc87710fa115c43a42e187aa0eac1e783a90886111c06a84e285b70b8416d890488bf195c32588e288b3117c22c892e89a30dbc3b9449f875233fa24dc1d916e911fe48282f711e510de4a4846d1261108649c88dd148a026c07743a18c3e037a17bc69b06a60c4c17b438d85ba0e343f288450d06192c326893a871f0eac1d491f481bf037c04e890681870274061894c86d3273c2d385a512750d8e4a283d70792172c45c80f914a60684470832902d10d7e0648a2a86bb12ec493435b813a1c4c4908943128e223432594370d2e0d9426186f910810cb642587e706310cae191831311a90c6616c8353062617aa18bc35306260e2217cc3590c150bc642d868285db0d8c41b42d587b24612169c36d0e2d0abe2318952851f164c43641af8b2206ba145c65b14ad06ae1d581aa84f704e421040a185aa02820c5c725031509e617882ae84c30fd496741f187ba489a0eac65d0eb5074620d84d8814b0fec05241b386da4aaa04ec6b30139069e1fd9472834b0ad49d041a3959247b20cec3cd1571063ea44922c8317180465b41539592054a0c1c3eb08fd036e02093a88183185467740ad875a0ea4430409d8306256c060809d12f6) (q (ReplayFast.packedGroup 6 0x5d40a7428b8752374a0d4c3a90c3e374a051c09b00460f5c1e483cf0752374c6e7828b0b0a028c20885fd0512143c2818d9114d6196ca2087690b8a146c6ea812b034216a40d4428b8c3e0a2653580c284ef256c13b82798da2252c331894684ef0f541d683ab079e0ea401793fd07460614271844b056e0b0c1cf4267920a23a446b831514890766231876f12b502be00c800d00b602bc0e4417582ea24cc1ae889282eb05d444484b9110d05d625f84c31235026e04d8799081e0aba0a7c3a901123742085c2e109bd026e01183870f320f5c1e78a8f0e3a026c0a7831b05ba0d640ba85d126f617f40ec83af25e22104421916d0f7e1bdc34a869d02160b6c46c8207217622c20bac023070e1e6454780a3078e119c1d489110baa42a20a7c7990136008c1c38a8f0e3a256c3ae82ae81471614235857a81371e6454783d707920ea42e28677013615ec133409b8f3219dc3258023070e1a5c547871d12b61d9c3b483c70b0a0bac23585d113ba41f41868467121e168c35f885710a221148b692f105524d12011c0a30046026c0a7879902ea19dc54783a907ae0f242e28267a14e168c0ecc467121d05d60ba8023029e1e640518a8f013619ec1d683ab075216142bd85f508d617440ec87130eaa1bf418d82dd0492099c02b86470c9220d2131c77710e5053e05183c9079e104404d80230146053c0ecc0df06da1adc06f809d0032003417582e3149216144e8414f87ae00641b9814e830348bc2c2414f8eaa1c4c01183d701460f2404d85c507aa0eb400c800d0756004c1e780170752143c28485030cb610bc881843128821c4494f814f0b0a15ec2ab805b051a09e42fa8dcf0342072c082807d01164fac54081a90656060419041a98b7625220c0c6bd0b51053e01183d701460f2404d85c507aa00640068017075242746e980850102016c07181c902d6429c4e8903d020a1af421041078c660eac07ec509085d028635b80de813705d408381750e92256c04d802301462a3c39b8798813719ec34f810b0046028c050809b11ba235c1d788d9020e1d2c07e895a820f041c339410b875a0eac39d40fd91c21cd446d40a18046028c1e483cf0f322414339836d0e960ac435b841081370a2434f802301460f540068017013619cc547831b0e960a7c4ad8735026a43240c8805107460cd41a0810b01762cac077409b81460f241e7809b05760ac414180a307ae00644ad814f13460e7a011c0a30046193415882bb014203f40c089030e96106435b887b08e224b20c0c0230c9a028c34f805705760f241e783a908221d244ad870d070a141464040fd8146028401183c9079e03f439b809b12b503f607e80a30142008c326814f12b61d2423688fc829f0aec34f871308c61c3426788fb08a223e4083c4a72a0503f6011864d05760ac4051874b01f90286011864d00ae0aec15880a312860284062890501fb1adc0b340c58cca0eb4137826d114a1d6c45d40a187920f3c04dc7490821008e05183ad07560314144817501fa02840ec8023122a19ac895834880470764050830d014603140ba80fd12e60eac5228023013609dc48b4023814603140ba80fd12e6028418681d904c60b5c1d692ef02d22914421884b0342026c40287e70046041c0c08545029e19ac4894023861a0f5c1e480f90b3e172c1218623025e008a0c0d2ef10862014522809b02d2068414483ad0752041c2a2866b118e17d42c181a909b9041e1d683ab0b3e14d4083818122561a6c4754263875a241c47c866b25de05a452288430342026c4028545020e150a0ecc0a3018a05d407e8a1f01460764233894283b30314051817501fa02844b981d908ce0b44186846910fa098c3f287c10515098e0a7838911a20d5c44784d519350766133826f04da119c45d88d1114a07640dd8263051b016c9f3426388d221f20d4c18d0f49053e13384088143028c062817501fa14941d683ab014208740d48949120e053c18788f5225619ac51441a981fa037c1d583a90352142428184431246073c2278914839f0eac94941a9843a0a2429283ad0756053c191832b225619ac512414f8752119c6e085d7010a39b2050c0a3018a05d407e80df07ae0f242e5814f03520c840da850f014106d64a185a7117506a614483290a59028605180c502ea03f40a783c907ae172c4b98289075a006400683a90142070c07c85830bea0852050c3c907ae172c19083ad25de05a4522884303421efc27f866b1416026c32b88b101421e94435414f928a241c45e826d063e331207ec36d0eaa064404e894901fa4ec42bc40fd8eaa02740c8836d05120f5c1e480fd0b9606a40a7829e83530eb43168a110a7a34740fd83a481fb1d5404e819106da0ccc20c886f13aa23d443f80fd1f4a22420bac0a302cf0f3c1e48410818b0f3c05183c9018a02740b380c5013a028c33d81a9036a235c2a586ab0dfa23a40e7817f062205d20e7c66d075a0ea40e741b58352031413188e3018a06a40da8263813a028c33d83ad0752152c33686fd04c6073e0df92f5039e150a131c67b0a961aac051817f02ea0c9418988ac839f0ad4172818e836b03140d480a3039e0c9c470809d0e260b74325868310821f4c66282671182081c0da41cf91c20f5c1e485cb1156169c19283208353028c062809d0e260c340d488e108be) (ReplayFast.packedGroup 6 0x26c01183d707920eb400683ab00260f3c1d48059020e05fc0368583015e1da43b385cb032207e4085856500ba17f44ee817520fa140c28482b705c6073c221818f018a01e484340c5818a09ac1ad40c5916621ac22988b0815f041c00c83d702fe01b4a44809b0cca0eb41d5800d015e521c52140af82fe01b4a448107014606a4a18406d82fe041c02c80a30136008c1ea83ad079e02bc06281ff054205a433285450db6073c0da806d03b20b841ce84df029d01b60dd86db00d906ee1eb83d50032005c0c38105294906d616282bb147d05a6057809b02fe0f3c1eb80230ad617e408380a300321da413b8214818b02bc04d80590146008c67080c5075a19942a283a9175a2ea451f406d8792003400b806d01760d82062c7690ece0bac83e40af82fe041c02c80a30e26026c01183a9034214e429b81fd037a07ec0da80af03b205d428481cf1b9e1a040dd8169018a250a0ddc8f90852099a0b4c1bb02d20c3c39641bb91c209b445541b58ed21d9c83e82bb05a505fe08380590146026c01183d707920eb400c800d078e06ec3b487670b9605fc0c8853d01f2443c0e181b505d60e74161836712ca072c47141bb820e028c04d83ad0cca14f424f81a9a6c628fa0c7c019001a22540e188a5113203e4a1888a7065206a2083c023031e076404d81070cca0eb42e1854503760164051800d0026080c02e818d0a7e142437c85c08407026c0838665075a170c29e85450376160ca4483d700320eac1d48203217e159415e91e30c8d080e011818f03b2026c08385c30cca016405183d7079e17f4103850f040601fc9054203875a15140dd853f0115063e08380af0145041e02c80a300460f5c00c87690ece06440838a470b65041e02c802301461da43b381f9020e064404d83d707aa0f240068013079e0ea42c1810b00ba063c2fe89dd20fa0adc10184b31b9e10940e58914840741f415881910e2e0f5c1ea83ad075619ac520864683f30ad4160907c82170f5c1d683cf07521cf48eb85fd28e9041e01180a30ed21d9c0c8805901360a2c08382eb0b6606ec10141078ed21d9c0c883d700320034009805d0e7a26448eb40598146026c01183d707aa0eb400b810b0ed21d9c0c8839100b208f40dd833d0666041c08486b103f2085c2a141f9801a06440dd8391067a09e4199801707aa04241cb83ab22b20b2c52e80b3266a07e213cc333002e0f5408483ad042e151211ec769061a1c4c1eb83c9079e172c11e81b501f215ac2fc89d904ef126c040851a836b19b40d0853907920f5c2e587130752169485381b506c605a42d388e4836b06d44a4423d87920f5c2e583ad079e0ea427f853d034206f42b585a50bf209dc0b489491296250c49f81b5047909de1e783d70bf20ea447288e711c2237c2d3823d8baa42aa02cc0a30046042c3b38769013608f402c8107850206441ea8b6b020e07e211ec3ad0c5652242a1853d047e179a02cc0a30046042c3b483910ece064404d83d707aa0eb41d5801700b20cf419981090d62191c10bc66b03f3003400b80bb07aa0f24259896301dd0166051802302161da43b3819101360f5c1ea83c9075a00341d580170bce41d402c859d09fe19ac25980bb00da295407741cb87560ea4233845b088e242a0d4c8a71152225444c88a30d2e169c8ae4175875236ca02cc013002e016468e410b8046028c05781d9013619941d686dd0a7a151436f8525001a0eac1d4850f14d605d408594890db2521c9a7821d047a2ffc2eb8bea82eb1b7c53581750cca0eb436e853d0d9a00341d580170e8a522436c854b056202ec0794175875a0eac15f82cb0db1042e05186df013619941d686dd0a7a151401180af03b20ea40fe8dcf037a06ec28786df14d6003400b80b9075a0eac59594650db21b3c0068017017213745eb40af87920f3c3ae84108147026c01183ad001a004c1e7895b01861994051897504f20644057810b12d20bac35b83a3058a0dac1a08a3d00fa085ca7685448217008c4ad80a312ea09e40c880af0136030c33283ad0216150c29e85c31a3a0cc43b9410b92b609e44ba8191018652241d18665075a00640068341067e28f489640af85620aec1d240a38136008c0618665075a16e429e85750e4600bc4ad840f149a02bc13b82b9058a0e7c1a080a2815f1bb49db80a3867e347204dc0230136042c144810b0146021404d800d0756005c0ba8431085e02bc2c2805b253d02be1eb83c914d6171432d84310846005c1d48e7f214e0da42eb903d015e4dd20bac10b01460224040809b004600341d580170752103c30f849f0352428c1708a6b086210bc0ba876b06be4a7a0d4c61d0c2e103c044808107ae0f5400c800d00260f3c1d484df09c60cbc06a805d197206a40b18371043506a6017808507ae00640ae81f9042a2fec10d410b8146026c01183d507920f3c1d481cb082206a430f828d0216428a146c61d0c3e185c044808501020ea485490a720ba401c73f8eff0452215497941a9879e0f24011809b0396104401780a30112256c13b8a4d05720b141d240a38136008c1e483cf014606a420881cb894e142406141a98146008c00c800d005e103c0d4895b0186293414582770cfa0ae416282c90b020e7c1008341067e072a13bc02312b6293406183d5075a0eac1e7827727fa137c1d1814f830a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1252135c01f003a3cd2133d231039d00360068402807b003401e4263801a1482127c00d14e509260068a3a847b00342544205801a0812067c00d019d035e00680d6842f00345034215801a1f6a065c00d019508260068db08407003472e41f9801a43920f9c00d0765079e00690d883cb0034a6741dd801a134a0ecc00d049d07560068ba2814f003405341cf801a471a0e5c00d256507260069196837b003435041bb801a4caa0dcc00d0d4506d600692de83530034671418f801a462a0bfc00d230505d600683da8037003400d4169823a00920b3c4db00d5053e0068d1e826b122c8ac410b86ea458c12d4107a0de086207ec21906ea077207bc61924e903962c989c48077038c01d40df811a214a062c9e5075e277a057c7dd091202ba061c12b198902be006808f005a041477b816b0412033a056c0ad1612115458040ad88da116c57e40a388761eca050ca5b252e05aa04fc00d03be079400d409b801a0ddca54406b801a488c556870c80b300341ee83f309fa0f6c8f891af0339008e011810f22e5008e8be8024803300fc0f340178efa4ca2009c21b066e0852006c00d0136016403580df0756008c33080fc801b026c006801700b201ac06f83ab0752004c02d826308d2117428180c28027026c0068019002e016403580df07ae0f3c1d48023151e02b43a780c50bf20e1c2ea8dd6801b00640b3809f00b201ac06f80230d0a0eac07e805900d6037c011874f0026003400c80170e2602841c381b9151e19dc18d850304de1a5c1768c9b0491028600b8263001a0ea4050888520da144a050c4530141004e00b88a100260ebc44e400d8032059c051800d013e016403580df00461a143448019002e0eac1e783a928fa140c05740c38886242a006c05900d6037c011874f0272003404f868507920f5c00b80190b8a0f541d583cf075210ec2728509085e0e1c26190a4815f110c30540a3889e026c050c05900d6037c1d583a90142140c22140a1802e0ebc48e409b8032059a006c0590032004c00683af0ca1003600b800d00261ccc4874013813e016403580df00461a141ea83c9075610bc28484b0801b006402c809f00d6037c011868509b20eac1d4800d0886111c15f91dd0dfe140c3b6400d8032005c00680a30136168c009409b80321174490401388ba2472006c01900d6016404d800d00260ea402e8db2813f006400b805900d6037c389800d0756004c1d4802302ce1d3c281828b078e110c02e8541281602bc44f8a8f063603141c386970185006600c80a100b201ac06f80230ebe005c04f846f0269031600b8911075e24d204fc09f0a8e008a050c09f004600642a38019013e0ea400b826300b6374a00cc019013f016403583a08033016403580df00461d7c362801707aa00640068013079e0ea430e82e1282e374c26f81c900ba502c1c38135013e40f4853409f8752247425c90a2813b09148154017813a005c2b98022802f005c04e805900d6037c1e793e1039d005e02c806b01be0eac1d480230aee059c2818443113e0274011856900b201ac06f81670e9e140c34284d90e26005c14191dd0d2a028406288f91222246404f82f8818b0eac1d48443018a113c48f40c587560ea4221805900d6037c389844f11f6249c061c26f05f102861d583a9088628d200bc3d7013a008c2b483cf00b201ac06f81670e9e17e428793e10d0a1a2426c83d50032003400b86b10a96477415f82bb057a015c04f8bff017203dc04082de813f244c13788f8813b003400983a90046374c32f854121ee0172035c09f00d602743b08022813f03140b3406b818a0164072894902ce0164050866105de19e41ea802f0ec2477406185ed0d5601ac04f834c81cb0164062893107560ea40838925275e0392083c0c500b2115c49840e588e221fa062c0a11092008a050c0a10045028e43d85a310f1028605180590ea2027448b82ef06da028420c887f08ca24c2051c0590186028c3b180228147016406183c9079e008c3b0841080db0adc8ff4059804650a432e877501ca256c062865d0cf20eb41d5868f05624ff4535806d081e0dec02c406d81ca0eb406286790756197434782b127fa29ac4ad810701460f5c0369041142d03161e480c50cba028c0068013002e0ea48bb92850d1e0bcc0858a1700ba0ba49ba84dd1acd042e32e928522ee028c376895b0dd200341d58017016610d4715840f00d903961e480c5879e1d643ab841081470f5c00c80a3081e008c32e8759020e256c17480c513120394177806d0b860862072c0a30f36008a062c0a300461d6452540a387920f3c56180a3003200341e783a90cf2041c996932f005e16fc2dc911f03aa20ec51e935301ca031481b410785061a9433c865d23b9031618a88e90e5a235202cc13500b20c6a057c0230cba197c33b409b928a241c13788a680db0c6c5478725070d0166393838680470eb404d80a300b2008c33285b90c3e14f2011c0590146187c036821d00b2026c29280230752103c6e982e1010a39fc5a085d680db01640518023015e01b402c80a301360f5c1e483a90eca0e4484c91fb0c3e03145198dd303e6020412d93c8818b0f5c84c861f053501b61eb801900da031439e8214818b01640518023015d01b602c80a3004601b4057c40f0ed501b602c80a30eca116202cc0a30e26) (ReplayFast.packedGroup 6 0x3d122a5c77321f2063c1b792808a8f444c6b3452d80c216243fa936684ef09dc6e18d93022235fa13bc52d04ee363a216c42b085a098a2a2c3e302ea121421a862f0cd648aa154c2a90fb9150638086130bf10bde2c98174813719ec04d413587ce0bdc146813504290a5e0cb830304620a5c9fd453f860627243ca8ca08a7b09f46768444877719fc1dd452d8256047c012410584fa11142488104808b08e4022448b892e52040978d5e86d704bc6b8428f86d6363c0928d6483a304dc24540458602164c14781d704320f440e88011008913ae36a85c6852f0a5c3234347987e0f649ab42798472164c13c419ba9de08e42c983130602086400a819b033e096c5ba82c505660dd4275943307961b8c1a385cc8a4742048bd914e8a430a641b9451b8c0a3fdc12688270f76439a28bc3f9198500de01b8efa8a2b0c84289c49b0929070611681c08933126497b44ff844a08a419044ab882a12aa27cc2290bad00de84f91b30efa1e243c288310f7233d401b909e89cb08a424d806689bb4a7c15680b489b3492413e886487af0f5c951449b8f0a126c3be44d58a56288222ac381029110be217845d08a9068e9cd8a78831308c424492bf060252ac61f81a30b3606240ce41c18a560702269d2770b8913462689408806f33dc01b90a0898714945bd44c1859a1a240c044bfa49e177225dc02b08d512a62cc939f23990f261e4921c86970d241a5823f0549127e21182be877719f41dd41c18382214a24ed3491cc9126e3dc88310f1200da238c48908e11256114930c819f033c8dd448b9a8e04f46a2447f87f6155418ac599062911c68dd8ef700e63332067c48900623bdc067446b83fa4112232c58906a50afe8888ef704d205aa026c2bf057a01340e443899dee0e22231c59904ae46aa214c3b526ee10a21d2c3a525e5117e20d841d021111669a48e8887630ec442784c1229d115e15a825a88a726a42398b4c817709f422980ba88ab116c4d74453a23202ca228ca5b1a0110de4068796885f26942398b44840f083410394df02e9093e216842b049d10a613e8bc683a715ac8224037845218142c4824d07de288400090db109e453ca0385dd03a64eec01b83650f9510869ea81f2883f0fec204cca3039d0e963c983a48807008411492092365100697687090d5205d21bec10f1f7507b65e2922a83d708e453d4199847a06620a4c22508010016126860707d61bd40028221280251843c2877d03da07ac3dc88310f1209cc1d485df229e0df433a85150a9a05243e54401a1d6214a1f4cb5124de2c1a1edc2390b260a1ca4e43d7901a4d9a143c287051d0e46338839087ab2d444fe84c3167d0dde5aa837707aa1ce43938b6287ab0ddc5aa8b170e3e2c4a1e7c3e307b2121c24293c30b890f2687c83a189a24b4a1cec39d07421b4c7b043c7985a4e0a0b3c3d102cd0d8e1e88dc4845708ac1b1435987b20d62198c5f706610be611a82f880b3120c02c402380ca008a191c323181d0e5e141839687570f8c50e410787b2041a0d8cce703610ce619c83aa862f14cc18b400d8cda00321d9c52f0be50e4e9b583928763018454943ad805e16d20d8d22103610eae33486268753181c2e943a580c213e21d0c39d023a1b4c794425f8c5e18ec375425d84be097451c439d9cf6386408c8e2c872f1abc20f8646872327a44b7438f92a238da142c2851b990e3603694b486db02941b6438b950e0e2c5a9873716150e2e398872f0e522c221c4c031011e219492340e781ce49dc3b44387a172219a1bcc37906ea17f21c1c1bd22850dee3338c0a86ef2d5488b8b4d0e422c1a142cf711c4604c4747418b962a0a1465a818b0e522c6a1b9c08f006246b405d436d9a262adc433436b825604c46af414187ce05021b4c02906790d9e1d189ba86c73d241128f4a86bf08ac8178225207108ae115822119890d76018829901c22c9a199cd1706661c343db435b87c612240fc428789264c7a140c28705020afc15894e281cb0f8c11d92ad0016039209bc143026d0d661e887ff0bf90d5e1f185c50c6e12aa1aad0d505664cc21a6cd1720c612543188542868302440478494867f1a7c3a486ea867b023c00d4333858244cc07f43319aca04cc6b4422f845e08a4662432d823a000a17fd3fd0c8e0b3417f834c813f027c2b2432b825204847b64325824e0c92194c12902423dba193c12d0da64694190432582423d7a191c129024e4222176c2ed06410c7e01a802b011e065c00d42db87c6183c16d431b9a564c8c6994319846a4b52004c009274d0bde2c882f6862f163c29143138b260c4a18ac0ff00d617e2189c2392765033e067816a86234f043f440e78d921da2072c59301ce0392187c26f07d10be60cb80e484e31b6c9b5827085ef12340ba425d84ba2a52177c6b314450bb62cc8c3e85d74664a1c91f285d3319469b42e585960b140b191b085c7122414742e18912063a16fc5930472524a16ec489039d06ee1ff8483235e0f940dd859707624a6216dc58d24e50b6624181ce85a70f94168c59903750abe14586ad07063312155c483080205d2154c5b70a2d0a262cc83ff036a0a22150cd4519e2353214fccf11b410a6e0049304851b0f9c2c990e285170dfc825428987fe4dec870817484f31b7430c85ca84ef04ac0898d7a84df0ffc0da426d837a)) (q (ReplayFast.packedGroup 6 0xba66f685230bd2050c09d84231bca360c27e830a842b37041f882148217042c17b846b05d215da210c7b308424f4a235c2f70216380c0cc8e8b1cc215dc69b8605049a16241f7806102da00ac73d846b0f664f4c06685490bba4b7490388331c5e11dc3dd90e71cde14842d1457782163a2217bc10b1c060fbc0cc8e610aee0f7c17b8e8702864bcc278878f1012164c69b8e7b0f6639ac21d8477098d0bde1ef83f31d1234dc9978e7b0f66132c17b45779ca63a2c2bb8e870286148a2bbce531d163a2469b8bed17de17a42918edf027639ec28b8e2e85d7123c17b410b8332042c175859c842304e49fa40cf8912033c1088c4c8acf505c2bb8a3685d7159c3d98c5b0bea159c1f893e127a600ac23581fd05d5159e70085f518ca17d42fb93d3005611ac3d981fd18b60fc49f082eb89fa01442b3856d02da466417583a30b6517de2fa802b07ba397c1268e810b1218142fb8e7d25e61e443dc883121ce340c7428e6d074a142436f84810fe638b22fec509296d17de2e883f327c213f41f9848307ba065c0da817505aa035c8b381f08beb00ac2e88e7f0f664f4c1d381f307e229c49e987b30ba210f428f45d394e210761d3801b03e6107428fc05109fa120c8a982050a3e0672085c199021616760b6808a88eb10044d9410b833216740858bd317aa11d430d85ed1c0111d60858dfb1bfa2f545e9859d1c12181423a83f10f664f4c9f08e0d0bd242041c284fb08ce208c40085d30e821bd470244759c02042e2ce84750c36014408583d787e20b8e3d993d314e2094e2f885e68217167423a85f50c36014408593e1265e139c12986071d09094e728824d1cfa3a1497983d70f2238b43dc82e304a5042e30d805107a2042c3038e8507ba142436d84b08217093430d83ef0ba2042c73e8e8509e21bd420389f482170f4c30d816d0a120eac10e8e7d028613c44fe93091542042c1bf94b91cd917d630d805717ce397c2f6c3f127a6179e2a885cd8b26063c9c8922a88eb167423a85ed049a0fbc1f887b327a64f8453885490aa2179c2fa8e9f0b9a3a4c97992db075117365fb85cc8beb162430285dd105645e463a45e7849a0fbc72c85890c0a17742f388330f761e4c873914f294e393a2f6c4750b3a17b41f993e11ca23a0412682231d0a33a484045ed9ca23a041118e7d0a564b84979447587de16740b680571cce2f9c7268e5f07e21ecc9e993e10876152435684751c2a174c73192c70a5a38a22e9c5510b9b0f7427e83f90b5710f40ce44758c0613ec295858901ba109c73c87f10fde209441887fd0b56176c38a84748b3b381c2e885d30b3a00a473f83f10f664f4c9ea85cc8b3b387473f83f1021a16722e9c5d11cfe0fc402093d50ba60da409f8e651d2e38c409d85228bcf3964713858925b9174e09f8e1d1cca1b1c74b45c789120afa24fc489093d16e627e814a88cb0da48dd8c4d032a4f720ccc095033211940428d9288cb021c0cc42a9884e11946ef4199812a39040448d36812b171c2dc85d30bce021404a802d050206642f68d4683330fc453883e50c360aa499781991cd517b604a87dd046617b22f9c4fd03e209240a545ed87e2021404a8d8d049a4f842f680af004a36742df8d948bdb01440f886010846175204ac0851a8e0fc453893e1010a17b46c685f50f1a09042f980948beb0f942e884010bea186c5c78d9d1abe365421386070dea2cdc2c985448beb17ac2f9c6070c0a409a2f6d3e109fa014499786011b1a17ac3c680959b3209346ce8d8f012a0e0440f92448bd7357c21385d48bd3181423245e7a3b2174a216c42d03e1177e0f8814b0cce446c27045d59b1636642328d8c8ba737e471f83f127c2392c71d824d0ba6391c30d932f00a2139c72183d705c200922e9ce3f1bf238ec696858907e24f847258607049a0fbc5ee93d30f6615242ee882b22f231d471c802b108e065c0f9841d00b116e604385c70a16174c2dc932f07e2022469a45d38112349a2dcc5c70112142c1ee8d3507e210449f085b90a160f741f88411005e18045388d3d1a6235042c4824d0ba634e437a85bf27ae34ac01a81530fe64c7492883b68ba70fc428583dd0ba2120c0f891490cce138421e82628b7318041f780611a7a34bc6988589044611942119324873f181c1394193806210ac2dc80bb2232111414a8299058603541cf81928b7329c41da8551049d13862dc84e08b8f171c72280851b2d173661281f28b8f021c2e0c0891a7516fe27783d68a5b0fbc277852c8b7707c4215805887f30fe424181748b7326dc26f45b789060fcc0c7459d831e1224718425d84ba16722dad3d506d116ce157899e8b5308849ff8f9685ff0a643ca82fe8b4f4f1c816452d890214b2013c02704664e8a2d2c43d088215642a882968b470a4407942539cbe39b4126940282c3058412990fc8b3f2eec6a98bb70a2635aa2a3c11d025e151c00143b18f120ec22cec59d14b10f8e2cc93ce85bf123c0ba40bd832e08d42c983e305be173437080bc8b3b285452f43fda75a1062103c3fd040d115e22b92908b37106c9714597846a1dcc87c856b06de50241dc44eb8c3213aa2c8c55507f6203c92e4541a1ce370a1ffc3ff0a81163e35d874282930dfc0a44579847615aa2bac10f000515ce2a4882c8ad7164c008804b04324abca24454d884e) (ReplayFast.packedGroup 6 0x4f4c2a8859304f239ac71e841b023e111401282c300da124c65687110d0a1b543b4409587de01842c4809485d7011400e82ef1b2e1744808900707e201049ea811d025e00941b48f40827f011400e813f07560f6c23583df07e60474175446b87be0fcc6c990030b2629bc3d984cb02e90f6e1f783db003e10b4212834f1932325c7f7824d011a037c2eb8d990f0a1df43c190090a4a1ee4418878910061ecc9e98441229e15242ac813908d6409c27a86070bba178413983c30e361282235c5030c3e3e6438184c0885b321c645901309ca3fa21edcc7118da3f8401083d789ca3f5a1d5c0451a5a011471c810b084a04fc1d58e4707e64cbc1ef859302ea132c3d98e3e875717a471d413f803a0114177813f07560f7c80385931cae44da175c2eb00490eae1f79011203e0d3e21283d685df3914022c01d00c20d3c02283ab08d611d4212808907b60884a0085e90bae1df43c185250f12200c8a7813905de11e4274812f259a12842c38133065a1acc21683df16dd10b66b793f906410bbe6f38dd10b260f7c30d8a6f1cd6171427382ee87b700845cd8b97085a186c08e8d7707b604cc6d0447588ea007c0448ddb028e373c0028a6f0a1e378a23ac0891b4911ae12680450ba2042c2358089084a17a469c8d3d08f213a469a83df0c3629bc1f8850f031a350430386f5080211d459b845d0ae64132235c0891a5d0eae00e834f008a015c12983ab0112367c6d983f114e211ac30d811d026633141ed8d7888d70fbc2128dbb07af1624116852b09310eae0448db484a70224698404587de01842e88253011234ec6e98ddd027e379423c92fd1bda04cc19680451b8d0d3e00e850507e60d3c1d5808907ae11ac21284c30bd24cbc1d4812f1add130e01083f3265e10b2235c021028e29bc6e74405a2b2299a1ebc10b084a34bc2f4932f1a790eae00e80891a6236d404c83a9a2260cb21a7c01d04a6022469d813f003e374c6ee8bc3177e13946f683df0b26395c138c11d1b05094e0448db883db10140ba41479b6a377c5d98baf09c9045e7389328812b1fdc97b401d803a07b408b8095028e09c430d834f01be1df43c490db229e00d409c91bb026e0ea41f88a7107720edc0288252875316dc802434f84e2186c02b8c770aee3632138c3dd07de09c412684d501be36643c2900910620fc49e993e10a92409c1d48607203617742c383f884e30fbc6c68fef0b1208b42958fe707e24f4c9f085490d5a180c2d6881d10421fec3f685db25ee1bd421181f11fd5051e0108d8b1fae31cc6388c6d18de13947f08fdb0c3617b208bc0950112142c08b861b028e29bc1d58ba90b6e09c41a78dd0875702242858a6f1b65051e6cf8b97049a09c46d78a750c0e11546d041178112142c1ee8117003e09ac1f893e10822180401781c11b7637d4126940108aa1df419087890612436c8a78d85006a051c1db8de7061710f402c426b9b6637545d58ba709c907b604a81ed04d60f747f680df0efa16dc2c990070f124064735830b229d09ae7f9846b003e08466498c8f203e13947f641ed812a07b409f80891b7209341108dd307e2214c3be85b7031e1e246f2848926e107b609f801f011236e45e18bbf09ca37b208bc021085903de41d944d016d007604a83ab003a03dc01083dd1abe2e0c5c08d630a1613946b7861b0c7e359a07bc095003a0eac0458021022e0f74285821103da09ac30d863f0442109c2eb85250b6e164c6e880f7069f00146ec426b84420d3c42941eda3661e143be883103d9084628583dd084e08446dd8593022a36cc97d8d788423162411692f70a561b4c3f887f3104a498a08bc3dd085a186c2c98a751b42045c6d192fb1aed07b63c483ef109e0ec48a786f30422167a00ec3ab012a0074044826b1e6a3cdc6148c2709ca3d0c30d80511e7e3cec00283f127c23d1a00ec09507560f74044801d03da186c028859d07ae023421385a30bae1b6c26145a3a00a0014806459d83da186c02b8c770aef17b47f341ed83da135406f834f8efa1e248a78139064d07b61a78fee803b00747eb8c7318e231b4637808d09ca109c2eb8fe11fb6149430d859307e207b2235cfd714423f821a7c22d084e0d3a1d5c095075604fc6b6801f1b2e2f0c5df8db90a1613946f6846b1b8e52e4369446b803e2f0c5df84e51bda0f742c98dd3022e2c7c735442d9b3e36ac5cc8b9509c90eae04a80891fda3d0404680df084e175c3be90071fe61e241f885b7031e453c80c830b891204da10fc41509c108560cc810b05d205b4042830b0912085405792c507e613f48d78838842b10b42358cf107ca08546b2837f043e0eac09c81430de235ac04b84fd03e228040a543ab849a0fbc29193091ade181c1d542158246109c2f4832109120852235cd6319e2048c662442d9ac233c40918da086170ba4042846b005a0c2c2bb940502da00b414083e50b3a2e2c2d181431b02120c1f9842c8b47148c8ed8d848b3b04ec291811123b60c822bbc7dd1af208dc0888cc4861700b4a02830a88d711ac2bb85a31aba04ec291859d1add168e08684270bd236142cec61b01c915de6bc810d1ac511ae6b0810d1aed0eae2c9823b075635ca185cda1022235da17bc14302763602174cf3d05d202146aa42e9810a04fc6dc82e907ca08ec2c987dd1ba635b4735810d163d))) (q (q (ReplayFast.packedGroup 6 0xbec1f984fd090605d409381f1096233140de86670dbe446c16a42fb80de005c24b810b05f20b7c090810f024e3c9466293ff04fa1ecc7a942f9802e0be402b85ba85f30be40378017092e042c16f801d021e3e8424491bb1dee05ac06a87b320bd0be600b80570b7601bc00b84970216162416f802907ba00741f78061021e049c66282fb05f214ac1169329159a1e143be8423104a1f342d8847709690bee02b801d00de11c462c83db1f3d0be602b806f021e02847c74017802e196400b812902423d5200bc2df00de005c0858e670b12044c71482f51cc6123c095935719890bd6037810b07de01840a184ed0146397a00bc01d025241a400b9065024e008ca4b8cc4802f16240878f9d024e33149ab834708ee40bc845801685bf007414ac06f011509ae207899c84930ba46da4237a95a096c16182b301e508661f893d30082174c3d9421387de050c21b92f28413132c4174203846e2caa0f6c0851bbd078641988310f764c2c9af41c3a5e642b20dcc51b025234ca081c08f06024c0c18282cb058a040a054c3e523a20852029c3df0b2608d4054819725620fcc9e58052823f0fcc16f40a1861246ec626808f060e16ec05040f5995a39aa05ec07309b9026610c8561042501161f981b4803b03d40b6806f00ca011404c801d0ba202a407a80bd00de125c04c85d101120cc40cd832c815300c41ef8593046a1dcc87c819707920dbc1d085330a6e14ec2b3825b212e070c16382c9056a07841048203067a0244054839705f207b49cb40f5810e03d404c806f0ba2022469a83f10b2d03d60b6806f010e047a05ec0bd01320f7c044816d00de06640328045003a17446e78593046a1dcc87c83f10ad639ac1b784d1077a096c20d82c7088902f6285816d00de066403280450132174405e80310b2608d43b990f9032e4ac41b79097146e096c2a58295058e0b240f0923f015206e205ec16d00de06640328045013202f430d8537063102f6285808902da01bc0cc8065008a026400e85d107be164c11a93630ee643e40cb92b106de134412d8317058e0b2415a80f5017a14ec34892311cd63d320c4c02b0b2608d43b990f9032e4ac41b784568133021c0b6806f008a02640448189049204bc08e8d6f1b0a0d1c23542498112026469e418982da01bc02280990112066400e8de71b7609241f8826b14e209346ef93e1043e37d430084550b7e0c840c48d8484d702640448dec84930084135409982da01bc022801d00c216240448249092e0bd401082fb259a04cc3be91b300ae02646d98cc5174231ac19642fb80420ee46db42f582da01bc0228089049210942c4801d07de018469c847909d21f3c1e288310d661ae435e8d411a6634ec698850f0c3e0e64a1a884e849305b4037819900420ec417d824905ea0ec4037816d033200840a38ba11b660fc40a993e11af214b4356424985ea01bc0b681990042051c6b18ba10a160f7408a8db31af20fc43f9931d27c2062412443b180de05b40cc8021003a0ec41dccbbb176e13921d8c01d1b6d0bd6037816d0332008417a8db905f746cc3c2877d10620ec217ac01d1bc9087e28591fc803b021c00e413f849a1624302884f0b5e501c139933f22de312200ec08902da01bc2e8813f07e6141400e83df265e014c3b990f905f6134412d81e10772374a0aac5370b2649e2029c593036a0b7c17a401d82da01bc00e8089043e014c0aa832c80a705b4037801d00a6087c044802104d609341f983ef09fe214c3c2877d10621e2486d803507721524185846b82660c82185c58916d1087e0b6806f003a014c0448021028e0f74241850507e601bc2e881750b0e0c2c10e84ff26ca14042868059043e12c2185c021049a0fbc42987850efa09ac418878921b6104401a8601097d014e029850507e602249978db880a705b4037801d01120c2c0299113023a35e2029c08900a60c2e0b6806f003a008402b850507e602242e88db9028e36cc1ee93e1036a0fe418582d487b714fc29889c887af0fcc2f943b187de0ec2143c239050d066e9e2819a877f0d749dc41899592062207bd0fb01ed0bd611a82f486c70f641b143b38a6a13aa1d6c3df149d0eae1fa9300869f0f7c542430387ea0efa177c3df26650bae1ef923a83f30f7c0fc41e787be079a13cc3b314cd094e2de83ac803f008467c8cfd09c90076002810b04a602242e08d350a0a29bc69e860516ee0fcc538824d07de0184a35801f22260074695853908f649fc8d38d330a920c0c96c401f9a5204646958155026234ca00ecd2b08f62724699927f1a7a0f7c30d82f8800b0074022813f05d6047c002801f05de0f7c1a7808b025e04cc3d98a6f0a220f7c2c982791cd63ce420d8029087e11121a7c1331fce3fd413c85a285df047c00e8045027e0bac00f800507de0d3c0999009064204bc08e8d991e8600949ab87b30052202a00fc0051fb6007c7f083df14de144409982791fb1007e0108c6d18e20f5a002c3ef1fba3224646900f003e0f7c30d8fe9280200143be90171b26400c2c982790f121fe43d993d30c7e0fc40ba914f0876106c2a884e708ee04dc2628445195a1bcc036868501cd007e7ee801f0859047e175813f008a00740858e391c8611e42128e3f012a391c53785111a5a390c71f8479084a0254723861b07be2f745ef85d10f66) (ReplayFast.packedGroup 6 0xc40478347067a00d40138d2d108e38fa013c49707de018404690db0f161e448bc87b9106204cca57813f0b12473a011c017003a3634042801d002e38ec03780051b1a125c011808f108e3f9a00bc149014602840138017010a35a40868d7e802f028c03280a1002e01bc0844149814601940a480170142009c2e8806f033602146b481231b85028e0508027002e1744037810b021e04840518d5d1e52051c0938f268147028c050806f021604840138017003a1744037859303360f7c08f8361091220bc0cf878b0efe214ca4181890455067e9798f6282930284037810b002e042612082148147028403780a30216005c11d8593010a36d41248a6d0429028e01380a3021e048479240a3804e005c03785d103360252050c027022602840518085024a3572051c0170142009c00e85d100de066c042828e8143009c24b801d01de005c0138497003a1744037819b06c1009e00b91db00de028c085810f002e00742e880a1004e0a540a38fb3021229d20a3c23929de164c9e980410f660eec417841b04f20e9ca248da92811009e050802700de028c085810f002e174402982df0052051c979878b0efe50040938f90828f043c0a38fb50b6e3eca0a3c10f049a17441f893d300821ecc1dd925b028e16dc5658fa91f8e181c0a441479f7e33ac0f98149033e0e9c30085cc8143005c2e8806f01fa005c2c9806f0146042c013801d0ba20f7c029811f028e00a40dc92f30f161dfc4298c3701420d7a0dcc12719d5051e00b814725e61e2c3bf9401024e36820a3c59307be047c6ed8489105e3742051c1290226051c5ec8d2b17b6028c00b8593047238b43d9882f083609e47184147802e028c2e8806f01fb164c11c8301062603f40eb40a38146125c00e8f7e8213186c7db40a3802e009c09484f70ba201bc02980a9021204ac10980a31cd9042600b83df0b26047c0548497003a3a445f88bf30c3639f49e9882f14de154424984910a2232b48ac92e301871b543d140a9825634ca013c01700de0b7c013810b0152042400b80c314ea186c0878f9e821300a40478cab011e015c11c830906024d5c18981d7199e29943ea84dc8187043c7ce40a980de009c0858095824e3312013c0270252044c714403784121eca013c0c30252525c047801707be125c16f80291cc60bd42c38e5f0f6639ac180845f2172137200bc017004e125c032806f0151009e00b802703da00dc0428016806f005c01381131b0a33c4013812b0641005e0138017003a01bc01b84970216043c04a81211ade310c797848902123d3c0158197007a051c9ff91a51e46025c1ba805902d5051e1ee824d0642052430086071eca18fc2848f7682130f746b7824d07de50047b987851eca20c41f893d31cd64f842a485871eee181c2ee4095802e01bc01b84970216043c01380950212319c634814707b63f320a3c10f07ba093419081490c02181c7dc863f0a123f4a084d1bb0272453c3c5877f10a60d1c27f4095802e01bc01b84970216043c013824d012a3e5c11094011f9a1e147dc87b907e24f847e98385073d02568dd808f0272453c3c5877f10a616a427f4037804e01bc01b80950656042a04ac037004e04a40928e1e806f009c00b85d100de0b7c04a810b0042043c7e1808f0212211c01b4109804e025400b806f0216043c7e180211a1a342c16f85d11f2a214c01b877d215e1e2428b81c2812b044c0138095025238ca04ac02702560c8404782df0052009c9ab848f0922137485c81290f663a02013c02700de025424b8065015102560138085004e005c04a810907c210c4302801d01e235a406e8427055236949f582331b86089c4b64109812a009c00b83e1010a181412681090a46453c6d2879127d61ee42a04109827204ec0a18d7f236e376a04ac027002e109408985e90a3602141f091d1053e35da013c0170c0a162412683ef00de009c24b810b0042463c5108229000205241cd81e10f0a14a4185884f0f724eec34b858b107d009e00b8605049a0fbc2e8806f004e042c010822903c204240a34027804e10c400b8605049a00742e8806f09ee109416f8095037209ac11b820d01ba387425d8e1884d72a6c2078a9c841b09ac4cd41b9802e025421285e9024a384a04ac0170c0a162412683ef004208a40f0812f0616504c2a484e527a630e2013c0170c0a09341f785d100de0254013810b004208a40f08109806e0c2c2a493d2804f025400b801d084a044c2f481091efe009c0dc909703fa38c20dcd3951441009e7138c5118aa009a084c017021210942f48095005206e410685210532123c05d87b3025239f2106d4971caa32cc65880268373005c21285e90a3606e4106808f108e39b2106c021063e29a20dccca71c9e32a4013410988f20e9204ac06f012a042c0108146812b005c08980951a562e145c48026812b005c0dc84250bd20d1c0948d2e804f00842724017802e009c0428dba804f005c032806f0212125c10a8027002e0254084849700ca01bc10a878d198a048c6b14109802e0be400b8095024a02146b14095802e019403782fb002e021400b809507e60f840168db5022635e4047848f165604241068174812b019403782fb07c202146db8db508f210940958095198a4fac6cf42fb892e02a217cc0851b69005e17c806f002e125c08583dd0ba2)) (q (ReplayFast.packedGroup 6 0x740f9806f000a00a40b2821101b201c410e8229044639fc30a8e51053207f413f92e50c8a52240e294870a720bfa038c01d0052008c0f9821100de00140b283dd07ea085430a93e100e204ec0878e850c1227dc22e844f08b625744f887af141101c603781651c5a3ef41c28609042601c44f389f7048e116c1ac91e71411085600e81f3042a007400281f31f6d08560878e7e8427050c7da42118886532ca5941f387ba00a41fa93d30f6619f42ad81f3041b0f742dc843d00a200bc9fe41f3817617c414e826683db166430641e18052038c134929f18150626020808f005212441c384dc820b255c0bb89e281bb0f747d781f0807300e48fc40a389fa120c8fb93f48073128c0e7401d8072037408283e107ea00746b691f91ad2359c92e87df087600d49e880cf1ad5007601c83e1020a037424b94191ace35b46b9925d0c2a47e405184fb087601440d3801d1aba161c1f6921081bb00e4011810501e2062421881e101ba04946ef40dd87c203742138615133a18240f681f32a1a378c0898d8883e701bc0b282f712a907b606e84270c2a267430483e103da54340928de283db0374213806f03da050c09289551b9e2ec45da8a5b24ba164422f837106d907b60928dda83c304946ee4189820a03c421380dd0072008c03783e507ea50640f0861523f201440f68dd51bea379c2aa8189070a050c9bb8993210e25520f6c61500a2506421380dd00de028c0b281ed031204346be41ed933a2554304813b1b11028e1fa80a283c30fd408281e1021a360a0f0c0a300710416042803980de04140f0808b007207b49a481291ec107b60948f6a83c301bc0458121020a049404c414987ba13f48fc4105827e01bc082808a8213062469a4105804601bc1fa83dd000a0594082934923f218549f081091c32043c7944109884e073c2518109024239f2084c14313e20484086903b071d04160828e1d021e3cb2082c10d024238c2050c7b3211a09f497381048047000401181090142052401141c389e2050c4ab40a387ca0b72050c0a1014636e40cf8db2814702846b180a3021a35e2051c0a1014601bc6dc8db307ea164492e908d08be522c08240a1810a008e0118d31004600040508e68833f06244d6419b89f60e2a0c4c3f51425052616980a2827f0f7416841398f2a4ff2051c0230002028c7348001021302146de40a38046028c17c81090046021405141098046028c1f083f51b6636e492e91f90fbe10ec01a93d11b6e033e26581ce814734c4050c49d1cbd026622c8e7a807338649a48e1c804f00046f040238046009c838800120ee4d2482f40279b76008e08780230072009c000907307ea0f7416e8f9e8073008c013803901324d2430a805100de3e6c09081271ea611c46624099807200047d190610046009c244800119ba0f7402b83f127a61ecc7358551013213f42d540998046009c1ee800100de033c0908f568073008c013806f000200e430a80512692169c7cd8121159a127c7a9403980ae33747d19035159a109c8308f5707e2145c9634027804e04a48334027804e4d24094905a804f0004094906a8047019414a400587ea001200fcdcf022e368a00ecd6909fa35aa00bc0dd1ae100161ee82dc800301bc2e8801d002e008c0cc8065000a007c0008027007200ac06f877d0f12436c01a8593046a43e40cb92b1046e017201cc06f002e008c0cc801d00ca022a013c001002e01bc011819900ca001400e8d8d18ca3fb2000c06f002e008c0cc8027003a007c03280df0efa1e248a7813921b600e43c288310f72093404680a3000a06841f780990c0a2884000830b280e07bc891912881330c9c7a1402780de005c0118199003a0084108801d002e007c03780230332019404c80051fce3cdc3d984bb019a03cc09682911989007e00b806f0046066403280050ba2014c00b806f004606640328005003a174401380a10146042409f801f201104fe01882188213042406f9009190631fc24d4109849a0fbc1f88a7127a64f842a480df0f0a20c41858c97204e181c22a83db0641028e010842c8143007400b8fe7003a008c00b8fe918ee01bc0cc8065000a009c01885d127a601043d9841d003a005c0378023033201940028027008246a41f88fe907ba3fbc63b805727c212ec35680e308ca009429683db07ae3faa013cd8d171a2e446cc849b01bd008e01380850046005c00e84971b2e2e4c5c780270ba201bc6c88579105e0fc411d83e70c3629bc09a83b70b361442011c023010a009a011c02707c2474400e80171b32363430280230bd502660508d8c804f005c0378005004600742e88197004e164c11a90f91b524ac49b2823704b60b2415a82df00564dca013c023092e0074077801d002e008c04c80a100de001424b802720120074011801700de001404c80a1092e009c05181091c7e00ac00f93d91441028e0118497003a028a013c02b032e028c084823106020a4410b802682133ce471e8c7b18f21452051c30d06c102866968b8d172236642898d5e8133007400b8e3b004604bc79b4027832e4f4c25d80988047009c8ed8027010a109401383e10046005c00e8d990c0a47442ea406187e201042da4027802e01bc00285d100a6005c0378005004600741f78061004e009423d811d1c8e34b493f8e3d212e07f47224027832e) (ReplayFast.packedGroup 6 0x260048015003a0004094803b825639da004c015003a0004037800901c6008c1918e8c8047286c00dd3030b75002600a8361004600541c6806f003a08dc0008055009e016c01d84fd0012097427d832507e604ea004c4fd09120fcc8d783dd023e0724122820b042e006c17380970012098c33583508077008c00a838d003a01bc228803b002a007400083248077000474e8e771d2a0dfc0a1816a802b00ec0ae8103002a00740e1c00102f9066e0008d3e82fb05f408981291c6905f6a608e8c820733c401d808f003a01bc0be935706020f64a1e819b233e086c081800b253d066e1ba8f5d058e096a0bec03b292e01bc0be93ad007601cc9fc417d8076005400e817d292e000488c87b3037604a4850417d8076525c01d8015003a01bc15f849121721ecc0dd81290002428201dc015003a000401d817d1ede044c798417d8002007400a803b017304940868fc4807733c401d407195e609942078af48077000400e801500760ca40928e8c807700047b781291c41005600a93f107ba007401d83f3090601c201dc03b002a02140788001003a005c011806f02ca034405c809309f6255c207895d0c12066c7ba40b9800214240e18de881273de40868fd4807733c400ac01d000201bc00a8093020a02e40be886f011600ec3d9837d03770004741403b8052111405d803b296505f600e809300020f7436f850909620f449f0817d1d3104161ee83f3090607c42dc82e508561b7c0dd8105011506ee24184fd07e61384051928b22cd041624184fd07e60f742dc86df09c24f4c31f820d0aa2188205cc093003a008c000806f02ca034405c8385020a05f40878fd482fb00041ee86df0a1212c41e893e1021e3f3a082c3dd1d2a3a8427886df0a124e6408284b12232022c1e887b327c239fa05cc165037605ac0be810f02f2278c284840f01723f520ddce9d021e3f420bec16b0452043c7e584f110a61e840be416b9d2a13c44f18509081e3a8405cc60913cd024e1848015803a000400a816b0002007401e8015802a007404981bb012612241ee80b8837721bc0378a2b2349066e0868fd08277000475093e11d31005600a801d000204ec0b5cf31021e388209dc015003a0366000803c81a304ec0a18fca807b04840868e34802b0074000803d002902e61f980a189fa177a049c3dd0bf900562448ac900de311c8d2830127fe0054049809700b205ac1ba919f036e483c9fe937f0cde0d2201ec48907ba00740378121011600f41f9807189fa16e436f80dd09c100f600e800100de3a0c1f880a0803b0364038803d07c2067c01e808501b201c41f0801d039602e4068827681d7077426785ef076903461f083d6817300b41f086170a060c3c14081ba807b0364038801d004601bc075808b03360f341e580d900e20fd400e8029007a0e8c03686170e02140c93391e113b617e4068916721e2475c05c403d83360f740388f7f004601c406c819b038a0a2c1ee83cb003a102c01e9381048a297c27d84f708c241247478acd216500f60148197007a07cc942837283e702b436b916713dd07161ee83cb0c2e1c04281926728aa477c06a9252833f54341d1419b8336036403881c483370b4406c40eb827e07cc0e2808b048a4e0401493d30f6601049a494e50cfa1574220840b081a080c16680eb00ba4a94179839106f61dc40cd828b033e42d20f9c1f301164f4c3d9804129ca19f42ae844123520b34101c707079a0f2c1fa820508160de4a2a41f3827e07160e58f7e833f37343768a630d7a42c206cc01d038a021406c8dd1033e379206cc1c5010a007406c8dd5033e37b206cc1c5010a01c400e806f01b2370409581111b9e02bc6be40d981b20714042801d00e20fd40f982030256067c6ee42039b86368421292f725761faa0f9c06f015e067c6e381111b05071606c829500e207140f982030252049c83c42039cf604ac73641f3838a008c0388245270201bc002816503e633ac0938e7c83e713c40a189bd0a120a2c1b341c5804601c41229381269207149a481f3025604a473941f3a10a0786093809881b303641f091d081b3036414a4181845e089c69940d981b2078424b801d00de06020f0c49700e23dfa0c0c19700620fd4047803d157e44441e58180838b01c40e2802281b301c403780d90be24c0c3d98c371c5a04445f440d9803a00c403781e101b20cec04790f5213a18540fe9489032e0da401e8abf246e0c1ca1e41818062073c26e804f2485036600e806f000a0594018821101b20f7403883f526da185413f81cf090a121c9be84a90c8e09549cd86870a7206020f0cc5b0f650716002806f02ca506414583a31eb226ea038c01d00e20576016820280e301bc04580710252057403881c5022638b20e2c01d292e071430a801d00de00a4038849707ea02f618080bd2879071673f815d80e204a4037801d00e2125c0ae9349102d057605283f514e21ecc0479303195607840e282cd02ba46d2038c06f011601c40f990af2692427a0f9c01d03e63a04002810f1f7101c603882130866084c0389349226d084e038801d292e023c655806f260600a41fa81c5213a1854109943d22220bf41ec937d09ba48dc071836921d20b32109c06f005202f6047859926ae0de405e41c580524f4c3d9867d0aba10fc22282cd09223bda038c13f0046)))) (q (q (q (ReplayFast.packedGroup 6 0x1e1441283ed00de18244238fe3159a31d4211854d0786171c09b84c6801b003414a4015891205d2006c00507ea0054006932f02924d242738017001200947f3801d2009003600a8005001a053c004802504c240647f684e7003b04dc24080df003a1df200ac00507ba0fd400a861502924d249f091f9002e139c0378165001200947f390052012403406f83ed026e1204304877d0ff2073c26384a3089e27c200bc0091c7d00561ee83f505b200340028009004a0084a0c901f20323fb4803902323660fb409b84810f6613bc906877c801b3914004c0150012000400b803b07e6003401e861b179a2f3c09a403d800237ba01dc085001b003400a81c3001216dc00bc0170012476c01e83d10012003400b80150002013414a932f02fa12142518269088a1ecc01d404d80de022c01e83d1002e00540008029084242a201ec009002a000401e8085105e375a01ec015001a00f401dc03b037500f64178008807700041be402d880e063a00dc58d02e9005600480150c220a340048015002e006c01685c32321006e3088140802b0a54042801b002a005c004800d159600ec7bf83df005218442c6803d0156171437183431026517402d8584807b00a4a7983df0c2214bc29a8288807700241308009002a006c565804d00760fd41ef86110b1a034c01e85c4809b00241308009009a01a611c80aa809b002400d803b07ea0f7c308858d007b07743db403b87ea18441ef87b3019e18fa00dc015003600347bf401b802a002401d8260802b00240068015003600f40068e2d024e3e9a01ec111021e39b200dd34926d9005e026800d0002006c0428017017235c200bc001009a002400d800d010a005c078806f00d200f40b280d1012613ec4ab840f01c900f61f983df090601a4050401b801a0134000801b007a456a034c61d07be1b6c28484b100ee4c42026c0090b1a0f7c1fa807302ea01342418431001a01a456580990b1a0f7c0d5826f07ea05d4241861101b20a3204ccacb010a03c4120858d07be06ac13783f502ea18449bd82ef2856090c29a9159054e067c15782b112ee1a3c6258099031501a604280f1048216341ef83f502ea120c218861115961a2c03480990bf20a3433285190a85026626680ee80d302142c683df07ea05d4241861102060bba026c073001203f4037804d015e01bc004807301fa013473a8073010a003413b404d8b1a0fd430880bd034e026404286110b1a0bbca158069009903f607e800d001216341ef83f500e605d41208085069a02ac081c24304ed03f600480730c22003407240ef89ae1132039c073001a03ba06cc58d07ea18449bd914329de4562069c25f03ba4b2a057c51104c101362c683f50c224dec1ef8175009a4e42039c0730529026611e826080e700240a78497001216341fa861126f60f7c006800100de059404c80af017a0e8c1578175090a121c1b1807323f208f42e281d50ad20a0c15d827b0e1a274c4f689eb03160c74a164073890e0fd41ef86110b1a01cc2e284a504c101ce03987b6817b0f7c16d86db0a1201da057c58d07ea18449bd83df26921ecc9e9863f0be250642ad868b07460abc0ba823d0a8a48ac24283cf24620a9c85c933d12ee062c711810f1e65026600a800880ef12c42579385082e10d2039c70d06c60b0489940158c2229d2006c00d0012476c00a807700e600046b881251bc101ce00a807300ef0214006c015001a01dc0cd80010252378203bc015001a01ce00482e107e200046eb404f94de37ba006c00d002a013c093800102563a32027c00d002a002402780150012000403780fd0645013e000806f01fa39da006c015001a013c1f8812703750036244801500120004037804f07a601dc0478c4d237600a477b83f107e60afc50d8a5b00e610ac16580d30166003483f8337292501de1f881bb000204847b3404f8912063c0044015809e0054004858d07be0fd40ba848923b604ac04281231ad1013e00a812b002a00242c683df07ea05d4244804f024e34da027c0090b1a0f7c1fa81750912078400a401d87da18443c487f900ee132412386f307550056004801523b6007414a403b875a144200ec03b002a00242c683df07ea05d40f3801d009e04a4736404f8912062201dc295002a00242c683df07ea05d4244801d20f24d24842401d805200242c683df07ea05d424481e70c2201bc05e40158076049400e801519e2359201dc01d002a00242c683df07ea05d4244806f1b8616341ef83f502ea122424884930c224dec1219303080a377200ec295002b00242c683df07ea05d42448085002a049400e81291c3100769a494fe802b00547b093491ed5005609080988013036400e8009009e00040958de080130024027801d01b200040888d868013013c00a801d000200240578103007502be56485ba8013013c004801d000201bc05780d90207048c6b840d98002013c00e80151b95013e042800980de0024045403b8002372a004c009002a0074000803b024e043c7d8403b800238d40888e768037000406c8e208013005400e800100760024037801b002a000400e8009064a2ff42dd804e8013005400e8001001200ee191803b1d190026004801500de040c014808f2376286c2e380b314b6034c94a81a900b9040e00a801d00020c9400a801d0002013e71081231ced) (ReplayFast.packedGroup 6 0x5d404cc667055901d61a18339287a454413681ce80e7143c28583f507be18442c6818d00e60ccca5880b7062a19b42ad854280e70fd41ef8611006214ec4098299037e0e0c1774033801a0f7c3088009006601a62829254806700341ef86110b1a01cc24b8075013600cc034809906aa171204cc58d0c22069c1fa83df226a0c52034c3f507be18442c683030ad202ac2e2865d037a08e43754033801200341ef809b011201d42c68611034e01cc24b806f00d209840c88033015617142c2933119c208fc050403384c244c42c68611034e0fd49bd83df0a6e14d429780330132170c998833f05660a941a24099a26205d49118b23056632b41a582a280d301d4006858d0c22026c0d3809900e6125c0048069011202861988d348133026c00680750c2201cc24b83f507be00241308191014202641c1834e8133170c04c40a1801a026c0048261032218442c683f500ea069c039849726f608e4a3282870739026e00480890f6a01ca04cc18b050901ce0398075001a16343088099034e00240448dce813301cc00b8ddc80eb00341ef904f001101ce00683f50c2200d2006c00d009b021c004403b80761e9c003800f288a2ada01ec27f0af900d610f8008803f164431e863124ba17c43ef8049000e003c1fa8a71014a155430a801f23f20f348e581a701fe17e404d8393231a0a4c377401f8fbe001c2aa83f5031a10a2006c017006a375401a803d001a005c02680b9003d013601a80171ba500d601e800d002e013401a8dab1b76377c11084250bae37b42928098806b013401e8021001a005c00480730c2a1f7c01a80990a4a02842c8850523f2472c8cd8247017a46cc27c87850efa109441287891b4a378c03a860921e502f66cf81171b690286318925e813302942aa861510ba434c2bd4073809a00f400b8073017a36e2039c03d002e02846dc404d802e002428583dd23f237b400680090a160f748fc80f9007a005c004850b07ba47e481e807309f2107c213846108ce35b407b8b48807b005c69a800d002e34f4697852b16ee002401e8d37084a4bdc3f887eb0fde2094401804d0c2a1f7c2aa8d31014a4334024822324c235042cc87a70a1e0ffc1c98d390d6601de3218a26809b005c69d403d8a160f748fc8d3a801b00f400b800d009a377c196813305d90136004850b07ba47e46f6400d802e00f4004800d00ee01342a38dce80ef008404c91b30efa1e243c28825045216641fa8077014a29c405e861504fe1f7c2aa91ab07fe497401a804901fe17e4123843d0e0a01d41e0857d176249645e840bd804246cc3c188030f0a209411480091bba109405e8df1018f1ae427a879c817b141c1384099801216646d98ba100ae14141fa8db924ba47e430a827f0aaa110421e82030bf207343828ca110b901de1ee83f8801b008403b91b30efa1e0c401800d017a374404c8dce817b374c05cc0090127142c1ee91f8801b008403b91b30efa1e242cc83f50012024c0528a71014218543ef855524ba16440d38007009203fc2f886310c7a143c1c9800d0ddd028601091b30f06200c3be8ddd1bca026621284e908f2289c2d084f88127142c1ee800523f2360c6f2811b254629fc6e340779b6600245d08057032e16641fa80771b6a04bc6b1803109b236e492e85910c2a15540d3803b01ae18c431e80ff0a1e1bbc1c94077801201ce28583dd23f236e2026c0090a0a0f748fc8dd2807b002401e80891a7900f62cc83f50012005c5bb8b791a6234d469d925d0fbe155430a800f000e012407f85f90bf6087c04d800d039a34dc6998583084a1af4344872b1b9235043048b34807700c41ae800c802f0224004400d832e08c49fb81a28013000400480171b3600240008017007a00240068001002e405401d9021023a009430d8c9d193e0a1c191403b8012000400b8d9b0002002400b803b007b0214724403b8012000400b8d9b001200340008017202a109481090251fe22b3427c8fe30a4a402c0fe938b01b604bc7a2401d8c2a0fd42aa83b50bf24ddc93840178b320fd4004803b0c220f7c9bd81cf002e08ec9a6828d010a0bbc0de801d22b2106c92e8d90803b00246cb4017852a0fd401d83df039e11dc2cc861126f6002400e803d2692005c08e8025026632041438ff4807b10941ef8611001239147f6808d01be175c3c185251006098456085c4807716641fa8009007600f41f081cf1b22365c2aa91f90c2a49742fc937701d652f201ec29500770214004801d084a00ec01e804d2692005c5668fda809b39147f68ff309f100ee004803a807b00ac004801d084a00f4026934903fa38fc27c8525233204cc7fa404d8056065c0048e45192a324480387b301ae01340998ffa809b0a440d1403d80123fb49a48fe6803b0034004801c8077031c80f401da0064d24808400d8002002400e800d010a366a00ec00d07ca0b44004800d28320f940428d9119be365a006c001001200346cd801d00020024006806f2042402c7248ff100a213f41f9932f27c240a41ee8c9d193e1ecc9e9843d0aa215b401d803d020a0e8c7ff8381049e267a01ec6d31e8900ee1ee8c9d193e067497d401d800200240068c9d193e402c1f893d32042154400e90250c36173200ec00d0012000480e8ff11c92037c3be900b07e240849f0902909de1ecc13e843b0ff2)) (q (ReplayFast.packedGroup 6 0x41ee80510c7e3bf2011c3dd08220f44042808900a20f7425884ad0d961b7c35983dd0c7e174405e8023018205cc0bc80c324264c9c58b899709720cbc57f40c393ce25740d9832f141a12e44fb40c1960e06cc909806d268e0f52011c00106fe05ec0b881771bfe27f44d48ea902ca032401140bd800237e404680011ff23b4a05ac09b015618041ee80b50822021431f86050c0e042c00080b91e0202c636d80b08173000478240b58002180430286070a123c6c78f80b5010a042a05ac0010a12308c61080891dae0f7405a81ad0dce049c6e640b5800214240448ed700a20004284810f1e0a3b0c1f887b3211a49aa055c09b010202aa058c3d307a203b410e835681570004606805707ba1744058848309fa0fcc04280891bfa3b1c05a806f0156049c66287f303e21b9420a8262815700040448ec7010a02ac6fe40b580020fcc9f08eea81630004050808507e202246fe8ec701624b1c0908ea68163000476380ab821e3ae2050c0011dc9026e00080770132020477340999b6a01de04c809b00ee020400080a100560214701809d03fa214c3c28825219e14948cc8089294502860428081000218142c48edb0c6a380a04dc0990136020404ec0011e0d026e0008099013601dc04e8f0907be186c04285931c06214c3c287b90142091c0588239015644542e5833514c102c60008089010a528c70140a18002319476d827301563bcca0180a0815700040298f0d070a02860448ecc813b020404c409b810a02040008f090002181c78680891c06014ca5140999bba026c00080ab09ce02645d88bb51aa234dc04e86070c0a378c6ef80830a060f7c0508d931bb6214c3be87f91b9e53d49d585510876343c6bf859302aa014c07a83b30a6a030a055c001013235441fb807f1a6e0274302932d1bbd028611280531b8502663008001013a026469b409d813a377c2c480a10c6a3692050cdcf000202746ef8077231e1e1441290cf1bba149c7d586530a4a1ee43be81a10b122ec45da8baf17663544a3594f527561564050827304ea091c12581e921fa035405582cf03de1ea40588de3248a1ad46e1877b08260a5a058c61f0d121612055c00117622ed46a8923302be35fc9838dda814300046a880831b260dfc6e189c92901027603b809d0002354403f8d3710a61e143dc8273048e00040508d5100fe34dc055831322bd02ae00080a11b26354403f947f1a6d028600080831aa10276000809d1b8635440298de301060e146c9409d800235441bf80831b2501de00085d100ee02040428e03044a08a47798f09028e3bea03bc00100ee377c6a8809b1a6e08941108dc31b4a4f146bf810f0106023204dc001013301fc6a84077800235441148a7680df01bc0ba407385d20662037c2d509be1234353817480a70f7c30e805280d3181c67240538b2608e4a0a404b8b12012a027cd93009b04cc6c7404b8c06340a024c301198900f60008f1680771e1c00b4035848e0f1a013c3df0aaa0304181401f87f618543ef821f000e29c4a7983fb0c2a1f7c2aa821f0022012402583b5003e10f4889850500d2009c1e682030bf21c1401e809c80674d24045401b8912006a013c261014a0fec53887df219a00ea00cc1291bb9005e09480de801b04a40b440098aae0062000c02707be00340048001010e00d400b8dad1a7e00cc6f084251b7a0884a0085d70efa1e0c6f78dd70a4a200c30d8a6f0a0a37a45138b9d00ed00d601a8027001a01bc0294035806a00340048001010e005c6b8812f1a7d00d60068009000200cc0448de08067009c00680090002142c00b804f1bad009e0268027013600cc00b86b3006a0004004800d1be637846de918f0efa1e0c4018077075237a201ac001001a35c40978de08067026c0138017001a00046eb8001001a37cc00486b300660fc4000800d0a16087c5388601038236f46d6840302a6149400680011b5a361c4e4811b1b9500ce1f880010012003401083dd00e600cc114821f0c020e6c2c392fb1ae204546c34027804e00240448033800200346f940278066009c04d80350012003400080891b7a37846f7918f0452109430f87850f0637dc4128803018d00d60048099011200d204cc3dd0296002404483f107ba1fcc0178601001a00046c38def022a187c6b884af032607046d64073801a00046de4027804e026201ac001001a375a013c03301360024044800d000237cc01a800901120fc42088a710796009c2128acd00e501d60e683be80e70004004800d00ea0474039409b80120224006819a806b0fc401a4033806602660068001002e375a03ac00d00020daa019c40f0002002400685050a1e142c00b8d3f07e2102c0c8818d030e10040068001004e109408e812f00ea3f447ba90b727b6062c57c80b1006501d6097811d084a2b346b88d871b5a00c49ed4073979a361c6d693cd0711009e0068026806702dc3308dc913e6204a006c009010e00340048075001a098400683f507be01cc0de858d02ea0024019850b0a1e02641a0818d016e02d489c800b138501ce0068261001a0f7c2c683f502ea01cc006861107be16342e280090a161494177821d003a022469a83951b9d01ce006800900e601d6282861107be4952039c00d04c20034004850f0a1600cc1fa83df0c22163403980ab0b8a06340c38075016e) (ReplayFast.packedGroup 6 0x4eac1ef861b01062ddc537812307e205ec2c98e6b00a6106c35491590309014ea7a855127560f7c30d80831cd6106c22281850ad2014c03680e6830b06bc269417b80022ddc2e68510802300440fc412385960ae416282c90c7219e4a448b050a6e080201dc0870076059c203817b0246005a0bdc08702ce005c0b7c1291b9d00ee01d81678106064a01dc61b0075048e08782e10005031e21794410185021e0008d3480ff000408992011a55000603f8087002e031c0c68001022606c2000c07f01f6000403f80c7031a021c091801680030c3400040c780fe0f940b79419018e103c27e80ef028f11fc0c940c782de0f948fc80ee802318443f48257075a08e462f8167242a004490d40458106021c06680c72226020c04480f5025e0112063c083018e02240d840c78106021c066811d008b051c02283f301064f8404480ee80df120c1f991af03e210540ce404581060fcc282814709060f740e7804500de0ac415d8633005e031c347870b06ee06149fa406f8a0a0f741f98483039e01bc2dd80dc828f020c044818c8137026c0a3417390d212aa0b8c0d302221bd40f441039bd60204081416f82de01cc0f4416f80ee07ba001c0031a5601fc0d8416b82ba01fc0d8810d01e905762ba8d2b021a34a2085c7e9091e136c188408da2f24c5c7d5403b87be415c03b808a802f36446cb804f009a365401d8d9b02f629bc30d807f1a5a005c6c9850902163672027c03b1b3601340b78d98809b00ec6cd817b00fe3634696808d002e364c1ee82ab0b0e00840268d990c0a0e6c35985b8809b05ec01d8d9b00fe34b400b81e51b2500ee0bd8d91008e1f7c6cb4017807605ec6c680170f0a20940468d9d0c0e51c46cc804d02d60f7c6ce85d1092e05ec1fb8d950802013c37a81ea809b363404680170f0a20946ce94711b32186c6cb403b80763664029804c8077057401d416f82f6363403f8d2d011a18146ca83eb0b120fdc010803b231e0e6c6c987850efa20944188b6d210200946cb8d8b27c2367435d804b28da363a01dcd951b1a0fac2c4805f007649320aecd970c3e05720b5c00d2402122a0aec17b00a2364c196812f2402357a09ac2092755042e0bd83f7265a1c4c5c98b8f096e14446c885e729e903ce1fb840b080103ae04d8de080ef01dc1fa83e70b1a05d40858085003a064a03bc077010a07a203bc3e104764c6404280f3010a01dc075818880ef021407a816b0216186c043817b024a29d403b410b810a03ba039c1350a560214085813502d61814039858902de03d40ae812282df088c92b416b810a073209ac135021601cc0428122826b0f849f5808502f9048e095818881a304d42f480d082170214079c08702f501ce03983e1010a47440be40eb824603d2039c065033201cc04d80850b12073430285e918ea064c213846108ce208c1f880f502ba20049f0828b0312163c0694073819a01cc04e40cd833e05bc3d9816f0216072c0758171097607f4066808903e604ac0d08291212e03ca0aac3f5043e022a085c17102de125c08581732692067a075c19f02de05c404481f301d606dc24b83f1233a15540b58173084a17a40aa932f037e1444029812b034106fe1f8816b01d646742aa8173036e10942f48155006e4cba0dbc10b02e64d240b841b3845208bc0df9357036501ee5648489060246948f781b700f60052105c0a700b9000600082a0840b0004a514203800230720f9c0011bf107be0008d5683d300046ac41e180023c020eec0011dd907560008ed2839b00046a541cb8002380a0e4c0011d69071e0008eb0838b000475641c380023a8a0e0c0011d4906fe0008ea6837b000478141bb80023b020d9c0011d7106c60008d44835b000475d41a980023af20d1c0011dd506860008dfe833f0004700419b80023aaa0c9c0011a9d06460008efa831f0004609418d800235420c4c0011a99061e0008b7e82fb00046a4417b8002351a0bcc0011dad05de0008ec682e7000470541718002381a0b7c0011a4d05ae0008dfc82d3000475f416580023aba0afc0011d6505560008e0882a70004789414f80023bba0a6c0011e4105260008ed4828f0004785414380023bc20a0c0011de904ee0008ec8826f000477e413580023ba208fc0011d9d046e0008f0e822300046a9410580023c42081c0011e2903fe0008efe81fb000476540f780023c7207ac0011a8503c60008f1881df00046aa40ed80023b42075c0011bf503960008ee081b7000476240d980023b8a06bc0011db1034e0008d5a81a3000476e40cf80022df2064c001180d031e0008c2081670004602400fa442339c91981b0800f003c00380b2817f10bc061916701aa0324a2080cf08a602fc06340cf88da11bc4d740c9941211cc4ae40bf818610bca2084cf017a19bc333866b0c5e192425b9167058e0adc05f8365019e2c54068847316c21a5c06486fb0ba215942bd8b5b0bb22a9c0698505200d034e0b681c68193000406440d193621c544d740cf86ca033c4c089b1135e507c16b82f0819f00041b2847316c2507c064c8630f3e05bc0a640c7882a1472061cafb08ce11a44d740bd96c611cc4d94023800201441ee84970c7e02ac05a80bd004603047824023817a125c1ee8411010a008c058810a818317441c286f509e60fa2011c497016a02ac2848022817b))) (q (q (ReplayFast.packedGroup 6 0x400b800300c6011c0248b791a7234c42408087006a015c259937f090a01b480080b71a5e0a749c6801304ae4b0c69f406d809a42e49d54057800234c40268d3916ee2de41ee84a5039e47c469f813907d64bf46974035802e0c240018019006a012402680011a7235042798b791a620e1409e83dd095e4a6425686e5271a270c05b929d275a10644f14049802e0c242ba4047802200040878d3c806b14249cc4019809201b40238017002200d46ea80191bae16240268dd107d608a4302819307ee2eac5d3805f00ae108c8c784f90f0a1df429485270f7220c40c187cd1ba611f49f086291bb2206437a858b0bb6092c894404782ce00d60088035009e015c28583f107ba01b40248019009a0044041821f03de04440f486010b1208a4010918f07361df435993070fe606c201ac035009a0444024806d0022379c11493ab082a53d400c8de9177a2ee41f88057084617a48c78da70f0a379441287b927c215442ac810329ae162c675824729b60a5a01ac035003207a40368049002237cc1148bcd179e0fc402b83dd29ea4eac20a918f0f0a37bc3dc93e10aa237dc087858b0006091c00a90fd197e067201ac3eb009201b41f8805700320134008803503de1624302918f0f0a03bc41893e102e24b44826403580da0fac024804d008e1624302918f0f0a1df4418930729ea4eac00185490be2105422280350bb9011e0088bc9185a011c036804907e2013403a93ab100e1054222877f056e0354090940100fa35bc0ec8daa80eb13c402b804d275610ec13e8415088a343c06a86f1000500d615b82c7006901b60008011019a010c0008d350002108c0088d3d0092006469f85e91a5e013469c84f107d61624066805700da10ac9d58031009a000469c8b7716f2033421d827d088a484443282b7211d01b6000805707ba03341fb8b77009a34a40868d2b1a76122400a94f52756156420a84450a7a0adc10783c680af006407580110002015c69f8129009e020c0f44057803203ac008800100da34f402b81ee80db108c02485e9003203ac0268011000201d40368d3900ae044203ac01901d60044000806f00ea34bc6948125023204c418d804e80eb03ac037812f065a122c19893231ac101be00080cd025e03d2036c3eb003203ac23c8049084617a4008800100da061c06780cd02fa017c114813302520cb483d8189009e023c292835d21be01d4077406d803203ac21180490bd200040418017025204ac0898d2f1a660d1c69540498032004400081cd1a62012407580578252010a024c0011a62015c00b857500da358c0e68489000234c40268db32756105409680490a7901b60e6804d2376055c93593ab1b65015e04181cc8087020c0274039985a2eb200cc0e7015e005c02b8039003221340b7403981ce506401c806f01ce02bc00b83f500ae01b4026801110a6374c6f88785185a4eac3dc85f1082a111415b82c301aa010c123858b1bd900e61ee83f50071039e01d80af8106004400080ef0c2a064c0aa801f086101be6dc884d1b6501b6008821d00da07bc6dd91c3044236aa036c21d045208b49a081cc80b3000406684631a69015e0008d3b00020424026c00107e6013402b8d3707ba120c0e78001009a015c69b8b7700b2000402680571a6e033403683f307ba06d415584fd082a0b549f08d3a80db0004026805703e234da02bc06d009b02bc0268229045a367c02b8ba1039a08bc6dc8db329ea16949d5404d808a00040458045009a039c1ee806f0216213409483dd1b9d039e0378045009a048c30a8601026a36f4073885309fa02bc2c4814a826b01bc022804d0c2a1804057812901d613f41558587026a052e3c288250b5e1acc0a54123808a013402880e700de2134022804d025201446e7406f80de011400c804c80df0114000808b02460f741558595090613f41f98051005e05fc03784de824736e40918dee826b463c0574123808a013405780ef0246209c3c3810f092a360c9008d6c8247042c05786050b1216bc35983dd0b71042e02280e7009902be0088ded002236ec022804d015e187c6fa8385081e042c09189a707fa02b2091c10b008a0134057840d07e606d4008861f1bea13ec6dd83850c2a103c0f78123026a05843858001002234f4022804d015e103c0f7815b0ae904d69d7844710de2c2423989948247004421e8dd4821702bc00881ef0ada53d46ea40af8022011402680511bbe00040948d3c81330004066805f0006074424085e480a70e1403440278252005a008c02700a603bc00880af02160262008c0111bdd042e094810b002d02be07783f7015e005c1ef80530b2600542ba410b804e0cb4099815103ae371a03fc40f161901b600080cd008a0134092807f1a51004601380ef00da0f7c008406d800201b402283f50b1a18441ef81750216022a036c02700da02be04180ee80db009c00b806d015e009c02940afa8320062036c03b004e005c02980af06b615d2029c0011a7500ee000808a804f0f7c000861b0076014c2c68027034e2134827808a80a7014c01d861b02460fc40368083043e033c0c68133023a062414381b080db01b4029861b0076048c1f88001002e022c9d594f50be215442e680e7825203aa036c03b14de000402281350115014e01d8a6f000203349d58209000200ec06694f50aa2) (ReplayFast.packedGroup 6 0x2d44ff403b803e043c06640338066000201cc1a9269206b201ac5090c3e008a019c08502420332015c0ab029d005e27e83f3008a0f7400b81c1006603340008177006a47e499781490056075201ac045002e03b2015c045084e17a406d80ed005607f409684f9288e04ea019c045002e120c1f983dd00ee075403981cf0291005e00b8027819a007e0428000802f04840cd800101ba1eca009d4190a1203b401180f08007000c15a81f70026186c2bf85830a6a1a3c9f085090161004e0fb8497007e004c0558251029d004e00193d303c207dc009800327a60ad48c78785104a005c27c8acd0a4a035c2bf85810056065430f948e802f08a41d790cf037a001408781ac8027022400193d301f9002e032913680070224005800f007e077c1b48003002303b408781a8801f0214066400b8026002c00182b5058e00443498691001e5064318862f2582157c22287b28023004400984970016000c00b80a5003e103c06180b501e1007e3d983dd058e07c42228019890a12b200bc01307ba00440058003058e005c2268449088e014432081ab0bc6157a00bc01100260f7424b82c10a1213f42078407017e01ac05a81ed0379004e0018085019a0274097816480230224a56400f8cba1a42005c089001e002ca56400f83b60ad400189ab05820af416482c726e600a421883dd001e459c4d384fd0a12103c25384070d6e01ac0c580b8801f0b1c3d980dd24d5002e0ed803f001500260a980d10209000e2ac8003011203f2001c03f03b615640ef81e300120ad40b68003001e026c0088051002652b40de80b50046031c28494f8802700fc0ed80030017077c0054011858e15648b3816d03be15b420789a7014e52b2007c1db03be00fc24b8431001700a410540038006021409480cc8007076c0b685590aa6077c0f18009057a0b2404d8003295a0154005861f0ada103c0d2809f03e208442578091015a4ff4157400b83be078c0ed800901360f74005923f0821002e0ef81e303b6002404d80510ab20b0415a85090d6e1c3c0de800f0155000e0ef81e303b6002404d816d0ab20b0415a82c70536000c224800b037a02d405580230186142435b85cf001f04dc02980b8801715b4207844c80070f7416082c9058e0fcc960848309fa01449f085c909c2094c27180a302c64ffc0b940018016003c28483dd00060004066801103de0734114805f009a044400c8013247e10240f485890c0a0fac9924013800600ea007c003039a000400881ef031a004c007860503d203bc0c9801f0065003e001818d000203341968003031a004c00781890002000c09980cc8027000c037400f868e4d5c1e883cb000605f4005801103de0064295800f0d66004c59291eb01f1004e0058003000203342878026801f004400181ef0a56000406684030399002e0018001019a00440f781cd0452034c304800b0312003c0c686b9023a04bc0d880f5068e05f4295930e801f00440008003019a002c0c4804d019e061c00c83dd001e0fd42cc81cf000a12140d8810f009e142c25786e527fa4e344e1801301ea02dc07480e1273603bc2a783e28027000c00080cd001e0014369400f87ba000c00881ef039a034c3048001019a08a402f804d022200640f4858907d64c940268003022207a41f5801103de16240b883dd0002033401081cd01a61824114801909ce142c04c94d920b1002e001801103de034c005858903d203bc30a8001019a0134099818d07ba051a005c00301de000c00080cd002207bc0e682290c1204cc0c683dd00be00640058127009e142c992400b809a000c088800107d607a430a81548007006400080030026002c5bc8b771a6e003c6948017006a34bc0008d31002234f421285e91a7e185402c4035832e08c484b8299006207ec0fa80b701964fea00bc001001634ea007c0010006002c69b8011024a010a005c003006a03ac12b859900260064041801722be5204180808f251220f4a4f800b29c2056400740358106009a009c0010106005c0018013015234da009c003010651fc00b4003810600d4009804d0022000400b800309ce142407982af074600e40238d3d1a6234fc6a08d330302181437a873e808f142401c8047024e372a023c095055e139c00c801109fe214c3c288250f72011c6fa86f500fe01a2023c4e70c0a433c13a8273075e01c201cc04d000206e469c400387ba006425680010912000c01c8d35021e005a01cc3f7002600d400b84770912000c01c804700c60f641ee80110002415c9f094f527aa18042a48107040e468c123810f0022000469e8d3f07d6469a023c04d27c2379201cc01700260e8c2448003008e121c02680350e12004c157806308ee0f640088001007204f402491a300f20abc00c800113c603144f684f3097a14946a086ad1bee1ec483d4049890e12142449281020249a416190fd0896278c4f684b913c100e60268001021e34e201ac01307ba0fdc02680110002166412b81cf000a12a48e68485090e020c20786170c2a43149408101242e005c15785ff05860b0415982590ac6112c317868d0159004e01a850b002e004c1ee8019007241640b540398dca00d4285801307ba012400193ff012e00e403d4049802e03ec0b5403580260f741fb801900024a6400a808302ba005a009c08300320c241ee83f7009a)) (q (ReplayFast.packedGroup 5 0x186c53784fd05c6022a003c00300ee03341708010800b000c03b80ff037a00cc07e8005006a022a002c00300ee0334050803301fa03fc30d81bd001e02e430383850b6e29d409b80c10746043c03493a5237606b2001c003001a00040d1802b26920282001c0010112000400b8003004e001401c810f007e03b2001c02d0002005c01380190026008400180f70292053400d8609005d000e01080130032009c00680b5005e000c0ea810f02d1000e00c8013004e00940078023000600249428031000e07fca7c805b016e003a003c02928be5174003805c8063003c01487b300824f4c41485710d1e411431890b88013002402d88530b0a1e1429292d68013162400680b50186031c2178423097610e41a98009017a1bd406c402f801e46ec2e38a1b14b632fca7c80e3085d008e00780ed021e049c0d483090281008600c83dd0c7e06f41ee863f004603f2009c01907ba142431f8013037a00d407e40138026006601380250042017c1ee86010032142430f803d023603c48c7858907d61df41cd87cd0d6611dc2584019801e00a41ee8621005e1ecc9e985510ade41142079119003242e2017c621005e214c3c28825031e00ea016c001002e009c012802107ba0fcc24184fd235e04fc01693e1082200bc4298785104a00c401dc00f03c202e40de94d72102050c1ed80d6806313f41f983dd082200bc3008483235e1ecc9e9843d0aa216e41ee86b327fa05d4823858707360512016c017000204fc1f984fd090646bc0078027004a008401e80f10b1218141cd86b301fe4b049e9842b0a3d0096007821d045213fc012936504060f6c01e40178002003400b809c801b009c094802d001a0004044811701b5003609484970066081400080fd0f66125c006800f053200c4290848f017500b6094803a804b077411080e48037043c0dd4017804a026a007c001001e000400b801b011204a40e0401b825e005e00b801b013a0004012d3490321006e04d8017802e006c0198176802f006c0168017004e00ec0218033038203b408a80250292047c023850902f2109c2f480db008a20ac3bf80de808f052408f848907ba023441584270bd2036c022817927c20fc407e4045825a012ca36813a8087006c00f8093000200fe9a480fc803f007c000403b83aa00ce0448000805b000400d802d011203f430d8089016603242f6402d8036007e04480ec803700cc000801f019a006c08781c2803700ec0e383dd0912059430d802d07ea006a016c15f005a008a01dc1650076070c244801f019a00840d980670f0a20c40cd8017038a0f7424b83f127a64bec9a493e10a92161c0af81c907d6) (q (ReplayFast.packedGroup 3 0xc002858d00ee03341ef800b013a4bec00080890021002e004800300ee0334094801e8013001c00180050b1a007417540078002000c002858d07ea01dc06683df011203f40038015021e00e2003c003000a03fc1fa932f0112001c03b80cd0322144408e81e70071001e00180ff000a0fd403b80cd00024f840448009032100160018077019a001400381910066002609480fc800f00cc0028003000e29bc004800127a615440018acb0f6617c4007802907e229c430d83df0b2620bc20d90b903a60612003c0070001002600280030a2200dc0004007800601dc066800f00c2002a002c00500660fc40018077000e) (ReplayFast.packedGroup 0 0x301020002001c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31046 : (runProg 6 (evenMask 217) (s31046,get4 s31046 0) p31046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1075 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [24, 58] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h34 h36 h38 h44 h72 h85 h88 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u36 Z1818 36)
  have u35 := (R u44 (R u36 (R u34 Z1820 34) 36) 44)
  have u40 := (R u44 (R u36 (R u34 Z1829 34) 36) 44)
  have u52 := (R u44 (R u36 (R u34 Z1832 34) 36) 44)
  have u4 := (R u44 (R u36 (R u34 Z1833 34) 36) 44)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s31046 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3729,Z7443,(R u1 Z3 1)⟩,⟨(R Z1036 u88 88),Z5296,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1999 101),Z6106,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2859,(R Z6892 u35 35),Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4120,(R Z7704 u35 35),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5516,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R Z6314 u35 35),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3052,(R Z7006 u35 35),Z3052,Z3052⟩⟩,⟨⟨Z660,Z4536,Z660,Z660⟩,⟨(R u85 Z1481 85),Z5729,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2465,(R Z6593 u35 35),Z2465,Z2465⟩,⟨Z3245,(R Z7142 u35 35),Z3245,Z3245⟩⟩,⟨⟨Z809,Z4987,Z809,Z809⟩,⟨Z1621,(R Z5961 u4 4),Z1621,Z1621⟩,⟨(R Z2697 u100 100),(R Z6774 u4 4),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3375,(R Z7298 u35 35),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3813,(R Z7484 u52 52),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1107,Z5337,Z1107,Z1107⟩,⟨Z2112,Z6166,Z2112,Z2112⟩,⟨(R Z2907 u88 88),Z6915,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨Z475,Z4292,(R Z7785 u35 35),Z475⟩,⟨Z1355,Z5568,Z1355,Z1355⟩,⟨(R Z2350 u38 38),Z6345,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3136 121),Z7036,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u14 Z682 14),Z4636,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u14 Z1512 14),Z5792,(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R u121 Z2529 121),Z6704,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3271,Z7172,Z3271,Z3271⟩⟩,⟨⟨Z883,Z5029,Z883,Z883⟩,⟨Z1655,(R (R Z5984 u4 4) u88 88),Z1655,Z1655⟩,⟨Z2758,(R Z6795 u4 4),Z2758,Z2758⟩,⟨Z3470,(R Z7340 u88 88),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R (R Z7535 u35 35) u52 52),(R u65 Z118 65)⟩,⟨Z1140,Z5383,Z1140,Z1140⟩,⟨Z2214,Z6221,Z2214,Z2214⟩,⟨(R u121 Z2942 121),Z6940,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4372,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1387 91),Z5625,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,Z6394,Z2398,Z2398⟩,⟨Z3181,Z7066,Z3181,Z3181⟩⟩,⟨⟨Z732,Z4704,Z732,Z732⟩,⟨Z1541,Z5820,Z1541,Z1541⟩,⟨(R Z2590 u98 98),(R Z6730 u4 4),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3289,(R Z7198 u52 52),Z3289,Z3289⟩⟩,⟨⟨Z929,Z5228,Z929,Z929⟩,⟨(R u37 Z1880 37),(R (R Z6014 u4 4) u52 52),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2795,(R (R Z6830 u4 4) u35 35),Z2795,Z2795⟩,⟨Z3566,(R Z7384 u52 52),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3884,(R (R Z7658 u35 35) u88 88),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1205,Z5460,Z1205,Z1205⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6274,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,⟨(R u121 Z2975 121),(R Z6976 u88 88),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z592,Z4456,Z592,Z592⟩,⟨(R u27 Z1404 27),Z5684,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2430,(R Z6492 u88 88),Z2430,Z2430⟩,⟨Z3201,Z7092,Z3201,Z3201⟩⟩,⟨⟨Z770,Z4935,Z770,Z770⟩,⟨(R u27 Z1570 27),Z5869,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2642,(R Z6750 u4 4),Z2642,Z2642⟩,⟨Z3308,(R Z7259 u35 35),Z3308,Z3308⟩⟩,⟨⟨(R u91 Z979 91),Z5260,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6046,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨Z2831,(R Z6872 u4 4),Z2831,Z2831⟩,⟨Z3614,Z7408,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3754,(R Z7458 u35 35),(R u65 Z21 65)⟩,⟨(R u85 Z1073 85),Z5307,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 (R u72 Z2047 72) 104),Z6114,(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨Z2874,Z6898,Z2874,Z2874⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4228,Z7721,(R u104 (R u72 Z397 72) 104)⟩,⟨Z1307,Z5523,Z1307,Z1307⟩,⟨(R u101 Z2311 101),Z6326,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3096,(R Z7023 u52 52),Z3096,Z3096⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4552,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1493 85),Z5735,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u104 Z2475 104),(R Z6660 u52 52),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3258,Z7160,Z3258,Z3258⟩⟩,⟨⟨Z813,Z4995,Z813,Z813⟩,⟨Z1628,(R Z5967 u4 4),Z1628,Z1628⟩,⟨(R u37 Z2703 37),(R Z6778 u4 4),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3382,Z7304,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3818,Z7488,(R u65 Z63 65)⟩,⟨Z1111,Z5349,Z1111,Z1111⟩,⟨(R u34 Z2135 34),Z6175,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2929 57),(R Z6920 u88 88),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z495,Z4312,(R (R Z7792 u35 35) u52 52),Z495⟩,⟨(R u27 Z1363 27),Z5582,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2369,Z6359,Z2369,Z2369⟩,⟨(R u121 Z3143 121),Z7042,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u14 Z686 14),Z4652,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨Z1518,Z5800,Z1518,Z1518⟩,⟨(R u34 Z2558 34),(R Z6714 u4 4),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3275,(R Z7179 u35 35),Z3275,Z3275⟩⟩,⟨⟨Z901,Z5038,Z901,Z901⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z5994 u4 4) u35 35),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2771,(R (R Z6802 u4 4) u52 52),Z2771,Z2771⟩,⟨Z3508,Z7347,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3862,Z7556,(R u65 Z129 65)⟩,⟨Z1154,Z5389,Z1154,Z1154⟩,⟨(R Z2221 u108 108),Z6229,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z2946,Z6944,Z2946,Z2946⟩⟩,⟨⟨(R u91 Z544 91),Z4396,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1391 91),Z5656,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,(R (R Z6457 u35 35) u88 88),Z2406,Z2406⟩,⟨Z3186,Z7071,Z3186,Z3186⟩⟩,⟨⟨Z742,Z4724,Z742,Z742⟩,⟨(R Z1549 u78 78),Z5840,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2594,(R Z6734 u4 4),Z2594,Z2594⟩,⟨Z3293,(R Z7203 u88 88),Z3293,Z3293⟩⟩,⟨⟨Z933,Z5236,Z933,Z933⟩,⟨(R u101 Z1890 101),(R Z6018 u4 4),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2802,(R Z6836 u4 4),Z2802,Z2802⟩,⟨Z3572,(R Z7388 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u72 Z285 72),Z4056,(R Z7675 u88 88),(R u72 Z285 72)⟩,⟨Z1212,Z5476,Z1212,Z1212⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6284,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,⟨(R u121 Z2979 121),(R Z6980 u88 88),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z603,Z4472,Z603,Z603⟩,⟨(R u91 Z1424 91),Z5691,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u44 Z2436 44),Z6513,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨Z3206,(R Z7113 u88 88),Z3206,Z3206⟩⟩,⟨⟨Z774,Z4947,Z774,Z774⟩,⟨(R u91 Z1584 91),(R Z5874 u4 4),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2675,(R Z6758 u4 4),Z2675,Z2675⟩,⟨Z3312,(R Z7264 u35 35),Z3312,Z3312⟩⟩,⟨⟨Z989,Z5265,Z989,Z989⟩,⟨Z1958,Z6058,Z1958,Z1958⟩,⟨Z2839,(R Z6876 u4 4),Z2839,Z2839⟩,⟨Z3620,(R Z7428 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7475 u52 52),(R u65 Z26 65)⟩,⟨(R u85 Z1086 85),Z5312,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u104 (R Z2058 u100 100) 104),Z6126,(R u104 (R Z2058 u100 100) 104),(R u104 (R Z2058 u100 100) 104)⟩,⟨(R u104 Z2888 104),Z6902,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u65 Z441 65),Z4248,(R Z7727 u52 52),(R u65 Z441 65)⟩,⟨Z1344,Z5529,Z1344,Z1344⟩,⟨(R u101 Z2320 101),(R Z6334 u52 52),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3102 u108 108),(R Z7027 u52 52),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u14 Z674 14),Z4604,(R u14 Z674 14),(R u14 Z674 14)⟩,⟨Z1502,Z5746,Z1502,Z1502⟩,⟨(R Z2484 u108 108),Z6678,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3263,Z7164,Z3263,Z3263⟩⟩,⟨⟨(R u72 Z823 72),Z5000,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1636,(R Z5971 u4 4),Z1636,Z1636⟩,⟨(R u101 Z2734 101),(R (R Z6784 u4 4) u35 35),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3388,Z7309,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3824,(R (R Z7508 u52 52) u88 88),(R u65 Z69 65)⟩,⟨(R u85 Z1126 85),Z5356,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6186 u88 88),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2933 121),(R Z6928 u52 52),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z505,Z4336,(R Z7839 u52 52),Z505⟩,⟨(R u91 Z1378 91),Z5591,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u78 78),Z6381,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3155,Z7050,Z3155,Z3155⟩⟩,⟨⟨(R u14 Z690 14),Z4668,(R u14 Z690 14),(R u14 Z690 14)⟩,⟨Z1527,Z5809,Z1527,Z1527⟩,⟨Z2571,(R (R Z6719 u4 4) u88 88),Z2571,Z2571⟩,⟨Z3279,Z7186,Z3279,Z3279⟩⟩,⟨⟨Z910,Z5052,Z910,Z910⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z6006 u4 4),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6818 u4 4) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3515,Z7351,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3873,(R Z7563 u52 52),(R u72 Z173 72)⟩,⟨(R u85 Z1187 85),Z5406,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2226 44),Z6237,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),(R Z6950 u35 35),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4412,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1395 27),Z5660,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2415,(R (R Z6477 u52 52) u88 88),Z2415,Z2415⟩,⟨Z3193,(R Z7078 u52 52),Z3193,Z3193⟩⟩,⟨⟨Z752,Z4924,Z752,Z752⟩,⟨Z1553,Z5849,Z1553,Z1553⟩,⟨Z2623,(R Z6742 u4 4),Z2623,Z2623⟩,⟨Z3297,(R Z7227 u88 88),Z3297,Z3297⟩⟩,⟨⟨(R u27 Z941 27),Z5245,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1895 101),(R Z6026 u4 4),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,(R (R Z6851 u4 4) u35 35),Z2806,Z2806⟩,⟨Z3579,Z7395,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4080,(R (R Z7682 u52 52) u88 88),(R Z321 u8 8)⟩,⟨(R Z1224 u8 8),Z5488,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2242 44),Z6295,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6987,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z613 u108 108),Z4500,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u91 Z1428 91),Z5705,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2442 44),Z6525,(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3210,(R Z7119 u35 35),Z3210,Z3210⟩⟩,⟨⟨(R u14 Z780 14),Z4963,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨(R u91 Z1591 91),Z5930,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2682,(R Z6762 u4 4),Z2682,Z2682⟩,⟨Z3316,Z7282,Z3316,Z3316⟩⟩,⟨⟨(R (R Z1014 u4 4) u52 52),Z5281,(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u104 (R u101 Z1985 101) 104),Z6082,(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨Z2845,(R (R Z6880 u4 4) u52 52),Z2845,Z2845⟩,⟨Z3639,(R Z7432 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3789,(R Z7479 u52 52),(R u65 Z33 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5328,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2100 121),Z6150,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2896,(R Z6908 u35 35),Z2896,Z2896⟩⟩,⟨⟨Z455,Z4264,Z7732,Z455⟩,⟨Z1350,Z5540,Z1350,Z1350⟩,⟨(R u14 Z2339 14),Z6340,(R u14 Z2339 14),(R u14 Z2339 14)⟩,⟨(R u57 Z3110 57),(R Z7032 u52 52),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R u14 Z678 14),Z4620,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1507,Z5750,Z1507,Z1507⟩,⟨(R u121 Z2516 121),(R Z6697 u52 52),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3267,(R Z7168 u52 52),Z3267,Z3267⟩⟩,⟨⟨(R u65 Z866 65),Z5021,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1648,(R Z5975 u4 4),Z1648,Z1648⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6790 u4 4),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3456,(R Z7332 u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,Z7516,(R u1 Z100 1)⟩,⟨(R u85 Z1130 85),Z5366,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R (R Z2169 u98 98) u108 108),(R Z6197 u35 35),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2938 121),Z6932,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z509,Z4356,Z509,Z509⟩,⟨(R u91 Z1382 91),Z5601,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2388,(R Z6387 u52 52),Z2388,Z2388⟩,⟨Z3172,(R Z7056 u88 88),Z3172,Z3172⟩⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨Z1533,Z5814,Z1533,Z1533⟩,⟨Z2582,(R Z6726 u4 4),Z2582,Z2582⟩,⟨Z3283,Z7191,Z3283,Z3283⟩⟩,⟨⟨Z921,Z5205,Z921,Z921⟩,⟨(R Z1814 u100 100),(R Z6010 u4 4),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,(R (R (R Z6825 u4 4) u52 52) u88 88),Z2790,Z2790⟩,⟨Z3550,(R Z7367 u35 35),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z181,Z3879,(R Z7642 u88 88),Z181⟩,⟨Z1194,Z5424,Z1194,Z1194⟩,⟨(R u44 Z2230 44),(R Z6248 u88 88),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2955 57),Z6956,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z560,Z4436,Z560,Z560⟩,⟨(R u27 Z1399 27),Z5676,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,(R Z6485 u88 88),Z2421,Z2421⟩,⟨Z3197,(R Z7086 u35 35),Z3197,Z3197⟩⟩,⟨⟨Z764,Z4931,Z764,Z764⟩,⟨(R u27 Z1560 27),Z5862,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2630,(R Z6746 u4 4),Z2630,Z2630⟩,⟨Z3302,(R Z7237 u88 88),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z967 91),Z5252,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1901 101),Z6038,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2824,(R (R Z6855 u4 4) u35 35),Z2824,Z2824⟩,⟨Z3595,Z7400,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u72 Z334 72),Z4100,(R Z7699 u35 35),(R u72 Z334 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5497,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),Z6305,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6991,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z617 u108 108),Z4520,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1470,Z5723,Z1470,Z1470⟩,⟨Z2451,(R (R Z6585 u35 35) u52 52),Z2451,Z2451⟩,⟨Z3234,Z7127,Z3234,Z3234⟩⟩,⟨⟨(R u14 Z790 14),Z4983,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u91 Z1598 91),(R Z5956 u4 4),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2691,(R (R Z6767 u4 4) u88 88),Z2691,Z2691⟩,⟨Z3339,Z7292,Z3339,Z3339⟩⟩,⟨⟨Z1029,Z5292,Z1029,Z1029⟩,⟨(R u101 Z1995 101),Z6092,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2853,Z6886,Z2853,Z2853⟩,⟨Z3665,Z7439,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3746,(R Z7455 u35 35),(R u1 Z10 1)⟩,⟨(R Z1037 u88 88),Z5300,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u101 Z2000 101),Z6109,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2861,Z6895,Z2861,Z2861⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4212,Z7718,(R u104 (R u72 Z388 72) 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5518,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R Z6315 u35 35),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3074 u52 52),(R Z7007 u35 35),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4540,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u85 Z1482 85),Z5731,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u104 Z2469 104),(R Z6597 u35 35),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3247,(R Z7143 u35 35),Z3247,Z3247⟩⟩,⟨⟨Z810,Z4988,Z810,Z810⟩,⟨Z1622,(R Z5963 u4 4),Z1622,Z1622⟩,⟨(R Z2698 u100 100),(R (R Z6775 u4 4) u52 52),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3376,Z7301,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3814,(R Z7485 u52 52),(R u34 (R u1 Z44 1) 34)⟩,⟨Z1108,Z5338,Z1108,Z1108⟩,⟨Z2117,Z6168,Z2117,Z2117⟩,⟨(R u57 Z2915 57),Z6916,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u14 Z478 14),Z4300,(R (R Z7787 u35 35) u52 52),(R u14 Z478 14)⟩,⟨Z1356,Z5578,Z1356,Z1356⟩,⟨Z2356,(R Z6353 u88 88),Z2356,Z2356⟩,⟨(R u121 Z3137 121),Z7037,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u14 Z683 14),Z4640,(R u14 Z683 14),(R u14 Z683 14)⟩,⟨Z1513,Z5793,Z1513,Z1513⟩,⟨Z2537,Z6706,Z2537,Z2537⟩,⟨Z3272,Z7173,Z3272,Z3272⟩⟩,⟨⟨Z894,Z5030,Z894,Z894⟩,⟨(R Z1656 u88 88),(R Z5985 u4 4),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2764,(R (R Z6797 u4 4) u35 35),Z2764,Z2764⟩,⟨Z3472,(R Z7341 u88 88),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3859,(R Z7537 u35 35),(R u65 Z125 65)⟩,⟨Z1141,Z5385,Z1141,Z1141⟩,⟨(R Z2217 u108 108),Z6222,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2943 121),Z6941,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4376,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1388 91),Z5635,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R Z6449 u88 88),Z2401,Z2401⟩,⟨Z3182,Z7067,Z3182,Z3182⟩⟩,⟨⟨Z733,Z4712,Z733,Z733⟩,⟨Z1544,Z5824,Z1544,Z1544⟩,⟨(R Z2591 u98 98),(R Z6731 u4 4),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3290,Z7199,Z3290,Z3290⟩⟩,⟨⟨Z930,Z5232,Z930,Z930⟩,⟨(R u37 Z1885 37),(R (R Z6015 u4 4) u52 52),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2797,(R Z6833 u4 4),Z2797,Z2797⟩,⟨Z3568,Z7385,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3885,(R (R Z7659 u35 35) u88 88),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1206,Z5462,Z1206,Z1206⟩,⟨(R u44 Z2235 44),(R Z6277 u52 52),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u121 Z2976 121),(R Z6977 u88 88),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z593,Z4460,Z593,Z593⟩,⟨(R u91 Z1421 91),Z5687,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,(R Z6497 u35 35),Z2432,Z2432⟩,⟨Z3202,Z7094,Z3202,Z3202⟩⟩,⟨⟨Z771,Z4939,Z771,Z771⟩,⟨(R u27 Z1571 27),Z5870,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2644,(R (R Z6752 u4 4) u88 88),Z2644,Z2644⟩,⟨Z3309,(R Z7260 u35 35),Z3309,Z3309⟩⟩,⟨⟨(R u91 Z980 91),Z5261,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1939 101),Z6048,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2833,(R Z6873 u4 4),Z2833,Z2833⟩,⟨Z3615,Z7409,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3756,(R Z7459 u35 35),(R u65 Z22 65)⟩,⟨(R u85 Z1075 85),Z5308,(R u85 Z1075 85),(R u85 Z1075 85)⟩,⟨(R u104 (R u72 Z2052 72) 104),(R Z6121 u88 88),(R u104 (R u72 Z2052 72) 104),(R u104 (R u72 Z2052 72) 104)⟩,⟨(R (R Z2884 u40 40) u52 52),Z6899,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4232,Z7722,(R (R u72 Z400 72) u88 88)⟩,⟨Z1329,Z5525,Z1329,Z1329⟩,⟨(R u101 Z2313 101),Z6327,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3099 u108 108),Z7024,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z670 u69 69),Z4592,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1496,Z5736,Z1496,Z1496⟩,⟨(R u104 Z2476 104),Z6662,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3259,Z7161,Z3259,Z3259⟩⟩,⟨⟨(R u72 Z820 72),Z4996,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1629,(R Z5968 u4 4),Z1629,Z1629⟩,⟨(R u37 Z2714 37),(R Z6779 u4 4),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3384,Z7305,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3820,(R Z7501 u88 88),(R u65 Z64 65)⟩,⟨Z1112,Z5350,Z1112,Z1112⟩,⟨Z2150,Z6176,Z2150,Z2150⟩,⟨(R u121 Z2930 121),Z6921,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z499,Z4320,(R Z7794 u35 35),Z499⟩,⟨(R u27 Z1371 27),Z5584,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2376,(R Z6365 u35 35),Z2376,Z2376⟩,⟨(R u121 Z3144 121),(R Z7044 u35 35),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u14 Z687 14),Z4656,(R u14 Z687 14),(R u14 Z687 14)⟩,⟨(R u14 Z1519 14),Z5805,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u34 Z2560 34),(R Z6715 u4 4),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3276,Z7182,Z3276,Z3276⟩⟩,⟨⟨Z904,Z5039,Z904,Z904⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z5995 u4 4) u35 35),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2774 u38 38),(R Z6803 u4 4),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3509,Z7348,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3864,(R Z7557 u52 52),(R u65 Z130 65)⟩,⟨Z1155,Z5398,Z1155,Z1155⟩,⟨Z2222,Z6230,Z2222,Z2222⟩,⟨(R u57 Z2947 57),Z6945,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4400,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1392 91),Z5657,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2409,(R (R Z6458 u35 35) u88 88),Z2409,Z2409⟩,⟨Z3187,(R Z7073 u35 35),Z3187,Z3187⟩⟩,⟨⟨Z747,Z4728,Z747,Z747⟩,⟨(R Z1550 u78 78),Z5841,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨(R Z2616 u52 52),(R (R Z6736 u4 4) u88 88),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3294,Z7204,Z3294,Z3294⟩⟩,⟨⟨Z934,Z5240,Z934,Z934⟩,⟨(R u101 Z1891 101),(R Z6021 u4 4),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2803,(R Z6837 u4 4),Z2803,Z2803⟩,⟨Z3575,Z7390,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4064,(R Z7676 u88 88),(R u72 Z289 72)⟩,⟨Z1214,Z5478,Z1214,Z1214⟩,⟨(R u44 Z2239 44),Z6285,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2980 121),(R Z6981 u88 88),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z605,Z4480,Z605,Z605⟩,⟨(R u91 Z1425 91),Z5695,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,Z6514,Z2438,Z2438⟩,⟨Z3207,(R (R Z7114 u52 52) u88 88),Z3207,Z3207⟩⟩,⟨⟨Z775,Z4949,Z775,Z775⟩,⟨(R u91 Z1585 91),Z5890,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2677,(R Z6759 u4 4),Z2677,Z2677⟩,⟨Z3313,(R Z7279 u52 52),Z3313,Z3313⟩⟩,⟨⟨Z990,Z5266,Z990,Z990⟩,⟨(R u37 Z1972 37),(R Z6066 u35 35),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2840,(R Z6877 u4 4),Z2840,Z2840⟩,⟨Z3632,(R Z7429 u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3780,Z7476,(R u65 Z27 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5318,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z2064,(R Z6136 u35 35),Z2064,Z2064⟩,⟨Z2890,Z6903,Z2890,Z2890⟩⟩,⟨⟨(R u65 Z443 65),Z4252,(R Z7729 u52 52),(R u65 Z443 65)⟩,⟨Z1345,Z5530,Z1345,Z1345⟩,⟨(R u101 Z2322 101),(R Z6335 u52 52),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3103 u108 108),Z7028,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u14 Z675 14),Z4608,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨Z1504,Z5747,Z1504,Z1504⟩,⟨(R u57 Z2490 57),Z6681,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3264,Z7165,Z3264,Z3264⟩⟩,⟨⟨(R Z826 u78 78),Z5003,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1642,(R Z5972 u4 4),Z1642,Z1642⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6787 u4 4),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3390,Z7314,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3825,(R Z7509 u88 88),(R Z87 u98 98)⟩,⟨(R u85 Z1127 85),Z5358,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R Z2166 u108 108),(R Z6188 u88 88),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2934 121),Z6929,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z506 u78 78),Z4340,Z7841,(R Z506 u78 78)⟩,⟨(R u91 Z1379 91),Z5595,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u78 78),Z6383,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3158,Z7051,Z3158,Z3158⟩⟩,⟨⟨(R u14 Z691 14),Z4672,(R u14 Z691 14),(R u14 Z691 14)⟩,⟨Z1528,Z5811,Z1528,Z1528⟩,⟨Z2574,(R Z6720 u4 4),Z2574,Z2574⟩,⟨Z3280,Z7187,Z3280,Z3280⟩⟩,⟨⟨Z911,Z5053,Z911,Z911⟩,⟨Z1811,(R Z6007 u4 4),Z1811,Z1811⟩,⟨(R Z2779 u38 38),(R (R (R Z6820 u4 4) u35 35) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3545,(R Z7364 u35 35),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z175,Z3874,(R (R Z7634 u35 35) u88 88),Z175⟩,⟨(R u85 Z1188 85),Z5409,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2227 44),Z6238,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2951 57),Z6953,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4416,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1396 27),Z5662,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2416,(R (R Z6478 u52 52) u88 88),Z2416,Z2416⟩,⟨Z3194,Z7079,Z3194,Z3194⟩⟩,⟨⟨Z753,Z4925,Z753,Z753⟩,⟨(R u27 Z1554 27),Z5850,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2624,(R Z6743 u4 4),Z2624,Z2624⟩,⟨Z3299,(R (R Z7229 u35 35) u88 88),Z3299,Z3299⟩⟩,⟨⟨(R u27 Z945 27),Z5247,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1896 101),Z6030,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2808,(R (R (R Z6852 u4 4) u35 35) u52 52),Z2808,Z2808⟩,⟨Z3589,Z7396,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z4088,(R (R Z7683 u52 52) u88 88),(R Z322 u8 8)⟩,⟨(R Z1225 u8 8),Z5491,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6296,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6988 u52 52),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z614 u108 108),Z4504,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u91 Z1429 91),Z5718,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,Z6526,Z2445,Z2445⟩,⟨Z3211,Z7122,Z3211,Z3211⟩⟩,⟨⟨(R u14 Z781 14),Z4967,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u91 Z1592 91),(R Z5938 u52 52),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2684,(R Z6763 u4 4),Z2684,Z2684⟩,⟨Z3317,(R Z7287 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z1018,Z5283,Z1018,Z1018⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6084,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨Z2847,(R Z6881 u4 4),Z2847,Z2847⟩,⟨Z3641,(R Z7433 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3792,Z7480,(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5329,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u121 Z2102 121),Z6158,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u104 Z2897 104),Z6911,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨Z459,Z4272,(R Z7782 u35 35),Z459⟩,⟨Z1351,Z5552,Z1351,Z1351⟩,⟨(R u14 Z2342 14),Z6341,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨(R u57 Z3112 57),(R Z7033 u52 52),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u14 Z679 14),Z4624,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨Z1509,Z5751,Z1509,Z1509⟩,⟨(R u121 Z2519 121),(R Z6698 u52 52),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3268,(R Z7169 u52 52),Z3268,Z3268⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5022,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1651,(R Z5976 u4 4),Z1651,Z1651⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6791 u4 4),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3460,(R (R Z7334 u35 35) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3833,(R Z7518 u52 52),(R u65 Z115 65)⟩,⟨(R u85 Z1131 85),Z5370,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2170,Z6209,Z2170,Z2170⟩,⟨(R u121 Z2939 121),(R Z6934 u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z510 u78 78),Z4360,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1383 91),Z5605,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2389,(R Z6388 u52 52),Z2389,Z2389⟩,⟨Z3173,(R Z7059 u35 35),Z3173,Z3173⟩⟩,⟨⟨Z726,Z4688,Z726,Z726⟩,⟨Z1535,Z5815,Z1535,Z1535⟩,⟨Z2585,(R (R Z6727 u4 4) u52 52),Z2585,Z2585⟩,⟨Z3284,(R Z7193 u35 35),Z3284,Z3284⟩⟩,⟨⟨Z922,Z5211,Z922,Z922⟩,⟨(R Z1815 u100 100),(R Z6011 u4 4),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2792,(R (R Z6826 u4 4) u88 88),Z2792,Z2792⟩,⟨Z3551,(R Z7368 u35 35),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3880,(R (R Z7654 u35 35) u88 88),(R u72 Z184 72)⟩,⟨(R Z1199 u88 88),Z5445,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u44 (R u36 Z2231 36) 44),Z6249,(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,⟨(R u57 Z2956 57),Z6958,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z565,Z4444,Z565,Z565⟩,⟨(R u27 Z1400 27),Z5677,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2424,(R Z6486 u88 88),Z2424,Z2424⟩,⟨Z3198,Z7089,Z3198,Z3198⟩⟩,⟨⟨Z765,Z4932,Z765,Z765⟩,⟨(R u27 Z1564 27),Z5863,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2632,(R Z6747 u4 4),Z2632,Z2632⟩,⟨Z3303,Z7242,Z3303,Z3303⟩⟩,⟨⟨(R u91 Z971 91),Z5253,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6040,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2827,(R Z6869 u4 4),Z2827,Z2827⟩,⟨Z3596,(R Z7402 u35 35),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z346,Z4108,(R Z7700 u35 35),Z346⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5505,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2285 37),Z6307,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7003 u35 35),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨(R u85 Z1475 85),Z5724,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u44 Z2454 44),(R (R Z6586 u35 35) u52 52),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3237,(R Z7139 u35 35),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z793 14),Z4984,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨Z1606,(R Z5957 u4 4),Z1606,Z1606⟩,⟨(R Z2694 u100 100),(R Z6768 u4 4),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3341,Z7293,Z3341,Z3341⟩⟩,⟨⟨Z1030,Z5293,Z1030,Z1030⟩,⟨(R u101 Z1996 101),Z6093,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2855,Z6887,Z2855,Z2855⟩,⟨Z3666,(R Z7440 u52 52),Z3666,Z3666⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3750,(R Z7456 u35 35),(R (R u1 Z18 1) u33 33)⟩,⟨(R Z1040 u88 88),Z5304,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z2045 104),Z6110,(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2863,Z6896,Z2863,Z2863⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4220,(R Z7719 u52 52),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5519,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R Z6316 u35 35),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3089,(R Z7008 u35 35),Z3089,Z3089⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4544,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨Z1483,Z5732,Z1483,Z1483⟩,⟨(R u104 Z2470 104),Z6654,(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3251,(R Z7144 u35 35),Z3251,Z3251⟩⟩,⟨⟨(R u72 Z811 72),Z4993,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1626,(R Z5965 u4 4),Z1626,Z1626⟩,⟨(R Z2699 u100 100),(R Z6776 u4 4),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3378,Z7302,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3816,Z7486,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1109,Z5340,Z1109,Z1109⟩,⟨(R u44 (R u34 Z2128 34) 44),Z6169,(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,⟨(R u57 Z2923 57),Z6917,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z488,Z4304,(R Z7788 u35 35),Z488⟩,⟨Z1357,Z5579,Z1357,Z1357⟩,⟨Z2358,(R Z6354 u88 88),Z2358,Z2358⟩,⟨(R u121 Z3138 121),Z7038,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u14 Z684 14),Z4644,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1515,Z5796,Z1515,Z1515⟩,⟨Z2541,Z6710,Z2541,Z2541⟩,⟨Z3273,(R Z7176 u88 88),Z3273,Z3273⟩⟩,⟨⟨Z896,Z5032,Z896,Z896⟩,⟨(R Z1657 u88 88),(R Z5986 u4 4),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2766,(R Z6800 u4 4),Z2766,Z2766⟩,⟨Z3491,(R Z7342 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R Z7553 u52 52),(R u65 Z126 65)⟩,⟨(R Z1147 u88 88),Z5386,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2219 u108 108),Z6225,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2944 121),(R Z6942 u52 52),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4380,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1389 91),Z5636,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,(R Z6450 u88 88),Z2403,Z2403⟩,⟨Z3183,Z7068,Z3183,Z3183⟩⟩,⟨⟨Z737,Z4716,Z737,Z737⟩,⟨(R Z1547 u78 78),Z5832,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R Z2592 u98 98),(R Z6732 u4 4),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3291,Z7200,Z3291,Z3291⟩⟩,⟨⟨Z931,Z5233,Z931,Z931⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6016 u4 4) u52 52),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2800,(R Z6834 u4 4),Z2800,Z2800⟩,⟨Z3569,Z7386,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z247,Z3886,(R Z7673 u88 88),Z247⟩,⟨Z1208,Z5474,Z1208,Z1208⟩,⟨(R u44 Z2236 44),Z6281,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u121 Z2977 121),(R (R Z6978 u52 52) u88 88),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z596,Z4464,Z596,Z596⟩,⟨(R u91 Z1422 91),Z5688,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,Z6509,Z2434,Z2434⟩,⟨Z3203,(R (R Z7109 u35 35) u88 88),Z3203,Z3203⟩⟩,⟨⟨Z772,Z4940,Z772,Z772⟩,⟨(R u27 Z1572 27),Z5871,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2646,(R Z6753 u4 4),Z2646,Z2646⟩,⟨Z3310,(R Z7262 u35 35),Z3310,Z3310⟩⟩,⟨⟨(R u91 Z982 91),Z5262,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1940 101),(R Z6054 u88 88),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2834,(R (R Z6874 u4 4) u52 52),Z2834,Z2834⟩,⟨Z3616,(R Z7423 u88 88),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3757,(R Z7460 u35 35),(R u65 Z23 65)⟩,⟨(R u85 Z1077 85),Z5309,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u104 (R u72 Z2053 72) 104),(R Z6124 u88 88),(R u104 (R u72 Z2053 72) 104),(R u104 (R u72 Z2053 72) 104)⟩,⟨Z2886,Z6900,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z434 65),Z4240,Z7724,(R u65 Z434 65)⟩,⟨Z1330,Z5526,Z1330,Z1330⟩,⟨(R u101 Z2316 101),Z6328,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3100,Z7025,Z3100,Z3100⟩⟩,⟨⟨(R u14 Z672 14),Z4596,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨Z1500,Z5737,Z1500,Z1500⟩,⟨Z2477,Z6664,Z2477,Z2477⟩,⟨Z3260,Z7162,Z3260,Z3260⟩⟩,⟨⟨(R u72 Z821 72),Z4997,(R u72 Z821 72),(R u72 Z821 72)⟩,⟨Z1631,(R Z5969 u4 4),Z1631,Z1631⟩,⟨(R u101 Z2729 101),(R (R Z6781 u4 4) u88 88),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3385,Z7306,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3822,(R (R Z7503 u35 35) u88 88),(R u65 Z66 65)⟩,⟨Z1114,Z5352,Z1114,Z1114⟩,⟨Z2162,Z6177,Z2162,Z2162⟩,⟨(R u121 Z2931 121),(R Z6923 u35 35),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z500,Z4324,Z7834,Z500⟩,⟨(R u27 Z1374 27),Z5587,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R Z2377 u78 78),Z6377,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u121 Z3149 121),Z7048,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u14 Z688 14),Z4660,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u14 Z1520 14),Z5807,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2563 u52 52),(R Z6716 u4 4),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3277,(R Z7184 u52 52),Z3277,Z3277⟩⟩,⟨⟨Z906,Z5043,Z906,Z906⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5996 u4 4) u35 35),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R Z2776 u38 38),(R Z6804 u4 4),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3510,(R Z7349 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z139,Z3866,(R Z7561 u52 52),Z139⟩,⟨Z1158,Z5400,Z1158,Z1158⟩,⟨(R u44 Z2224 44),Z6233,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2948 57),(R Z6947 u88 88),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4404,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1393 91),Z5658,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2411,(R Z6469 u88 88),Z2411,Z2411⟩,⟨Z3188,Z7076,Z3188,Z3188⟩⟩,⟨⟨Z749,Z4732,Z749,Z749⟩,⟨(R Z1551 u78 78),Z5847,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R (R Z2618 u35 35) u52 52),(R Z6737 u4 4),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,⟨Z3295,(R Z7211 u52 52),Z3295,Z3295⟩⟩,⟨⟨Z935,Z5241,Z935,Z935⟩,⟨(R u101 Z1892 101),(R Z6022 u4 4),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2804,(R Z6838 u4 4),Z2804,Z2804⟩,⟨Z3577,(R Z7392 u52 52),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4072,(R Z7677 u88 88),(R (R Z298 u69 69) u78 78)⟩,⟨Z1216,Z5479,Z1216,Z1216⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6293,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,⟨(R u121 Z2981 121),(R Z6983 u35 35),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z608,Z4488,Z608,Z608⟩,⟨(R u91 Z1426 91),Z5699,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,Z6516,Z2439,Z2439⟩,⟨Z3208,(R Z7115 u88 88),Z3208,Z3208⟩⟩,⟨⟨Z777,Z4957,Z777,Z777⟩,⟨(R u91 Z1586 91),Z5894,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2678,(R (R Z6760 u4 4) u52 52),Z2678,Z2678⟩,⟨Z3314,Z7280,Z3314,Z3314⟩⟩,⟨⟨Z1000,Z5267,Z1000,Z1000⟩,⟨(R u37 Z1973 37),Z6078,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2841,(R (R Z6878 u4 4) u52 52),Z2841,Z2841⟩,⟨Z3635,(R (R Z7430 u52 52) u88 88),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,Z7477,(R u65 Z31 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5320,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2093 121),Z6145,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u104 Z2891 104),(R Z6905 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u65 Z447 65),Z4256,Z7730,(R u65 Z447 65)⟩,⟨Z1347,Z5535,Z1347,Z1347⟩,⟨Z2325,(R Z6336 u52 52),Z2325,Z2325⟩,⟨Z3105,Z7029,Z3105,Z3105⟩⟩,⟨⟨(R u14 Z676 14),Z4612,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨Z1505,Z5748,Z1505,Z1505⟩,⟨(R u57 Z2499 57),(R Z6690 u52 52),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3265,Z7166,Z3265,Z3265⟩⟩,⟨⟨(R u65 Z859 65),Z5005,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1644,(R Z5973 u4 4),Z1644,Z1644⟩,⟨(R u101 Z2738 101),(R Z6788 u4 4),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3437,(R Z7316 u52 52),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z88,Z3828,(R Z7510 u88 88),Z88⟩,⟨(R u85 Z1128 85),Z5360,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6189,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2936 121),Z6930,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z507 u78 78),Z4344,(R Z7850 u52 52),(R Z507 u78 78)⟩,⟨(R u91 Z1380 91),Z5596,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u78 78),(R Z6385 u52 52),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3160,Z7052,Z3160,Z3160⟩⟩,⟨⟨(R u14 Z694 14),Z4676,(R u14 Z694 14),(R u14 Z694 14)⟩,⟨Z1530,Z5812,Z1530,Z1530⟩,⟨Z2578,(R (R Z6722 u4 4) u35 35),Z2578,Z2578⟩,⟨Z3281,Z7188,Z3281,Z3281⟩⟩,⟨⟨Z918,Z5196,Z918,Z918⟩,⟨(R Z1812 u100 100),(R Z6008 u4 4),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2781,(R (R Z6823 u4 4) u88 88),Z2781,Z2781⟩,⟨Z3546,(R Z7365 u35 35),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u72 Z178 72),Z3875,(R Z7637 u88 88),(R u72 Z178 72)⟩,⟨(R u85 Z1189 85),Z5410,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6239,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,⟨(R u57 Z2952 57),Z6954,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4424,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1397 27),Z5674,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,(R Z6482 u88 88),Z2418,Z2418⟩,⟨Z3195,Z7080,Z3195,Z3195⟩⟩,⟨⟨Z754,Z4928,Z754,Z754⟩,⟨(R u27 Z1558 27),Z5851,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2626,(R (R Z6744 u4 4) u52 52),Z2626,Z2626⟩,⟨Z3300,(R Z7232 u88 88),Z3300,Z3300⟩⟩,⟨⟨(R u27 Z954 27),Z5249,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1898 101),Z6032,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2811,(R (R Z6853 u4 4) u35 35),Z2811,Z2811⟩,⟨Z3591,Z7397,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4092,(R (R Z7684 u52 52) u88 88),(R Z323 u8 8)⟩,⟨(R Z1227 u8 8),Z5492,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2246 44),(R Z6301 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6989,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4508,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1430 91),Z5721,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u44 Z2447 44),(R Z6577 u35 35),(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3219,(R Z7124 u52 52),Z3219,Z3219⟩⟩,⟨⟨Z787,Z4979,Z787,Z787⟩,⟨(R u91 Z1596 91),Z5946,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2686,(R Z6764 u4 4),Z2686,Z2686⟩,⟨Z3321,Z7290,Z3321,Z3321⟩⟩,⟨⟨Z1019,Z5285,Z1019,Z1019⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6086 u52 52),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨Z2850,(R Z6882 u4 4),Z2850,Z2850⟩,⟨Z3661,(R Z7435 u35 35),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3810,Z7481,(R u1 Z40 1)⟩,⟨Z1095,Z5331,Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z6160,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u104 Z2899 104),(R Z6913 u52 52),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u14 Z471 14),Z4280,(R (R Z7783 u35 35) u52 52),(R u14 Z471 14)⟩,⟨Z1352,Z5555,Z1352,Z1352⟩,⟨(R u14 Z2345 14),Z6342,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨(R u57 Z3118 57),Z7034,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u14 Z680 14),Z4628,(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u14 Z1510 14),Z5752,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u121 Z2523 121),Z6701,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3269,Z7170,Z3269,Z3269⟩⟩,⟨⟨(R u65 Z872 65),Z5025,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1653 u88 88),(R (R Z5981 u4 4) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6792 u4 4),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3463,(R Z7337 u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,Z7519,(R u65 Z116 65)⟩,⟨Z1138,Z5371,Z1138,Z1138⟩,⟨Z2207,Z6210,Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z6935,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z511 u78 78),Z4364,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1384 91),Z5607,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2390,Z6390,Z2390,Z2390⟩,⟨Z3178,(R Z7064 u52 52),Z3178,Z3178⟩⟩,⟨⟨Z728,Z4692,Z728,Z728⟩,⟨Z1537,Z5816,Z1537,Z1537⟩,⟨(R Z2588 u98 98),(R Z6728 u4 4),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3286,Z7196,Z3286,Z3286⟩⟩,⟨⟨Z924,Z5215,Z924,Z924⟩,⟨Z1817,(R Z6012 u4 4),Z1817,Z1817⟩,⟨Z2793,(R (R Z6827 u4 4) u88 88),Z2793,Z2793⟩,⟨Z3563,(R Z7369 u35 35),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3881,(R (R (R Z7656 u35 35) u52 52) u88 88),(R Z191 u100 100)⟩,⟨Z1202,Z5448,Z1202,Z1202⟩,⟨(R u44 (R u36 Z2232 36) 44),Z6250,(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,⟨(R u121 Z2973 121),(R Z6971 u88 88),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u44 Z578 44),Z4448,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨(R u27 Z1401 27),Z5678,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R Z6488 u88 88),Z2427,Z2427⟩,⟨Z3199,Z7090,Z3199,Z3199⟩⟩,⟨⟨Z766,Z4933,Z766,Z766⟩,⟨(R u27 Z1565 27),Z5864,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2639,(R Z6748 u4 4),Z2639,Z2639⟩,⟨Z3306,Z7245,Z3306,Z3306⟩⟩,⟨⟨(R u91 Z973 91),Z5255,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6042,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2829,(R (R Z6870 u4 4) u52 52),Z2829,Z2829⟩,⟨Z3603,Z7405,Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z4112,(R Z7702 u35 35),(R Z352 u69 69)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5509,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2287 37),Z6308,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7004 u35 35),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u14 Z621 14),Z4528,(R u14 Z621 14),(R u14 Z621 14)⟩,⟨Z1476,Z5725,Z1476,Z1476⟩,⟨(R u104 Z2463 104),(R (R Z6587 u35 35) u52 52),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3239,(R Z7140 u35 35),Z3239,Z3239⟩⟩,⟨⟨(R Z802 u8 8),Z4985,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1615,(R Z5958 u4 4),Z1615,Z1615⟩,⟨Z2695,(R (R Z6770 u4 4) u35 35),Z2695,Z2695⟩,⟨Z3372,(R Z7295 u88 88),Z3372,Z3372⟩⟩,⟨⟨Z1031,Z5294,Z1031,Z1031⟩,⟨(R u101 Z1997 101),Z6094,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2856,(R Z6889 u88 88),Z2856,Z2856⟩,⟨Z3668,Z7441,Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3752,(R (R Z7457 u35 35) u52 52),(R u65 Z19 65)⟩,⟨(R u85 Z1070 85),Z5305,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u72 Z2046 72) 104),Z6112,(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2868,(R Z6897 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4224,Z7720,(R u104 (R u72 Z394 72) 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5521,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),Z6325,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3093,Z7022,Z3093,Z3093⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4548,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u85 Z1487 85),Z5734,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2471,(R Z6657 u52 52),Z2471,Z2471⟩,⟨Z3257,(R Z7159 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R u72 Z812 72),Z4994,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1627,(R Z5966 u4 4),Z1627,Z1627⟩,⟨Z2700,(R Z6777 u4 4),Z2700,Z2700⟩,⟨Z3380,(R Z7303 u52 52),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3817,Z7487,(R u65 Z62 65)⟩,⟨Z1110,Z5341,Z1110,Z1110⟩,⟨(R u44 (R u34 Z2132 34) 44),Z6173,(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,⟨(R u57 Z2925 57),Z6918,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨Z489,Z4308,(R (R Z7791 u35 35) u52 52),Z489⟩,⟨Z1358,Z5581,Z1358,Z1358⟩,⟨Z2367,Z6357,Z2367,Z2367⟩,⟨(R u121 Z3142 121),(R Z7041 u88 88),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u14 Z685 14),Z4648,(R u14 Z685 14),(R u14 Z685 14)⟩,⟨(R u14 Z1516 14),Z5799,(R u14 Z1516 14),(R u14 Z1516 14)⟩,⟨(R u34 Z2547 34),(R Z6713 u4 4),(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3274,Z7177,Z3274,Z3274⟩⟩,⟨⟨Z898,Z5033,Z898,Z898⟩,⟨(R Z1658 u88 88),(R (R Z5993 u4 4) u35 35),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2768,(R Z6801 u4 4),Z2768,Z2768⟩,⟨Z3495,(R Z7344 u35 35),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,Z7554,(R u65 Z127 65)⟩,⟨Z1148,Z5388,Z1148,Z1148⟩,⟨(R Z2220 u108 108),Z6228,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 Z2945 121),Z6943,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4388,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1390 91),Z5644,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R Z6452 u88 88),Z2404,Z2404⟩,⟨Z3184,(R Z7070 u88 88),Z3184,Z3184⟩⟩,⟨⟨Z739,Z4720,Z739,Z739⟩,⟨Z1548,Z5837,Z1548,Z1548⟩,⟨(R Z2593 u98 98),(R Z6733 u4 4),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3292,Z7201,Z3292,Z3292⟩⟩,⟨⟨Z932,Z5235,Z932,Z932⟩,⟨(R u101 Z1889 101),(R Z6017 u4 4),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2801,(R (R Z6835 u4 4) u52 52),Z2801,Z2801⟩,⟨Z3570,Z7387,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3890,(R (R Z7674 u52 52) u88 88),(R (R Z270 u8 8) u38 38)⟩,⟨Z1210,Z5475,Z1210,Z1210⟩,⟨(R u44 (R u36 Z2237 36) 44),Z6282,(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,⟨(R u121 Z2978 121),(R Z6979 u88 88),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z602,Z4468,Z602,Z602⟩,⟨(R u91 Z1423 91),Z5690,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z6510,Z2435,Z2435⟩,⟨Z3204,(R Z7112 u88 88),Z3204,Z3204⟩⟩,⟨⟨Z773,Z4945,Z773,Z773⟩,⟨(R u91 Z1580 91),Z5872,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2674,(R (R Z6755 u4 4) u35 35),Z2674,Z2674⟩,⟨Z3311,(R Z7263 u35 35),Z3311,Z3311⟩⟩,⟨⟨Z985,Z5264,Z985,Z985⟩,⟨(R u101 Z1941 101),(R Z6056 u88 88),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2837,(R Z6875 u4 4),Z2837,Z2837⟩,⟨Z3619,(R (R Z7425 u35 35) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,Z7474,(R u65 Z25 65)⟩,⟨(R u85 Z1083 85),Z5310,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u104 (R u72 Z2057 72) 104),Z6125,(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨Z2887,Z6901,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z437 65),Z4244,Z7726,(R u65 Z437 65)⟩,⟨Z1331,Z5527,Z1331,Z1331⟩,⟨(R u101 Z2317 101),(R Z6333 u52 52),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3101 u108 108),Z7026,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u14 Z673 14),Z4600,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨Z1501,Z5745,Z1501,Z1501⟩,⟨(R u104 Z2481 104),Z6665,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3262,(R Z7163 u52 52),Z3262,Z3262⟩⟩,⟨⟨Z822,Z4999,Z822,Z822⟩,⟨Z1635,(R Z5970 u4 4),Z1635,Z1635⟩,⟨(R u101 Z2732 101),(R Z6782 u4 4),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3386,(R Z7308 u88 88),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7506 u88 88),(R u65 Z67 65)⟩,⟨Z1115,Z5354,Z1115,Z1115⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6185 u88 88),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2932 121),Z6926,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z501,Z4328,(R Z7837 u52 52),Z501⟩,⟨(R u27 Z1377 27),Z5589,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2378 u78 78),Z6378,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u121 Z3150 121),(R Z7049 u52 52),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u14 Z689 14),Z4664,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1522,Z5808,Z1522,Z1522⟩,⟨Z2568,(R Z6717 u4 4),Z2568,Z2568⟩,⟨Z3278,Z7185,Z3278,Z3278⟩⟩,⟨⟨Z908,Z5051,Z908,Z908⟩,⟨(R u36 (R u34 Z1726 34) 36),(R Z6005 u4 4),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,⟨(R Z2777 u38 38),(R Z6805 u4 4),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3512,Z7350,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3868,(R Z7562 u52 52),(R u72 Z172 72)⟩,⟨(R u85 Z1186 85),Z5401,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6234,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,⟨(R u57 Z2949 57),Z6948,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4408,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1394,Z5659,Z1394,Z1394⟩,⟨Z2414,(R Z6472 u88 88),Z2414,Z2414⟩,⟨Z3192,Z7077,Z3192,Z3192⟩⟩,⟨⟨Z751,Z4921,Z751,Z751⟩,⟨(R Z1552 u78 78),Z5848,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2621,(R (R Z6739 u4 4) u35 35),Z2621,Z2621⟩,⟨Z3296,Z7212,Z3296,Z3296⟩⟩,⟨⟨Z936,Z5244,Z936,Z936⟩,⟨(R u101 Z1894 101),(R Z6024 u4 4),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2805,(R (R Z6850 u4 4) u35 35),Z2805,Z2805⟩,⟨Z3578,(R Z7393 u52 52),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z300,Z4076,(R Z7681 u88 88),Z300⟩,⟨Z1219,Z5480,Z1219,Z1219⟩,⟨(R u44 (R u36 Z2241 36) 44),Z6294,(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,⟨(R u121 Z2982 121),Z6986,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z612,Z4492,Z612,Z612⟩,⟨(R u91 Z1427 91),Z5703,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2441 44),(R Z6517 u52 52),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3209,(R Z7116 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u14 Z778 14),Z4959,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u91 Z1590 91),Z5910,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2680,(R Z6761 u4 4),Z2680,Z2680⟩,⟨Z3315,Z7281,Z3315,Z3315⟩⟩,⟨⟨(R (R Z1013 u4 4) u52 52),Z5278,(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u37 Z1974 37),Z6080,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2843,(R (R Z6879 u4 4) u52 52),Z2843,Z2843⟩,⟨Z3637,(R Z7431 u88 88),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3786,Z7478,(R u65 Z32 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5327,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2096 121),Z6146,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u104 Z2893 104),Z6906,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u65 Z450 65),Z4260,Z7731,(R u65 Z450 65)⟩,⟨Z1348,Z5537,Z1348,Z1348⟩,⟨Z2329,Z6338,Z2329,Z2329⟩,⟨(R u57 Z3106 57),(R Z7031 u52 52),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4616,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u14 Z1506 14),Z5749,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R Z2511 u33 33),(R Z6693 u52 52),(R Z2511 u33 33),(R Z2511 u33 33)⟩,⟨Z3266,(R Z7167 u52 52),Z3266,Z3266⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5008,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1645,(R Z5974 u4 4),Z1645,Z1645⟩,⟨(R u101 Z2740 101),(R (R Z6789 u4 4) u52 52),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3445,Z7317,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3829,(R Z7513 u35 35),(R u1 Z99 1)⟩,⟨(R u85 Z1129 85),Z5361,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z2168 u98 98),Z6190,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2937 121),Z6931,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z508 u78 78),Z4348,Z7852,(R Z508 u78 78)⟩,⟨(R u91 Z1381 91),Z5599,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R Z6386 u52 52),Z2382,Z2382⟩,⟨Z3170,Z7053,Z3170,Z3170⟩⟩,⟨⟨(R u14 Z695 14),Z4680,(R u14 Z695 14),(R u14 Z695 14)⟩,⟨Z1531,Z5813,Z1531,Z1531⟩,⟨Z2580,(R Z6725 u4 4),Z2580,Z2580⟩,⟨Z3282,(R Z7190 u88 88),Z3282,Z3282⟩⟩,⟨⟨Z920,Z5201,Z920,Z920⟩,⟨(R Z1813 u100 100),(R Z6009 u4 4),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2788,(R (R Z6824 u4 4) u88 88),Z2788,Z2788⟩,⟨Z3548,(R (R Z7366 u35 35) u52 52),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3876,(R Z7640 u88 88),(R u72 Z179 72)⟩,⟨(R u85 Z1190 85),Z5413,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u44 Z2229 44),(R Z6245 u88 88),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2953 57),(R Z6955 u52 52),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4428,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1398 27),Z5675,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,(R Z6484 u88 88),Z2420,Z2420⟩,⟨Z3196,Z7081,Z3196,Z3196⟩⟩,⟨⟨Z761,Z4930,Z761,Z761⟩,⟨(R u27 Z1559 27),Z5857,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2627,(R Z6745 u4 4),Z2627,Z2627⟩,⟨Z3301,(R Z7236 u88 88),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z964 91),Z5251,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1899 101),Z6036,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2815,(R (R Z6854 u4 4) u35 35),Z2815,Z2815⟩,⟨Z3593,(R Z7399 u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z4096,(R Z7685 u88 88),(R Z324 u8 8)⟩,⟨Z1254,Z5496,Z1254,Z1254⟩,⟨Z2276,(R Z6304 u88 88),Z2276,Z2276⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6990,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4512,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1469 u21 21),Z5722,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2448 44),(R Z6579 u35 35),(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3233,Z7125,Z3233,Z3233⟩⟩,⟨⟨(R u14 Z789 14),Z4980,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u91 Z1597 91),(R Z5954 u4 4),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2688,(R Z6765 u4 4),Z2688,Z2688⟩,⟨Z3337,Z7291,Z3337,Z3337⟩⟩,⟨⟨Z1025,Z5288,Z1025,Z1025⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6090,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨Z2852,(R Z6883 u4 4),Z2852,Z2852⟩,⟨Z3663,Z7438,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3811,(R Z7483 u52 52),(R u1 Z41 1)⟩,⟨Z1106,Z5333,Z1106,Z1106⟩,⟨(R u121 Z2109 121),Z6162,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u104 Z2902 104),Z6914,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u14 Z472 14),Z4284,(R Z7784 u35 35),(R u14 Z472 14)⟩,⟨Z1354,Z5556,Z1354,Z1354⟩,⟨(R u14 Z2348 14),Z6344,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨(R u121 Z3132 121),Z7035,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u14 Z681 14),Z4632,(R u14 Z681 14),(R u14 Z681 14)⟩,⟨Z1511,Z5789,Z1511,Z1511⟩,⟨(R u121 Z2525 121),Z6702,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3270,Z7171,Z3270,Z3270⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5026,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1654 u88 88),(R (R Z5982 u4 4) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2753,(R (R Z6794 u4 4) u88 88),Z2753,Z2753⟩,⟨Z3465,(R (R Z7339 u52 52) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z7521,(R u65 Z117 65)⟩,⟨Z1139,Z5372,Z1139,Z1139⟩,⟨Z2211,(R Z6217 u52 52),Z2211,Z2211⟩,⟨(R u121 Z2941 121),(R Z6937 u35 35),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z512,Z4368,Z512,Z512⟩,⟨(R u91 Z1385 91),Z5618,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,Z6393,Z2392,Z2392⟩,⟨Z3180,Z7065,Z3180,Z3180⟩⟩,⟨⟨Z729,Z4700,Z729,Z729⟩,⟨Z1539,Z5819,Z1539,Z1539⟩,⟨Z2589,(R Z6729 u4 4),Z2589,Z2589⟩,⟨Z3288,Z7197,Z3288,Z3288⟩⟩,⟨⟨Z927,Z5216,Z927,Z927⟩,⟨(R u37 Z1879 37),(R (R Z6013 u4 4) u52 52),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2794,(R (R Z6828 u4 4) u88 88),Z2794,Z2794⟩,⟨Z3564,Z7383,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3882,(R (R Z7657 u35 35) u88 88),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1203,Z5457,Z1203,Z1203⟩,⟨(R u44 Z2233 44),Z6269,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2974 121),(R (R Z6973 u35 35) u88 88),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z586 u4 4),Z4452,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u27 Z1403 27),Z5680,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2429,(R Z6490 u88 88),Z2429,Z2429⟩,⟨Z3200,(R Z7091 u52 52),Z3200,Z3200⟩⟩,⟨⟨Z768,Z4934,Z768,Z768⟩,⟨(R u27 Z1566 27),Z5866,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2641,(R Z6749 u4 4),Z2641,Z2641⟩,⟨Z3307,Z7246,Z3307,Z3307⟩⟩,⟨⟨(R u91 Z977 91),Z5259,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6044,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2830,(R Z6871 u4 4),Z2830,Z2830⟩,⟨Z3613,(R Z7407 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u104 (R u72 Z383 72) 104),Z4116,(R Z7703 u35 35),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5510,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R Z6313 u35 35),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7005 u35 35) u52 52),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z644,Z4532,Z644,Z644⟩,⟨Z1477,Z5728,Z1477,Z1477⟩,⟨Z2464,(R (R Z6588 u35 35) u52 52),Z2464,Z2464⟩,⟨Z3240,(R (R Z7141 u35 35) u52 52),Z3240,Z3240⟩⟩,⟨⟨(R u72 Z808 72),Z4986,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1620,(R Z5960 u4 4),Z1620,Z1620⟩,⟨(R Z2696 u100 100),(R Z6773 u4 4),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3373,Z7296,Z3373,Z3373⟩⟩,⟨⟨Z1035,Z5295,Z1035,Z1035⟩,⟨(R u101 Z1998 101),Z6105,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2858,Z6890,Z2858,Z2858⟩,⟨Z3670,Z7442,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31046 ok31046)
