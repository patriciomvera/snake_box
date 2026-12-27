import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s40087 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 1062939679260966944) (lf 57349)) (node (lf 128655344124066) (lf 8486403077401597247512) (lf 128655344124066) (lf 128655344124066)) (node (lf 1843407) (lf 107764152565768) (lf 1843407) (lf 1843407)) (node (lf 139104127590573) (lf 1071964470836232200) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9961593105863866925062) (lf 3482023) (lf 8781641074365243818044) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 8855473069064303984668) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16711950549) (lf 135804584968206) (lf 16711950549) (lf 16711950549)) (node (lf 8121131061) (lf 1153011673150554124) (lf 8121131061) (lf 8121131061))) (node (node (lf 102815008792731) (lf 1144021518340046878) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 9150395803058917769260) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664186958) (lf 990882084149420068) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224653533) (lf 882808885621522446) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 53328528777241) (lf 954873085252239432) (lf 53328528777241) (lf 53328528777241)) (node (lf 1859779) (lf 9150620994035402981440) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 120952453169160) (lf 131407143526599) (lf 131407143526599)) (node (lf 9482770506747171700960) (lf 8707745989688981749780) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1335431) (lf 3260741) (lf 999907975236206624) (lf 1335431)) (node (lf 1433647) (lf 8486213928416270598172) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 140746078707720) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332567638062) (lf 1153052355081388040) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 46732801155093) (lf 3416479) (lf 9445723865418042146884) (lf 46732801155093)) (node (lf 2023615) (lf 9372026940224896368670) (lf 2023615) (lf 2023615)) (node (lf 6241869907) (lf 882803943187972116) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 1062958370958917644) (lf 16443547829) (lf 16443547829))) (node (node (lf 51129237069837) (lf 878307491996762156) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115557073053) (lf 8855446056262632734764) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 1153024867290284083) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 1071965570347876366) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 29140078370853) (lf 1135023667417153620) (lf 29140078370853) (lf 29140078370853)) (node (lf 98530627489893313900199942) (lf 9150611991234194735176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121016361) (lf 140746078404616) (lf 8121016361) (lf 8121016361)) (node (lf 3227913) (lf 9445795896623801139220) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630814725) (lf 3490133) (lf 8191201135623248773156) (lf 4630814725)) (node (lf 1974447) (lf 7084360458003596869660) (lf 1974447) (lf 1974447)) (node (lf 14832804037) (lf 135802839924748) (lf 14832804037) (lf 14832804037)) (node (lf 8657969261) (lf 846758097832804364) (lf 8657969261) (lf 8657969261))) (node (node (lf 7822230218758660702340) (lf 1080971123154092056) (lf 8707863122861712195676) (lf 7822230218758660702340)) (node (lf 12416622745) (lf 9371810772940340330536) (lf 12416622745) (lf 12416622745)) (node (lf 68725987057755) (lf 846761396367941658) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 846758097832804366) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 1144021519413788718) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341791) (lf 9371810779537410097204) (lf 4228341791) (lf 4228341791)) (node (lf 15504023779) (lf 1071964475467087940) (lf 15504023779) (lf 15504023779)) (node (lf 70927023808625) (lf 7305604288900155785236) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 125906229436549) (lf 1080989267981631588) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490512069) (lf 9372026976508780085344) (lf 13490512069) (lf 13490512069)) (node (lf 7449976939) (lf 891797393312530440) (lf 7449976939) (lf 7449976939)) (node (lf 3178773) (lf 8781388854094412939290) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152082650513412) (lf 3342687) (lf 8781650068370359042084) (lf 9740205152082650513412)) (node (lf 1532083) (lf 8265042150715703230492) (lf 1532083) (lf 1532083)) (node (lf 12618104422856248573974) (lf 135799618306062) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2007267) (lf 1153006175592333324) (lf 2007267) (lf 2007267))) (node (node (lf 31338296188949) (lf 1135014318951071772) (lf 31338296188949) (lf 31338296188949)) (node (lf 16845856923) (lf 9371954888128416448552) (lf 16845856923) (lf 16845856923)) (node (lf 139103322218709) (lf 135804450734112) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889607277) (lf 103358119804942) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 52228882915343) (lf 1008913531397734458) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806208975238779568160) (lf 9372026955618059157562) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134706081079461) (lf 1071978769118249054) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304359002361) (lf 7231862348601457147924) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1384489) (lf 7084252369413516525592) (lf 1384489) (lf 1384489)) (node (lf 6375989319) (lf 3422666760) (lf 6375989319) (lf 6375989319)) (node (lf 68726792478765) (lf 882795691481792520) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277089) (lf 8707755000186771390490) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 90119) (lf 3522875) (lf 990895278289027104) (lf 90119)) (node (lf 59926403915789) (lf 9371954879332323426328) (lf 59926403915789) (lf 59926403915789)) (node (lf 1974473) (lf 135802974158856) (lf 1974473) (lf 1974473)) (node (lf 1135037413930598572) (lf 1062958370958917640) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1812111379) (lf 3309941) (lf 9445732868219250393148) (lf 1812111379)) (node (lf 516153) (lf 9298239962830412316700) (lf 516153) (lf 516153)) (node (lf 16711852185) (lf 135805658841102) (lf 16711852185) (lf 16711852185)) (node (lf 7852564565) (lf 999902477677985804) (lf 7852564565) (lf 7852564565))) (node (node (lf 981886983952629915) (lf 900827139132686376) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 68723570810925) (lf 7379562415175108132908) (lf 68723570810925) (lf 68723570810925)) (node (lf 105785658223678075989245982) (lf 1071955128611618852) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 139104664527037) (lf 1062952873400696846) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10625756950164884652056) (lf 1026930679290298440) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 11953868501719538221060) (lf 8486457146985404858440) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1108016365720846502) (lf 140746078388232) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 9482770504547611443392) (lf 8191246162823429537812) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1597603) (lf 3211591) (lf 999920069864292384) (lf 1597603)) (node (lf 1433767) (lf 7379454319987958022172) (lf 1433767) (lf 1433767)) (node (lf 51132995510293) (lf 16576004108) (lf 51132995510293) (lf 51132995510293)) (node (lf 132507192058031) (lf 90162369511436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83418980840616371656237074) (lf 3408255) (lf 8781713136357328388164) (lf 83418980840616371656237074)) (node (lf 9076653869361316282518) (lf 8855211866882985787432) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967087323) (lf 990890334245060628) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 1062970465587003404) (lf 974951) (lf 974951))) (node (node (lf 51129505521685) (lf 1035935128222482476) (lf 51129505521685) (lf 51129505521685)) (node (lf 139100905971869) (lf 8855464070661142249516) (lf 139100905971869) (lf 139100905971869)) (node (lf 70925010313249) (lf 891820483057057843) (lf 70925010313249) (lf 70925010313249)) (node (lf 140204578824415) (lf 1071977664975962126) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 88253503491431971867082756) (lf 1035945575126450262) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023060679) (lf 9371981927318366765128) (lf 127008023060679) (lf 127008023060679)) (node (lf 7584129065) (lf 846758097832804360) (lf 7584129065) (lf 7584129065)) (node (lf 3195149) (lf 882790193923620890) (lf 3195149) (lf 3195149)))) (node (node (node (lf 107763146588293) (lf 3490135) (lf 8117450188125295378468) (lf 107763146588293)) (node (lf 16174817453) (lf 9150395794262824747036) (lf 16174817453) (lf 16174817453)) (node (lf 14295802005) (lf 135804450734092) (lf 14295802005) (lf 14295802005)) (node (lf 17248952559) (lf 999880487445102604) (lf 17248952559) (lf 17248952559))) (node (node (lf 5838675991) (lf 878294296783290396) (lf 8781713150650979549278) (lf 5838675991)) (node (lf 12416524441) (lf 8486403086197690269736) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 999883787658313754) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833403) (lf 999880487445102606) (lf 8523833403) (lf 8523833403))) (node (node (lf 120958896808090) (lf 954870335466537012) (lf 120958896808090) (lf 120958896808090)) (node (lf 12953575611) (lf 8412724202890844700724) (lf 12953575611) (lf 12953575611)) (node (lf 8634112179769926238370) (lf 1112511167039520838) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023743041) (lf 8781343814799604269076) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 8412526037914533249156) (lf 1080990367493259366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 876623) (lf 8855473108646722584676) (lf 876623) (lf 876623)) (node (lf 15906726115) (lf 1071941381091704840) (lf 15906726115) (lf 15906726115)) (node (lf 3408153) (lf 8191201130125690634266) (lf 3408153) (lf 3408153)))) (node (node (node (lf 106507) (lf 3309929) (lf 8117450201319434911804) (lf 106507)) (node (lf 64325255864341) (lf 9150485866255372320796) (lf 64325255864341) (lf 64325255864341)) (node (lf 14967038151) (lf 16576151566) (lf 14967038151) (lf 14967038151)) (node (lf 2023603) (lf 108856349032460) (lf 2023603) (lf 2023603))) (node (node (lf 10330428896601853558792) (lf 878304192522305566) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026797) (lf 8855473075661373751336) (lf 35738222026797) (lf 35738222026797)) (node (lf 1135030266232520916) (lf 135805524607008) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68726792364093) (lf 122052099178510) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 104464276209814) (lf 1116999922454822970) (lf 104464276209814) (lf 104464276209814)) (node (lf 11806492703664705568800) (lf 9150485886046581620800) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1099008066820260004) (lf 1071986465699643500) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141304358969585) (lf 8707601874500905631764) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 2751766537) (lf 9150287705672744402968) (lf 2751766537) (lf 2751766537)) (node (lf 6375989263) (lf 98416222961672) (lf 6375989263) (lf 6375989263)) (node (lf 68726792429613) (lf 1062939679260966920) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375401) (lf 8781641055673546145818) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 286739) (lf 3375425) (lf 1153024867290284064) (lf 286739)) (node (lf 1941677) (lf 9298275989428408090648) (lf 1941677) (lf 1941677)) (node (lf 5839167571) (lf 122052099334152) (lf 5839167571) (lf 5839167571)) (node (lf 69826572574823) (lf 1062970465587003400) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10403094675) (lf 3424633) (lf 8117459212916736180292) (lf 10403094675)) (node (lf 1515687) (lf 7822284265248361283614) (lf 1515687) (lf 1515687)) (node (lf 16711753881) (lf 81367283269652) (lf 16711753881) (lf 16711753881)) (node (lf 16980582645) (lf 891820483057057804) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143888236565) (lf 1026927928699289640) (lf 18143888236565) (lf 18143888236565)) (node (lf 139101174472891) (lf 8855301941074556616748) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202833862815) (lf 990895278289027123) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131196) (lf 990899676335603726) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10699552943005363372067) (lf 1135017070347386952) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 125908377182341) (lf 8412724213885960978504) (lf 125908377182341) (lf 125908377182341)) (node (lf 7584145509) (lf 90162369511432) (lf 7584145509) (lf 7584145509)) (node (lf 3227907) (lf 8191345242015231868948) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1071978764487606304) (lf 1409359877)) (node (lf 16040583343) (lf 9150341751067296202780) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879316) (lf 135800021008396) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9372026984762366017742) (lf 120952453185548) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117110136283283) (lf 878294296514854936) (lf 8707854103567829532742) (lf 117110136283283)) (node (lf 8120639541) (lf 8264952085320225423400) (lf 8120639541) (lf 8120639541)) (node (lf 14967070931) (lf 1112518860265586708) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 1071978764487606284) (lf 2023655) (lf 2023655))) (node (node (lf 33537050976269) (lf 878304193596047406) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401632412) (lf 8855337970971087274030) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1843423) (lf 990899682174271556) (lf 1843423) (lf 1843423)) (node (lf 9445881521099733975230) (lf 1153043558988234766) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88255274414894044026257412) (lf 1026943873429831776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 9372081006510169096264) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8121098313) (lf 999880487445102600) (lf 8121098313) (lf 8121098313)) (node (lf 3326221) (lf 1062934181702795290) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1543626759) (lf 3244381) (lf 8191246171619522560036) (lf 1543626759)) (node (lf 1974465) (lf 7822284264148849655836) (lf 1974465) (lf 1974465)) (node (lf 134705007206549) (lf 135805524606988) (lf 134705007206549) (lf 134705007206549)) (node (lf 17248952557) (lf 84664543035404) (lf 17248952557) (lf 17248952557))) (node (node (lf 10268893319) (lf 878307490923020316) (lf 10268893319) (lf 10268893319)) (node (lf 11585104751533025091634) (lf 8486457129393218813992) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 12839492374438441861204) (lf 103366105989152) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16980598971) (lf 84664543035406) (lf 16980598971) (lf 16980598971))) (node (node (lf 18144022454287) (lf 1035935128759353396) (lf 18144022454287) (lf 18144022454287)) (node (lf 12819325087) (lf 9371954894725486215220) (lf 12819325087) (lf 12819325087)) (node (lf 7315693637) (lf 1153057307581481030) (lf 7315693637) (lf 7315693637)) (node (lf 70926889590849) (lf 882786895388737556) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6912548903) (lf 1117024662070427760) (lf 6912548903) (lf 6912548903)) (node (lf 1695939) (lf 9150666050922397696102) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 107756703186952) (lf 16846282987) (lf 16846282987)) (node (lf 3195163) (lf 7305793443383040573466) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1206980094170578948) (lf 3260781) (lf 9445615774628938547260) (lf 1206980094170578948)) (node (lf 93091568025198314593337364) (lf 9371909845535072895004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 107764152565774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1859795) (lf 130849265942540) (lf 1859795) (lf 1859795))) (node (node (lf 101165338640532) (lf 954870333990141982) (lf 101165338640532) (lf 101165338640532)) (node (lf 33539064504349) (lf 9372026945722454507560) (lf 33539064504349) (lf 33539064504349)) (node (lf 1135030266232471708) (lf 135805658841120) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 141304224768221) (lf 846766893925957646) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122058542669974) (lf 963877535526600768) (lf 122058542669974) (lf 122058542669974)) (node (lf 17248559289) (lf 8412724209487914467392) (lf 17248559289) (lf 17248559289)) (node (lf 1099008066820014244) (lf 939622408) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 141304358772929) (lf 8117414150532183326740) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 101166412513444) (lf 8412471985918548705304) (lf 101166412513444) (lf 101166412513444)) (node (lf 1958095) (lf 135800021008392) (lf 1958095) (lf 1958095)) (node (lf 13429788191944845590572) (lf 999902477677985800) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3506485) (lf 8781713113267584204826) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1062957271447273504) (lf 1204357)) (node (lf 12684992677) (lf 7084261378811794538524) (lf 12684992677) (lf 12684992677)) (node (lf 14698586323) (lf 129754385448968) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324271) (lf 1071978764487606280) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1220629) (lf 3187075) (lf 9445624786226239815748) (lf 1220629)) (node (lf 1466535) (lf 9371846796239801221150) (lf 1466535) (lf 1466535)) (node (lf 1117015867253129368) (lf 806234503185203220) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980549861) (lf 1071964470836232204) (lf 16980549861) (lf 16980549861))) (node (node (lf 15944730714125) (lf 1135014319756378152) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399599773) (lf 8486403088396713525292) (lf 103916399599773) (lf 103916399599773)) (node (lf 9371954918371161194654) (lf 1112511166368432188) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 1153029265336860686) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 1026937276360065108) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 9298167929425630068808) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121098343) (lf 120952453185544) (lf 8121098343) (lf 8121098343)) (node (lf 3547567) (lf 8707863083279293595668) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3293515) (lf 1153052355081388064) (lf 2483134469)) (node (lf 12953444521) (lf 7379472334386467536924) (lf 12953444521) (lf 12953444521)) (node (lf 14295916693) (lf 16576151564) (lf 14295916693) (lf 14295916693)) (node (lf 1974385) (lf 140746078404620) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 954870333587488792) (lf 9445732873716808532038) (lf 117110136283269)) (node (lf 3825541145) (lf 8265006128515753967656) (lf 3825541145) (lf 3825541145)) (node (lf 16846119067) (lf 84665818152986) (lf 16846119067) (lf 16846119067)) (node (lf 17249018101) (lf 1153052355081388044) (lf 17249018101) (lf 17249018101))) (node (node (lf 85837127663781805736280084) (lf 1035935128356700206) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4362592315) (lf 9150422829054728552500) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 1112511166905303108) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841401) (lf 693635708623208468) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 125905692598437) (lf 1117015865977405536) (lf 125905692598437) (lf 125905692598437)) (node (lf 40136939708425) (lf 8855464099248444571744) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196226605658701896) (lf 84664543035400) (lf 13282196226605658701896) (lf 13282196226605658701896)) (node (lf 3260687) (lf 7305649328194964455450) (lf 3260687) (lf 3260687)))) (node (node (node (lf 108862792450183) (lf 3162463) (lf 8191345250811324891172) (lf 108862792450183)) (node (lf 483379) (lf 8855301932278463594524) (lf 483379) (lf 483379)) (node (lf 52232641372183) (lf 140749501890572) (lf 52232641372183) (lf 52232641372183)) (node (lf 958515) (lf 990876586591076364) (lf 958515) (lf 958515))) (node (node (lf 14429708439) (lf 1026927927893983260) (lf 14429708439) (lf 14429708439)) (node (lf 12685107355) (lf 8486511172588747358248) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441811996) (lf 108859637678112) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16846250171) (lf 990876586591076366) (lf 16846250171) (lf 16846250171))) (node (node (lf 34636831121423) (lf 1144021519816441908) (lf 34636831121423) (lf 34636831121423)) (node (lf 17114325151) (lf 8265006138411358617658) (lf 17114325151) (lf 17114325151)) (node (lf 130307497681093) (lf 1071977669606621276) (lf 130307497681093) (lf 130307497681093)) (node (lf 70926621089889) (lf 1062930883167911956) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 15503532199) (lf 1144050657881211000) (lf 15503532199) (lf 15503532199)) (node (lf 1925315) (lf 16576307214) (lf 1925315) (lf 1925315)) (node (lf 1941613) (lf 129749620097032) (lf 1941613) (lf 1941613)) (node (lf 3440927) (lf 8781532969282489057306) (lf 3440927) (lf 3440927)))) (node (node (node (lf 25840603750407) (lf 3211631) (lf 8781541995173441486908) (lf 25840603750407)) (node (lf 103915996881045) (lf 9150593952646429409308) (lf 103915996881045) (lf 103915996881045)) (node (lf 16711950551) (lf 120958292295694) (lf 16711950551) (lf 16711950551)) (node (lf 2007157) (lf 990882084149297164) (lf 2007157) (lf 2007157))) (node (node (lf 85231410240267290920763402) (lf 1035935127282958366) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 68723570860061) (lf 7084360466799689891884) (lf 68723570860061) (lf 68723570860061)) (node (lf 69825498701855) (lf 882803944261713956) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067049149) (lf 999889283538255886) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 35736342749209) (lf 1080971125838446656) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 9371954901322555981888) (lf 581699) (lf 581699)) (node (lf 7449927751) (lf 90162369495048) (lf 7449927751) (lf 7449927751)) (node (lf 141304224686273) (lf 9445579723841686962196) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 102266259734690) (lf 7379508360984463310872) (lf 102266259734690) (lf 102266259734690)) (node (lf 15101190345) (lf 90163376324616) (lf 15101190345) (lf 15101190345)) (node (lf 139104127639781) (lf 891820483057057800) (lf 139104127639781) (lf 139104127639781)) (node (lf 3424567) (lf 882795691481792544) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 1071946878649925664) (lf 155653)) (node (lf 1417261) (lf 8855337958876459368472) (lf 1417261) (lf 1417261)) (node (lf 1974479) (lf 135802839924744) (lf 1974479) (lf 1974479)) (node (lf 1135039063399416036) (lf 1153029265336860680) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9961593105864873598986) (lf 3359091) (lf 9445723861019995635772) (lf 9961593105864873598986)) (node (lf 9002857885867424759956) (lf 9150620974244193681436) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101239449) (lf 129754385448974) (lf 15101239449) (lf 15101239449)) (node (lf 8389566565) (lf 882808885621522444) (lf 8389566565) (lf 8389566565))) (node (node (lf 120409073885339) (lf 878296496611885096) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311917) (lf 7084387488397454164012) (lf 68723839311917) (lf 68723839311917)) (node (lf 105784551419033653416149022) (lf 1112511164757819428) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224653501) (lf 891816085010481166) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 53330676293661) (lf 963880284506996808) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 9150666030031676768320) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 122052099014664) (lf 131407143526567) (lf 131407143526567)) (node (lf 9482770506747171700928) (lf 8781532965983954173972) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1597575) (lf 3293509) (lf 1062958370958917664) (lf 1597575)) (node (lf 61026049777679) (lf 8855148809891132719132) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 140746079264776) (lf 1744981) (lf 1744981)) (node (lf 132507192090855) (lf 81365202747404) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46732801187861) (lf 3539325) (lf 8707863109667572662340) (lf 46732801187861)) (node (lf 1368215) (lf 7379472340983537303592) (lf 1368215) (lf 1368215)) (node (lf 8255152219) (lf 1112496870032703508) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 1071965570347876364) (lf 16443416757) (lf 16443416757))) (node (node (lf 51131384569883) (lf 900827139401121836) (lf 51131384569883) (lf 51131384569883)) (node (lf 139101174472861) (lf 9150593961442522431532) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329693) (lf 1153024870713393212) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985951) (lf 1153030364848504846) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528357437477) (lf 1144030866671910996) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 9371972920119112007752) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912811049) (lf 693635708220506120) (lf 6912811049) (lf 6912811049)) (node (lf 3260681) (lf 9445804903823055896596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 11074183301) (lf 3539285) (lf 8707709969688055742500) (lf 11074183301)) (node (lf 1417385) (lf 7379508363183486566428) (lf 1417385) (lf 1417385)) (node (lf 16443482325) (lf 108863664209932) (lf 16443482325) (lf 16443482325)) (node (lf 141303419363565) (lf 882786895388639244) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7822230220957683957892) (lf 1116999920173121560) (lf 8781650099156684619868) (lf 7822230220957683957892)) (node (lf 16711622837) (lf 7822320299542938452008) (lf 16711622837) (lf 16711622837)) (node (lf 68725718605909) (lf 882803943590625306) (lf 68725718605909) (lf 68725718605909)) (node (lf 8523849851) (lf 882786895388639246) (lf 8523849851) (lf 8523849851))) (node (node (lf 121508719730837) (lf 878304193998700596) (lf 121508719730837) (lf 121508719730837)) (node (lf 8523341883) (lf 8486403092794760036404) (lf 8523341883) (lf 8523341883)) (node (lf 15772459235) (lf 1112519962998456388) (lf 15772459235) (lf 15772459235)) (node (lf 70927023808609) (lf 8117261028144852451348) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 6641602578041397330052) (lf 1117018065000661092) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646791) (lf 9298276029010826690656) (lf 1646791) (lf 1646791)) (node (lf 7315742819) (lf 990876586591076360) (lf 7315742819) (lf 7315742819)) (node (lf 3227925) (lf 7231970438291049119770) (lf 3227925) (lf 3227925)))) (node (node (node (lf 79791760605869319544422404) (lf 3490145) (lf 8781713118765142343716) (lf 79791760605869319544422404)) (node (lf 1466531) (lf 8412616103305648078876) (lf 1466531) (lf 1466531)) (node (lf 14967038163) (lf 84665818103822) (lf 14967038163) (lf 14967038163)) (node (lf 2007251) (lf 90162369658892) (lf 2007251) (lf 2007251))) (node (node (lf 31337759285257) (lf 1144021518205829148) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 8486529186987256873000) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890928797) (lf 122052099334176) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889492573) (lf 107756703186958) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 86441664369572614550798358) (lf 1026927929907249210) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 11806492703664705601592) (lf 8265042170506912530496) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 130307497435301) (lf 1112519964743286878) (lf 130307497435301) (lf 130307497435301)) (node (lf 141304359002353) (lf 7305649324896429572116) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 22542605918217) (lf 7379400274593406222360) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449731143) (lf 12012601352) (lf 7449731143) (lf 7449731143)) (node (lf 68727060930661) (lf 891802890870751240) (lf 68727060930661) (lf 68727060930661)) (node (lf 3457315) (lf 8781541976481743814682) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 155655) (lf 3309885) (lf 999902477677985824) (lf 155655)) (node (lf 59927477723149) (lf 9150611964845915668504) (lf 59927477723149) (lf 59927477723149)) (node (lf 1974497) (lf 120952453488648) (lf 1974497) (lf 1974497)) (node (lf 1135039063399366828) (lf 1071965570347876360) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5570207763) (lf 3252619) (lf 8781713131959281877052) (lf 5570207763)) (node (lf 93696104730989123072213014) (lf 8412490003615593103390) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950537) (lf 693635709898276884) (lf 16711950537) (lf 16711950537)) (node (lf 7852564533) (lf 1062952873400696844) (lf 7852564533) (lf 7852564533))) (node (node (lf 981886983818403986) (lf 954870334661230632) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 95509714816837451367415836) (lf 7822284272944942678060) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123710025195735) (lf 882808893070671932) (lf 123710025195735) (lf 123710025195735)) (node (lf 139104664395965) (lf 1071960072789655566) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10625756967207516225564) (lf 1035937878545055816) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11953940559313576148996) (lf 8855392028460266979400) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1108012517094375590) (lf 81365202747400) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 9482761497348356702400) (lf 8707754996888236507156) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 873787397950718084) (lf 3227975) (lf 1062970465587003424) (lf 873787397950718084)) (node (lf 1564847) (lf 8412471988117571960860) (lf 1564847) (lf 1564847)) (node (lf 64327672045589) (lf 98416222961676) (lf 64327672045589) (lf 64327672045589)) (node (lf 140203907735759) (lf 103358119657484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 83418980840616371454885892) (lf 3539327) (lf 9445795923012080205892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 9150359772062875484200) (lf 4362543157) (lf 4362543157)) (node (lf 14832853203) (lf 1112510064172433428) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 1071977664975962124) (lf 974935) (lf 974935))) (node (node (lf 33537319477261) (lf 1080971124496269356) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905906333) (lf 9150611975841031946284) (lf 139100905906333) (lf 139100905906333)) (node (lf 1585337444088922144) (lf 891820490371940420) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 140203773386943) (lf 1153042459476590606) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044227608610) (lf 1080981571400237142) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489772093634) (lf 9150666034429723279432) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8121000009) (lf 882786895388639240) (lf 8121000009) (lf 8121000009)) (node (lf 3244301) (lf 891797393312579610) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3539287) (lf 8191237164420267802660) (lf 1105927)) (node (lf 1974445) (lf 7084387479601361141788) (lf 1974445) (lf 1974445)) (node (lf 16443416725) (lf 122057803939852) (lf 16443416725) (lf 16443416725)) (node (lf 17248952559) (lf 1062930883167813644) (lf 17248952559) (lf 17248952559))) (node (node (lf 5838725143) (lf 878297595318222876) (lf 9445795937305731367006) (lf 5838725143)) (node (lf 16711622825) (lf 8855337967672552390696) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 1112511164086730778) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114833147) (lf 1062930883167813646) (lf 17114833147) (lf 17114833147))) (node (node (lf 990895282651873428) (lf 1008905279020490804) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575583) (lf 8855446060660679245876) (lf 12953575583) (lf 12953575583)) (node (lf 1876069) (lf 1071965570347876403) (lf 1876069) (lf 1876069)) (node (lf 70927023611969) (lf 9445426601454356086804) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 8412526040113556504708) (lf 1117019164512288870) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 647179) (lf 9150621013826612281444) (lf 647179) (lf 647179)) (node (lf 16846266603) (lf 1153006175592333320) (lf 16846266603) (lf 16846266603)) (node (lf 3424537) (lf 8707709964190497603610) (lf 3424537) (lf 3424537)))) (node (node (node (lf 122891) (lf 3178861) (lf 8191237177614407335996) (lf 122891)) (node (lf 33538661720085) (lf 9371846795140289593372) (lf 33538661720085) (lf 33538661720085)) (node (lf 14967038103) (lf 103358119960590) (lf 14967038103) (lf 14967038103)) (node (lf 2056419) (lf 120952453333004) (lf 2056419) (lf 2056419))) (node (node (lf 10330428900450345598984) (lf 864777994370547742) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026781) (lf 9150620980841263448104) (lf 35738222026781) (lf 35738222026781)) (node (lf 1008927827197329564) (lf 130849266098208) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 129749620097038) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 122056462254230) (lf 1144021520219095098) (lf 122056462254230) (lf 122056462254230)) (node (lf 11806492703664571351072) (lf 9371846814931498893376) (lf 11806492703664571351072) (lf 11806492703664571351072)) (node (lf 1062975421309026468) (lf 1112519965682810988) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 141304358969569) (lf 8781388850795878055956) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 10920724715757726105608) (lf 8264852997332330070040) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 7449731087) (lf 135799618306056) (lf 7449731087) (lf 7449731087)) (node (lf 13429788193594314408036) (lf 882808885621522440) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440943) (lf 8707863086577828479002) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 548883) (lf 3408193) (lf 891820483057057824) (lf 548883)) (node (lf 12684992677) (lf 6346391615862070296604) (lf 12684992677) (lf 12684992677)) (node (lf 5704933395) (lf 122057803939848) (lf 5704933395) (lf 5704933395)) (node (lf 62129856897071) (lf 1071977664975962120) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161191059) (lf 3449251) (lf 8191246189211708604484) (lf 14161191059)) (node (lf 1515671) (lf 8265006123018195828766) (lf 1515671) (lf 1515671)) (node (lf 1117015867253227720) (lf 81371846672404) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114405) (lf 990899676335603724) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143888236557) (lf 1035935127954047016) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399665325) (lf 9150449846254446313516) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579551) (lf 990895284127760444) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513900345000124) (lf 999906875724562446) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11208532131) (lf 1144024269602144328) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276696404162) (lf 8486511190180933402696) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 8121016421) (lf 103358119657480) (lf 8121016421) (lf 8121016421)) (node (lf 3252619) (lf 8707854076080038838292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 1153043558988234784) (lf 2483101701)) (node (lf 11745468585) (lf 6641602571436743295004) (lf 11745468585) (lf 11745468585)) (node (lf 12544308434414017740820) (lf 3422814220) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8855513644349823500462) (lf 122052099031052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 99516339658901) (lf 878300893584719896) (lf 8781641079862801956934) (lf 99516339658901)) (node (lf 4362543145) (lf 8486313014205142695976) (lf 4362543145) (lf 4362543145)) (node (lf 16846151899) (lf 1071938082557026324) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 1153043558988234764) (lf 2023639) (lf 2023639))) (node (node (lf 51129237020685) (lf 900827139535339566) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298010295745849426076) (lf 9371846805035894243374) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 17248821471) (lf 1112510067393658948) (lf 17248821471) (lf 17248821471)) (node (lf 9445881518900173848766) (lf 1071986461069115406) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 88255274414894044227608580) (lf 1035951072684589152) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486466157489704943750) (lf 8855446078252865290324) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8121098281) (lf 1062930883167813640) (lf 8121098281) (lf 8121098281)) (node (lf 3162383) (lf 1071941381091754010) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3277149) (lf 8707755005684329529380) (lf 4764852231)) (node (lf 1080969475363537064) (lf 8265006121918684200988) (lf 1080969475363537064) (lf 1080969475363537064)) (node (lf 9003002017000365523092) (lf 130849266098188) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974509) (lf 846761396367736844) (lf 1974509) (lf 1974509))) (node (node (lf 14429659287) (lf 900827138327379996) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 8855392010868080934952) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839366271999406669852) (lf 135802302988320) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816747) (lf 738675003700232206) (lf 17114816747) (lf 17114816747))) (node (node (lf 52229017165851) (lf 1080971125033140276) (lf 52229017165851) (lf 52229017165851)) (node (lf 17114325179) (lf 8855473082258443518004) (lf 17114325179) (lf 17114325179)) (node (lf 7315693605) (lf 999920075568562268) (lf 7315693605) (lf 7315693605)) (node (lf 70926889525345) (lf 891794094777696276) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 6912598055) (lf 1135039060579942512) (lf 6912598055) (lf 6912598055)) (node (lf 1794255) (lf 9372026979807314968678) (lf 1794255) (lf 1794255)) (node (lf 1958123) (lf 108856349032456) (lf 1958123) (lf 1958123)) (node (lf 3277083) (lf 8117450182627737239578) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1206988890263601156) (lf 3309933) (lf 8117459208518689669180) (lf 1206988890263601156)) (node (lf 93091568007182266614972436) (lf 8412724189696705167388) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15101255893) (lf 135802839924750) (lf 15101255893) (lf 15101255893)) (node (lf 1859763) (lf 140746078552076) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 963877533244899358) (lf 1269787) (lf 1269787)) (node (lf 68723570860085) (lf 9298275998224501112872) (lf 68723570860085) (lf 68723570860085)) (node (lf 1826911) (lf 140746078707744) (lf 1826911) (lf 1826911)) (node (lf 141304224768189) (lf 882795691481792526) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 18144022470681) (lf 1008913531800387648) (lf 18144022470681) (lf 18144022470681)) (node (lf 1153027620231151800) (lf 8855446067257749012544) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892455) (lf 81365202731016) (lf 1892455) (lf 1892455)) (node (lf 141304224751857) (lf 8191201126827155750932) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 12550791341) (lf 8855193843688383250456) (lf 12550791341) (lf 12550791341)) (node (lf 14966972615) (lf 3422814216) (lf 14966972615) (lf 14966972615)) (node (lf 13429788193594314358828) (lf 1062952873400696840) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3522869) (lf 9445795899922336022554) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1071964470836232224) (lf 1335429)) (node (lf 15906218149) (lf 7895918118056491204636) (lf 15906218149) (lf 15906218149)) (node (lf 14295916691) (lf 135805524606984) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 1153043558988234760) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801122323) (lf 3219847) (lf 8191345268403510935620) (lf 46732801122323)) (node (lf 1466519) (lf 8855446048566051340318) (lf 1466519) (lf 1466519)) (node (lf 1117015867118911640) (lf 1112479277846396948) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16980549845) (lf 1153029265336860684) (lf 16980549845) (lf 16980549845))) (node (node (lf 33537051025429) (lf 1144021519011135528) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021037) (lf 8855337969871575646252) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161129118) (lf 1112518862949941308) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023726687) (lf 990900775847247886) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1859747) (lf 1035944475614822484) (lf 1859747) (lf 1859747)) (node (lf 1630279) (lf 9371954905720602493000) (lf 1630279) (lf 1630279)) (node (lf 7584145481) (lf 122052099031048) (lf 7584145481) (lf 7584145481)) (node (lf 3383707) (lf 8781650059574266019860) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3342667) (lf 7231970443788607258660) (lf 4630618117)) (node (lf 1433769) (lf 8412490002516081475612) (lf 1433769) (lf 1433769)) (node (lf 121510330785989) (lf 98417296834572) (lf 121510330785989) (lf 121510330785989)) (node (lf 7584211053) (lf 693635708220506124) (lf 7584211053) (lf 7584211053))) (node (node (lf 6641530511650192507012) (lf 1008913529116033048) (lf 8781713137456840015942) (lf 6641530511650192507012)) (node (lf 8120639513) (lf 8486367057400671240232) (lf 8120639513) (lf 8120639513)) (node (lf 9224371956933029675162) (lf 98416625713178) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114361) (lf 693635708220506126) (lf 16712114361) (lf 16712114361))) (node (node (lf 85837127663781805736280076) (lf 1080971124630487086) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4362592303) (lf 8265006135112823734324) (lf 4362592303) (lf 4362592303)) (node (lf 17248821469) (lf 1062957276212330564) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841393) (lf 6051225691885624573972) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 125906229469349) (lf 1135030264486920288) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528713) (lf 8855473106447699329120) (lf 4899528713) (lf 4899528713)) (node (lf 13282160192310947151912) (lf 738675003700232200) (lf 13282160192310947151912) (lf 13282160192310947151912)) (node (lf 3293455) (lf 8117306067439661121562) (lf 3293455) (lf 3293455)))) (node (node (node (lf 40134926082057) (lf 3211615) (lf 8707854084876131860516) (lf 40134926082057)) (node (lf 417827) (lf 9150449837458353291292) (lf 417827) (lf 417827)) (node (lf 12618104422856248672326) (lf 140754065293324) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1007699) (lf 999883785980035084) (lf 1007699) (lf 1007699))) (node (node (lf 1253401) (lf 1035935127148740636) (lf 1253401) (lf 1253401)) (node (lf 16845873339) (lf 8855446054063609479208) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218715) (lf 135802974158880) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846119099) (lf 1062934181702746126) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165839) (lf 878307492936286266) (lf 52229017165839) (lf 52229017165839)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 130307497681061) (lf 1112519964609069148) (lf 130307497681061) (lf 130307497681061)) (node (lf 70926621089857) (lf 1071938082556870676) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 15503515811) (lf 1144052856904466556) (lf 15503515811) (lf 15503515811)) (node (lf 1925339) (lf 135805658841139) (lf 1925339) (lf 1925339)) (node (lf 68727060930667) (lf 130849265942536) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178785) (lf 9445615755937240875034) (lf 3178785) (lf 3178785)))) (node (node (node (lf 43433863667727) (lf 3285391) (lf 9445624781828193304636) (lf 43433863667727)) (node (lf 134702859460757) (lf 9371954881531346681884) (lf 134702859460757) (lf 134702859460757)) (node (lf 16711868617) (lf 120954265763854) (lf 16711868617) (lf 16711868617)) (node (lf 8389599349) (lf 999889283538255884) (lf 8389599349) (lf 8389599349))) (node (node (lf 85232590831888008332066826) (lf 1080971123556745246) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738221977645) (lf 7379508371979579588652) (lf 35738221977645) (lf 35738221977645)) (node (lf 52232909938719) (lf 882795694904606756) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224719085) (lf 1062939679260966926) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 53328528793625) (lf 1116999922857476160) (lf 53328528793625) (lf 53328528793625)) (node (lf 1614019) (lf 8855464081656258527296) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 103358119641096) (lf 7449927719) (lf 7449927719)) (node (lf 141304224555201) (lf 7305793440084505690132) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 128654538801314) (lf 8412526029114077249560) (lf 128654538801314) (lf 128654538801314)) (node (lf 16174932169) (lf 98417296834568) (lf 16174932169) (lf 16174932169)) (node (lf 139104396091621) (lf 990899676335603720) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473719) (lf 891802890870751264) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 286725) (lf 3440955) (lf 882808885621522464) (lf 286725)) (node (lf 33538124849165) (lf 9371846792941266337816) (lf 33538124849165) (lf 33538124849165)) (node (lf 16175079625) (lf 108856349188104) (lf 16175079625) (lf 16175079625)) (node (lf 1080994218402152620) (lf 990900775847247880) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 81605370723245044522893318) (lf 3391859) (lf 8707863105269526151228) (lf 81605370723245044522893318)) (node (lf 9002839869819446395028) (lf 9371981903129110954012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16711852233) (lf 135805524606990) (lf 16711852233) (lf 16711852233)) (node (lf 8389566549) (lf 891816085010481164) (lf 8389566549) (lf 8389566549))) (node (node (lf 837756402579759250) (lf 878300894658461736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723839311901) (lf 8264979109117012951084) (lf 68723839311901) (lf 68723839311901)) (node (lf 105785658228184424664121374) (lf 1062939679261089828) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224522429) (lf 990895278289027086) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 53330676293657) (lf 1008916274136809483) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042054213) (lf 9372026958916594040896) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143297191) (lf 129749619933192) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171569856) (lf 9445615752638705991700) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1335443) (lf 3342661) (lf 1071965570347876384) (lf 1335443)) (node (lf 61027123585039) (lf 9297870667660967264284) (lf 61027123585039) (lf 61027123585039)) (node (lf 51132995624981) (lf 140754065293320) (lf 51132995624981) (lf 51132995624981)) (node (lf 140203907735787) (lf 84664140283916) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83417800140907063963435012) (lf 3359103) (lf 8781650085962545086532) (lf 83417800140907063963435012)) (node (lf 2023591) (lf 8264916056523206393896) (lf 2023591) (lf 2023591)) (node (lf 6241869851) (lf 1112497969544347668) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 1153030364848504844) (lf 991351) (lf 991351))) (node (node (lf 18143888187405) (lf 1008913530458210348) (lf 18143888187405) (lf 18143888187405)) (node (lf 103915996946589) (lf 9371954890327439704108) (lf 103915996946589) (lf 103915996946589)) (node (lf 53332690051105) (lf 1153024867290767420) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304358887647) (lf 999920069864292366) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 55528894308389) (lf 1008923977362178134) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821732469624815622) (lf 8855473093253559795784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121098341) (lf 81366008102920) (lf 8121098341) (lf 8121098341)) (node (lf 3326217) (lf 738675003700281370) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3359063) (lf 9445579732637779984420) (lf 13221666949)) (node (lf 16174653609) (lf 8264952078723155656732) (lf 16174653609) (lf 16174653609)) (node (lf 14832803989) (lf 135802974158860) (lf 14832803989) (lf 14832803989)) (node (lf 16175194349) (lf 891794094777597964) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957885309060) (lf 1135014318682636312) (lf 9445732885811436437596) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 8265042157312772997160) (lf 12953526425) (lf 12953526425)) (node (lf 51133398294557) (lf 1112496870435356698) (lf 51133398294557) (lf 51133398294557)) (node (lf 8389615723) (lf 891794094777597966) (lf 8389615723) (lf 8389615723))) (node (node (lf 103364630364308) (lf 878307492533633076) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228243487) (lf 8855337974269622157364) (lf 4228243487) (lf 4228243487)) (node (lf 15772475619) (lf 1153029268759904324) (lf 15772475619) (lf 15772475619)) (node (lf 70927023808577) (lf 8191048004439824875540) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8412526040113757855906) (lf 1135032463510175844) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1646789) (lf 9372063005305799114848) (lf 1646789) (lf 1646789)) (node (lf 7449960547) (lf 999883785980035080) (lf 7449960547) (lf 7449960547)) (node (lf 3277077) (lf 7305757414586021543962) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740205152083657170950) (lf 3514795) (lf 9445795905419894161444) (lf 9740205152083657170950)) (node (lf 1466515) (lf 8486403079600620503068) (lf 1466515) (lf 1466515)) (node (lf 14430134471) (lf 3422814222) (lf 14430134471) (lf 14430134471)) (node (lf 2007219) (lf 103358119804940) (lf 2007219) (lf 2007219))) (node (node (lf 31338296188937) (lf 878297595452440606) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548349) (lf 8855464068462118993960) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 122053777408032) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889492541) (lf 108856349032462) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606218076311) (lf 1035935129162006586) (lf 122606218076311) (lf 122606218076311)) (node (lf 96718788228421268288241696) (lf 8486403099391829803072) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 134705543946405) (lf 1153057309192093790) (lf 134705543946405) (lf 134705543946405)) (node (lf 141304359002337) (lf 8117306064141126238228) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 2751782921) (lf 8264843990133075312664) (lf 2751782921) (lf 2751782921)) (node (lf 5302181903) (lf 16576004104) (lf 5302181903) (lf 5302181903)) (node (lf 62129722662957) (lf 990882084149297160) (lf 62129722662957) (lf 62129722662957)) (node (lf 3227941) (lf 8191345245313766752282) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3326269) (lf 1062952873400696864) (lf 286727)) (node (lf 1417381) (lf 8855473066865280729112) (lf 1417381) (lf 1417381)) (node (lf 131956429406408) (lf 120958292295688) (lf 131956429406408) (lf 131956429406408)) (node (lf 1957999) (lf 1153030364848504840) (lf 1957999) (lf 1957999))) (node (node (lf 82814444134824463330082835) (lf 3375481) (lf 9445795918614033694780) (lf 82814444134824463330082835)) (node (lf 1515699) (lf 7084360459103108497438) (lf 1515699) (lf 1515699)) (node (lf 15101141145) (lf 806229005626982420) (lf 15101141145) (lf 15101141145)) (node (lf 7852433461) (lf 1071960072789655564) (lf 7852433461) (lf 7852433461))) (node (node (lf 981886983952621714) (lf 963877533915988008) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 95509714830349899516968988) (lf 8265006130714777223212) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123710025162911) (lf 1112496872717058108) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104127525053) (lf 1153024867290284046) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10625756967207516209176) (lf 1080973874818842696) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 97926681115941660810297348) (lf 9371900862525073948744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720617126) (lf 84664140283912) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162371) (lf 8781541973183208931348) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3293511) (lf 1071977664975962144) (lf 1089541)) (node (lf 1958063) (lf 8486258964412544385052) (lf 1958063) (lf 1958063)) (node (lf 64327135043605) (lf 135799618306060) (lf 64327135043605) (lf 64327135043605)) (node (lf 140203907735727) (lf 107756703039500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 83418980840616371656237060) (lf 116561319460875) (lf 9445804930211334963268) (lf 83418980840616371656237060)) (node (lf 3825639465) (lf 9371720700947792756776) (lf 3825639465) (lf 3825639465)) (node (lf 16846135515) (lf 1062930883168067604) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 1153042459476590604) (lf 2040055) (lf 2040055))) (node (node (lf 51129505521677) (lf 1116999921515298860) (lf 51129505521677) (lf 51129505521677)) (node (lf 9298023808194401697964) (lf 8855473077860397006892) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101321437) (lf 1112497972765573188) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099734106334) (lf 1062971565098647566) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 88255274378863047984037892) (lf 1135024766928781398) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 9372026963314640552008) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8120999977) (lf 891794094777597960) (lf 8120999977) (lf 8120999977)) (node (lf 3260685) (lf 990876586591125530) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1006706695) (lf 3178845) (lf 8707745998485074772004) (lf 1006706695)) (node (lf 1581225) (lf 9150422815860589019164) (lf 1581225) (lf 1581225)) (node (lf 134705007206597) (lf 135804584968204) (lf 134705007206597) (lf 134705007206597)) (node (lf 1974511) (lf 1071938082556772364) (lf 1974511) (lf 1974511))) (node (node (lf 10268893331) (lf 878300893853155356) (lf 9445804944504986124382) (lf 10268893331)) (node (lf 16711622809) (lf 9150485872852442087464) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 1071941381091909658) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980599019) (lf 1071938082556772366) (lf 16980599019) (lf 16980599019))) (node (node (lf 120958896808084) (lf 1008913530995081268) (lf 120958896808084) (lf 120958896808084)) (node (lf 17114341567) (lf 9150593965840568942644) (lf 17114341567) (lf 17114341567)) (node (lf 6778806341) (lf 1112519963132674118) (lf 6778806341) (lf 6778806341)) (node (lf 70926889590897) (lf 738671705165398036) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8412526040113757855876) (lf 1135033563021803622) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 876635) (lf 9150666049822886068324) (lf 876635) (lf 876635)) (node (lf 1941739) (lf 90162369658888) (lf 1941739) (lf 1941739)) (node (lf 3522841) (lf 8781496940485470027802) (lf 3522841) (lf 3522841)))) (node (node (node (lf 221195) (lf 3195245) (lf 8707746011679214305340) (lf 221195)) (node (lf 64325524299797) (lf 8265096193911231774748) (lf 64325524299797) (lf 64325524299797)) (node (lf 14430036119) (lf 103366105989134) (lf 14430036119) (lf 14430036119)) (node (lf 2056403) (lf 122052099178508) (lf 2056403) (lf 2056403))) (node (node (lf 10268893333) (lf 878307491057238046) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311931) (lf 9371981909726180720680) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 130853897093152) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 130849265942542) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552459926) (lf 900827140743299136) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17248559295) (lf 8265096213702441074752) (lf 17248559295) (lf 17248559295)) (node (lf 1099004218327990436) (lf 1153052358504087662) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 141304358969537) (lf 7231970434992514236436) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11342766245) (lf 6641584554839210524696) (lf 11342766245) (lf 11342766245)) (node (lf 1695943) (lf 84665818103816) (lf 1695943) (lf 1695943)) (node (lf 13429734148749317144620) (lf 891816085010481160) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3375413) (lf 8781650062872800903194) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440961) (lf 990899676335603744) (lf 77978150488493595035746308)) (node (lf 15906218149) (lf 6420178592157042720796) (lf 15906218149) (lf 15906218149)) (node (lf 6107619411) (lf 135804584968200) (lf 6107619411) (lf 6107619411)) (node (lf 69826572574767) (lf 1153042459476590600) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10403111059) (lf 3506553) (lf 8707755023276515573828) (lf 10403111059)) (node (lf 2023609) (lf 9150449838557864919070) (lf 2023609) (lf 2023609)) (node (lf 1008923978503880856) (lf 135799618404372) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16712114389) (lf 999906875724562444) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537319477275) (lf 1080971124227833896) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665309) (lf 9371810775139363586092) (lf 103916399665309) (lf 103916399665309)) (node (lf 9371954918371161194702) (lf 1112510066856788028) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872513899808129212) (lf 1062957271447273486) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1351843) (lf 963886881576763476) (lf 1351843) (lf 1351843)) (node (lf 954873085387358340) (lf 8855446071655795523656) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6913040457) (lf 107756703039496) (lf 6913040457) (lf 6913040457)) (node (lf 3318163) (lf 8781641052375011262484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3244363) (lf 1071986461069115424) (lf 4630585349)) (node (lf 1433773) (lf 6862963500321660567580) (lf 1433773) (lf 1433773)) (node (lf 14832804051) (lf 12012748812) (lf 14832804051) (lf 14832804051)) (node (lf 9372026984762365821102) (lf 129749619949580) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117108525703317) (lf 878307490654584856) (lf 8707863110767084290118) (lf 117108525703317)) (node (lf 4362543129) (lf 8855247895680004816936) (lf 4362543129) (lf 4362543129)) (node (lf 14967070875) (lf 1071955127537877012) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 1071986461069115404) (lf 2039929) (lf 2039929))) (node (node (lf 51131384569877) (lf 954870335063883822) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808193998979228) (lf 7084387492795500675124) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 17248821471) (lf 999906881429028932) (lf 17248821471) (lf 17248821471)) (node (lf 9408965512754617893054) (lf 1153051255569743886) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 99517145063587) (lf 1080987063388209219) (lf 99517145063587) (lf 99517145063587)) (node (lf 1646665) (lf 8855473099850629562452) (lf 1646665) (lf 1646665)) (node (lf 7583899689) (lf 1071938082556772360) (lf 7583899689) (lf 7583899689)) (node (lf 3211535) (lf 1153006175592382490) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 8781541981979301953572) (lf 13355901063)) (node (lf 1466419) (lf 8412580074508629049372) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 130853897093132) (lf 1761367) (lf 1761367)) (node (lf 2105585) (lf 882790193923571724) (lf 2105585) (lf 2105585))) (node (node (lf 10671546515) (lf 954870333855924252) (lf 10671546515) (lf 10671546515)) (node (lf 12819341499) (lf 8486466136592473571368) (lf 12819341499) (lf 12819341499)) (node (lf 12839492374438441861148) (lf 107764152565792) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114816731) (lf 846761396367736846) (lf 17114816731) (lf 17114816731))) (node (node (lf 18144022421519) (lf 1116999922052169780) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819226783) (lf 9150666023434607001652) (lf 12819226783) (lf 12819226783)) (node (lf 6778560549) (lf 1112511168515915868) (lf 6778560549) (lf 6778560549)) (node (lf 70926889525313) (lf 990873288056242196) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 11342766243) (lf 1144046259834699888) (lf 11342766243) (lf 11342766243)) (node (lf 1925327) (lf 9298276037806919712880) (lf 1925327) (lf 1925327)) (node (lf 1925347) (lf 120952453333000) (lf 1925347) (lf 1925347)) (node (lf 3326235) (lf 8191237158922709663770) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1206988891270258698) (lf 3342701) (lf 8191246184813662093372) (lf 1206988891270258698)) (node (lf 103916265447589) (lf 8486511165991677591580) (lf 103916265447589) (lf 103916265447589)) (node (lf 16711868629) (lf 135802974158862) (lf 16711868629) (lf 16711868629)) (node (lf 1728691) (lf 882795691481792524) (lf 1728691) (lf 1728691))) (node (node (lf 32437673631771) (lf 1008913529518686238) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064438813) (lf 9372080988917983051816) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825498701911) (lf 140746079264800) (lf 69825498701911) (lf 69825498701911)) (node (lf 139105067180253) (lf 891802890870751246) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 35736342749213) (lf 1026927930309902400) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 9150593972437638709312) (lf 1597507) (lf 1597507)) (node (lf 7449927779) (lf 84664140267528) (lf 7449927779) (lf 7449927779)) (node (lf 141304224751841) (lf 8707709960891962720276) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 12550791331) (lf 9150341748868272947224) (lf 12550791331) (lf 12550791331)) (node (lf 16040714439) (lf 12012748808) (lf 16040714439) (lf 16040714439)) (node (lf 132507057873125) (lf 1071960072789655560) (lf 132507057873125) (lf 132507057873125)) (node (lf 3359031) (lf 9445804907121590779930) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1153029265336860704) (lf 1597573)) (node (lf 15906349229) (lf 8264852999531353325596) (lf 15906349229) (lf 15906349229)) (node (lf 14698602707) (lf 130849266098184) (lf 14698602707) (lf 14698602707)) (node (lf 110621361578709332567834702) (lf 1071986461069115400) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 29139004497941) (lf 3375485) (lf 8707854102468317904964) (lf 29139004497941)) (node (lf 1564839) (lf 9371954882630858309662) (lf 1564839) (lf 1564839)) (node (lf 1794139) (lf 846758097833058324) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 990900775847247884) (lf 16980549813) (lf 16980549813))) (node (node (lf 51129237069845) (lf 878300894926897196) (lf 51129237069845) (lf 51129237069845)) (node (lf 139100906021021) (lf 9371846803936382615596) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918370892693662) (lf 1071960072789655603) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 999907975236206606) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 1080980471888609364) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 8486529204579442917448) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584145449) (lf 129749619949576) (lf 7584145449) (lf 7584145449)) (node (lf 3178761) (lf 9445732846229017837588) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3375445) (lf 7305757420083579682852) (lf 2483200005)) (node (lf 16174669993) (lf 9150359765465805717532) (lf 16174669993) (lf 16174669993)) (node (lf 121510330785941) (lf 135802302988300) (lf 121510330785941) (lf 121510330785941)) (node (lf 70926084202605) (lf 81366008102924) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822122132367603810436) (lf 1026927927625547800) (lf 9445795924111591833670) (lf 7822122132367603810436)) (node (lf 12953526453) (lf 8855301938875533361192) (lf 12953526453) (lf 12953526453)) (node (lf 1810525) (lf 135800021057562) (lf 1810525) (lf 1810525)) (node (lf 17249018041) (lf 81366008102926) (lf 17249018041) (lf 17249018041))) (node (node (lf 103914386186389) (lf 1116999921649516590) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592287) (lf 8486367063997741006900) (lf 4362592287) (lf 4362592287)) (node (lf 2105569) (lf 1112518863486812228) (lf 2105569) (lf 2105569)) (node (lf 70927023841377) (lf 6936669407425293664276) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905424130181) (lf 1144037463741677664) (lf 125905424130181) (lf 125905424130181)) (node (lf 4899512329) (lf 9150666047623862812768) (lf 4899512329) (lf 4899512329)) (node (lf 13282196226605658472488) (lf 846761396367736840) (lf 13282196226605658472488) (lf 13282196226605658472488)) (node (lf 3326223) (lf 8191093043734633545754) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9740061028098481635332) (lf 3277151) (lf 8781641061171104284708) (lf 9740061028098481635332)) (node (lf 417811) (lf 9371810766343270563868) (lf 417811) (lf 417811)) (node (lf 12618104422856248672278) (lf 81367283171342) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 111830139851395718072385586) (lf 1062934181702746124) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13745439023113) (lf 1080971123422527516) (lf 13745439023113) (lf 13745439023113)) (node (lf 138001394393243) (lf 9150593959243499175976) (lf 138001394393243) (lf 138001394393243)) (node (lf 121510733455517) (lf 120952453488672) (lf 121510733455517) (lf 121510733455517)) (node (lf 9372081034554964132026) (lf 1071941381091704846) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 17044242358287) (lf 900827140340645946) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862567457) (lf 9150449853951027707962) (lf 70922862567457) (lf 70922862567457)) (node (lf 125909316706469) (lf 1112518865231642718) (lf 125909316706469) (lf 125909316706469)) (node (lf 70926620958785) (lf 1153002877057499156) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15503581351) (lf 5829873772398985314328) (lf 15503581351) (lf 15503581351)) (node (lf 128657491869890) (lf 12012584968) (lf 128657491869890) (lf 128657491869890)) (node (lf 68726792478821) (lf 140746078552072) (lf 68726792478821) (lf 68726792478821)) (node (lf 3211553) (lf 8117459189826991996954) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9961448981879698046982) (lf 3309935) (lf 8191345264005464424508) (lf 9961448981879698046982)) (node (lf 134702322458773) (lf 8855464061865049227292) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430052505) (lf 135804450734094) (lf 14430052505) (lf 14430052505)) (node (lf 8121131109) (lf 1062939679260966924) (lf 8121131109) (lf 8121131109))) (node (node (lf 85232590957989897477251082) (lf 1116999920575774750) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738221977629) (lf 8264952087519248678956) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364451359) (lf 1112496871106445348) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719069) (lf 1071946878649925646) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53330676293663) (lf 1135014321366990912) (lf 53330676293663) (lf 53330676293663)) (node (lf 1630403) (lf 9150611986836148224064) (lf 1630403) (lf 1630403)) (node (lf 6912794663) (lf 107756703023112) (lf 6912794663) (lf 6912794663)) (node (lf 141303956250817) (lf 8117450179329202356244) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 128655344124076) (lf 9150395792063801491480) (lf 128655344124076) (lf 128655344124076)) (node (lf 1695945) (lf 103366105989128) (lf 1695945) (lf 1695945)) (node (lf 132507057823917) (lf 999906875724562440) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506487) (lf 990882084149297184) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 548869) (lf 3506491) (lf 891816085010481184) (lf 548869)) (node (lf 59927477723173) (lf 9150593950447406153752) (lf 59927477723173) (lf 59927477723173)) (node (lf 1843401) (lf 108863664209928) (lf 1843401) (lf 1843401)) (node (lf 1135039063399415980) (lf 999907975236206600) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 1204243) (lf 3539315) (lf 8781650081564498575420) (lf 1204243)) (node (lf 9002857884217955877012) (lf 9150666010240467468316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295834777) (lf 130853897093134) (lf 14295834777) (lf 14295834777)) (node (lf 8389566517) (lf 990895278289027084) (lf 8389566517) (lf 8389566517))) (node (node (lf 981871590655615122) (lf 878307491728326696) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 33538661785629) (lf 9150422824656682041388) (lf 33538661785629) (lf 33538661785629)) (node (lf 105785658228184424395685918) (lf 1071946878650048548) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 139104664527069) (lf 999902477677985806) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10625612834976808796184) (lf 1008916280780783688) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 11953940565910847266882) (lf 9372062987713613070400) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1108016365720846534) (lf 130849265778696) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 9482770506746634698944) (lf 8117459186528457113620) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1597587) (lf 3162439) (lf 1153030364848504864) (lf 1597587)) (node (lf 1360121175480778766) (lf 9371657643955939688476) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 64327672045637) (lf 12012601356) (lf 64327672045637) (lf 64327672045637)) (node (lf 140203907735783) (lf 2147598348) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 83418980732527781374738436) (lf 3383707) (lf 9445732872617296904260) (lf 83418980732527781374738436)) (node (lf 2023575) (lf 8486276985408123666472) (lf 2023575) (lf 2023575)) (node (lf 6376087579) (lf 990873288056397844) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 999920069864292364) (lf 1040503) (lf 1040503))) (node (node (lf 33537319477269) (lf 1026927928967725100) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100905971885) (lf 8486529189186280128556) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329633) (lf 1153057306910392380) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304358887615) (lf 1062970465587003406) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 55528894341157) (lf 1026938375871692886) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 9150620998433449492552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584129097) (lf 738671705165299720) (lf 7584129097) (lf 7584129097)) (node (lf 3178765) (lf 846761396367786010) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221798021) (lf 3408215) (lf 7305793448880598712356) (lf 13221798021)) (node (lf 1581229) (lf 8855247889082935050268) (lf 1581229) (lf 1581229)) (node (lf 16443416773) (lf 120958292295692) (lf 16443416773) (lf 16443416773)) (node (lf 16175194349) (lf 990873288056143884) (lf 16175194349) (lf 16175194349))) (node (node (lf 2080579607) (lf 878288799225069596) (lf 8781713149551467921500) (lf 2080579607)) (node (lf 16711688377) (lf 8412616109902717845544) (lf 16711688377) (lf 16711688377)) (node (lf 68725718605853) (lf 1112510064575086618) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 990873288056143886) (lf 8389615675) (lf 8389615675))) (node (node (lf 120956816408724) (lf 900827139937992756) (lf 120956816408724) (lf 120956816408724)) (node (lf 8523341855) (lf 9371846808334429126708) (lf 8523341855) (lf 8523341855)) (node (lf 15504007331) (lf 1153057307447263300) (lf 15504007331) (lf 15504007331)) (node (lf 70927023743073) (lf 8707556838504631844884) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 8412490009117514285188) (lf 1144039662764933220) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 745551) (lf 9372081019704308629600) (lf 745551) (lf 745551)) (node (lf 16040960235) (lf 1062934181702746120) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 8117414153830718210074) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152083657170948) (lf 3539297) (lf 7305793462074738245692) (lf 9740205152083657170948)) (node (lf 1482805) (lf 8855337961075482624028) (lf 1482805) (lf 1482805)) (node (lf 14430134423) (lf 12012748814) (lf 14430134423) (lf 14430134423)) (node (lf 2056439) (lf 107756703186956) (lf 2056439) (lf 2056439))) (node (node (lf 10330428900450345598996) (lf 878300893987373086) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026805) (lf 9150611973642008690728) (lf 35738222026805) (lf 35738222026805)) (node (lf 139103053717661) (lf 129754385448992) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889361469) (lf 120952453333006) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 122608365592731) (lf 1080971125435793466) (lf 122608365592731) (lf 122608365592731)) (node (lf 11806492703664705601568) (lf 8855337980866691924032) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1099008066820260036) (lf 1071986461069115443) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304359002305) (lf 8191093040436098662420) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 31338833158153) (lf 8412417942723020161048) (lf 31338833158153) (lf 31338833158153)) (node (lf 7449862223) (lf 81367283171336) (lf 7449862223) (lf 7449862223)) (node (lf 68727060930605) (lf 999889283538255880) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309861) (lf 8707854079378573721626) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3350935) (lf 1071960072789655584) (lf 548871)) (node (lf 1548461) (lf 9150666008041444212760) (lf 1548461) (lf 1548461)) (node (lf 1728595) (lf 135804450734088) (lf 1728595) (lf 1728595)) (node (lf 69826572574827) (lf 999920069864292360) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10134659219) (lf 3408249) (lf 9445804925813288452156) (lf 10134659219)) (node (lf 1564857) (lf 7084387480700872769566) (lf 1564857) (lf 1564857)) (node (lf 16711950489) (lf 693635714461679636) (lf 16711950489) (lf 16711950489)) (node (lf 112434676557187076642734132) (lf 1153024867290284044) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1286173) (lf 1008913530189774888) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 8412580083304722071596) (lf 106115557187765) (lf 106115557187765)) (node (lf 123710025097375) (lf 891816085010481203) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345131228) (lf 891820483057057806) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1335331) (lf 1117002671837872200) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 9371909869724328706120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870067985174806694) (lf 2147598344) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195139) (lf 9445624759837960749076) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3342663) (lf 1062971565098647584) (lf 872488965)) (node (lf 16040452263) (lf 8855193845887406506012) (lf 16040452263) (lf 16040452263)) (node (lf 12544308438262509879364) (lf 98416625664012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773485287) (lf 108856348885004) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516339626131) (lf 878287699444989976) (lf 8191345269503022563398) (lf 99516339626131)) (node (lf 3825639449) (lf 7379508369780556333096) (lf 3825639449) (lf 3825639449)) (node (lf 14832853147) (lf 1062947928283119636) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 1062971565098647564) (lf 2089207) (lf 2089207))) (node (node (lf 51131384602653) (lf 1135014320024813612) (lf 51131384602653) (lf 51131384602653)) (node (lf 9298023808194401697948) (lf 9298194935630231552044) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101321437) (lf 990899676335603763) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099734106302) (lf 1071978764487606286) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414891845003001860) (lf 1144031966183538774) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 9372062992111659581512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778593321) (lf 990873288056143880) (lf 6778593321) (lf 6778593321)) (node (lf 3293453) (lf 999883785980084250) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764803079) (lf 3195229) (lf 9445615761434799013924) (lf 4764803079)) (node (lf 1974441) (lf 7379562406379015110684) (lf 1974441) (lf 1974441)) (node (lf 121510330671253) (lf 129754385448972) (lf 121510330671253) (lf 121510330671253)) (node (lf 17248952557) (lf 1153002877057400844) (lf 17248952557) (lf 17248952557))) (node (node (lf 10671562903) (lf 878304192388087836) (lf 9445804952201567518828) (lf 10671562903)) (node (lf 1531963) (lf 9371846801737359360040) (lf 1531963) (lf 1531963)) (node (lf 68725718556701) (lf 103358119960608) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 1153002877057400846) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302559) (lf 1026927929504596020) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 9298167918430513791028) (lf 12819325103) (lf 12819325103)) (node (lf 59930162520101) (lf 1153030368271532102) (lf 59930162520101) (lf 59930162520101)) (node (lf 70926889590881) (lf 846758097832902676) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 3154452519) (lf 1144040762276560998) (lf 3154452519) (lf 3154452519)) (node (lf 12175328519692063621130) (lf 9298240002412830916708) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16040943843) (lf 103358119804936) (lf 16040943843) (lf 16040943843)) (node (lf 3162395) (lf 9445579727140221845530) (lf 3162395) (lf 3162395)))) (node (node (node (lf 24740957888517) (lf 3244397) (lf 8781532987974186729532) (lf 24740957888517)) (node (lf 93091568025198314593337380) (lf 8265105201110486532124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 135802302988302) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056371) (lf 129749620097036) (lf 2056371) (lf 2056371))) (node (node (lf 12416393365) (lf 900827138461597726) (lf 12416393365) (lf 12416393365)) (node (lf 33539064504365) (lf 9150666016837537234984) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135028616763703452) (lf 130849870561312) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768237) (lf 140746078552078) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122058542669978) (lf 954870336271843392) (lf 122058542669978) (lf 122058542669978)) (node (lf 17248559293) (lf 8265105220901695832128) (lf 17248559293) (lf 17248559293)) (node (lf 9003074083391570215076) (lf 1153057310265835630) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 141304358904033) (lf 7305757411287486660628) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 12416524453) (lf 7379454317788934766616) (lf 12416524453) (lf 12416524453)) (node (lf 1827023) (lf 98416625664008) (lf 1827023) (lf 1827023)) (node (lf 13429788193594314407980) (lf 990895278289027080) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391797) (lf 9445732849527552720922) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 999906875724562464) (lf 1106053)) (node (lf 15906349229) (lf 6641539521041959993372) (lf 15906349229) (lf 15906349229)) (node (lf 14430150867) (lf 129749620252680) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833839) (lf 1062971565098647560) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14161240211) (lf 3539321) (lf 8781541999571487998020) (lf 14161240211)) (node (lf 1564851) (lf 9298023791147809767454) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227672) (lf 738671706172063764) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114357) (lf 1062957271447273484) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129505521691) (lf 1116999921246863400) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021045) (lf 8412616112101741101100) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265145767599913156766) (lf 999902483382517820) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 1071964470836232206) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15235063971) (lf 1008922877850550356) (lf 15235063971) (lf 15235063971)) (node (lf 1026930679425286276) (lf 9150593976835685220424) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6913040425) (lf 108856348885000) (lf 6913040425) (lf 6913040425)) (node (lf 3326211) (lf 9445723839029763080212) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1153051255569743904) (lf 1409392645)) (node (lf 16174669997) (lf 7084324429206577840156) (lf 16174669997) (lf 16174669997)) (node (lf 14295916741) (lf 7986216972) (lf 14295916741) (lf 14295916741)) (node (lf 9372022478413690945710) (lf 130849265795084) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 900827138058944536) (lf 8781650087062056714310) (lf 117110136316053)) (node (lf 8120705081) (lf 7379562412976084877352) (lf 8120705081) (lf 8120705081)) (node (lf 14698569883) (lf 1112519959777230868) (lf 14698569883) (lf 14698569883)) (node (lf 13872528070710259515448) (lf 1153051255569743884) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 1008913530592428078) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 8264979113515059462196) (lf 1564735) (lf 1564735)) (node (lf 1843421) (lf 999906877402497092) (lf 1843421) (lf 1843421)) (node (lf 2105473) (lf 1153052355081388046) (lf 2105473) (lf 2105473))) (node (node (lf 99517413531813) (lf 1080987068958376032) (lf 99517413531813) (lf 99517413531813)) (node (lf 4899528773) (lf 8855473100950141190230) (lf 4899528773) (lf 4899528773)) (node (lf 8120770601) (lf 1153002877057400840) (lf 8120770601) (lf 8120770601)) (node (lf 3244303) (lf 7231862351899992031258) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 9445624768634053771300) (lf 13356032135)) (node (lf 434227) (lf 8486367050803601473564) (lf 434227) (lf 434227)) (node (lf 52232641470535) (lf 135805658841100) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007733) (lf 891797393312530444) (lf 1007733) (lf 1007733))) (node (node (lf 10671546503) (lf 1008913529384468508) (lf 10671546503) (lf 10671546503)) (node (lf 105016045559963) (lf 8855401018067335692328) (lf 105016045559963) (lf 105016045559963)) (node (lf 12839492372788973043740) (lf 108856349188128) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 17114816699) (lf 882790193923571726) (lf 17114816699) (lf 17114816699))) (node (node (lf 52229017165847) (lf 1135014320561684532) (lf 52229017165847) (lf 52229017165847)) (node (lf 17114325167) (lf 9372026952319524274228) (lf 17114325167) (lf 17114325167)) (node (lf 59930162274341) (lf 1071977664975962163) (lf 59930162274341) (lf 59930162274341)) (node (lf 70926889394241) (lf 999880487445200916) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 11342766215) (lf 1135043458626453624) (lf 11342766215) (lf 11342766215)) (node (lf 1794243) (lf 9372063014101892137072) (lf 1794243) (lf 1794243)) (node (lf 2056427) (lf 122052099178504) (lf 2056427) (lf 2056427)) (node (lf 3490077) (lf 8707745992987516633114) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9887652997285959254020) (lf 3162479) (lf 8707755018878469062716) (lf 9887652997285959254020)) (node (lf 101716973625493) (lf 8855446047466539712540) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430150809) (lf 120952453488654) (lf 14430150809) (lf 14430150809)) (node (lf 9224480056518695862450) (lf 891802890870751244) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029859676187) (lf 1026927928028200990) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860077) (lf 6862999537914772619308) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690001951) (lf 846766893926080548) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180221) (lf 990882084149297166) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 53328528793629) (lf 1035935129564659776) (lf 53328528793629) (lf 53328528793629)) (node (lf 565315) (lf 9298167925027583557696) (lf 565315) (lf 565315)) (node (lf 6913024071) (lf 2147581960) (lf 6913024071) (lf 6913024071)) (node (lf 141304224751809) (lf 8781496937186935144468) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 15772115107) (lf 9150359763266782461976) (lf 15772115107) (lf 15772115107)) (node (lf 16040845519) (lf 16576151560) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091627) (lf 1153024867290284040) (lf 139104396091627) (lf 139104396091627)) (node (lf 3408183) (lf 846766893925957664) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3227973) (lf 990900775847247904) (lf 1204359)) (node (lf 130304812884133) (lf 8412426952121298173980) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698569875) (lf 130853897093128) (lf 14698569875) (lf 14698569875)) (node (lf 110620845065368920025317422) (lf 1153051255569743880) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 3391869) (lf 8781641078763290329156) (lf 46731190542357)) (node (lf 1564823) (lf 8855473070163815612446) (lf 1564823) (lf 1564823)) (node (lf 6376104027) (lf 1112492471986126868) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 999907975236206604) (lf 16443547861) (lf 16443547861))) (node (node (lf 33537051025421) (lf 878304193461829676) (lf 33537051025421) (lf 33537051025421)) (node (lf 106115557138589) (lf 8412724198492798189612) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 1112519962461585468) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 1062958370958917646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29139809902627) (lf 1117009268907638868) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768226848834) (lf 8855464086054305038408) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8121016393) (lf 130849265795080) (lf 8121016393) (lf 8121016393)) (node (lf 3211529) (lf 8781713109969049321492) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 8117414159328276348964) (lf 4630683653)) (node (lf 1581231) (lf 6862999529118679597084) (lf 1581231) (lf 1581231)) (node (lf 117112149942421) (lf 107764152565772) (lf 117112149942421) (lf 117112149942421)) (node (lf 8657969263) (lf 738671705165299724) (lf 8657969263) (lf 8657969263))) (node (node (lf 7822230220957885309074) (lf 1035935126880305176) (lf 9445804931310846591046) (lf 7822230220957885309074)) (node (lf 12416622761) (lf 9150449844055423057960) (lf 12416622761) (lf 12416622761)) (node (lf 53332555817045) (lf 738675004706947098) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153058410315284664) (lf 738671705165299726) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 121506572230805) (lf 1135014320159031342) (lf 121506572230805) (lf 121506572230805)) (node (lf 8523358271) (lf 9150449850652492824628) (lf 8523358271) (lf 8523358271)) (node (lf 6913040483) (lf 1071964470836232243) (lf 6913040483) (lf 6913040483)) (node (lf 70927023841345) (lf 7231817312605183361044) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 125906229502117) (lf 1035953271707844708) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 9298240000213807661152) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 882790193923571720) (lf 1925227) (lf 1925227)) (node (lf 3391763) (lf 8707601877799440515098) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9740205143286557491204) (lf 3318163) (lf 8707863092075386617892) (lf 9740205143286557491204)) (node (lf 1482931) (lf 7822320292945868685340) (lf 1482931) (lf 1482931)) (node (lf 12618104419007622332438) (lf 98416222961678) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056437) (lf 1071941381091704844) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 1116999920441557020) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819325083) (lf 9298167911833444024360) (lf 12819325083) (lf 12819325083)) (node (lf 139103053766813) (lf 120958292295712) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 90162369658894) (lf 2072701) (lf 2072701))) (node (node (lf 34636696870927) (lf 954870335869190202) (lf 34636696870927) (lf 34636696870927)) (node (lf 70922862534689) (lf 9371846811632964010042) (lf 70922862534689) (lf 70922862534689)) (node (lf 134706081079493) (lf 1071978764487606323) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926084087873) (lf 6936714443421567451156) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 15503515783) (lf 6198808653873847435288) (lf 15503515783) (lf 15503515783)) (node (lf 1695823) (lf 16575987720) (lf 1695823) (lf 1695823)) (node (lf 59930565189677) (lf 846766893925957640) (lf 59930565189677) (lf 59930565189677)) (node (lf 3244321) (lf 8191246166121964421146) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9961593097067773902854) (lf 3342703) (lf 8707854098070271393852) (lf 9961593097067773902854)) (node (lf 6936804533563976614036) (lf 9150611967044938924060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 15101239497) (lf 122057803939854) (lf 15101239497) (lf 15101239497)) (node (lf 8121131093) (lf 1071946878649925644) (lf 8121131093) (lf 8121131093))) (node (node (lf 85232590957988797898440714) (lf 1144001175226966046) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311925) (lf 8486313016404165951532) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 891802890870874148) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719037) (lf 1153011673150554126) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 35736342732825) (lf 1144021520621748288) (lf 35736342732825) (lf 35736342732825)) (node (lf 1728707) (lf 8855473088855513284672) (lf 1728707) (lf 1728707)) (node (lf 61029808365639) (lf 108856348868616) (lf 61029808365639) (lf 61029808365639)) (node (lf 141303956119745) (lf 8191237155624174780436) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 128655344107682) (lf 8265006119719660945432) (lf 128655344107682) (lf 128655344107682)) (node (lf 16175079631) (lf 135802302988296) (lf 16175079631) (lf 16175079631)) (node (lf 139104396091565) (lf 1062957271447273480) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522871) (lf 999889283538255904) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p40087 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488a3d2c80f0f49488e22a80db09290e561bd8441008e0e52910c5d3045a07ea90fc6e909a943fe02791b2839b0a2c32e90ff0fed07160e6801b0389487620c84baa43712ac33b52198fb6062a3ffc28b10321ffa3e8c89b0fa1485e01280c0a3af17548eb521586f60e52909d2111cca394c08b8e86a4234844089812d1f8d484680481211f4d483e3cf87a991361ea2689cd131a2a0aa2906c37f07b9482e298840ca4130dec0238396a40f41a43719070a1bf098486f520592e625fc3a1897a90a7214c43d8820a3771b948dd52038daa1cc257ac6e90bdd2bce8a3863495bf2bcc56f874315e947d627684eb0da21a6c8fa42e384c20d441715201a40204ac08a812f1cb14806900813702463942900ce6b023e3eb28ffc52909a91f3e13082e28f831f3c05388990f8147f62eb8676a3f706540ff51f98ba607f2442c8850cb947de01081c6a3eb10f48f9d1e50ced47c601d85510f2547be39486768f43102c2038b6680cf222c3d0806580ce000403251ed878a10328f5c7ad0fc206328f4c0ab0f87222c3e151e78f9e226440d51e5870217541ee51e38bae175433b51e18f9e22643ed51df8a7213b22e8c5d10b9e19da41fc2cf04011f263e4883ea3bb009c1ee51db81b602f28ecc4b50211475e0cd8200a3ab1c9431a51d3870219da8e8c19503f1473e0ca81c2a39b148c26a518d84ee03021e5c3cb078e46328e5c4b502191ec640787b0a393110427547e190f61f82427c89b109d471e2e98634a38b174c1ee51c381221c5a8ddc02f237547062e98200a37f12d408351bd805e01ca8ddc3c92351147e35986af0a3d46e635986af0a2946de14c86730b1146d635786bd229921a6434838aa36700bc03051b185b204228d7c553036146b6089919b0112461a3e9c87b0fa51bfe23485148de71bcc37f8676a3571af424c51a9a34201ca8d3c6e9041604dc2f790eb00e9469628e8854a3470994131802aa34343ac2f7519f8f1618b43c251838076460a8cec045089e0e528cdc069006e04940385199806e01dc439d0eb0bd9147642f88728a3314741e985188c570f541ed85168c4b18ac31283dca28f1abc1a991468e631abc398519784be02cc1608282907720ec1e7519591161e82436c89b10d90b4e12c80f505a5464e12c82d2a3230a4c1478168914f2044452c8a7114945268a483628d7f1ab416586bea31f129c0b080faa31b022407d518ba30201ca8c4c7b5103b226c40e518781f6461687787a6a30701c41c491818f62203c412517f9056222c3db517d814209c2400c8a7100145ee0908f3ea2f304846dc41d983b2162a8bbc29f01e145d67a88e4302263cfa8b9c6ad0d7d45063569140a2e311a428b516f886a19da8b6c6990bf61c3a8afc6ad059645023fcc3570c651f6634c915e82c7058c14587f90fb11fce09a8e588f331e643f9427184ae09c28b5c6af0d961cb28b4c8a1107d452e358914a91272054448c8931121459e34c8712a2c71a748b1428784be0a1a8b2c6cb0e21458e12f82bd050545860898f3ca2bf17ec388416f86b205a20b5c16b053e05ba8aec11d1ca1456e3d4889b0fb945662b3866b0e1d455e79e81211ee1205e3cc8816a2ab14dc27551538a6e13a23e5c8930f954546356869322960a4435f48838d5a1a5c16186be8f9322843e4479b8f36220c32e4845908a1f1a8a7c7ef0f914536148828f0e5e19ac2c4514b8a82162a8a4c8130fdf22843f751478dae1cc20f2c2ad04ae07a40f290fd04e51fd63cd87f50515451602d8dab076e36b28a1c0e721f70a2c87d87c6a2831a4435f513f825a3ce289ec6cb0ced0d864088360a27704840898f54a273047472a513784c21abc36b86768503097c140428584be0a1289ac6c705a309641684845914e2112899c6cb0e5d44c62e6912f832a07ea896c0a7225720843e2c87b0f891c5e257810684ff097c13f47158e2e197c38a51298cd615a287ac33b06d20a2c87d88108ae31ac40ed85470b1115ae2b586610ae12b065608ab90e862afa004c00f0012000424f8137079e01dc87a8830a24f2de45e0875b17894496147829d03e12f565c18bd50e7e2f5a891c091020d2c9634f856686e32c343a28b2486db0dc41b682a8a24311a41d64a11a2361544434c8230b761e563ca886890df21bc40fc88b103d118635584608fd70a2c3f587f991261fe21d7c37d075d16360ec858c93ef282c50885e913ed447e0ee85410b1144061dd9100a23b08b4319511b86ee154401a838a8f2701cc3d58793103e0e2a88cc5510bd9445e26a91158f5a444e43d8852a22300cc0f48060a21f17341ee510d833619da885c04106ee0e2c0d8910990461f9e42f87e6a20f19142e38604a20b12d41ee50e9807243a403941f783ee0f72881c6e90be101ce0348072a203013c030408180d6020287fc8a11109209e44c8826a1fb0a2c3f690fb914e1fd287cc49f0a0943de06f8188a1eb22643d350f380a60202870c3590d964382878c7a70f6722643d950ef91321f3a876c7d111361ed2875c87310be1eba874c1ad0fcb1eac44587e4a1cf132434286ec90c7219443150e58672096417482d0a1c7104422e50e18d5e14443b28730a1bf0d4c36b82e2a1bb0cf40be8368a1b707742c750d98b2216545d550d783b2162286ac47101a6126a869c0550765434615582e706c5) (ReplayFast.packedGroup 6 0x4cf604480a6a677056c03f533981be07a402e533788c6108299ac05307ca0544089933380fe43c40385241832a4902998c70708a213ba997c5c722094cb62b1929ea65707a48805329809a017a993c03b0aa24c969868070a647037c02f5321874645fc03f531f8a46134298ed181249d4c6e3e287ac911305844445319845207ea98bc3e902c2020a0dac091017606d4015531581761a8c05e5313888a02fa988c3e30af20e7a987c073261b46041c5530b8f6a1ea403953098b964c1e2e48676a60b02ec05e86a305014c0e30383dd0dbe127426b53018d420a1a97fc089023221da97ec19b0ad94bee32887010c0d4be61d182210ae618ca97bc69d0c114bd62e585c925314bce2d58a30a5e3152c1c552ef8ff6216a976c37b07b94a2e1f1928aa5d712e4170810aa5d30fa489d52e783c20182972c3bd25914b8e1088604a5730fa495c52e18126108296fc025038d4b762e3923ca5b70fac9438080a5b3158c90452d7a4560a0a96ac3a3018b45fc87940bf818a006405f52d3842a071a968c4ad095e1f3a967d20f23654b362e6821103f54b2e1018072a59300bc0f4928d248646ca95fc5610ab64afa963c6f50ced4b162fc83dca58712dc33b520d8e0e1bd490d920d0ced4b0602181c7004a02f295fd21b09da13ac37a916ea57b483c038529f8b8e086c94f52bb826610a444f52b982c201fa917c0470ac648ba958c397242a4ac41ee52b7876e4ad62aa838aa56710a41c452b18966156494c52af8f4e01da956c0470ac60e62955d0f100ed4aa63c58789254f1b2c39a52a586a61b5c39a52a3809e0ee4914c3e324514a862a08588a53f191c30247d38fa60f3a94ec54b0c094a6e1bb804f07721e5c4128388a53310dc223867681ff129407f5297893e134a94ac82525271ec403852918f4e01c2945c555076e4a2a947c82710354a362aa83bd07154a2e1c585791036209c1d15289a32a4402943c22122614a161a787ce8207040c25b84b9221a07fa941c8290f5201c2940c69b0e2549fe413879ca4cf499c93c527d807e1544927527b8e4a145293cc089023a03ea93bc6db05c549d606a927381ae00aa938c7b300fd49be3e987b900fd49b604480faa4d71ed4934c81d223517862ee84d68bbf10a401f85e10bbe135c429924ea4cf479c927510587ee4412932c4492429498e1108080a4c311a41d5483f831e20fa92fc3b90711497642684d2a4b708b431a52598b4e16a403048039006204a92bc49f1075064e0c9802aa4ab129407e4809901222aa929c133006e01da928c3cd09a915962ae85650ced493e214838ea49b1a4c2a08568a49721f430f5249a1de129407d80130fc548fe252808901fd48a62bc83a2a3eb21f441651f18ae61c6430e51ad805e01c28ccc045089e0e628c7c4a71111461e026807ea3070fd41d65171809601fa8a6c3bb00bd44ee0268080a243058443b90e3801601fa86cc0250175435602687a70f660202508c3f31421434641c842e942312a48b848a184c247d2434c37710d1227e0349182913701b48d6489980d246623c9c03b0f25222e35990d4911300dc8c3488786ee47c2442c3bd142122061bb922890ef01b48c74865823244ea42fc6af229921661f9912087130ddc1c4438d86ee0e321c7c377071d0e1e1bb838687170ddc1c5445b8d56116a22ec6ab08b9212635590e28d6f1a9435b445f8d56117a38fc6a70e3d1c76353871c874f0de41d340f980da03e207fc06d01fd03f603680fc873f0de41cf43a586f20e921d1c379074520662c990d881f701b407d408380d6020a137c25704dd09ce12b827280fb01ac03e408580d6021203fc06b00fd0e861bc83a0901f0ce4868407180d201c203ac06900e901de03480769013206440447cd90321f323cbc80f0f2d2036407880c8fab203c3ea47bd901e1ef23fdc89b0ff5005644d801490832194424483990ca21023ebc8650fad06464408190906f2284442408d9142023241ac8a1113d200e45088028d1f217c347480b90be202a3c8c88b0f2120ae445882a8fc722643f1478d91321e32419c89910ed20c644c88588d1f2224347465d910e19721e7c837079d1ff641a83ce8ff720cc1e747f790720f3a3f1c831079d0a2e3fe828a8f7f1fec145478f8fee0a2a0c8c7e3032102363df808c802b1e3c00a47978f2e00523c8c79100291e363c68014a44b0ddc1de8551006a4892879c3e500d643ca0ecc6b103b144ce3579132a23f1ac488f458d8d62163288dc3bd22350ece1be83b287570df41d550d386fa434a396c6af0e591cd635787348e5f1abc397442186fe1082399c6af0e650a0e12f82828b171ac42c550db8d62436a2c7c6b10b1d161e3588586a1af1ac486b45898d6216221d8c37d07610eb61be83ac8a930e042a4439386f60e4a1ccc37b07310e5e1bd839688e31acc23851b786f648fa334c669236d46761bd919ca48f1dcc8af5131842a44c243dc42309d5217643d885ca30f01a408c8089230e01da922c20d225d490e40e879ea48308340e3523f808e11342b28398a47b0fd41ee521b895a486a91dc1e12473152c0e35237841a070a91ac3f322e148ce1e984ea90fb217c43e5231841a0712917c37b08820e62310c71b0c4148b60cf80a4a457010c0e35229807608242ab8792a44f1b440ff5225871621bc2f652238846)) (q (ReplayFast.packedGroup 6 0x46548d98205001a06a2033c1e10e161c1c37e908d0d361a6406d8e1f294642aca4c83930f560ed403354a3a11a528c75b812b206d52960b09186a947387c01a80db293e1e7c3d494a180e23adaa4fc1e1293b0ef4032549b826201c2a4cca3723320e648328fa1005a3adc0989497840a01da584c75d0e862c2458e834d06e5525633f86b6a927138434d870ea92314441ac8732a91f523c77985511df5523e2aa85531e2951d62b28a37808e0e6251ac301060e0bd459a4a33946a2be451982e7146d2be651a82eb05e22be2566d475159a1664564547f8436503a57bc04d27d6018251aca3515ee0bf458140d1816e51fa066c0d1019a00aaa46c03500bd08c601d8072845f08bc11882a8a9171c1427854898ace521e10a856ca24343bc3d983e922415216321940ea90701340298d7ea64b00ec992548183d22b1a31bc6b10d5e18daa3fc6a3050951f6026807ca8f7110c90d465d8f321972a3cc1cf21e951de02983e5010951865c88ac50b522e52572cae528c12a062d08a80913b200444e54758b6616745d354738b3616c42da8aeaa8e300ec8c58388a8df0f6c1e9946d8d621abc318546b809a0182a34c11f00e9519e02a83aea8cb010c05d479386ee1e4aa31c059234521de876887695cb2b94a3185b50b4e2b9aa31cae515de16bc5e64ae58b6216dc2d58ae4a8c35184a318b9f0b5a2eaaa31c5a90b662e82a30cacb159a1694563545f8f4e01ca1d4c4710752126aa2ec3f10c921032938c04d24e21e9aa2dc14f0a2d516687180faa8af04cca1d911509a5515640e92b2a8a711d41d6545180a60e8a9c0c1112701513e16f82e10e5d513636882e2a89700ec9f654498e361412a23c7b110fd46868d08076a88b014c1d054438dd2135a93cc4a524f151062e681fea87f214c26b543d8712214c269543b806e04cc0385439809e0e82a1bc121286b00ec03845e186ee00ec214813300e21e9c3d587ad0fc6207c88985e1071d50ce048943185b2042aa17c273229e03a2a16c8830385219e0ee858881d703ac29587cd10cd50ae063817b01d51b3636686cf07b950a600b802103954f6601c855327b1509e2e992448ecb1b2c3b2870ea84b0d243e7431f863e0dcaa11c685056a0bfc8be54218d3a1b443e7828f069e44c4140541f8e7e0cfc1b2541d867a0d92a0dc6250e5d50661949196a82f031ca0ac0a101cd0b8e08082e2a827504c5668ac90b262b1aa09d4130b5a16845ce5413974e165c5d054118ea20adc35b889306c9503e2e38606a81b1b2c39851cd893e47329e3c06b02c2129c9e3807ea81712a41fb83dca813486c37a84e8a80f00e4a02c20900e5500e0008070a80301cc00692cea7c70de49f145bb8b761e5441653ff841a06541ed84af095a44bc94281fea7fb0d6439a53df8a724f7a9fdc6df09d14fe62df86df0c0d18ae1ea862b0a2a0d6439751dba32a476a9cbd39722454fde1ed8604a7eb0f6c27553f380624c8a9f8c43508864c229f7c02f27db04b4038527b87ee49ea9f5d2710f390f3e1e7911309a14c1e30586050d9a4c1a9f4c7910f554f9e0a7851aa7cb054403f53e3a45217049d8478f908e1172046c08d0f1d4f860279355805e4d529efc70109d14f762b1821b07324bd430253db805e4f662f693d7a1d601ca9eac4a50ff54f4e2cb9100a62b4c5433b53d187d2056c04153cf8f664eca9e6c4b502e14f2e2e38634a793206c8ed53c78f7a20ea9e2c03507ca0ee48c39189a3120e2a9d5c6a127554f0e07780bca497492c3fb41ad8716208c41287e70f4a06b40068060a7834bbc28153bf8da21f3a884d109035902be01580af03954ef63d28060a7774a3c1c553b98a8219da9c2c4b327094ede25984b127194ed60208557071d4ece02983e500fd4ec641587fca75f11b41d651db806a0e2402f842323b54d863cd9360a75b21843de933aa75706fc140444988924dea9d4c50308aa0eb29d3c4292566214c94b53a58dc614a426c53a1904220943e287a52742029a9d1c4ed09d61a6c3668676a743002c02f462f895211a429683b30c5e14529cfc08926b14e7636b83530e5d4e6e1de805ea733013401f932324864aca9cbc35102154ace01f92b2a72b175c94c539380ae16241d5539182b614949a2538f897212dc9c6c5590abe19da9c5c04f00620eec99193898f3a209c9145387a52e4cec3de8856a70b175c1ee538390fa1eea9c0c031009a4c8c3cf879d0fa21ecc1e5537f82a2461a9bec44126f70f0490a409b813606c29bcc05d04ce07840e153778a5a13a29bac7a923354dce34c8568a6e312a4887536f87ce1f8a9b6c2c1050544ae8958388a61b4c3403b536b870a25d29b4c43d26114d9e254852d09d54a5e2929296a6cb04fc048810aa6c71e7c3d491aca6c32274375535f80e21eac8ca932aa6bb1eac9adc81f22354d660a984a701f54d5e29c84e8a45b48b43c65355824a4af4991518d81de46329a9d30907b945a6208845d086245a44235351809a018402f804d07ca01fc0aa80e526760f9487983a100fe073c0ac817b0ffe212c22e88490942134a9a7c4a502a203ec8f08188a4df12940a8926f01f544162e89104a69b1b8c544534b81de03b4154534980860a0296ec37d25b94d1e0a7807ea68b4cec9a1c18926831f843dc533f80ae0aa299dc3e926750f2e0a883cb00fd) (q (ReplayFast.packedGroup 6 0x4fc8518fd7148e42546ff802f14aa036c24d83b5257a43fc99581e12946413252ac10f14ae2952523c3c3148d295e3d187e1030e054478a4a559bfe4254027802f22990e967ac919920310c1e1d280db02da043ca1a87ab232a00ec348870b0d321a6c383869d00ce14dc16283710dfa198c18380db021e50d43d687e109be0d742938187029e222c52a85170a3628f622a810f286a1e9c413847d08d21034326824b049e094489981c5051e28f41028de920a6418c1de931094ab3e64796813f02a23faa445c3fd07da0fbc4458492948b013c1dc805e947b2c3c5858b13070a1d64584840916210e960b6810f286a1eac8ca87a7104e00ec34886990d361c1c34e8537147a125c24d8455076a0f0c9928a451b660e947c54a3d821e50d43d591950f4e209c01d8497093611541da83c3264a15546f49053074b013c9e983a486e3043c8068f750a4e4664842906d1d1600eca1a87ab232a207c51e849706e211a482192b720ed28f606d8a3d1be529361f183a0947b0ef402f804d1e110dc624b94a308d2078483b91011be50b160b6853700ce1a74383869b0d321c2c34882c506e23dd48cc906d147a410c522ca510486528a51ece8b021e2ac424d43718d221c2c34c869b0e0e1a74033853702da0b141b88a3d048e090c5ba8b710b5a2ae251ec6910e161a6434d87070d3a019c29b816d058a0dc436f865f147a29145268e4b040a3da40e2824d049e2dd45b885a516e529360879199027e29445268a5514ae08fca1281f894af2cec0d38b7094ab009400d80c094a3010c90b81ca949b39f47df904d286a1eb43f0818b02a23bea522cb0d16462c7c12685ad154928f60878f592332406473794350f5e202c5228b0d061a2c7c12681c5154a06948004371821e0d747ac9199027e40647378a3d06e2291610290010086292251ec243049628f457283b526490dc61ad8afd16460dc417390df160928f6121824b2946400451e81a5169a1d6c5a54a3d95ba1d6c56d42c5821e036c1628a3d027e3d64725835d031a1f743d494351f0228dc1cc8f69005a525a51eca45147a036c162810f149a0d748178fb11cde50d452887a6949b043c52694350f4e1eb43f0818d205e3ec4528d1211dd529360878e6f1d5e39740c687db224238d2524c1950395291606d814523323a5c08782c520320d740c687dd0f5201c40178dfe947b036c162810f147a29140c687dd0fb61f7c3d487b3232a50d472e8d851c6a00d40a8804d230e017c1f283b51d42291e2348492948b043c73794350f564654737803b01b60c1a51ec0db021e0d74737803b286a1eac8ca83079bb23bac17ac04d27350b16087900d1eea466409f906d1d163f2ca1a87ad0fc206240a88f0882db14dc033869d0e0e1a6c34c86fd0e1612f491e84eb095212bc0b6919922ee0b1480690851f96149c52281131d150b1634e869b0d321a4432f8a3d058a291c1838a491676091ca128afd05ea2cda524c75b06022d2c1258afc860f197c33c82fd05e20c1c5248b6d16e22d641c29277228e2d8c5498b7908fa29445b74a49848e50945824a47969a0bf41838b75048e2c8a162c69d0d22197c1628a4714922cfc3af830116aa092c5804a49848e509458082f51671291e17e82f1060e291c1239425160d291e5ae9277228e2a545c3817709f240ba162c69d0cbe1d743a18759148e0bc418382c51492451c5ad824b160529265c2824b16290b16162942504a20d345b04a47948e0b14128834d16ad291e5a0940d228e0d6459a8a8d01ea05dc7d84a3d8d3a1a445228a3d14921d743ac8a4104a2291a51ec691149a1d7c3ae82fb150e092c51e4a4d8d221a6452a865f14ae296c1239425147a0bbc5264a578e861d642d6859314c2297452c8a570c4e45aa530c251049a28ba52aca7f0eba1d6452a825114f9291634e869b0d321a4433c8a7914e629b452282b1070a298423e8a6f082210c442187990aaa09ca8bbd06d2032428c7eb917706ba149c0a98a53143a0d2c1625499847e07ea91ec0bf09d605b67ac8f7506ba12a42578f991e8e149c08a815314a628741a5816d05260dca8eec37d247945de0958e96a2d314fc0e65065822650d2528c4ff019645a2527ca4f14a20e1452a42c5858a0dca7d0d1dd02152d261e0839293cf217c28a40678e161bf434c869b0e0e1a7403389e701b6423475b90370256387c017949900ee1eac8ca8f35009a017c1da8393077a42aa4f6c2c522ee0dca4f3c70b0e0e1bf484690370d361a744f680bf1f42049c03386990d22387c06f89df13ce16b44f449ed8e0e1bf4033870b211a1a7434c86910dbe043c27294a720ca27b47d0919921563adc020949900ee1eac40f89fb1c3d2ac61da89fd8aaa4c924fdc041251927b6846803d04d627b44fd82051d6d27ee087908d061a202c3d794a093db4234135903713da06145588b4d0b5a2d224f6c9ed13fa16b44fd54a780ce1a7434c9230a947010c0608025039152661018205038a4192033c70b0e0e1bf434e869b0d321a440339498a93f0f94a2254999c3e07848469499215600d4a4f879f0f52529c7d0949b1d6d527e0f0949f294652a47d080df206d52a605f84e50935528e01a83b529460182a53c0bf021e5282a51c04f078642f2a4cca3723320e64a4c839320ca3e8401687af0f560ed41358eb70fce) (ReplayFast.packedGroup 6 0x1a840dd8284a9670eec58654b18a964c92a57c5a926490d2e1a58372a95b0b0c14154ab85861a5c1404b2387ca2c8aa54c651294f1c0c30354a5843a181aa51c70d0c0d528600180faa8671c6422a8514a84b1a4c35f5063a0c6140aa0dc7bd10c150560968074a7d712bca1853d38e1619da9a4c4a907de4d229d4c11300e146c6257814123614e6e16c8104a71304f4a1953498a5e146a99fc3e9294943de09490f6a6470fcc93052f988d2295295ec2df03f14a4e029922886e344ec0e7804d00fe00bc02f80c7068a0dc293fc3d900550146028815500fd465e34b91969a7b4fac02f47a1881619348548dff1a7a42541dd8579233220bc3de804f07c6094432a86390806406478a938b230e4cec0a88f81029e428c7eb80910f4134f6120824b07da10246ff864d21521954855863920323c540268d3d16da428c91e837d08d221641d5805724ef2dbc2c44b6d87d6056c38d8b6d267534f61be90ab1a7634f42948527213a428c234885909520eac52a805700aa145c1ac885f05512da63a58b68a3ef005c8fb523d804215c41d7521780664caa8ccc3e3074545de41787bd010145362a08586a0c721843de807e9f4349fc0314b8183f22df6012810a96e312940a880fc96df15140fd47a1896a1e840864b6d8f761ee443e885d0a0a141c1e68b6388aa18742b983aa96c3043401281f88f4312d485582d9289e41b428d835d0f412d7602783bb271244025adc00b01f52d6613c81c296ab084c8974b4da22a01d22dec5610ab619da2dcc6b5110616f42dc81e10a9607125a0c6e90b82468259fc15b15ed2cee0ac918696730b640fe4b3789720b747d04b0d87ca2c3259ac21523f52c8e02987b3104e4be40404b1f894a045c07d4b15825e149424f921e962704ac03b4b1180760e22587c49f10621ecc292933b02b6012c9d44b0d904e1ecc029944500fe1154a2d4b0b8a6e1032584c3bd009a4b22583c19505b207fa1d1c04f07452c1636f85ea957f36d455f85371c9a2c141ef83c5081a00bc58380710f5e14745828639157e32d465b8441072a0e4c7b5854b16123e7c2fd85590abe486c2744b09879208242f64b07960a3d6c55f83df196a32dc08781131e9212bc97684eb087617549d1487b821e21ea582cf83160a3e346da8f5b160e3b3455883e91f352c1e1de803507be2afc29b83c3081a108c1c488250f62090412586531c9a3e7c0388881022604ac7b58f491eee0b648e84abf957e3e34582c3e51d992c0e1c4885309a12c06411851d0bd52afe55f8f9b07d23b3257ed0fd28452b7626a929310ad2afe1be83df08d20f0c42c83ab002e015c5588589157319c43308541072e114a558c3c314db0df442c805508d214c452bca47092a0b340784a4f812e108251ec653081927b61be83c110b1222e8c280708fbf0abca0a46fd81962122158c2b10d6d0e9602a933e874302fc048869705864d2405e42c9859203c20c3d1210f4d05b61f683ef08e1034e0b687070d361a6453680d3030e295c80c8e9714e63c520c3ca571bfd034e536816d0a6e019c34e87070d361a6437e870b0d22198c0698df31bb20e841d280db024e0d7401f8d851b3a526c3d387ad0f661f8499d8187031a385c445814f0952146c28b8a3d09d50e9606d8dd9024e0d7401f8d851b3a526c02987ad1c121f84523818702b6385a1d0c3a11b3a126c02983c31c110e8601f8d851b3a526c24b849b0f4e11541e1882715723822069cab114da05b429b80670e0e1a6c385869115ba0d7409380df0fbe063429380d3074201340278f2d148e3c7a1d0c03f26464d543cf8e350f520f941d28a471d5d034e348869b0e0e14dc0b68a6d15622b7409380df00ce0d743ef818d01321a6437e870b0cc2197c069849713da0e823efc03f0fba1f7c3d4919529364fcc0268e348743124c1ae83a10eb22df41e185a90b222afc0ec8b808743124c2048b8316f60f0c2d68593157a07645bf40d3824e0d7404c83a1093627b4069896d16c62da452780f10e861d6426f828f16d6506c5b343a1874238d49aa804f07863c7a1d0c455007e0134991879f0f3a1ea441383a107860e9256ec03f1cde3baca4d804d0f4e1eac413919500be036c24b849b08aa0f0c8118ab987ca0e82558ca6d02da1c1c385900d1d163c24539c04d26a929b60b6853700ce1a74383869b0d321bf43858691076a0e4c5368a73152b0ef46f94a7382da1a4438586fd0d321a6c383869d00ce14dc1da839314da0ef4539835d1bb129ce348870b0dfa1a6434d87070d3a019c29b816d076a0e4c53683bd013237641db849b092638244f6846914e6149c70b4a7396e20e145b64a6d876a126c24980d31bfe41b41da8099203227b4078835d051e0b24572824b0c9a0714899904d03d22b02530c131024a403252ac4a907e614521d2c03f20ee526c75043718572450a183c11f28690b1608f912082db14dc033869d0e0e1a6c34c870b0d2205b416283071c960e941b8810f027e39bc1ae85271d5e291c7508d85077200d45238ea11b0a013c72e8e6f14aa1e743d188270fc229840c381511c69298606d849708aa0e841f28e3494ab013c02f80612656036c0f094a31cf90e9672591991d2d0c1e348870b0d321a6c383869d00ce14dc0b682c506e20c1c1d2852714aa3e0452bc3c5072529561ae810f2332)))) (q (q (ReplayFast.packedGroup 6 0x32ce6838cb31ace33340488c53021e1c5ca658d57026e0b6468e4d6798a6044c6754c1d809a3072683cc53024a33aa5edc4af09da1c346b384eb17b609541048d07160e175416c93a30836042a6a5c54121ad112660e8c5300d6097412d8257009a00bc9658d57089232cca1d81330f5e1e9c3d587e70f1a1f0c1bc80ab1a96108c5a4937b0a96011ca6d444998a64b2c6ab802f009a01ac12e825b008a33ac9f787a708921e32a6dcd0703d206ba224c3790892352a9cdc09127354b2e9658d2519654b2e6298ceb005e049496593a78f8a1eb48cd510da7120b64303860525d612dc0ff8699221947a601d825d04ae50ec21491e896b3010c5ac531d80764c74a1d539f84b6095c01c81b0a3d304cc8f487aa90f72c4443d9434a6ef0ddc44f532b8c9e181a965c25d04ae4a3606f80a4a45704fc8e151afa35e083468351afa456314c01c820304b6095c94687af0fce46ba946cc5300724b2a915c2111acd423629d840ca11312b49c6508389524dda83dc4af028213ba838c129274d411610782d5045607e26fbc5cd05aa07f2033c0671bed4046292849f28ad3f3e42b87b1287522861f7852f11413de61f78b0a9e1b460492948698af221a2747c3f307b91c7638e850480cf019c8084d2789b60f72691c5cd0c0928de026933a80cf348c8468a3720e23a3c01a80670406349a033cd23211a3a3c51b9071006a019c693d35d00e5019e691908d146e41c47478d27041241140ca8f0d00ce152c83d8f7921124c94087812d0226420c7e793ff0122042c29b88a0a11f0df401550899a4642347478209208a0654786908f076a2c2ca6d507ba11e28dc8388e8f006a04948cd93250f560ed440f8b0b249e420a033cd23211a3a3c51b907100ce3de49ae919a80cf348c8468e8f041241140ca908f00ce28dc83880350086071c0f083bd0aa218ec5ae8b9f078641ea786ca3720e23a3c01a83df07da0fbc786907b211201341dc815b167e4d549e281e11ef2152c91551f3893e1352691ca3720e20ef47478d23208a2c247864d238b9a423c51b90711d1e00d46938d23042a44c459a86050c0e08841a7854b0d32156c368838b264a1c4c90d86770f9e206c08780970f66041c0a7947d1e19423e329863900ce28dc838908d0b82489403385c10c7228dc8388e8f1a4e348c1049045077a4c9c88d8551021e04b408981251046420c7e78f790a3a4ffc04885eb25d61b7c27684ef07fe10f422891f280cf423c326908f07e228dc8388e8f006a349c69194ef211a171c946932b104a1ec4038807327de044c10190831f9e503c37a8067095e0f748e9c37f23a54cae1da94ef211a171c51b90711d1e00d41c5854b0c0a080c03987ab232a28dc8388035078641ec99594f0a51b423ca77908d273e53cc412928ca9e70fc474787b127de2c2c841528d946e41c401a838b251a152ca78d29f208953be1f88a3720e23a3ca778b0b21064d74a2554ef946e41c474783b51102509c82254ed8b2e0e8aa68c7e121ed4e7e51b94d0a67b01341de93f2a4c304449cf49f9814627e2690c11126792ac6591879c946f28dc8088ab11e1928dea76907b07da3a3c51b908d1e1a49841049045008e4df46905261a1123c340268e8f005e01cc3d387b3267640428f8c3f308d249848f88518a9db013c74790111e1a2ac4844933b0f6a0f143d493ef2336420c8ce8f78a72b0dec1ee91e5272953ae23983aaa9d30f1490a54e78a221cc2a72c3bb27c5538e2a58392946f28dc74754d7a502180a51bd4e5210600bca6b907b1a4e348ca73908929c620bc3d2932b208a158c8db8a370ca6086c21d9306a9c7535c83d83e129c650e422a83c50a6e11042498393092a1a4c1669172a9cf5394841837b09520fbc88754e5a9ca3de4932c045078a4992a72d43b29ae41ec3d59195078a4b64822802f2655538ea6b83bb20f5538624f84d6a9bb17340fd54d787da535ca6e54df87d22c3aa6ece8f29b7348478654d788822d24a6b8d271a46157c2ac930924360fb497654d786f612aca69c3ed221d2ac674783ef1a422ac41f78d2129ae1e7c40e87a9095214bc026802f00e24d540878f7909d6108c22794d2a9b302740325109a2120e2aa22c3b92889418e0ad83e90a4a127c8314d21a022013484193ef0f4e1eac3d9919526764224690908f07d6461c0a781511f9e12d4298944f8a36513c084810d01220532a6bd011156214bc254802f009a017c9f980db1ef21114275813f1f9e4cd483d9351878611a424a4d25878a4672558c3b5077a0eec838907b233a11045584d21a022193469083b5241534869f787ad22261e9c41387b3025a00bc6908d2526a214c483d94d587861032a69cb1120e153461de9070a99f0fa403f53bda77a20929b7c49f26dd53361dd92288bdb170431d85eca68b056c9a2480987e60fdc2c3471d86861b2416888090e39532e048810483270df402b8192a99304cc0988dee88d711ac28b5427845a509aa63c6c70dd9531634194c4a4274804909536d8d4602dc9b654c58bd21b1c17b86eaa987111414148a7914e1c7aa60c44509d10a0634e828085631a0415854bf86ae1ccaa5ec73f29771b0c38f5271a4e246b2a02c03b280a46049da47e58fca06c2a08c67b282152e6277854b296f108c1c75363805e01349b18060a8ff191ca3f54b5857e) (q (ReplayFast.packedGroup 6 0x1e12a7cc02503850956109825489a3127c29284d0a4db0444936480d901a21d2a7ac19529e9497624f8525025210a492e54f7895e13baa7ac2d929e7084c0fc47c181be498408880890f8153c628e85f0a9df054c2538502a9b704a4a6d54ed812204f4a3254db88524a5a9e0c49f0a4a4f029cdc06d27354a6e25a929aa9a7159c35081c2a97b51ec275870b243551ee276947b09e14d962579364a93714a489fc35d03152196432913f024a04cc7d6513f90ca44fc7a14283a8521a7414152df80324b7aa3cc25f04c6072aa39c1ef04ee0712141d42923ee07bc141521180964b9c8fb5161825604948b05201a4024842a34d11500ed5146252812109a951161ed8606a85f50bc09b81331e9d50be80481311ea9508680781372059506603b91810711505e252849f1b894fa695991e724f14f6610e870d0c153c3678692b2a5c717349714c5d8e1a31749e4c21d29454f1e0969296a73f180c1ed84e8a737129c3f1537184f229440e280db03c201929a7c0df27e6002c05243e18f5646543d3882707c253b487f52b783de4ada99bc4a702a603f296dc25f04c20cca96bc26504c2042a965cffd02423e92964d1d3005500561088014a58712bc9c45285832a2f828f4c8310a014436327853d08193336386814118d714dc2764c65812204f402182790185318e25c92c298bb0f6c2764be183fe4a140fd4bd9839630743044a49804a041212ac04304f2292200ac653002a095463585cd17c218142a583bd264a04ac63242558ca600545ec82550b9a528c63b8ccd23d2318c8868c5ca577007401481c2a56f09d40e2529b81220432945c65f0cd615b2937c7032819499e302856d0d32181a927c5cd03fe2cd497e462187ce1882924c579247f18fc38d8bd2a21b024409e85cd221948ee2a586df0c15470e13c81c4a21301048844b4184162d028d7c2b328f1469e157942ea30b0fa49e343cb82220f2a885c035253537de08b926e82070f6c0814d67807e499a0dac0430369357e08b934e967f01b49244af987d22cfa51aca3515f1222625388889a3b0abca0b4d1184124f62687c041251518be1f9862e8bbf0f342ef4d0780d2469a680c3e528892dc608b8b7099ff00fca4d4a478a62291a589c02f162533de1059468959b51cc566431f857a0c7a66ec35502e1335e02092b6999f0ddc95d419184b60642660c03f249d32fe10b8df6992f0cfca5e4c8b87ca5142583c213160d307618b9420982f12c499b4c0b823a48fa59ac5cd1669034616080d097cf1a74a0c44c58ca6181200ac015042e17345f384c4980b0edc1c54be78e1a329a07cd2d703890056262801522624ffca138221089213145f383eb00760ddc07c804d10b2301200acc0b002a1312605cbe7098b131401d837700d6097412d8c0b009a2c243c88d010f6e305a5fcc3b7245103e6035825d04b61e443db8080802b03e46458bf900292f9e00a80f900760ddc035825d04b6014c1f2878d0f2230743d387b7021e04c403990f300fe2f9c1028221029e470c8988cbe97f315545fc4c8b997e33fc257885897f300ec1028c9700e500562628d1101f23304257803b002a2164687401586ee01ac12e825b00a60edc3c68015103620a495b922917f233da629c0cf02e103e612e8259199e314c0a89435230a03e2629c37700d6322c6298cd699170fb41be84c519ba50d43d391211915333e089811f199d32e60ad85270e36141a645d37119c52f9e6458be6995b1c343044ca78ca6181a64bc7af0fce4e7a645cc8b1612325a64ec5cd0c0d322e1bb803b00d6097412d804d0f1a1e9c8de87910f6e30742628ca7182e32b41058c9d284e11241f585c100fe1ff40a780f72362322a60bcbf317f3509c2244bf3809a4b6a5f6c645281d131626288250f62512c1bb803b00d6097412d8d0690b30df4a6946198c321412262c85908920fac01d837700d6097412d84c5009a1e448f48ccd183a1edc0878137025a01fc0a78c9119724e6c66744c5898a3014029803b06ee01ac12e825b0f1a1e9ca258bf2898b216401d806b07da0f0c262838f23d22f9c6668bed01220df41bb923d0aaa2fe4021802b009630740968bf29823148ca2444c5898a0f0c1f6885908920fac206853117e63044a258b0f0f4d131642c844907d601ac31c83770ca6195460b8c210aa2170437185eb10d621d43f187b1098a50d207fc12101fd21661f8837700d6347460e94350096014c02687a7180a0f0c602837d10b22fcca6f8c109a3b04b468e83bd17e5347609691e91a3a32426abc6a10acd34760878ccd00760ddc035825d04b6357c6ab8bed009a4b2468e878d197e00943d3879d103601cc030838b040648ea6afc03b06ee01ac12e825b0036010c6af804d25921e343d3881b00e60e2c88d82030a96441c6824d5f84b6095c5fc85552216080c9104d57812204b4087803b17e634761bb806b04ba096c026878d0f3a4f22683c81b0f1a01345f94ceb86fa2162666c121286e461407f4cb3845a2ce207fc25d04b203fa629c053183b097412d803b27d250d23fcc7f90c612f6e40d838a8893314c035825d04b6112469f837700762f6ca1a87a7183a1e325edcc53089234fc01d8377235e01ac12e825b021e30743c687910f4e1edc0398d67199a32cc0a7807f07d2357c675944b0256355c68e852f17b5) (ReplayFast.packedGroup 6 0x44c11c804d265246cc0b981e1230e0fac64d9427157d08e611c8ec118de3b5478280430122065492284af26ca0b7c91588a107b249cc0b84239866253d475d40f78452154488d881b104a1ec43d29327110e080c1058181021e1ecc411851d0bb201a41c18377047201348d981e10666509c922900f0b7e0f6c2ea958107d603dc36f807f0fc63e9c0a784c7020e402496f8b2509dd0cce88d88250f4a01348d981e1110e080c993810f104614742a885d90706065ca13924529ea0f6c43283331eb604647d94333821e560436f8c6a8473043c7709427248a53d477685bf07b63b44ac0812127361b7c7738ee90a5e13b2114c5512236206c41287b10f4a4c9c44382030416060408788270f66176401d822104724fbc8cd81132afa08a47608c6f1daa3c140219427032a08ac04884af26ca48ac78588a1254605c478180d7211d08a61c183311d8e317c75d8c61284e08a411582d9160e46c42578ecd07aa175408592a30b12007c04a80971d8a0ecc28681708663065c13c81e100ca036ca7680bf088a3b6211cc2210aa2446c40d88250f621e9499388870406082c0c0810f0f66208c28e838304720cc4026807d2276053c1f59427201e509c7ad8ccf023240b48d88fb28663221c1058203264e043c2a88ee118d23af46678119284e08a41158ee71da23bb416c84af2b02042c36f8095066254fc19942398442176411c804d227646cc1f581e1032e509c80742398bb23b840cb8279284e08e477683350dbe56020c0c8810f6617641c183770ad656ecac793ef2336470c089888100763b4c99481730302461c9e283df07d62e44abf903d2b7240faabfd5bd20ba55fc7dd55bdab4e56e47dc4b918812102c5c8558f821e3b7c7fb804d23660784ac78b7d85b22ce40fc83db16f9563e0348fa5259603dc80183f10c9a4884ac785d3238e00a41b7940b228e07f207bc7b30b820fac03f80f70fc556ee440803b044256ec8cd957d1da63afaabec04d265205cc03e4ed391023b4cabe55bb84423b7c89d822d07d6400a9a8c53126a156e61e18b0aab6f02bc51c55b583c24902ad9c12d024a3d92a9fc25f2a7d519611691c0a38732647af4d1f8076470c13c8b590a9600941c59465104a036c3d29328993701340968113021e0654a13803b00862d64920854b0716206c41287b30f4a4cec9948173230e51f41f582211a3e3f34840908703f212bc4504c99993632640878113025a3cec7b282d9236212bc0858025012a025c82281ff02e2175429793a29da7044c0968ed325863bdaad8c21926e156be092934f81be4d3aad6c53324f556ae39291c7845a471a0cbc04304f2470c5ac8025032e2c94061554d824a037c8cd93250f56152c8ca87c3269f0194aa6934eab53209c3d355a7a7120f6c59c55a591023732ad1c267246156861b78252ab3f2074978559d8dca0d74186559b819e03c2accc3bd076e3832acbc26104c60802a8ac6e52a294ade10c92b6a303494c8c08cc0ab2b0fa43f143cf87ce0f3aac9c6e32a29564644181c8a7af4f5c2f9558f845a083c129558d841e48821d0c3a10935562e1108620ab1301a425387d325fd561e11094f4879f1b8c2e0806906ee148c24f936f079e21ac1c29582ab0b108400f83ac8bbf1b8c09985de88df0e9423783b2ab07170431e85eaab03170431d85ea9a7b013469e45df8bbe17aaabfc5d3196555f6440879304163bc2a93c2792a4d55ee18b810aaaf3009400d80c2aaef06540fc831709dd55d609881371f2d55ce24f8df0aa4f549c5ac5571841a07faab7c4a9161955b631e85c12ad71b94ab4c1312341545631e9514aacf04c403b520fa37a483c99451c38432470a987c54b261d559635686af0f11558e1d28ceaaac3170431d9224aabf318c0864b41826e2d02aaec20d04a5556e3d4881d10f503be077844b09355566274916f888645baaabc53b28b9555609691ff8dc647faa0cc03b09d213b4211810f2831554e257814109d953b613c94eca98314dca6054f7827e53da8fec20123ae47f28f9c52523e555460a184f09f7f4b0c7df554f823e044c806554d83c2099c0e2548b8286522a88cc5c10c764462434c55110d1301601d8551180921a601d863b076e21a2a21c429093e510a0e6c3390399552e18980baaa9304cc37191a0aa8b0ee487f518d80864632445c11311165512aa3c4af021955160899358aa871a642b755418bae07eaa9fc2bd055154f62228c64aa77044c08c8f589acf12946b3539b87ce4e6aa9cc81f13f554de40d911aaa6b112c13e80c0aa6746942f95531894a10a408e84d2aa5f1acc3578518aa5b1c143c5552b8d5a1262047c08f005554a62e0936ea4d349a43cf5527804a5192a92c5c107c61f8aa91c5c107c61feaa90c8410df94e8601a80df256610a409493a0aa3f0d34399551988725462a8ec71b1759143628693a2aa37054c2538504aa33024c60b550faa1e1e7a2a4c1970a9118be1be862eaa2f045c9ac446388c649eaa8ac5c10bdd18be317940aaa27030c01281caaa2310440e6550f903a27eaa86c3250391542e0018b1e84ff06dc15f832504fd54262df85eeaa0f1c94a83524ba49613f45e952b580824ad2a83c5330f11541612f82630cca19cc2b381c8aa0704f408554ff832a53faa80c579174953fe1098b58a9fb050c27554fb8a26))) (q (ReplayFast.packedGroup 6 0x227c2a587a7084651cca3c87b321de209c68d8edb1bb2306c7088195284e49040e58e1d03da09f41f58b1f1b8e02447e582a901da02f4081903f0096014c015837d1c1140fe1f5933b245201fc70b8e09029e562a7e5c22b25792c7e0a890e3163d3b6e992854b1db5346e01d80710f4e1ecc1bb889f08464c942a58203032e010c06b903f1bb24ffc0ca94271c3a0fac8aa813f1b8e4cd40a88e0900fe0df402580ae90d3080c03281b5032e035c450886917fb2ff4095813720552ff6806812d20fd22866ec812b1be521a606b954f021e06d4032820300760134434812b1f62509c9159035029e0fac5fe4869809a403468d8fcb26ca12bc9158351114242140b88af92676033c0f0886897fb2bdc69e807f03c2036c434cbfd0f69065e06b803b06ee09e40cb8869264a01c444f854b0f4e1eac2119429232a3194ad88dc71bb24cd48908e091c2e347e1e18cea90d309e402180d70076043c4348d1f0f3e2074821c38b0712152c211951290d337640968e10832f035c01d8383028621a40cb882503c21ec43d2946b00e23764089953d1b8d40fe992854b00863b6eada9362836b019476d80d7036a026406b803b06ee4004821812b00e2227c3d387ab0f66209c8ca8de91a0b108c682803b009a4ca499d80db2a42417c9a890529db7035c76d80649f7f1114a454edb9db62c242aa8dd9211e4c9276dc03b06ee37a4800804d1db64c94038889f26c61e9c3d584230b2e1ecc413919519164cec994905320be036c9a84edb825a044c7df905a866b11148aa41b5961208146f9406581ae367406b83351e4e3bac09693250a96512c3d59195207e010c101803b24220654a1392411e6607845ae806100ca3c7c00580db07860df467580af1e5a06d476d433581ae3bac81f95cb0076367419a8f09025601c4a1387a71e66209c951850d1e3d40fe1c1948f207e4c92ae5c0d71dd6080c19a8f09040a04ac77d9325032a010c2a5824f038d0cd606b838306ee572c992889f08460cd2ae5d03f1dd50cd62a58335291d572698a8604ab8f2e440988dcea7d7182ca2293eb09d92e0616c8b80ab8b0b6408655c38f3e1e743d4881d0f6621ec99d852f1f3157067ba81371f2556fe6d98ccf1c214c562e69314a44f489c5f054d587da5352ab7c3ef0a5e55baa90c03b28d60ae402683e51a020e8c9d990f30d5603240e8834522860a2c99d9520a2870ae4026913b00fe073c8a155bd8a9655f2addc2110c0d56e610e860b0e124c1aa34c12d026e3b823e6c03b026e51a4ad340e78f9a039aad3c6e7239956961ed84eeab1f08f40fd558b8a6248d28a1c0c7068a450aabfc199040140fe095903f1e1155f632992e2aa7f1b9c26c54b18ca645e2a24c3e91a794fae08794b0a62b0b643038709249d4b2629b92c1a4662c2a7f3c1131fcd3b6e4458eda97fb20745fe52b787ca0fa483a5273a05604847d851c38336033c98a5179a9624b8a88ec151163d32fe1158cbea1a712d49c4508f822604b46e392c31c2140fe089812d1db64b0c7934d1f8076347c0f0946a9da717349e44ebba2f2375264cc5cd017e30740ff80251931326e1f584a702c2512264cc01b01792ffe1a8817097fb0e2c1c4854b08464b02443c12502563b02199c13d224508e60a084ea8303097c13181c281ef174c88e40d7910e060411c80f701ae2e449934181910e08e407b80d703020ccc993418181ae00ec2a8838b104a1ec440d87b30472060407b93272336044c6c58da3284e46c4a7a8db5029e08841f58082972304940958da890d30e2c1c4854b08460cd23fec1371b9d08e611c88868bbf05049f5446f8846420a06bc23901ee035c2378331264d11be06b8239007615441c588250f62060407b942729fe0784a258c0f181a384c04788691c09035e0c080430472082c01d85510716208c28e80f708de2ffc5fe9427032a4ffc9938df5021e044cac08dbd0dbe4d94048922b29ee0b7c17088a102e2035c22892c888df08e410181810bb20e0c0a1819703c24c9c089818101ee509c9618bef17e2372404788691b8108e6105803b0aa20e2c411851d103e206c0c080f70bb201a41bb8d8f1b9e509c6ed85c12b020fac36f87fd093a2e446d2823908de177c6678dd48bbf0e0c1bb91e5164a41ec8418db92736375a237c0f70416373c5c88da5093a154401d838b104614740c094271bb6560431d85c10406206c034837708de37542ef936f098237746eb86550a6a2ee2237c181256e03dc5c88da50aa200ec1c588230a3a509c6ed95810dbe18ec2e08195208a2fd45fb88210f8a21f440d837723ca326464d8ebb03c207b486b88690552374c869846f01b2375c8d8939b1b713aee0e292df04ce02ac0448db9028250c264dc42322a53266087811909da36e429d852f29ea3774ac58dd6972303dc0c094271bb62fd45fb94ff011e07844348dd2910343cc3098c8a8a1b0fb4adc43358086086413c81432a250cce09681251b5d0cc6095812d1bdd0c2e133830a84730f541f78b071bae56246dc4229841e569a0c0c229264e03dc09588811bbe083c0c0422981ee56920c0cdcd022604b40928c991b764b0c6f2408f832a4114a7f81ed06fa065402194ff03de0aa41d2808e81ef446c41287a50f62206c3d985510bb200ec1c19327110e043c101820b030208a407b93ef2336) (q (ReplayFast.packedGroup 6 0x37eaa8ac7a72895544e01d80770f5e147488c5505a1de4e6c0099358aa07024416e9502a9ef082ca8a43998a3a0e62a77c5450b1153963508676a9b304a474954cd877a035a5c0c20f1701040e2328102a1ff2074057458d8b1a45342b881c69837044c7e9482d983620b286cc02f04f2010c02790ff00be078406d90d916b107de01481f6a51f4a3ca384103812e040aa4bc3b50729523ea3895a927dd51e63289478a73f19449cf53fb812e305a1ccd1b7008e0e642a5855d0bd6486c9fd539f8a721c049cf93f10c05522e1b7952ca113110429c86510e024f7c9cf84ab211151e6380860aa8e7209ca38c04f2999416e0a99261094e416a406c12704d6081c372880ca8d31734976542987724f82a00c0912a054fce252811723fd4f4e02783e329c94c160199304a6e300cc0f48b5ca6a3013c5fc928f22354d3e3719582a333013c6874b39841e2ce22ddc5790c760eec0f485530b7646627d0c3bb009e07a47d09228901b567440685f2a60b082497dc0730f56465490b47d38fa649e25c0c4af02822e02965c84d23e54af634e8286a547060410d9504a4cf1ec4430520fa41e4982908c039292d483ea7787d510c146361ea92faa2e324740d2892693fb154c4fe51578416082481d41b184d606c28aad1551c8600f473a5155807200dc7b047e5826209ac3f2807697b715445ed510990364ad2871cc31185e0aa2847c38107b2499a82dc7d110b61412821c3cd0a093f1e08c8fc69fcf04b47f3503f825a4b2a786c1131fd135ae06793049ad335a46b582a89db7455c08f81371e8531760a18c5c9d770494096812b1ee134160968f90983721f430e47cf8da230743e7831d01752eae00d92cc93fb08242e0863b113121a638295528df31be49e947958f2a04940898f408f2b3eac08c8f528b73083c0fd430b9722571c6d24239a8d23b9c0958f04815f09e405741b59d7604b40898dc2832f2b345d58ba50b422b2a057c043208501960da819700ca035c01d807328e21e9c3d58827232a207c1c580af047256fc026920f28d6165c645830b029a27f41e188688617027cae04239815e00ec03987ab103e4ad43d38831104e1ecc06b8283061608e46ec87952676385cab784a91c1240fc286864d1c3908e601d80730f56207c1c591950f4e209c06b804d28d616e42cb8c8b047221a681193551f150c2e4348de8815f00ec03987ab103e0e2c2a587a7104e51c421180d71a0a3b6c18580af1b8d2286a6f8e16815f02448c68c191836010c0ca9427248208347e58e1d03da4a4c0768e09017a0df41d280ae8617035c682830b1db637645fe803b00e61eac40f838b01e64cd40a48e09078627f2185cd05008600ec03987ab103e0e2c2a587af101651c421180d71db637cc6ec88a11e1a371c09f809126ca53dc06182cf0dbe0c2a786c0730f4e1ecc890933502a2385c704852f09520df42758043032a509c1068e1d015e0fac8b84edb808600ec03987ab103e0e2c2a591952b6a51aa682c099007601cc3d5881f256a46543d388270f6651c406b8de91a0a400251cc04d27e527f651c824b0486299c2d48a28836b035c03289fd1e4e3c340da8eca99cf0f0c25a958b19d6059c1d249fd8706035c0cb8f091dd604ac992948f0a96019401d80730f561f0c8ca8d9d036a3b2c9a79355009e3c7c11cc24b0a1906d61c180d7032e3c24775812b264a523c021854b00ca00ec03987ab232a1e9c4138d9d032a509c1068f3324224a8c78f837d078656da0cbcedb19ce086403280d70076065c03994710f4e108c3d990ef106227f40da85b91bb256fc3ca8537047127f606b8db313fa16e20dac1b5013e483a76dcce70432019406b803b1b3a3bac03994710f56108c8ca87c3103e0e2c2a593712b5e3b2a68dd3cd021533a619280c099cf019406b803b19ce01cca3887a70f561ecc4139195103e4ad46f49001009a4d546824ce780ca035c01d83831b3a3beca4781e928024422658d3bb252532be2b980f694c308ac0f6462f80a6343a141ca611eb204ac7ba41efaade14bc3d3881b10f5040e21a842080cb019410180d700760ddc08181ef195e4c94038889f0a961e9c21187b321de209c41885b91b6656fc6ec85370f2a4cec11c8e172ade12a48418e09207e0a0c3178e1c8f2b012c0298e0907da14341e186550c9a33ac1d68e1f1c3a385c22a83eb197108e699d83cb1c2e371c25482388b7300ec03887ab232a1e9c41387b30f5e1e541bb889f08464c942a580d7009a4d8c92c93292422165c06d8c8b1962333c9aa902b2046143429b83c30caa16e424d4cb1809a3d647c5933b1a3e3e62657c065020607bc10180d70076043ca9d81b513fa333c0988125205640346748ce71f6212bc29b84eb2aa6108c22184350df20e2433b88250f4a51ac0f08caf0a862c1a657c1c525be55ea4fec04d2a76043c01d8cb1195e3d647a3812d02563e4c7ba84af2b864ca40b9853709d6554c2118443086a1be41c491d310361ecc99d807f1f320fac8828f9e83df040c032820301ae00ec7658d9d2a9a3baa0f6c1ef03da0aa2081c06501ae040c4348de9036a27f2434cb09009a3da49aa9000836b36cc0928dd8820700ec1c18ecb1b3a3beca4781e9256a4b949928823104a00343f387a529b206ba032c1b50086019410180d700760ddc434932500e2) (ReplayFast.packedGroup 6 0x3be35d80eea447010ca9a47c180621f02805c3f12015422e0489396a0ff0494abd42738d1a09ca168c34305a141de0ca95709967174c6594cdd819e3372836c03d245940361f193e29eeb0f6c9d14f098da60f72745c3c507290a0e7458283078a41b41da80649be70ef46674b6d8f4e50d254ac53d28b90a0e745828300f60fbc298840d0c9a40346f9908b152a41b49328f752716573483b42839d163c246f98b6d20ee40346f9802f009a4cec3da87a927de41fc29b922320da4994141807096db01341f6900d26761ed43d493ef20fe143431c864d0caa422c033852716d94b561db8064a2b7456ca1a4fa180663e82587cb0f20c61e9ca0150878846575a842c7210c6141f6029872507ee18d431882210ae64b5283ad0f127dd2a5654a8064a0d70fa403587b30fc6003c99d504186f2549259fc12107d6054459f87a727da00040018df6a0170dec8e2434582ce0b7c94d42b98716214c26a4163aa721eaa06ec3450572073c06e81629ee7567c3024f078ce215a2744c6310ff2480a6f8c3d50c05346629e94d49a2f0ee4591407b80f63a246f88d17210e34647e4906a9a3319341f8807b210a3a24af8907d201637c49f787ab232a00bc783804d025a49941e28f73029a103406f93550a7a017403387150b6a4d3268bc07b210a3a24af8907d201637c49f787a70f663c1c02685c107d644ec110907520d618ec6889041248a175c68b935524ca3dca68bc0471a32345c1da95f5a41257ce90a855d253141d603d8e891be23f261de806480f73a24af8907d201637c4783804d025a194c03d93551ee649948bc906a80f7194c74495f120fa402c6f893ef0f4e1ecc7838d191a2e0ed4af9906b00f6421c1f5913b26fe08847e482110b9a4b8ca6e81fd0abe156400d82e10cee10dc90a407babe641ac1bd83b50ca63a24af8907d201637c49f787ad22261e9c3d9812d1e0e346468b83f10b8e1034290907500f64dfc7e483dd093a12e425b84d3271a4ade211839280f73a24af8907d201637c49f787ad22261f840968f07078e4adc03d84d321ee108c2fb8f72a0eb013468c8d1721e651f4040907502a20f1c7e484d308464b749c78392abe70ef46f846c9841218f42e086c8913f227c40d55f1812a402a692c2cf166917de022937a812b3a2478385f7012a3f24692906b00764cd483a850d1be20ef4af6c65300c917de04a8fc91e0e05440b58f73022214dcaf68e89028a231c2fb906b08820e4c8e4923309e212b458586550fb117de01b8537012a3f240a88111286a226c99a87af093a41d428e84ed07da14342fb83dcabdf014c3db882b17f157b61da93811be1040e314911e812b025483a810320d60f141ca8df1208257a41f89371210d57a629b84af088213a41e283930d320e5458592ed0bf6571a081c537012a41d480581032bb23a247b994291be1227e4138bf8820711147b98423012a41d48058e8906f204941db889e812b12bc68c8d1706fa0fb41ee8095021e04fc7448f73006e0f0c2868537020657a483594350f5e1eac28e881f0bee13a42118443071e4c242a890848bef18e42df86df0bee4214af5c5510bd557a629b850d08820e545a484e90a862ffe2fd9372812b345c68c83c3095e2ffc04a810a97ff0fb41be84af07ba007c04b83af0a8a14dc9d1409587da02541be84af07ba57a45ff83af0a8a14dc2758417274557a604a83ad17ff007c5ff8716812b015404a83ad01b21c5a659c20f196547ee10991faa22f04cc88b9252abcf04dc90855e5961a1e9a8fad29323ea187e31d85790b820f8c30f550daa1a071aaf1c62d06ae1cba5eac74917a94a5639c874316ed2cae74880531c592c9e01d9295071d2c5e5938b170b3e2caaaf0c1292721577e03091432651488e3db882b232a1ed440e83b91a022c449119328abbb015ca775375a6ea1ed2aedc4450a6e5766257813f09d5575e9e3812d270e215c00095d58f624fb2a81c4b92a05477e38091dea88704d4a2155d381be4d1244cc20b02622262958c37b002e4ac2747c4b506fa3a3aae8d28b0c05573e01d837700d21294ae754fd8a5e53f2ae7c7e30f4e5702ae6c9ed2646572e00b805725420e5aae3c5d50ad156ae1fb95aaa82b1c0ca425251a1d65052525c53528b9290601a838a947f0f145854547805e01da0edc1db0a8e162a51ac0750f5e1eb428e911324a217c2139c2af014209ca519ca33146a292c51f82e91481292e17d82ef14952e1eae38b8716ea1d245e24b878e8e1d7c5c355c78eb61d643a08b78ab87010c13c81ca9ca73a1c720811d1ca5514e24294528d931b8c8d442d18d920b42ae0c12100e1533e02694ceab7f098c130820d03f156de3e880faab6b0fdc8ea55a984c6097c02181c8a883171ca054c2f843656a24ffcc2702a230ba4f0c26304c251020bbc17702f605cc529417793fe05dc4f055b184c20994aa341b1807a06c2a32c26304c2519296dc14325b530be0a7826104ca309c617815b021a12d462553cd852e0a6c1308265020a4f3496b55af8eaa062a9e7d3cf0f4d56a6131825f0ac6072aacec24d0301472e1308265029e05440ad8cc3239634d2ac1c26304c20844a20557b821e04cc08c8cdf2a9a32eaab9d0eb0be14b6e38692daaa9f02246fb554d895e4b5aa9ec1131fb954b6ab98deeaa0b044ca825521893e))))) (q (q (q (ReplayFast.packedGroup 6 0x60414c8297051a0a6c6138aab1ef246746258c2b17ba30d40b88a3713fe56c43da90e30fa2129c9364aab988e06045ee8c27186a013455583ed081a4994615812901be14c49c88c4a955730d44ff8c2717ba0dec14c829b188601649d987b90fc22aac615804523452aae02681810252037c87b93910a42290c6254aa58e36416a131c1810ce60a64131829b04ca162c02c927f0c65060614686650caa45cc32686690ca606041018673049e1024552856915d52a96339866504c6097c0e181c5008e159a124c6391a2108f686a91bc83032aac124804704c609841068181047a07e2124c65304921e845528fc9189d092612485c11556195431c826304c22ab49128c3f18e2351401791bd07d601343d391a90f661b940408d0b044253ca556c6650ca619cc2b3828d0caa45cc326866918022f742a88065076a2b8c1228b1695570a6414681f10c9a19a4332865522e6194c339856908122baa552c653183109263268655051a19948b986530cd219cc131825f049210145558aeb0ad22a942b34aab84c6098455542498c9a307c131826104922aae11e824503f10926326829705360a6414686531ad2098c12f824903d2342462a94cd1a822a9602392368493193432a8d6d051a19948b982970cde1cbc3298ac104922a94556874315552b066b682970cde1cbc3328ac115be1c441078aa50eba2aaa56fcac115be1cfc3a8875717892a7638d8527153952ee2bc898aa6a7167c4e14a69821e030a289c51306b20364398866d08e128c62af9352945328a45188a690b6a2a1a514d4bb145216c451754bb8b6e16cc533518b8076462c1c745f58bea571aa09d5a529454c6e80f953d1d39306e60d8e92a5e7014c5fc52739f8e399ca6c8e429fcf21947f38e591c8e044473552079caa3a4c08e8e42a2bb426c7bf81331d2940fe84e855320913f9e7f3915d1c793f9e09481171c753f1e7e38f7d024a40527e3c12d02663d4276dcfe724e50d0601b83409ca704b481f820924e5334e1f495889837306c80a4a7194e2048408e8e4e94e33ab408c8f9694df40a475381131fc90d06099943b263602b2169c34105a50d1e27c83472975298e5318a6f14e228ba5e8c8d900552e76469802a94c728ac53185b514f929fe5ce8a7f0b5e4bca53fca7f0b6e28aa5cfc4af09d12e765cf8a628b4f169c5ce4bcda756181a5e5cec702623c12577c12b023e3ea2091c12315de3b6c0998fc695df048c7294acd82663db23c0c6ad0d5e1e02541ca83240e0a0a541c6e70dca4272540c37b0acd065e5778197159a167c2db8ae8945b2a0c5408a2d0b3228ba540c5b315012a0e5188a870b3a2a0a5e4c51903ae01ea5d3c37b0bf6159a5d0c37d0b152bbe0cb8acd17a2168c57748199a3605a22d3c8190b4e2e9c2d28ba49593152c6698ac88fe70534aa3814482472e843f98e3b0246391a3f9c11b0fe52e860988eda973f28a42d68a6895d72b8ca094ae782623df2571cae30b2a16bc2d58aea95c72b8c2cf85a315cd2b8e57185b717952e765ce8b9f179216c45e54b9f8b3e166c5e64b9d97422e742cc8b9e8b4f169c2d58bd09a37346c0824cd38b5a169448a4ac9922e27442d489c2899f133c2668996958f0cc46e84a718b2e16bc5d24a6f94de29c42ce85b5173929c65378ac70b362b8a537c5910b52169c5644a3584161ba451a4a1b943630e4624812f1879286e50d8d150256338250dc12d026e334a0ebc1d7143629bc27f8a7a943713e427b8a7083af287450d84f5144d07560eb81d490070cec4014371806a0fa49b18ccf00e21eac8ca87a70f660dc2b12cb0d0f395756aea8856ac4704a49c3562187764d52b0fc6e3239958761dc956eac370134831545b80d61ecc3f1807f093a516ab0cc7bd146d585e1de9110a893056ca245615a1e24cea985c03b26164ceab09d4352c230f84992527b87ca527c83e845507b649ea8dbd1b70e2107be25481eeac1f173410a8b35032a181430385610ab6489c36891d30cee12dc1ee560d895e58028f5d3ef025a47aa8fcc22d23f1500e0db9402ac1719f435b41d583aa00aa401d0e510060d8ab04c6d30e59581e32794d4a5630fcc4f683c12562015ca779322ac0b10a4a2b52358a46515a52ac64508191fae0238195248a0834aa085d5044f1594a3a86770d46072a0d9c7eb044d05be29684a908d233ac91a8a5500aa05ba0d5c5cd03f900160d9800503552f8636d8be0a253197c89456038ce219ac25d560186fa5802affd5ff2002155480c560187da0f72affc5510aa63fe2afec39d1c154d4e1bd93b726a557ee21195f9877a4ddaafbc1e926c54a0e0179283191557c62e383f725d9571631a863103ba162a8edc81d23b52c3e1f4812d161d567ea6f87a727dd4bfe08991210f4e4192168c80105a143b697f90ed267d55ee25a9234aae3053cae2553987764f82521c3ef081927e6521809f13f1290e4f180a1148554d61de93a08bc301a424f83e90bc154962219082a50b1734942550fab8204840c354c3aa1e51aa8c9d1472381227634f84530ce22c92375c6c70dd622748c95403857e0a029f1c2c329854a9e1ab92a686d70d0489a4367836e52aa144c36b05120d9a9d1c7692bc547f617091fca72f0a44151926501e14d3606f9328a52b04b40928f70a45b1d1494a4c2f808e30ba847c37b211d) (q (ReplayFast.packedGroup 6 0x2cc286cc20325394356897823b29fd0ae630386050dbe152c15c507f8a4e326a806c03b0e1a528c3018fb584064c3a7d9c33b28213ec642787fb27f213527d7c49f18f13eb637195332c3d3eae21194e28837170420d4fa9893e2b727d3c13f095e48ac84581709f4b141411087190c693b4691386069ca70fbc1ee4e5190ee4cfa6dcd33f02c2129c0448d6dab6e1ed26afc1fb03fa066c16d92989aa7302c8f38cc099bf175c16d91fa997b0fbc25883dc997710742de4bf3878a4b625ecc3db26624da2598c5cd166a06542b1804717b12cbe1df92d8849300ec1244a75966252fc5d6458580ae16141d7455d8c8a18d2124cb2328bd064e2e38647279101be0378fb103263e941248fab1ca208246dc843f80724bea1fdc20923790926728806f1f620fec3268fb30b82064c1248fa487f7064c7d2806f1f620fec7d985c11ca2106e31d8d1087f70fec7d48db900de3ec4a668e5087f70fb41df8db91ca2064c7d2806f1f6208242a981e921d2063c11685d3238e1bfc54a91470401064e0c994271f6509d61db80d6832701bc7d885c10c1a394465e8cbb0c760fec7d583ed1b7253347d483bf008e482490a923d0a964f6c0c983af28ce09d41058fa684eb086482283a503da09d48e74193808e447c95087eb0836064a1fdced107f608342bc839b00de3ec431d860d1ca201a465e8cbb00a64b547d480470b1a10fc7d3855d14ea48a48fa900d105e088424e87a50fd636e4017928316ba337c08781e1087655dc8e74a75877636e22aec06f1ca24b547d4804706f608342bc8fb10c7632f465d8b2d0caa3ed453a83b5292e482490a8fad0aba4a6437186cd165d29d6029922910521ea48de8db8887f0dec728806f1f620b941058b2d0caa3ed43728b2f0e2a1b348db43fb841a01bc72892d51f52011c1f7816b1f5e0f542bc83e306f20e6c7d8863b0c1a163421f83fb0caa0ffc90a8fb5088249947d68865028e148c53a443f9f5e17043068069153e41dc92292a50442492a037cdb9087e0fb47d5806f1f662fcc9b88fa497e710fc1f68fab1da201bc7d98bf31a2745fca38443f80de3ecc3298e511da236e40178d531f5210fc7d28d5f077a2fcc3da87a9103a46f4a1a838b1a26152c9ec443f9aa63ea4768843f1b71354e6a984071b7201bc7d98653197a32ec96c8fa50b9a084497192ed0c0e15642af86cf0cee4dc420c841d1f564dec00b83ac9aa7194c2068d53078a3ea26a9c653081a0ed47688db91ca200bc5848fa50436357c6b48fad199e354c79c4d698e1a4faa6afccbd1976583a037cdb91da2509c7d2806f1f5210fe5848e5080df509c7d281e9006610fc2e383f10ca601bc1df8fab1da234760278ab100c101bea138fa51b7207a47288039087e19341f88ed1009a01843cf87a900de2c2c7d6406f9f4a07a472884bd26c601bc8de443fa84e3e9432683f1076a10347288ed11b72148401c8b091f522c2c37f8a9524ca3eb47d78fb510ca127c56e86df0dce503c10e8fa680df3474728806f04063f9c909810f036a173432986070dee4b8c65e8cbb1aa63e946af938d012610fc022937b01863eac60e937123f23eca6afcfa51f522c247684d53997a32eca13808f29fe3ecc7d581e116b93476728806f04063f9c9098cbd19763eb4729804304f2473ca13808f03c23ecc7d58b5d0369344e1018e5100763f9c909810f071602bc2aa8fa49a131ba456e4cdf821e080c4328cbd242643640478faa99a30fdc32191d498f301acaca477b86921dec188837298db05d4a0e4c43856e19fc0bc8d1d229e45f261dc2c722e50d2e1b9834b0692042260fc68705fe09ba451c411014210ca422c69729590a1634b82c305091bb606480e888bf032420880a108be2114074465b863a4efa218c68504e21fc43cc8839114610c432d86ec983358248b58606982702f406082790291303630687370c7e1c6c8b58bad17a6167c2d18bd70d7e2bc2603c16d15563354130907f025a044c6508d3126ca330a5fdc6df15b92c5ea43860295bf037c0448d5e95572b7c5554ae383d22be256fcadf077a560c0324aab9556560c6274adf9556560c60c4ac1a9be1e9a556c3c3075d2aae55680d7076a06041de83b717ea301c1f6850d181a2f8ca2587a729be2aac6094aad8cca05b42ec86730ace2f7461a8035077a446c41287a5184e01349a6911128d630ac61d81e12b512aae0c086fe94c717041f5883a8fe72c8c3d345358a6a103237fc3ef241519d63aa8751141d15a687894ce872b053c8f843918a661bfa0b6c37b02da011c8d1829b052e0dec1e2816d008e0e4429881710cde0e5461786650a7a1c3c90a8481084649941308265009619d43f981051fce15a233ac26104be0864ace832c8ad3060414c8297051a0a6c130825f14520934121832d146631b46898cd1270e01ea1c8c18105320a6ca6a946282db0a6c146926501e20f141bd81810ce60a6414b867504c209940f8856929aa10342c583d302da0fbc24a8171088204340a38fe714c601641c891a28ad306044ff8299051a07c45559265078a19cc3378665052e19d414d826104ca148429b853d0a6245cc398819715ca162c334856907da4b742e3849d097618d468d8235021e181c36f8add18f2337c6068ca91aa60134ae94aab805e00e45fd447f890a11fc3c549ff878a) (ReplayFast.packedGroup 6 0x136c37a85f90c02553408581070b7a44bc1a782a702e12a66356849294d71ab40cb4a0580ce01ec606906e911f18042fc801d0e1a006c44684af244d22361fe83dc908308844208829105e20743de838b111a44ec6fe8e0324923802446cf131e32492478b4841a62250e4a4f8d9e900739346c38ea31c6e527c41787a5269a39c23f7cc4d188a15e491f8c5a866f18044f086cb0d5e06f400e855b0ac617e430086990bf616f465e83370e6a0f4c3f79147249d200629182b88fdf1abc381960e8e6b0fc41ee43378d961abc02180190fde45ac9fe8735254a1c0c380955f066e052c0918a2c8fdf1d848a0828f22651f2614e858b0ff11c7e00b83f5075a107496e46ed8d661b3c65d46a5a36e0e5a340cead1cc2045c739467d8cae1c7a32cc0c119d252aa266d46122962b12219cb7b22962dfa19bc29d0e4e162218ad61523350c060188429077a50f2160c6cb0d221d8438842bf955605b466a427fa85e07c471e81351cd509c6349856683e307c494a930f1d0d07c6a178e6483ab031c19e87f4837f104437687c90865040e33d874f0d6d02e63bb8c3a816f1e6442540b3a5de1412058cbaf16d609c45a380b7058202e458e80b105ca4eac5d181bf17620c1453580b304fe040a0dfc2c105ca4eac5d19387020716b456740b181722c741388b47016e0b045d780b1270e0c9c9b48ace816302e458e8baf04e22d1c058888f106a2dac5cd875d17621e1433d806706260c945af8a6b099a531a05cc0b7175e09c45a380b1112e205c446880116d62e6c3ae80b9037e2ec43c28067020629ac18a8b5f067244d20dfc0b917ce29ac081c183051102e6181830117622f9c53540b7975e09c45a380b1112e205c5b58b9b0eba0adc05b80b9163a4e7c86e8a9881732e6c5b58a05030a2ebc1388b470162225c40b875d056e0da419d8339108102de5cd8b6b140a06145d78271168e02c444b88170eba0a22058cb6b17361d7415b8993292a2e3405b8a05030a1adc33e8ba302062b3ca5a82bf037602c405c81d503e1040e15b86b70cfa2e8c33d8bb10cb2195c351825f0d4a16cc2d08bad17521ac4081854116662ffc19d91af037e0da40648b1d10222e3c400841721ca4edc33b40b796d60adc5cd875d292a2e349b680b7159e4efc58e85ad17460b9415b86b70b66195c33d85a1175a2ec45d4831702062d7c4018b32816f2dac15b875d292a2e3405b94b52c162e8a138cbaf17362dac3ae82b1175e2dac5cd93d9140a4f5c340875d056e223c44b87ef102e09bc1388099066e29ac0c18c6d06ca2a6419d833916662d7c06782c9159e06849984337912e205c5d793d9140a4f5c3ae82b721ba0d8c4078a99066e2d7c0678101820205a29ecd3d70eba0ac40c28897102e0a229ebc75d056e0b9417e82ff05ce29ac5d88b5f289a2a641588897102e43729dfd4950b5a2e345d181bf01a14e7e181939f17614ede3688b5ea73f0ba41808b5f14d60d4608083510cb54e1e1939402a6d34eac2d68ba2a66307cc58e484196be07cc59944618d2a30ea145c6ab051621042304e598a463d2c08c8e6082773d0c08c8e58827304e408c813aa63f028c04f88b29193232446681a511b145d68ba81191cce044472a4b958c62077431a4ac5972a2b142ce8b92a61f04a40978e40a5f700e41028072a5ef076c2c5838100554b26a0d8504a3f714a4a9f50d98c9e18127eec7010ca2086c9cf8607288a1584984843527bd3ce61de8d829b770fbc1f69092812b1acca95408f97de3f240478865011e194c08c8f391da64582047cbef011e3f74037812b1daa04ac329802f021e013429b844526ce14349fa80951f8a4c2c86c8dba9fbb4804047c653180e2fbc017821d00de04b4abe85cd0a96528c6638ed91b763f740478b091f7536ee9e283b902e60e2c921932897df2fc45f781191b46043c03781b5025636f46dd91fb1b8e087c3298bd8a3f749946df80d7076a111410c8279008655e40e1824f259136ee6d18dbd24ca36fc6dd855524ca36fc8fd92f71b8e082497d842323154bee1da92c9041218e401d853709e21b7c9eb52f78e1a111429b84f0a3f72fc45f780d71b8e194c10e8bd9a7922f648fd47cf804a006c16a87cea5cf2ef45df875116e50466092811900dd4b6638d83e7105b15e44169470a53b080c883527fa8f652f421a86f8a4db4e341c9524b877201925e3c6b30d620eaa5e2cbc5178e1d445bc443ba43610ec2e892eca46f0a4c1478170a3f71c34a094ce999d202f28fac703042e52128dbd3b72be13ed625b85bc98cf3ed463386530422423a878d14f0c0d3ed68fa8e2698cf0dec771837d1dca47ec6338e27076e0dec771803b1f69319e8fd854b06f63b8c1be8ee51c4e00ec8db838b104a1e946c7804f25ce152c1bd8ee31c4e00ec1c588250f62206c413837d1dca0e04014801d06fe31a463381c30d4219dc8fa94711dda51fc37b86f51dc208e487851fba3f6389a905c31503fd47ee1ec91fb040613148fa51fba3ea47ec1ec8029003a086c97b81caa3f747d46338c6904360f641c08029003a0dfc1be8927038e4c1c30481d9248e24a42c9892ca3eb0dec771837d25aa3b928f3c6ef0df6474a8eac57912ed46de1bd8ee306fa0edc772514f8dee1c248e950f1a422509c76f50e3893e1b8c98f41ad806a06b2598c5cd160e))) (q (ReplayFast.packedGroup 6 0x9fe0a68a2903e309fc0f8812b025e049c723426d808609b4216850f077a0edc5f4845b1b59143e02185631b5632841dd845b1ef510b61368563085a143c6be8c3f0776116c748450f877a0edc5ee845b1afd10b613683370ab617e430085fb085a0ef41db89e108b6381c34c86570b0e38346068e0a885b09b419b855b0ac617e434c85fb085a195c2c3850f0776380c6fe8c0d1c01143e2879092885b02dc2908253005a158c2fc86df08b65804698849d0859143e34c86570b0e4264606909684db1804136850f13c2007405b84010d9a17e41ee85fb037a109c12983370382010c2ad845b0b7a195c2c384b7028e1a3a287c337008600b42b185f90bf6152c7218d7318560e2c22d881b1c8a195c4138433a8e23932136c0b70a42094c021802d0ac61b7c136850f1a6a32842198d308a1f17ec0de8427016e148412983370382010c00e802d0ab6158c2fc86df08b6195c2c381970902123c20083dd0d9a3f1c24e85bd15ba12dc7be814714bd09b605b81c1037a00b430085fb0a960e2c99289e11036043c413826d0a1e0774347c1970902123c4fc8a048a1f094c19b80430bf217ec6d7845b1f0e51c432b8f9483bb0774898426d8a964c94096931d005a0e2c40d88270bf618042fc89e1066e143c136865787e2183e5ca914b0c61143e02186990bf6195c2878db71b62116c8a68c0c8a1f0cdc02185fb0c1e143a32bc0431eb5183e31f8bad0e363d5a287c0431f46116ca388f8e83bb156c43381dd04da452a266ccbd07de1b342de445b802e17e4b0083ed100510ce24f842d82662b72213c6b114d509b62fc85fb23ba51bc1364417866e17e42fd8841099902de19b85f90bf602dc20b83f10c61105e2fd843284db17e438f91dd0d9e16f205bc0b704a60cdc0e08043037a00b42b1819d0c0217eca6a86990a9645340cb80b904da37ec84f90910dfe51c42bc83bb1e22426c4178ba9158a1ef427c94ce84db09b420686ff07be105c6cc8e051c260edc6584417877a2b14551842d071a281440d8453082e1ecc4138427215e3c6c28794ce884f51c4a1c8f29218613dca67426d9efa36bc20694d507e20ef41c58f87251e3e5205bc3370086158c2fd80b704da127c2138e431b561034a6a843307e201a41ef8f7b1f060de41dd94710af220a45d28ba90c1e1fea213c0b704da094c19b81c1008606f40168563033a180434c85fb0a961034a6a843307e2065c05c8427076e0ef46d6442787162b14551881b084e1ecc4138a0508a6105c287845b1b5a362c9498db488b7533c22d450f89ee13e45c7445b9d8a51c4766426d808600b42b185fb0a96116c13644cd87ee18c222dc40d29aa1bfc1f88f891b623e6c1db8323a51e0e2a136c6ff1efd02de1298043003a158c2fc86990bf60c8c229841907ba02dc136845b0dfe0fc46dd915d1d2a37f478990a50af24a0a22dc54b1982206c41394d50dfe0fc4667840f9d3e3ac49498e3284db02dc34c85630646108c19b81c1037a067430085fb0dbe152c24f8433032e2b1435a84890172148c2928aa304da330407588230d1e02744f78a030b3a2802136c6df04da399c09984d684db1b7c42a88570d1e1ec4136943b1d061c0c74d426f9f9e135a075d43f198102de2fc801d00861a642b182530646114c20c83dd081e105c19b81c1037a067430085fb0a9610cc0cb84cd156e122437f80b9016e195c07585b50b36143c5598abb15da2b54134875f067e13d4453836281d709bc2d18bd316a62dfc5db8a0d055a1d2c27a80c900b60614075426f95e22ba456b839d09ea36ec98e8f38816f28bc554850f15e22ba455e8ab515ae0aac1ce84f504de02dc22d432384a60cdc0e08043037a067430086990bf610cc0cb8aaf099a2a9c2158ab713e6132c1914ab7956e2eec2d18ada956f16d42cd8ad8954f2a9c2da859b15a12a9e5da85a315a527ce5178aa915a6132c4f94a2f8b6a166c2878ab315762bb4155875f154d27ce5548a2f156a02844f982cd22821c0c0a64aa98b462f4c5a98aa916fd2abe5628a050856132c1918aa395462d1458d8acb175a2d9c554c2ad0e962aa2551caa30b3a2c645a18ba916ca0ab45614aa395462abc55b8acf05562b0e3af8aa985f62a9e19f914904dd28165c48ac30b3a2e2a210c0170032119421083d30759223e2918adc86470c8c05c814d14510c8e3818323187628a2420c6b1003a156c2fc880907ba1b3425885bc90071bb41d644db896616f2129c5fb111e136c0de8253032e10ce20683ed07e24532129c4db111e1bd438083370382010c0de801d005a00642ad85630bf2180434c85fb0a961ab48a0828d05220b3495f921b0b7a45bc24a83dd182e11942c5870122820a4461d870d07e2094c266843300ce01ec5028c0d076e41e2219c50f0b6a168c5a982fb0865143e287859b157a0bec55a450f95760bec55944cd899a2aa42cd8aa6899b16d42d18b2c84a71c0461d914105220fc4166849508aa133428783f107be094c4208dbb2132149c809450f8e024504166849508aa043c99292871006143c606863f2a023a7a287ce391d4a36240628d0089b7139400e85f91a4e1c3400d80190c02136c2878717244d136e386801b0bf2180426d922694bf04644fc8a5e89b7006430085f909b61394897810b069e041c2708b1d02e203642104b1d89ca) (q (ReplayFast.packedGroup 6 0x167464548818c720f641e887b3104e2c8c4408eb890cf090c48381eb07020dec2d485b312ea25ec42bc6932911210658982311c051fa62c8897683d7200c03382030496091c121823512f2245449d8841019639cc71c8d8907ca00d41dc898d080e26dc0be81851a79032e0e782b31006019c10182310f4e1ecc41381eb19e633d463390f51bba4ecc0658d0083d7080c11887ab103e1e9c3d981cf06760acc0958857184630846d083e500a21fd43f48cd703d5215e10182310f56207c1dc8065085a335c10d8efe90830dec80e8e9b1e32380c58987a70f664ecc51b817d214e14c44db4809881225b2401c06704060dec1be8ea5204e4264095803b00ee1bb63d387ab0f66207c12586ec8e6b16d4a57471f83b2241a376c37d06f642647528f230dda0ed41be90271c1a1bfc51b90b88ddb019495a821b20ad1b3e2d6897a8d6b0c740ff468fa416070a2fcc7b523b61eda2aec6a3050d143e9b5896e8a17270448885b3138513362cb898a886710cc49082ef128910ce17482e7123907761ec81dc87fb0f641e883fc885b4d8c9418597264906a600881a8882f51c475c440f87b2087487843fda8da35ba1efc2030a96441a1d9cea51b123ae49a88eb6866f0e041bd837f1a8a351c37c42f98d32159a13fc8d112b60be44be426d83d20ef4a61426582624842129c4411691077601481fe821b009c08383190219075e2e383f10ab9070610d8ca68247156c2b0856329123272075d425285902de13280970b79023e021825301d61c0c0a680eb03821ddc047870304a6010c0de85fb016e1ac46248c2d187a04d451640b781d607043bb85fb0c0217e412980b713c200741fe83dd0e060cdc02181bd0ab6142c09181d6838317ec30080b713c20ff420380eb0e065594b07413b9b0651c474f408f8276023c0758703016e0ed412981c1008600b42b186010bf607c40a680710f5646541fe840703ba55941368a331eda40149a68f0084db0984b0741dd816e094c02180eb0e0605340f88337037a156c2fc85fb0eee075e2168a2c8277023c09d80eb0e06094c02185630dbe30046d58c03299250ec3d69113099a37f48f98dd0811f023c09dc0eb0e0602dc1da8253008600b42b185f90c0217ec2a5813b195632a47be8daf0716206c3d99325225e075cb07413b84a6158c0ee8d311a6602dc1fe813a83bb02dc1da854b264a152c01680b7076a0e2c40d87b30c0217e412989e101d61c0c021801d023204c4a648d150a160f7489781d787be088489d8bca827703ac38185fb2c1d03ae2a586010bf202dc1da80eb13c204ec021801d07fa4c941ee81d703ba04cc0908beb0a16368a0eec2530086303c6d7850b0231075e129801d016e0ff42a585fb0c0217e41da80eb13c20f74376813b264a00b41c5881b104e010c00b808f1fce142c358946d19560ecc6ad812528e2336a047c5f9003a02dc1fe83dd076a152c992860113c2010c090826d0a16023a075c0eb0276075c05b82530086007401685630bf21b7c1fe83dd081e127469981dd04fd103e00e85f90c020f7420789e10a15103e2fc801d07ba1274075813b03ae094c021802d0ac61b7c22d840f1bf6223c6fe440f8ac6010c129813b08b600742fc83dd093a03ac0eb802d0dbe09fc84d8f7d1fa643b4788427f95ba148c294901683af094c02181bd003a158c2fc86010bf60fbc1ee84b503ae116c13f89e1099909fe35886ad028e28b20ebc5f9003a0fbc1ee84b5016e0ed4021802d002e18042a589e107164c944208417099a1bb440d81190766209c5f58ca528e232da09dc27f04a6010c00e85630bf218042a589e102760fbc26683dd2a5e31246168c41096a053c6b38c308277094c2b181d7189204ec62041d78bf618042fc856304a627840758337008600740eb8e431d2a3a4c21983dd081e142c89c443387e20fb48a68e9924923a42207c5631afa010c72186010bf2278400e83dd0a1639540448e511c59075e300825313c209fc19b80430a1e103c376813b1d4e3f9c0a3816b03ad04ee20783d301d602dc1da8043003a00b42fc86010bf61b7c2a5838b1036208441391130276473498184291c91103e07580b7076a094c19b801d005a17e42fd86df0a961cd4b00914d0d1e10cc207450f8c022784285850e8d1f3a9c75592491d39103e1c5881b1042209c88991cd081d143e05b85f9003a2232219d3bb027709fc19b80430bf217ec09d8d7329aa195c2198e44827703ac05b83b5005a1b7c21481291cda127c2918b0281d702dc1da8253008600b42b185f90dbe152c09d8c591d36316c7278ead08521334759849f01d62c0c53881351cb22c1c03344cd803a17e4266413b84fe02dc1298337008600b42b185f90bf6152c28783b5264a29c4aba80670d1e2c1c09d468fa63a2c1c7a5450f9f0a4284701813300e21e9ca6a88270cae4264a3890ac8a171b3c7da445b8232116a216c3c30859116e8bd8f7c885b195c2c3427f880e02da136c133025a32520eecd330266328a05bc253008606f400e80170ab617e42fd80b703ba09b413f828d053245040cb880922960f7428583ac84ff09fc37b85fb037a02dc0ee8427003216f442081970902305a13fc5fb037a010c12980b703ba09b400e86990e260fbc366426d8e061dd413f41dd8bf606f405b860104da1dd40cb89e103b9) (ReplayFast.packedGroup 6 0x8cc35d837d0702161c030837b051a0a5c15f8d0b1a5635041b9835d23a91aee03082330422423c35d840f07a2583a35dc37d0702161c1bd8d2d1a8615e431f89c881d700a400e80ea8ccb50940e144518b422452119c23307a20f64323946d07020dec1be888304c6114414882cb0d76162c8e986650c621b2c58b466587020dec1bf92bb0ada4c1a228c3d9228245cc349860284c70a34332917284670f443238caf07a20f64323946d081e01841c0837d046627444e481d90b162b2448a8299172a27042db8803131a101c2284233881e0e041bd801d07a20df4119825f04c20a3414b82991a16098c2c58373046a10cc4b2423387a20f64323946d00c20e041be823303b2162c5648b951082270c48b88030b6a1144203880884670f441ec864728da18c41198bed1006441a420c0610e9a16cc4888803123120264c785b31211200e1ec838107a248343659166881f01841ec837b07a2103c4018d430c8e51b2401c37b06fa34b435885790c7e194c4e446ed8dda2732207c653081d1fce12085b88f27241c3a889168ddb272c3a889768dd725b44c787511321103e10e83d906f600741be908f2792103c15f92a3180234ac69881e1009e0eec61f92cf27dd1a061ba89d513a21d144bc45dd829e4cca18cc31913a627443a8897888a311444dc89bb0e9a26da228c45113a61d644eb44518ea61d3c4e843fd929a1d2c4ac437586ea1d243ad89d887670ecc3a4875513b50ece4ea873f13a50dd64bf874112f50c8e02d88c486330c644be874d12f50c663ad875513ad0c4e3ad89b880e704847e1406186f60c4c03990ab1a8e351403083d10632194cb07908e86330dec03983132156351c6a28653081d0c4e03983191d6e194c18c8d89006a01cc75b8c5b18b20df4acc831300c20f641bf83d10c0a181c847854b0b7a1b2c30783231d710c661ba837d2b3201cc18983810632193432985872976433a1bac40906330df4acc806506262aac1ba804f00760df4acc806107b20f44302908f0a960e2c40d882724520ff418c437580e601841e88c251c3e194c8478319881e583a039c37d063201ccacc80d680e70c4c030837b1c060eec1ba807312450dd61bd8319203a0c4c70183bb27c23e1403083d90416082403390d5209d01ce1bd83131c060eec0278319203a00bc03080730f4e1eac20387b3232a249478c805f02f64eca19bc15b26650c66030802924420dec74d85d906fa0eca189c37b06fa3a9484c95990626035c85e431386fa0dec84c95991d4a409c6a88d4f00c20f64189914f00ce04ac992854b09890c4e03083d9194d07ae29b9558821b20244bc40cb932e101c4c0406183d6018400e80270626032c67480db08a1032e0868e73066e3ab4065837d1d4a018417283751c9e10a409488ad11aa0cac19283210632051c4d0894912de257c07984c10d0e05f419c8e3927661bac1f287b50ff620742ee8cc088a3043473983371d5a0c4c2928eb30a42032c1be8ea507ae0f446c48035077229143ce8b0d1c710c4e065810d06fa3a9422883131d6614c445d8d89006a0ee452289870f3e1024248881d136e26e42d2838a862711440f5810d1c72043419b8ead06fa3a94739806100a64e44af086810626393a228c1eb021a39cc030801d004e036c67484179c9e037c6c441eb821a362421180cb021a0df4752803507720e2441287a503d63984228810d1ce601841eb801d004e036c06f8e4f280204f4aa541eb821a0df47528e73066e3ab4065803508460ee41c488250f4a208488987c51036209c8778c5b18b20f641eb8117094a07ac94b84d309ae393c75986df0896474c228817b24aa0b3c36e8729082d11461be810d1d4a013c06583b929190cde086837d1d4a032c1db83d700c20e041bf810d18b6316437c83370a6e13a421180cb0286393c0a08e611ce6362401f80df2256348219bc06107020dfc0868c5b18b21be41eb8c6a86270f5c00e8027280204f418980c283d754c4690817b24f10436086820301961bb4118410d821a080c06582310f56207c0308217180a3cd2086c1eb0406032c11887ab103e1e9c3d9803b00c24cd49d9814f021a085c6028ff2821b0f5c08641eb86fa409c10180cb04621eac40f81eb180a40da0f5c21700c1032e1bd8f1900c207ac1bd8e9b1a8e40746a2812d0226049406590a11fb63e148e9833708a241ea0f5c37d06f6426402983e51d36407403083d7004e084c8278039266a4cccab88fda81970dec74d901d07b20f440878113166e3f6a030c06103d60e041be858704860e041bd8881122616a42d989bf10ae272a030c06103d618e4401806704060f641bd83d1046a18cc3c9840d114e080c40181eb0c72018411a83d907a218cc1c0837d03b2162c148829d06e61e4c1db890912da032c499479387020df40ec8067076a101c4648ac90f260f641bd83d1203a3c643f9884091930e041be858b0522076403383d907ae0dec014801d004e1214441849122a2450406081c909d2180caba814d25aa232482748a7a03a380c78c8841009e1e9c3d985312676429a447d17f227522061c0837b0b3216742c8891710ae2442433c5990b3a245a119c63907b20f4431989cb046616cc48940619b1238e412388671006013c1bd8e9b077200d473981eb11021e74994806102f24ecc3db882b111b)))) (q (q (ReplayFast.packedGroup 6 0xc944be85e912411ad655d81a312ea08cc1bd86b512fa1d943d085e91242233c4bd8659036e234e2d689068cb325d41c08029003a0df40e481d90cb1233e35a81a301d60f5c014801d119e13a434a93e30d7e0722467c37b00c22aec35a897d04661d943d086e501d60b4400e802709c625bc441848f128a22d40608a2e8ecb2aec4be80eb00c225e43a9853712e51ad60d180eb05a22aec119806109ca25cc35a89790e8e1d644bf82c112f51ad655d89750052007435a897b22be564235acabb00c21d0c4bf8a030cb3164c4bb41a381d608cc1c0837b05f208cc1bd83d707022c948a940eb85a2068c1ec8abb01d61ad44be40eb957608cc030837b01d615ac4ba903f0dc61e844bc85910b521c7a191c5e9034a2484192894481d703ac03086df15760c644bd874f12e61ce44bf8a0312ee167c202896c81d70184119837b15060f6401480eb04270c9490540eb8052007410c80eb0395068e168837b00c208cc1918a8303460c9432c82130ec919660d180610dbe2aec32c476586f6018411988e3119e1d5c3aa838106fa15bc3b289b71382254c23c89ab034a2454245898d03b2234a471d04d0dc64122469c39d1391233e1bd837d212a1b8c8484765846615bc030875706f61e84371903f0d1f102c4d841a380c21d5411983d900521a3c46781a32b1e15bc49589c111a617a43b28952834708cc2b7837b11c6245449589c10bd2068c82648e3846615bc030837b0f421b8c82488e311a617a40d0891091c70dec82482330f4215bc2a989268d1f0dec030823315060f64014801d0d1e0dec030823315060f64014801d119e509490581ca919f01843a886df15760f640148319119e28a2191c3d906460b4435ac2330e2a0cac01486b486470c8c46448d7938a164c37648d180c2275c3a289db15760c641ec8029119d071e119838106f600a400e94d3038d233e0fd83d90052578c36b81fe9193018452f89bb1576229e20583188cb3092c18c432385a2233c46888a306460c94a5543239146255c19186bf046615bc4e2837b003a009c34a89a11192231445386590142154c7c048c987020df424881d9132216544e6432392ae08cc2b789c50d160dec48c81a520920c8c030837b091e26ec2948ff886470dec1bf88c5114e11d434a8453135a026406484850646469a453c8c506f6007401389a10cb2229a2b7c38106f615ba451c23307020dec138819d005200744e2888312ae072434588c9137612044d0848f118a09cc3f8883908f2228c4d648c980c20e041be875f13a607644e6840911912346014801d11a203ac44181ca91a30b44119838106f6234c468856f8d2615ba469c3d90052482ca5548d1919e27144978abb046601841ec837b0052255c17d81a7209a40ec2f2832d13a607ec16d8629274627344ed874b1376122c46448cf85a208cc1ec80290e2a1a4438786d1118f0cac0ff476586f61e8482681a7125512361c08a8085a32aec119806111a22b4424688df05a21d5c3a588e111c61a44365870e85a30b44466848d11be235c2478027003a120405e88450d5a097c34b91d319be0a12168c8d7091a237c5688abb11a208cc1bd801d06fe009c13382ab118e22bc05d88d311c21c5434882e508a61c3c3b288d50da2238c346917d119e0b443f648d384ce123446f8ad115762344119806107020dec1bf86df0eaa1cfc54188dd11c60cbc3d091370dc61a547be80a111a9231e246848f11bd12365688abb11a208cc0308029003a008c01387510eba1d143ad88e111ae238c46e87150eca4384365916d05ca1a6c34e88c717a223544668c43115e12342d588d295a32aec468806107ae0e041bd837f004e2b4456a88df0eba1d143ad88d711c6237435790e10d96060408388c70df2474c86f869d119e23341738fc31e0205448024ad595762344568823300c20e041bf86ad0a6e235c3af874b11ba238c569c1810df20b02568c06107ae13b447084ef0ea2120446f4acf93a2275439c89d295971d0c4e84ac999421be2562c5e3124d2b0e2889146957b007401380bb0906030a501c38106fa280a55dc24707b200a4a4c4ab7923226442d789c4956b27042f489d28a172b24285445b88b6481a559c3d90052085c0ff4aaf955e2acc4de873913752ace3a1874f13b52abe4eb89d90e7a26e2554c69b08a518a61c0837d0c52436a553c0f51f8506868b881a10346253a551c97d00c20df418c897922a21d4c4bb8973073a11e44b8432386462642538ca6b13b61d2c4dd4a6b8eae1cfc4de4a5f8eae1d744eb4a05940a275c3ae89ba94670f641c0837b0c0e180c10f8296945f02847b64a2da26e07fa514c9d90e7e275a207d425081d28363a78972940b1d443ab89b89407189c2c3471f87020df438f8976940316bc2db89c290cf0e041be89bf03b224422d2c9cb0b4a26fa228c86708a227424fcc5910b2e24524f9c6af0d96474a4f7c97b0b2625d2492c405051924761558c1e919327142ca8990851b0a349a98988851b165414648ad930216544cc4881929e266445e89a7055e2202453c0a11ec1220605081be90af132446b484186f60df469685791a852026404892c8f271e4c48c480993ae0c0c4bd48038af23a6235dc37b06fa419c2bc906e881f0e041bd8029003a50b414bc6930ad908ce3298232851b164c4c74233881e) (q (ReplayFast.packedGroup 6 0x5cc24188b48d6b0f5c013810b1586041a122ca290ea21d144ed421384660c9c0758027021e0f5c08583d90052084c1bd824515de399c08a8e54848b0dec122468f81861114345c0eb021e007401380c30d362aec11980610e1e2af436587990eca25ca178c061157603ac332837b05e225fc3a1897309c225bc05183fd1eda3d440958e428ccb043c1eb837b25ae32846618111057d0bc636586af021e0f5c1c0837b06fe009c37c91d30d3625bc27580a321c23db408382f121be256a272c06107020dec1bf875d0e8a1d6c272869b08a613843cc89b70d5e1b2c0c0916e89cb1394075837b08b608cc38a80eb021e0f5c01394308bd30dec22d44e581d6043c03083d706f613ac27285e91eda0d747a845e9821e0f5c1bd802709c6438408390df0bd219944a180a312bd19961758aa68bd3239c05188f089cb0f5c08784eb07020dec1bf80270e160ff427186af21c244dc37c81070302330c47d80f512cd138e4d180a312b10ff61c0837b06fe328c56442d181d62aec4bd823305a20c9e34e86d1062e1c42168c10f07ae0dec013810b12d20bac11b82459f8640140898e82846f0f640148213864e07fa0d2c10f003a009c06181a48393267c119871501d6043c1bd8029003a009c387916d0d3a270c4aa80c30146069418d81cb125a071e0d38f60834b0dec08783d7004e042c22d41a3821e0f5c1bd801d004e1e644dc86af0d9608dc0c091d30d361a7427580c3133e255426580a31ef903ae119837b00c2084c55d80eb0702159c34c83fc81d7071c10981a5034603ac1688abb00c20e04014801d06fa07240ec82450ea2235c3ae838106fa07642728843064909160e381a5005200740e581c90426068c07582d100c2138c27289b9048a08da271c38106fa069400e81c7005207240ec82131396068c55d806106322494502432987020dec6ab41c780c2084c55d823305a203ac0d1832909c60c640d2824b038d138e119837b00c2084c55d82d101d6068c19483190f4206940dd81b711a21d444e185e91259084e0d2823300520074109959104e30e041bd827086471b3c3af87491379084e19181a300c20f641c0802906fe078410986b50766138c1b386971459138e03082130346078435a9425034a067407584bd05a2228c3aa875709c5084e0d28883048a084a191c32305a20694119838106f600a400e82712a190c8e347832289c7254c4db89c10d16247427184790fe226744d58839082210ba109c029003a19940e541a581d60b440d282132956050c142432980c2139419488ce842706940d180eb05a208cc0308213118e1394467c69d22ca1e62109c3d90052084a463c06115760ff618c88c7034506960d18abb00c20ff40d288c98632231e2058a048a9f1d4446441a587fa068c07582d100c213940d28313846e0c4c4db42378ebe1d744e841a580c2068c1fe82d101d613943cc86af046e0e041bf81810df2231c3ae8955119e06940d3854f048a24b2467c37b20760d747fc48c79372231c2d6890e918f0e041be81d91087164c4d947998f3226f43a289b88f331d743a589d88a9f243c3ae891687fb068c07582d1046601842a784e50d220ff434782c10d7e243c3a5891a8d6b0b4407584e5034601848af86b48d9f27543a589b68d6b24543af890e8d1f1ab4075838106fe15be13186f887fb153c34882d101d6139411b854b034608cc030837b07fa19bc67c8711065606821fec6910d5a0e041bd837f0df2474c16086d107fa069481d82e712c21d2c4b5454f846e152c2a7856f156e0c8e19180ea8adf03ac1eb8485091613a22a7c237034603ac168806107ae153c2b7840b14d613a42cb85af140612144c5456f8d061d5c3aa84bd12a626dc23c81a509c626ac48e899d082243443f8454f846e1a0c0d180610eae1d5407584bd05a2153c4a989b708f2138c4d5899d082210bc42187992846123c460454f846e1a0c0d180610eae03ac25e82d104660dec3d086e106462414487825709c611e4485890d0d561044217883d10861e6c3cc854f12390c8e1eb88ce846f068c07582d10466018411b838106f613941919543064b26c43ae89c286470e041bf86ad0ade26c43af874b13822b4c4e342378346018411b89c50eaa1d5c34789c0846f08cc1bd856a834708cc1bd81a30ad62aec1c0837d12ea1ad4191897d046e241c0ec924713de25da11bcabb12ea0c8c4be823306f61ad43d08181034603ac168838106fe08dc19583250df2068467e423795761b3c1bd81a315760c8c4be82d101d613944b988c7128a069481d86b504660f6401486910e221b444ad8433046e0802463cabb0466018434e94ab0e2225ec36587658e8625fa191c23306f61ad43d08abb0bd22484191897b048a234a191cabb04660dec35a87a10bd2248403086e5034603ac1688323048a241a191c37b0f420df446383230eca411a463c37b207652ac0d289448ecb0dec3d0814302820c8c7fc91551f6e39d499a8ef28d6b03ac1688abb046601844bc86b512fa0c6455d806112f21d4c4b983d109162c2a35ac3d9070200a41bf84e512e61d1c3ac897f12f61a441609137118d068e1688029003a068c35a88e30eca0ca419581ca91c70b4401481a3003a1ad4a868abb12ea03ac11983d706f61e8419281cb065619644bd88cf8d7e1a548a943258652) (ReplayFast.packedGroup 6 0x1ab41ec83d7003a009c247869723a61b741a4830f063e02f4422423781460e14341848f110611e445b8947130608ce20882570aaa153432e827283471c6406380a300c225f413f873b090225e44b781398426122c4ba838512d9031e051806106b6031c38c873f04fe09141d9848b0902084c4c889a1070a2712063c0c70272275c030835b03461bac11985b70f2508ce4eb80610dd60e041be81d903ab167c37641a382720184502835b080a0c6209cc0c706fa04e4a129151042624644e6859d13a504e606380a300c227140d181d50271068e06389c50146068c4dd81d5891626441c284811341068e06389db14062734354888312ae095c1558173132212144d081a30d7e11ec248865f135a23149d180c9030a24fc3ef833b03a643ea0d1c9c50b2e24620b9c9c501460ed41c289a10d2a1afc55b40c780c21d5c0d180c702e629c409c95e30cbe1afc11b4173818e068c051848102e60754245862905a211e41ab862d2bc65244399865f0d821b5c279848f0d7e08cc0d2833d05a6242c4cd88b9132a0a2c4af42d3870a24444df88bd134e258c145c2b303a203241ce8259051508ce4848981131222dc4c1895d13160acc0e8868501921aac2088259067245a20eac17300c21d5405180eb046505ce030875507020dfc1be94250d26454424782130766267448a88c1139211e489b868505661aa40e889ab12ce032412c833905da1fd43f6917d1106254a063c1a300c2028c06381d5090205cc16983b30916084c16842d380c21d5405183d907a20df4a48848b05a64544109863285a70b4c4c689091312189c26642d381d6189c16983851222168c4df42d3915a266a0b9c0a3284a122c16881730cbe1afa168c993138e0e144d141d580c21d5c051838106fa29c449b85130676269435581d5284a220c35f81d91362253434a89b304ae0aac4cb81d3070a261c24888bb01922bf20eac061027208dc53840c7834601843ab81d514e204e449b88f5018e08de11b89b10427084c2074237921e280c2cb89b2818f0cec030875701460e041be942511061afc0ec89b1129a1a544d982570556265c35481d3070a261c24888bb2846031c87e41d58816068c030875507020dfc1d9893b11f6120423c833b133a26ac3558237138250943498915091e44dc15981cf1182259c0bc825905da07541b0423780c21d5405183850467122c4c642138bfa09c20d2c8f7070a23c20d1c061140a0d6c453417386b2539a07ac385136103ae4e083851339027698f8949013a22e2051c06106f608cc55d80eb021e03d40d18173042608dc0d2827f01460ecc3d082d113b61b8c7be848109c50b4607a8061046e028c1bd80eb021e084c0d2817315761cfc4ab82fd05a2231404e8f6d065e0b642f442d181ea01840d182371576123c13f40a381d6043c07a8237042606940b981a3157608cc030837b12fe25f44a2873b12f21e843718f7d013a028c45a848912dd09fe538897f12fa1cf44b94263864625fc3a38978846f08dc07a86ad07020dfc2b780f50d22084c075810f04660f5c1bd80270e221b44085826302323a0c08d8e5484c73db479f811f1c8508de07a8691042603ac087823307b20dec1e887150e1e2cdc22d421382e603d4075810f003a009c06184890175068e0d180f503931a440e3c26313e5068e07a80eb021e0f5c00e802702e6071c24484ef0186068a0e3c0eb021e03d40b9801d004e02ec0d181a587ae13b424084ee834703ac1bd927282e7220c07a41398272274c3af89ba82731d543ab89b681eb2aec0308139119204e40758173042625a41758237004e043c1eb810b00c20dec0d181c721c223f407a8cc313e6072434e81a4842704e411b827f0426139412f869d13e509fe09c854f00c104e611b802701d6043c1eb817302162aec119806107020dec4bd82d1063225f413f87a114061b84371874f0dda25cc09c88ed06b21444398865f0ace27ba168cabb12f608dc07582130cca27cc34c89750b5a164c38f421381d6043c00e802704261a3a11bc02701d6043c1eb817302162aec030837b046e25ec4bf873912fa0b44169868b08b50b4e55d823705a225144bd806112fe1ce44be82d301d6043c00e802709c2030c17842d180c22aec11b897b12fe1ce4109897c846f018455d82d3048a08dc29b82130d16139211bc061048a2aec169837501d605cc4b489d105d606040e381c9046e0696087837b06fe069434d8abd08a50726075810f07020dec00e837f004e0b4427086f912aa030c4cf80a31945071e075810f04660dec00e80270e2a0b4427089550186267c0518f6c82e703ac0878abb046601841bd801d004e05cc1ba82d3038e091436883272926030c272899f12aa274405182fd03920ff47b641c780c22aec0b982d306ea03ac087823306f60074013897b12f225fc39c897d0da20c9ca498945018625bc17880a30e2a45b418d865912ea071c49042d38f3248120b9cabb00c20e041bf913702e60b4c502897b141a25f2169c0eb021e08cc1eb837b003a009c193869b018613ac939417386fe0e0489b86d701d6043c119837b003a009c35a90df02e60c5ca49870b0186116a0b9c0eb021e1ad486f83d90dae2aec119806106f60c6450195e30dda2d54202856b051904e64ad810f07ae0dec07a82d31fa6201c27787d70272))) (q (ReplayFast.packedGroup 6 0x40e08080610ec60724144836906760ce40f98103112a218c86e919f05624a94474846119ba1262158c4f30a5507ce404893d03e625a20e4c1c9020108fe50184cc8393205444881031406272c2d1824f122d040e03087630206167c50189cc820307244c38abb12da08fc17f898f0eba0adc03082b105761d8c4c88101060620544488102860700a400e8023004e0d8c14490dd12ba0b9418288ef0dae0b8c5ce4101932225b44c782b70eba00a400e8023004e060c0be8b9d11de0d640678103112e205c1b1810112b90ac64b6898705fe263c3ae8061056e00a400e8023004e1e14181818302fa06145ce88ef116e2f9c1a8894705622574449880e8607264c19f8987131e1d7403082b703020e041bd8369102a2244a4a89810d360c0c35991e7049e159c2d643039022229440a8891131e260c27a867d0d6d0bfe4b6861b13261d2c19f84e500c20b943b98991067a0c0c17f88ab1246251c40b83670b32242415983688c3706043b4861b018d0d9623084928577126c4b68987131e1d74030876313220e041bf82bb05fe0bb44a3895d0d4644da15dc987131e25b43ae80610ec6264433d88b70576225c40b8185056e0e041bf8fb306ca24cc19c895d047644dc34f85ac89cb1d2c030877313220cf44558817115220d436190e7130219fca0f818509c919fe15a84e5891222da19ecc97067a13cc27a88ef09ca260a2ccc029003a008c0138183030a2e748cb88b685970f44206423f87a210340e4c40b131a072411f898f07020df42cc81d9131508fe0e482cb047e26442d9c775228108fe20581c9034e26344c586df08be16444c441c98816263448485b3131e07244c8810d0ed616842ce898a839316cc4c7840b131a0f64014877500c207244c9874912da0b1c11f877b040116ce484840b0b6626322d6c98f121216b44c44665933e263c1c289c28cbb0e045d345e984be1a7433b42fb85f6247a191c9750e96271a158c5e905621adc33f894886270c4c4b9897b0eb225e2131c263064625ca316c38106fe1bcc31686768cb325c427a897e8c5b0f5c01386d10de2042c909462b8c561d1c3a089b88c572b2c4db461b8d2227ca2f4c0b50d3617a230ac69b13e517a61bd837f09ce114a2f2c38106fe15bc28586b10b421a6489e45a58e821d644de45a187020df42a78586880b168420289d48b43185430d89c8854b0a9414c91e68b2b26842f1899c8b270f645e686028b0b00ec986456f88a2244c4e485b31395153e1ec801d00460f44013837d172a4bdc318454d8b3224b2289c38106fe097ca7245118d5a1abc3c144f789ee274427b89c90b26270227bc5a50b2216644e144ef87022e82272c37f06fa036423842bb85761ada271c2bb056a25ea266c28d10ce262c2d589ca88c3031c1bf837d01b211c429994fa818f031c086897c817b043405e89da88bf0f641c0837b052e1a4c0dc86070acd116e22d892f158a24aa22dcab50bce17944e2440f89ee26ba202c613139d0ff6308893886c70ce4176836287c327042ce89be852f0e041bd829685a700f416943b387b618aa15ec20b057909fe617827e84c71484131439d806a29121bac12d261d0d861bf8cbc86af0874a544349895253f212bc03704ad0d1e01d838a867b1cf41a3432f843e2cc218fc3ed15590c6e2968a1086330fc452a40b98d2202e218bc3f50b09043636f810c85fb0f9483e42f1842e4c52175c35b17a90b4e10287e4857b00dcab542ad806e5522145c3bb07c109fe02393dc84e700c49464257841655b211bc3792a450756097949a834f0e041be81d8821b2aec08641a1938e16bc48d41398342244448281a7120503d607a8996821b02f4063806112fe075409c89730ea625e41098a0312ea25dc2ca80c700c204e44b98753021904e60ea80c7046e251409c848b12d904e6063813908f225c4240896f01460e144ba94251546241c24782ad116a016c22f4139890225bc09c80a283ab031c4bd8061017a25fc18c874f12e610140ea86ea848b058403742379106031c0308319017a25fc11b86a1140627bc37642378d5e097c8e9831912f6280c37689ef06f64a2c0dd85a10f25075650181d4846716bc48341a386f60dfc34a845282e706e42b540e7857a0d241878372817b02f4030871901ce2b3c2058aae81cf1d0439d89d6817b1c6403081a301ce05cc2408233017a09144ab80a306fa11e4245848f135a26444628385055e2714a129151123208dc4e640bd8902097c05e424580c21cec0738173090208cc051837d12a611e4245848f1356263446080eb055e50948a88915139208de02d839d08bd08ce4d0873b133905ce0b9873b0e7a26da0b9c9d30e8e26ea073c71900c20f5c00e83d1004e08cc0b9849109161214462847b1376220c4d084e9135a14544ab80c109ea032405082af10923e44425852901cd05ce109823302e62642119c2130302068c38c80610e7a08cc4d88481017a123c109894f0916120400e8027018212044cc88bd01420abc4c480a308f2269c11b8867073a0ef422f423786f60df48a242338d86018439e86a701461a0c11b84910916121445d847b1106265c4d28233129908de030873d034608dc122825708c2265a12bc48107020df42d7890b03b216544cd4245930e12044c042378d86018439e86a701460e1411b8986817b) (q (ReplayFast.packedGroup 6 0x210435d91e704c209340e341a1840603ac02d80a300c206dc204853d049a1e2a075c05b0146195407541838d72474a086c12d066d040e3598a988203101449d840507fa2502075c05b0306028a065c05b01461c842a740c781d6231202dc05b021a2aec06381830202043402d8abb018e0f641e883b5034e101c3c5848508f6032c11d81a3020618cc26481a082070434081805b13a627142c889cc834704340818999133a16444cd41a18342016c55d80c702020434203878b090a0f5c9ab83d90206180c0e490c683430404086805b1576031c203878b04760ed40d3848508f6032c08181a1034a13240d181c98486116a0d2c99d1336184c49a41a1821a016c0d089d28347016c55d80c702020434203878b090a0f5c9ab81e107b2040c301837d2162384401a8b5c83432734309893e81970e0455d805b021a031c3c3837f0f161ae489b81030e6e26c44db8973137626cc06589a512c21a0c2f186a90a7e104412c86c705da4d82080c103021a068408081a30916142a0d1c05b1576031c086851102060e041be878b0f0e1ae4068858b0b0e0a6439091d281a303444fc89c90b52244a0d0c10d00b62aec06383b5030714f4165410d80b62aec32a80c68207016c55d80c702060a5c0868183080e1e2a0c1c103052e10240864103820610240c1805b1576031c29e878a8307016c55d80c70d7212341ec81c08207016c55d80c707020dec1e8810d0d7244342b340f991aa027445780a1119903d6190814c81d723042f188bc81d30d34163876d06e5039e07389a111c2132c4dd40e7899e215c46a40cf87b209441238606817b02f43be86ad07b20f5c12f869723a61b7418780cf108903461f08910819f0b1c014801d004e030434b859329561234126824701f1016e02d810d0812033c03080b987020df427b81d90a1501861c0837b05f1016e05c81a507b20f441be80e700c203441318407091e120423c810105124544a12863101d203ac48388b512f225c44bb805b0c2257f2075c7491392168c48a40e99236168c4e740d181ce018406882b70d5a0e041bf81810812102c92382130df20404075848908ea068c04c81a10d4e03d44b08973134a22ec48782590686016c15a80c901d21f1c3fa81cf03a224dc31489b281eb0c8c3a5823281d703d408040e781a21ab41c0837f15561bca068c0d12282033c3ba83d10ee61034348848d15560ac437880d101ce0b0415b83d9003a009c24885a101d605340609077295503ae3b986910d5a18b446e88d90b22236a073c3d122821dd43b984850819034606782c1056e00740138293051e0b0c16686bd00c21c54073823f09ce098c05d80d11032092c23a81c71791039e06782c100c2039c13182bb042603aa073c0cf0a6e1c52067c3d90052033c203840b021a1a443ba82b700c2120407389f302060b1c144860103fd040e06784070b660432073c0cf080e04343ba82b70d2219bc29b8ab30e25033e07381a50306018407380cf08120c4c5558103049a142a0c1c0e70d5e2aac8f340e781ce1bbc0c18aab0561060e073864f0b42060c09cc24d0add039e030813901ce10240e4413980c200a400e83d106fa1ab415b82bb020210340c085ff0bf6491c05c8883229e50b409c81c7076e40f215dc4090172098a15bc2610da20ac2068c3d706fe0f44013837d0216206428d847101a201ec15b806f02363d5a15bc127022a3d12158c6ad0d22474a0e3c43312b60bec4a141a58d221d840e340f581ea0694287428d87ae0f44391851481d7018408082d101ea1d1c3a580eb04a2143a144c1010a1e03ac3a482d0834b1d2c168410d821a039c0d2837b0496093c328856b06524aea0dbc32906f600a400e81b6834b033c08085a1034a27442cd89ca81cf033c03082890d020934067806105121a0408680bd0d320e041bd856d0ace180495d80e716690a2608680cf017a1a6432e423f89c214ec05e41c98c5627642d289d483070c4c3c48060821b04041c0837d14020a34266886703b216ac48b40d181a226f4207890081a3034447a84f511e5034627c84ff1349033e0688183019e040429e810c830707240c141f387020dfc2f441838306199455586148307060c55581028393033c08081a587020df42db859f0b62069448a4183819e040406881830a7a031a0dbc1c30ad506960ec89c883071dc4086c10d13a616c44eb40d18596033e12881810202033c3b780c70c2a040c11f8664819f0404067897b1406167c4bb40cf820206dc0808181039201843b180d102fa07cc47e8461019e0e041bd864f164a124a067c1f3020203440be88fd030a230c067818311be06944e180b5059216bc48b41f3820206040e4806103e61d8c1ec838106f60a2459285fd26550a26080823f8b6e08fa0f9c10103020724068817d00c21d8c501849308c2167c47c41a5820206040e480610ec603440be83650349072650289f30c2a1a641928385132e1d744cf40d1820203440dbc9b91406167c4d941038d3227ca068c18101a228143ae89f30d361a6433240d180c21d8c08182b3056e138c155891713ae230c4aa81c912d21b1c1768289102620d4873899f01a206dc0dd892d298a270a0e4c6af07020dfc36b91370a261a8c332410380c21d8c0e4828921ba0da4172833b0672040c49f88e512620c1436b82e31195) (ReplayFast.packedGroup 6 0x1bec98342e7874e50cc30e42e3895e333216dc4af03990b462e6821719590b2e25782128593174c0ee42a1854e0a840b4952e858f4fc427442c38e0e5492160c20f05b22d8215dc01103610ade35486ab073d0ace1fb946f23710ac606f9448854b04bc8fd429780da4f52146c3f703b10a26659806e84db191c136427184325682136c21d0dee503a131c715151107f616d81fc84bf07cc25d401d803a4b1212dc01d1a4d096600e8e52847f007493a40cd803a0332119c01d265d084e00e91c4840300748d141f3803a1b320eec01d2815076600e938483a3007488241cd803a443a0e5c01d0c49071e00e83dc8057007401541bb824201ba0dbc18f05a5069e00e9440834b444ca9841a390ee4ae20d0c64b2b55065e2e982fc830710a426941779f621ed20bacbe103fd05ce2e68ed08237046c6dc4139806609b2091c7a5242d040609b900481f3335c921921681eb04dc90f40eb84b609743c640e782c20fa4090933281a305dc0be817902ea2792067c4a51135032e01a838e815b4d6c42840a9815a000c05440c980a60f946fb80032669031e91b8d6b02e103060cb911f15c902f600e92031e121cc205ccae52296065a051c3c51529027624e900a80c300741f7852f07ba47948dc8f7480b7012c999402994920802013c3ed077e0eb4ae583aa804707ec89792fc803b03ac204801d0cf2008c2ec848d0052009c06485a104860342013c01d0cf203ac03080230bb2123424280268053007433c80eb00c2008c2ec848d00b6028c3b6876108fe009e00e8027138a1a244d04027803a1a1434189988047018402d80a30046009c3b0854e804f008c00e867900c21ab402d83d906f6009c3018d3b0196474a013c01d0cf2018414b947f0919008e03086ad00b6028c1ec837b004e42a46a091e70046180a013c02700c2016c051876107020df42c38101004608ec06840278046007403080eb00b60f641c0837b06fa180c84a84850b0e15e44e686851335008e00e867900c20a5c246812300c2016c0518777018d0076030805b0146008c00e87610eee1dcc063897912ea16843f4401d80460184075805b01460f641eb837b00520074013837d019e039c07c877f0eda153c242847b09d202f4060809d01ea181c13880b908b6072c84a90a926e2413207cc02312fa039c03086ad01d6016c05183d707020dec1bf837d090a122c35c847b09d225bc4b9878712e2104426491370d5610bc8488d311a5e256c41e91d30d8e1e6c06585770b0e25da073c06101d6016c05183d706f60f44245877d0ed225cc4be848508f613a44b786590a2a132484d40cf80c21244075402380c203ac01182b3056a0aac06780e70812069c248845f118222f42c888be81cf018407584911161033e03080eb0192124445893871165008e0118061056e0f6401480cf00c2016c05187610ee616841ad80c701a1032603082b703b9031e0308691056e1ab402d80a3091a1bbc0d2860103e6071a011c0eb0812008c12f80610d5a1a5c8e986c106b603ac02d80a307020dfc245847b0f0e0a34065913701d60184242848b08f6031c355838106fa161c1eb84e900b60dec064909f212e34fc852845708b2039c292901a81cf26cc4b0857d0aee0732064c0eb00c21214245847b018e1aac1c0837d0b0e0f5c274849100b60dec07385790aea15ec6949093212203e44b088bb132e0ce4064951081f3016c1bd837d0a4a404a073c3d709d2018402d837b139a27244d9899b12ca18ec26482ed213a28cc83440c787020df42c383d709d2016c1bd89ad132a26944d484c9212215e484f402386b60184075805b01460e041bf8409080e121424886b90f0e44dc063806100b6028c07586b9081228cc246802301a20f6401480cf84760802063c09d004e007406083d709d2053204ec027003a03041eb84e900b60dec04e40b9804602e406780eb00c2197c246805b06f60074013837d090a124406088811bfe38046fc8dab018e16542bc80a112a1033e02d80a307b20f4484240b980c21ab402d80a306f61ae460091d280470184356805b01460e0400e8023004e0df42d092f70b0e0a64390818280c3018405c80eb00b6028c07384090f15018605c806101f2069406789770272097c130895105ce259209cc0f9019e039c4d9806100b6028c37d83d706f60f448f389f30d6646e44e789a909ea34e2073c40701d5033e030805b01460a9427740b980c2016c051837d01721de415280cf034e452c28540cf80b6028c05c8779027102e6067806181d61024030409d813a039c7be406182e601840db850a80c305cc07c80eb00b6028c1eb838106f60df40ec89c91252101c4d980b900c22c944e693571336179c264909c82e703ac203805b01460074011802706fa05cc0d392f70532091c2f2878a82e713dc0b9856e81f303e402d837b03a21e840d081bb08a215ac0dc854d125503e607584090376068c12184508177030c24380ba813b027407c41d181d610242ec81bb03a20684495845102e70dec0b941d1837617640d0837b08a215ac0dc854c839300bc68e41a1834206ee2b980eb081213da0d2c05b01461c0c1bd8d0b1a1a479a0d0c20301d6068420481a380b6028c1ec838106f60dfc1e884510c0e423c34c87030376068ca36854f23ce1d9c89b81c71a15068e02d80a30e06)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x71a3a3d38301010d3e59a9131039a0d3c96847459b9e36f46bd8d9325fe01ea35fcceb08d21afa328c6b502e6181e34c92fc86e304dc1b8453985861d121e8c6510e0251e429c8607288a1e04274854307a11d168dc93088e870784ad1474188d2516a057c10f242602bc432473f829e55ea22cc20b08b11cf608789fc8e77106c6e647398416377a399c15126864dfa390c20b23751c7ea138cb322ad1c2ea1390468cbb197484946f7a84e4122379c11323591bc638086510d6914b629692f88ddb49046ab91ce8dd753bc9208a6124891b86104820b20791b768d885df0456035236dc5590abe110408194092719035606a81708daf0914a67444f889e5762367c02f0ccd1b362e592f524d91b1e0d08e0c8d871ea43e8950b27d91b06a138d788d7f012ca2d4643848a190a35dc04b268d033e0a880ce8d73448c1ed92448d6f1b7c35ac5cd2b751ab62af86ac8d6708842a646b1833607ea1e0c3c12b9912361e0848c8d5f4e5490a46ada6120f82355d4271cf503ee10580fa8d4f1c648e3448d87e62f1c24646a59966019a07ac20b01e91a7ea138e7c89ff127c83542dda37e476404b84ff25be0b74a724697a84e3bca0d5c21103551a3e20d90188d1711a417c4183811200fc2528117030633046b3817b22590a6614c8332833f1ba42ab93b5033e208c1e694f0833f50fc9da40fb9a0e0f3407a40a5840647da03cc26b02620292036c08900da02ac07d819f00f21e5a344cb0d103516662cc93168d07155498e46818dee181a1b9c3730f6913965808cc086d71c54a81870e855f129404492791816135c05380ab06d60abc40287cb2855118e1ed84630ba109ee13d84e48cff19fc57390688cff04dc566407380e641a408f8fd280e704dc039467da79e01d233dd1e121ed17c692c85f08cf321349e346678c762d0232cc0750cb219960898aef1f85197678790670c8e3f4232cce6715de401211fc23f2455191e16287a719ed190e6c781531b190a6e122807e8533422c62994ec847f12bc021813f211608fa100c29b05320164100462da886214c959462b87d2122601784888c53154c6c840f5826e2d3407a46258cc63c1a30dc0530629185682087a724a5182629c8fbe8bff0ed491445fda29a49222fdd00320ba04b473f44ef8e6e13ba245c48109160e4a2f4c54b077a4c922f3c3eb26fd0b1e386821d2792511416343b188aa15cc1d845e582b628dc9a0845e8bc7049453d45cfac121cb436a81c68b6700ec11894350406043c3059445297116c6aaf8025083d15be10e856e8a67132c095915a89df2f04a8f916b0a6613ba209c11f23590236209808c8b5b1b448b345a5842e1734ae445698ad246f22d0d6090e5a45acae845498dce15222cfd2a5297e06aa2cdd2fb222a0cda2ccd41b193513865c384e10b321d743a58bd68b3313845c38b850e862e0a2cac4650755164e2e682150c0d14ce399872d051e197c8b944638a66118a2bac3d31d110c0e10a830280c312a403043e387c620b22b7d2db0ae9107e336856e87030e04a10426184c2107a1c8c3f3072105d61ed817485d71c6417545919d7650ba2c2c53d2c0d0df62ad837c8afb1114aa84227808e089a2bdc043182515deacb8d5e84bb13cc606408d84ba0232246c48d256110b61dd842c8aeb050c5ec456f8cce47f22b3c20f21a9153e0358a628a9b56fc3f542eb8e8a0baa2a4c13715b914fe21c92e08a5719843358712883f1b6c20f8676816302c4295922d16d114ae5cd8b990e722e5a289c4db1e26405c0a88fd489b7091477181531dad12c625884da8a2300d401f803b1ae5143e1fa83170a172f1c285445b8a1e116c543875d14b1116e3af845a8a1f29e453b875b14a5142e1d293af055113fe00c94f889ef10741d644efa5ce13bc5e1875b16ed13be3aa87530e9a2dd2272c44b017d138e5e2922d17861cfc5ba435586b20d5431a44e1970e449c5de874516e5133e06f804d2bc113362c08c6287fb0ef41fe4309825e0c248f944cb82b604ac22f44c99b4a4e246e744bb996601ea249cac127d9123e09a95a6891b27b41e080170d491226026810c889b1f743ed87d10f66516221dc44d0875118621484612639060e66088530305061e0908187286d0c161108304835309ac09881a8890f4a2c14e87310c1d11fe2aa8584835306a40554461a476136222fc527227d116e3ac8a5a848b056c1224459806e559a04fc09f1621115e01b812525564cea228d5c127da01ba219c03315c510be1db8cce865f171c2b192ad065e2cd410a86050c121b44321928088231494282440fa516580c25d86630ad91016049809109750ff62aa81e903590f869c781c687bb149415c43d9806a4ef41c5429d853a452c3fc43d782422fba1e8c5cb22dd0e7e0a7815124563f5a1c0c12d025642021bfd45510510df62e4854886f71c6487c437384063ec21b1c3631e090da62a5834686cf1a64011436599660a0a1b1ccb31db10d6e00d9214869b35b49d943438d560e9a11fc23f02e102a6135813101510cfe104820505050cf604481a286731e9ca1d4337826e569a194c5c719a10c9677992b31d7d0c8e3ce839c8643173c93f43138b9a528c0b9430f8ba2071a182c2cf03550c0e0ca81728347014c0d142ff90364aca17ec49d038d0beea138d9e85f312d4ad642ed8c16) (q (ReplayFast.packedGroup 6 0x4e9247bc53107e22c34325c3b50dfd0abe58583b52ade2f6a09ac36d1b0210a4a138d79026a4ed46bd881b104232cc87787c522260abc6ba436d8c9a0fc45858d77076a056c2a89189276508be392864b07ee18d45ca822f06da1af4a8348f5876a2c8a448ca95214d222642691fe8fa70fa40ad8525093e3e949e8472b8852575a345c6bd09350c86464814106410abe15795308d0701ac25281510fa50e9621496228347022408881a2859b509c34588f5059a37fc6d58de11bf6082492987a707860fd432683a50dfe37f21d2c3c329be3742166c8f50d16509c1668db31bd21a0c70842cda84e1a2c47a83c307ea0b346d38da51b5e2244a0287a70846537c5368db0859b224c345942711ea23dc104855723023754a02940708461ebc3f3864d07ea0f0c5e391c71112383c234853119d6291c3958495059a0e92444c889062a370c0068cb3036237ba47bc8e91bc923d61fa83c311e7193458548f1a1464064587909c91df3d3479d92ff1ecd1a2e6be8d85284e35e46b985570c9a14346c08d771982208488984290252060ca6d93a51aea360c3458d888397072c286452d8aa22c9a0e5c4a9039614b2476d4df24b923a62a8931c91cf206c93e47f98dbe5292365c66b0d965712307c3f10c8a171c14e448787e219142e388bd090e441c10e860e8f930fc432285c70c621fe4937460f8a5657143e4940c853b183c14e80bc91cb0f941bc806b0fc6238e2df8b2291c348749bd48df8dc62b7246ec6411f59236e58683db1a2d23661f0929c91af0874a0747e98fd23ff246ac82d0039234e37186410bd517c601786e90be2341a15ec64105792346a9d8f591b7240ba162c2c5255d233e6e88dd706ee4612466c80f26490d3e01783e9048a1b5c57b87b503d22074466834f1ff123362b483df87be0d1a465c64d1ef1232625781c6918f020c3d348c587e2071a461c3f10425096e12d86b491830fc432285c7117e121c10f940e915b1a642a0856c81a303444ee88ad1431097e12f81c6917f183c14e940c917b0fc432285c70382121c30148bb8ca63de245cc3e91c161224859480f8a964a7a041c3e90c8a1ecc41880830a0a088438c880e916f171c1f8864528da0d5c10e95b90aea503c34c93b8916b4ecc85948b387ca2bda458c8b1022e04b472f48b19e1a3aaa456c0db030a22b2457cfeb019242d2140c0c327860a02456c9eb152605fc50e41978c92065a455cd7d1c864e0472a48a99afe395c9c08e44914f0fc40edc22d0ba616e40ed80f6914b46949d242cb87e20b2a451cfed216e3864017933491370f1c44d4877884615ea063cf9b10ee4182022c045018d1d2e049857a887b0fbc3a540c7a58648ac9b28091027e0b7c21e80c6912f108c9b34895a962044c5c8806117dd224e5558c009123512ca1d8daa9103561c89d487780f201ea439c143087921a6017804d230e4ccc3da81130f520fec7db4867825a306a431c14f058108a610782d9271204f41ed93cd03fe006c11440618282177c36e809700c11b7636e8b808ec30fb45e38c630ec108a61078091271208a4a81813d05b20f6c25b822b1a36532c0ff82a7238507f610781fc90af1e7c3ce87a90f660fec8cd8a371ecd14d632a853490a743ac2f648498256082c37291a09087318cb004841aafa007435a483d9c2e386c2e094070412155c31e88729073444c8f94681843a1a0239cca070816283a19fc33f0e7120d6704841b1bc520b625b84b90b7a4fda2b2c565241120669c58ea0902f4d0c8c34305a1de2d6c18241cd87de073240ac3ef03b10a5e14b87b527c916b63298b352afa16b42c9481380a6227a408cb0707aa1da2337c5cd03b21d2c33742af823a0aba036c03d00d90a6609e8298835308140d446c980721b2214dc3e905350ebe1df83ae8cdf0854942457587b615d220fc66f083d06660cc9318901f0fc49e54809896e293a0d4c03703511c3e0f9870e900f014c0268dac900b45ac39686d509d11fd62e0863b04162bd23f8cf4f05832ce41ed82c08fdb1734abe82110ea11fae20d8dd88fd340545848dd48fcb10345cc81f322da1c3c34d83928fbf199c833462f9d4a18bc74d47d78c0656e494047cb9b063a7c2dd8eae8f8f3a7c3178e94860b1ecc8778085060a03f23cdd5bd068d1a3e584868e8f334dc420d90228577053c91582448153184c1d34079840a09943d787ab0fce1f0c0548fab057601e23cbc21106251e4e803900507da0efc91e92cc8f1719542064079807201e239cc7391bd11e261058076839b12d40e643af87da0ebca75801726f51e162038bac8f07173c5d6423f8e32053c9a441f7895e08fc0fb93648f030a8c2c494668eff2aac61f43878aa221b440e83872b011df60f6955c8ef714ec434477982b61de21c3c38708df1b7c2374769841a1da23bcc1511cb51dde32a908c8eeb18ec6c247738ca63b4a3b8c5cf2a391dbe2e78b9a8edb2e6c8b58b988ed70eec6fd4769a3ca1bb23b2c71b09dd1d868f19600887b4d9c21e806087e70fcc25481c68ebf12a41f781cc8ebb3b1c9308ed8833f410c0cf475b82a24cca1d8cf9b263a430a0cfc61d0762141a09ac207085204d40cf41838852060a3acce85024e39123aac84f23fd0b5610782d523f11d4eae18d4b16b11d462b8931925411d3e92683a88e9b1b7ca84474b896a) (ReplayFast.packedGroup 6 0x2240378e6d1fce3942316c30111d2064403680df064623d403683190a42064406f804d0c5a3f9c9a2430180da064447488ed11ee171c1f881c7096e12e424e8645186a39ac73494d50a4222dc0f8830091ef171c1f8864507722c8c40d92b31cd523d601a83b507864e8415890ae91db01b40c880df0646171c1f881c7096e12e4474804d0c8a2aac45b81f10c5a133c9a28e9d0a425352316c62d03210c8e1f886450b8e0c8a474c191006a232e03685c70c8a0fc4464850d16160ed444b806f1cda046c9e48e64912f0fc432285c7056228e49c08ab11fbd06460368191112e35cc01d82330c8a14c4a6a8dad1b4a4cd46d1424984922c8c101881b06d2441a44bc19100da225c46588e8918f149446348e99b5e36c46d2852502b6127c463944a91b73e447aa92ff1e85232e44b819100da0fc42e388c9117b36c46d292ff1b45225e0c88d7290ab4ecc3db882b076e322a428c49f0f7f10a4667869528ad1c2e70391211b811a5629083b506310abe7bc83b5201a4ddc0a28896832301b432285c7032208cc29886ff29aa0ed41578dd31b8205449f481dd1c090abe32286ff076a08cc1f885c70b86206c95981a71baa370c17e82ae832301b41f886450b8e064434a87c50e160c6429083f10b8e1efc1f885c71baa383c8cd815b0f4e0bf404147c58a1a23246e08e0725fe374a34ac19100da121c02987c5076a333c34a47c5890e014c1f885c7063214843e243a5a28e0e923e2c6950f7f0bf4b0246959c1e0c546ea448787e219142e38b0b11920ed408c8b2316d906460368191090e1a54385c3b50786381c6e990711c091a561f88d831aee35fc4768d80890f19142868d7e83470fc432285c7090e22f445f929e832301b40c880530345189e707933b1ba90e960a6802883973a9c99d8e6a8347360c6bb83a51b0106461f885c7119204d66c18d77034635d2036c13500da06440e58f808c470eec47241cb9d2e0fc43d0804d20320a2485185310c461ecc87785c3079642547eb83c3039655ec525909d029e42aca1d852929a21eb2311c3f120320a248518e970f4e1e74a1d8a39213a0ed4465428980621e8426782b111d242720c8c135051201b4721802f03223d443118f7d27da1e9c3138f7b0c9a170a313c15d0321188e164819085130a2409a803100da06441648fc700e21e9c026864d0b86057401880710f56465480980df00ba07a438545c387ee23dc37f83db11e90c86b128a38851b04a406f8031009a47fc42a88510a3a465414642b781be00c4026886b0f3a0a364698a390b5e0172144c19100da04d4733828900da06441f2815d1d210a2632682891d260134aa78e55051a1e743258a38851b12d429887b311ee461c39f8e9085130fdc25481cb16163a441da88f70f3a28e20c8c19100da3dfc09a806d1c860fa41f88ca119463d44244815b1efa49c429b812b22ea0c847b641cfa84e455a0c8c13500da00c40268191039e405c06f919b0f56465402e81e9284e412a0e7c13500da0134876831500de0b2c7e39427196615acaff8ff922ae053451d81e9048628aa0c8c13500da3a5432683f1023a00c458583b50562399a0b2d09b146e405208ece951cce133c749406d826a01b40af811d00da04d40b2804d03220ef466793552055064602681cb077a4d540f7902282cb047403681351cde0ef451c93990f3a3aa4ab781cb1d4104760368135023a057e1de80651c95047603681351f9200d4757834d1cdd01b609a94cd026a01b409c94271c7d01b609a94cd051214c409a811d00da05761e18ceb00aa4c8c2c083f7178e11a429894d5051a060431386230a323a3c1b091910cee03c424a8695093101b61de939907ee01b4734411d877a04740e5911b104a1e9451c8e6a823b0ef488d881b104a1e9451c8e6b2ade39a2071c16508d503763d280dc80db0ee4959881b104e340422a83e5056e20943d288210f8a00d4026806b06ee03ac87787b3085213cc58693b321e60e74a3580dd28b612740af815d039e038c044811d0b8601b43df8191221503769d990f326520374a3542cd87ee0ee41ce88db0f390a2609a8289059a533472442cd85120b3409a94cd11fa391a480d26b146d23f632683f1093e0fa471e8525146e056c3dc885d0d4f1a9c2824289826a533409a82cd051218b675395351cd90c8e68b8322851304d4a6682cd026a240426783bd0c5a23f41448e64920300d41de82b11cd50bfe1dc88e505fd23f60b093e8859b23e416648fb877a4c9a47cc3f10c9a0194474c3b5161513ee02683bd26a90b3609a82cd09f61934473c50d1c8913ee32684fb0e57143474f44fb8c9a0fc401a850d161639a41da82b0869b0ef415842cd826a0d341668e48869b0ee41668e6d24d228e2166c64d07e20ee488d881b11ca1ecc41394cf09f6340209ac2cd026a36ac6fc834d1bfa0b246fd8d7d0c9a374401b805307ca553c9f68dbf0f4e12d447b434d859a04d46fc8dab00a60d32288c86b11a50d366e883151af904d616681351c124b546c24135869a04d416685111b5a193403283b51ef223a47024511a5aa04d21a6c135059a0fc496a8dad1c0e19340328dd3076a2c2c3958e04855f02240888151069904d6166864d07e214446bf8d73026a360c1578d811aee14c432688e7104e192c0948429256649ec4108d892226))) (q (ReplayFast.packedGroup 6 0x1034a6a83b5032e35fa16acd811b0a362429486410dc62ee45df869922b106161648040812714a432086e317722efc34c836a80830cf402082d5006a01340498e6d07d2091414d83bd15ee1ed40f4881d1cc64bc494f409385aa010419e86450b8e00d43bc80931cb60ef40c28ea7094a045c09c8e7b253e086c2a582b9278a1484a6a8e9e830b0ef455583f10b8e1914a3680350e5614341f28af703d239ec074cfdd053a4a7a049c041146e1ee442e87b7232a0fa419e877915560b541f885c7006a013403680e5030a51fc074809304bd06161a781d70a4a0dea074ca370f6a207401a929f0a960ef4a24838d01b621da072ca370f7221741f4816b07e219140368099097a11140c9853716160ed4a2480db01ca230c24e84ab095a0db40eb871921be141428481850a4e115424b94ab01d24c4c5468a91151e137c54b82f308610db61f885c70c8a51b42de929e867b0b542e383f1038e127446480410c8a51b455582a503ae1c6419e836d027239ea1b6c04d07d2056c51b87b70f72465442e8411069d075e1f886450b8e075c3188235220e22b45f6434fac2e39e216ac04105aa509c19ec1391cc50b56020833d077a28dc3db91950f6a2074026911b22221a7a0fed1c7045a0b540fe8730867b04e435542ff86ee495a0eed11b1d51036609e93cd07b60ccc845817118a60a9c06c827b0a7e1742041c22900d90106020806d1b0635dc17f8d7b067a36046c1812f0a4a127c0ad83f10b8e020c3ed881b109a117c8f98d890dbe44340e083b503b90cf66bb815b07d20fc42e388c91aea129c08a844d08be1bc46c442ff9aee360c5ee83f10b8e1914a36837705fe35d425383391b02045c29283e907e219142e3806b043a3ec43da885b0fa50ce629b82c685ff2f741f885c72a06071c25b88b683bb4ad46bc41a58c8a441c8b3940e81670c64290815b01064862020c3f100820ddc036806b0c9a36146c18d771b020fa40ad8525093e06944268b151af608a40b58d75022e4fcc8f98d890dbe14f41b78a9b0f0e176c38c80b2834b0fa44188c790a0a16fc38c925a83233ebc288411d876e3702020c64d0a1a36146c18d7f06da0104360406d83ba01b4322811d0a6253541198191034e06947be8f511ef6032479f41a580da04740ee8191034a14c40d386450dfe0ed4a6a8a73202640542e1833883bb01b408e86450dfe0ed411981911156399a08ec1a5032201b41f886450b8e047401781dd1efe3d441f48a3702b612243db8f7d232a20ac464850d1616064c0b591751ef60ed40a291010746167451141dd834a04740c8806d0b8e19141f881dd24e60bfc80b8cd5202a43b4a1d806f0f4e1eb43d99113038e4ba425b84b9044218cc2b9833d203a569c45b9004867b44342c283b52506404a17fc1a5009a064403683f10b8e037c17f8d3521364fbc9aa87a70f5a0ed43d990ef0fc20c6488683cb0a42429c7ea818d06ba071c03d84b7097222da17fc0df005e01341588695268907760d2811d005e064403683f10c8a171c464850d16160ed444b93c9069e405a08ec1911c8606940c8811d034a00c446541a58322374403681910c8a069429894d51bf2171c02983e5046636fc6d5954f03ba37ea0d2c1911b5606940c8806d07e219142e382ff1bfa37446fd815b093e231ca1d432380a60f946fe8dd1021a37ea17fc8c90a1a36fc08c8df9067a37f2157c525259106966be819180da06440d282ff055d0c063d3881b07be46f2157c3010a62191437f83b529aa08cc2e38b09055e3f9c992842d0a964a7c7b142af855e07bc3ca43018a621914a6a8e450b8e191411986ff076a07742e181970f3a00d471e8e3b1c8e3f9c7279217094a14a471f821b05710bfe03681a503220bfc1198119286a171c1f886450f4e345c02685310dfe53541da9355199e0abc80f42ff80da06940c885310c8a1bfc1da94d504660fc40d383011cd601bc73484a505fd0c0606f82cd1151069619181910602069403684871f223d5c09683bd16124c944078f66890f2aac1918191060201b42e3864507e251b424383c3077a158410e910717da152c3e49325115a23547f34561877a16440a693630e6a299a243c1910602069403683f10c8a171c23083b916461e9c21691bd03461644101941488c30fa47c384891ea50c8e0c88301034a01b42e3864507e251b44648b0b0a6e0ed4806814515562c2447792bf253d0c060d28e4907d20c040d2819106ee01b42e3864507e251b40358aab1c7a391c51b815b0a4a127c3da87b910ba141438c81d70c6208d48838bed1f62071c456882d1fcd0c060d28e4900da19141f88b0b076a06442e388c9034a00d41f486d7048a1edc57b882b00da0fc42e388c902d6191458583b50a1a4f2472081451c7a38ec7228115111a288a152c21b105906960c8830100da121c32282a529aa161429084fb06460464037943521da1eb40d2902886472aac2e3864507e251b40e3849d0aea1efc2c08c630fd2158494f42a586460a948108851203d0a96191804d07e219148cd8125062a23d43d690af0632443488984290a4242e41528461043a01ea191c3f10c8a171c1dc8b230646206c04fc09f0859121e02683f10c8a171c464850d1616121c08c83b5286a4d543d387b305364082316c6df043a2fb2180c30111d2064431688ed80de) (q (ReplayFast.packedGroup 6 0x176447c864d07860fd41bb81b5286a1e9c3d6911305f2505c0cb91ff04910b6e21182db0c690be670792ff1b850726001800900da0724a6685d911f237546eb8aab07ea0f0c5e385510c9a0c5c1148dcf041604dc3e68a35231637742908423238e0b6e393850f26961a2a0e4c003299a000c00483f5078619341bb81c9289604b43d787a70f5a14740cb91130aa20054124ca951c35072600180090786176447c806d03922a5470a41c99c1e040629982291bdd03965fe82832b4e40da00ad1ff079a234a004c64d000601b400485c707e200540728d2b18020eec0e481e103d233e402192a281cb000c00a81011bf200241f8806d20260394a8c82330a62290c7e883b5030a044cafb904681cb040400a9013000637e4017800907e201b4041909305b60aec072410180a6005400483f1000601b40809519046614c452185c3076a1e9c3ce8185034e068c017911108a241220d1cdfb1ba203246df41018492000c004801505e600bc02983f10b8e068c8868357076a2c8c3d3879d22221bdc9f6810100e10bce6fd8dd11bfa14941794249802a00242e383f105b62c2c28983b5056615cc3198235220e2fb41e888be802b2aac124800907e2000c03680152a3208cc2988a43076a06140d382f91ba62c247fd42f9a2f204b498d40158492002400182f90012000c00a83f10b8e068c8868357076a0ce46e98cd9203e40841b8900686730fc419c8e07215e2c2409688cd20a10ce61bb82c902b60fa47029073025649c217cc5c707e20b6c58587c5076a0c0458487b30dae509c82842498012092400142f3825a014c1f2837900d6056c24f933b06e619f2166c49d0a9109262e383f1076e0922164c1972a290686096842c832f20c43d98faf01df16fc3e94009800600241fb82cd0592065c3d787a70f561eb428e85c3232a444c6fc90952122404c02680ef039e419c2f883cd2aaa068484c419785ae509c0ed9157032d0b5e80c8dff27de4272164c2c900110b36004800300ca23e496a82d5025e03bc16683bd1ba50b3609683bd0aa237b451a85290d8d04be1de8e0481df0fdc0ed400980060b341f8800901060f9408a88a7039e03bc3d787a70f5614743d99195276604bc0ad90151ba2127c311412f80a601ec84d8dfd025e238c2f8412f877637f2004c3f106ee019445383b705aa0b5c0978231001216fc3d390211f5e407a16ac3bd1c110026118800905aa1eaa16bd4270dc100260ad83e9025e4c2c2b485bf1c0a00246f642d5903e0b52097c2310f4e1eac3d98831103e0b5409790232236374a16ad0b52236381a166c003114e0fc447c82cb1616144c1da82cd0cba4252166ccaf05670f9402993208377306c43381ba83af04b40dd4197a80e46f46f0412f946e1f4c7024115a032428c84e84891bfd03be8de8ac700e902ee66a88931a6a12246984083a026424c848862b1bf1010616b83550209000e04180030c8a1bfc1da822f00da54641f88041187e2cac7488d7d030a170c73a879d2221000e0208e671d2a056c05d8e8300063a4c292812f01de05ac0a48a1d0a7a3a6c2f28d7c81df01040418e671d2a000c7498525093e056c1f48c3f07e2171c322946d038e0a940eb8d7d0e324b2451b40038106010405d8e831cce3a540ad8c3f07e20b6c72a8d7d022a394400180e481770104041806d1d2a0fa461f8e6707e2171c322946d06721a0410e8e93220e2fb429286990f9215040e38677080a318c21c8e55022e02ec06d87331af902ee2bd840e810701043268e67032e35f402694271cea020c74180ef1caa08bc0a88e910b861e743ed80bb03423a4c0ea8e9a81df010403694271cea065c3268d7d187e31040778e910b861e7490b40838082065c036864d1cce3a5c1238e93010639541178e910b8621349f981a11d35091e2228348832f0104733864d07e23a54a138e75032e091c5858d7d076a10ca123ce971d06056c1f4864d07e23a4c292849f162a213441886a6832f0104a138e751cce3a540ad83e91d2e193430682e5010639542538d7d009a28dc3da87b70f72213c3e8919510ba02ec749852527e61c745b840bb87e22c2c1da911081270244021813d04f253b463280bb09061032020c093008214c41fb8645081a0ed41598233045e01b4a8c8aab290606140eb87250e52065c01a82cd034e0b540d281492426091c22d84850922220c05f42d5806a2aac0c286450b8e56e42a5838b038e206c412849d11ca1e948888e76859b39cc7308e811d4a07460a881e91165065e29883f70c8a10341da8d7f1af2170c88441858c8a171ca3f86cb06d902b602683b90bf24eca049c04100da065c0c2864d012608bc0e8864d045e14c401a804d015a3a847548e5d077a0f942e182cd027237dc40d80db1cfa021c43b8388815b193416a81a1015909c61108270845f14c4a6a40ad9cae3a7475280ad27e5024e02085310c9a0acc0c28197155601b4077809303a339bc16a8e68812701b455585310c9a0acc07780912a32024c75082cd0272036c73e922303a1024e0368aab0a62193415980ef07ee12d4071809105e6024c09c82f9045e39dc231840d08fa488a077c4b50a6254641fb83c301dd024e74e8ea50aa2024a179c64d05ab170ca9b40ef88d2339c991851501de16048f7419780820fdc0c285310c9a36146bb855105aa) (ReplayFast.packedGroup 6 0x444c1668f451fd62fcc16442cd82a25144ad78a228593013406f83cb00ba07a47de427b9b62033c6e2418b878a028c932827b27de1ebc3d6851d2226062c15ac54b002907967f780cf1f39062e1e283f10c9a1034290816d01460ad41c940b3839e000c1e283f10c9a10342908b0b24ca02cc7f28f911c1e054406f889b0e6502ce0e78003078a0fc4326840d0a422c2c051926507d2056c0c58a2324e20fa46d78e151b86384482d84a70e9202ca0e7c003078a0fc4326840d0a4205b40519265039e03bc16482cd03ca0b6c7cc90cb01be47ac17593ef242a1eb421184810906444c33a84d885d73e6406f8003008e417c03c836485b7171ca3683e083cb30540f28e16859b0f141f8864d081a14840b68397072600b42118437088e4fb43d6911309a612740e385c71aba1742164c003078a073c07783f10c9a1034290816d0146499413d93ef0f5a444c15a83930a9628d425d42b5884610dc22384d3274a12746b2830e84f70fc4326840d0a4236c470d8037013b1b8c04e8adc81df000c32683f12bae03bc21187a7242a00b49f641cf80060f141f8864d081a1484585816d0146499413d82b5059235540e790c08593000c1f4815b146e205c3da80df0f5232ac7c985470b8e236215ac16d0c9a0fc460781cf1c2109ee00183c507e2193420685211616028c932818b1f224314707919b01be1eb43f0818d06ba12ea0c5c5d900060f141f8864d081a148458580a324ca0fa40ad92711b5e38548cd83150f4e1eb4025805310621f84702818b075e16048c1845508e611e4283921507260bac0239372805300a40dfc00324ca0f141f8864d037e2c2c13d40d99bb22fdc5fa81e48053036400180a324ca0f141f8864d1aee2c2c71e88ed1872000c4ff864d07e200a473781cf8b8e4bb41f084b709721f5c1c940299cda0fa47358d77009a39ccb0f884d0f66533c040814f044200a40c3ccb3029900a632683f10ba600a48e340d9800649941e280d9030e06fe1f8864d16163f9a0c3c0d90006028c93283c5030e12f40b583f10c9a10343bc81470a42288c0df8e5b1c922b7c6c141bf87d2127c0e781d5016606fc51b84cf0f7238ec727885d0e92546a0dfcd891ae635d43a4905a830f000c0519265078a0fc43268b0b030e3a9a0cbcc0f032d03660df800301b2499413dccb303e107962e383e0837f000c1e29265014603640df81e507e219344ff840d189a09ec75785c707c2090e883848b04862b9213dc003078a0fc4326840d0a42499405180d9037e07946c18eb31c9209240a785d3196608b41d291c68053451c014424981be43dc40b87dd078e1d520f2c00307e219344ff81cf03aa171c976946d096e12e435688b729ae0e4a0eacd85099e392a0e7c52502b603bc3ed884d0312587c20b40ef8f6620c407784fe837f000c06c8ea70006028c9328186832f1ab4708418782b60fa47238ead1b02149c06f881681b30fc4af440bb822649c2036c06b07d2586417f40418e1a16ca004d3b30f6a1f4499a81132941000e00481c9000603640048187005e193428681bf0082144c0dd845124e21e9c1f487b321de405c7ea947d16e20884167806d0356428a036c003030e06fc00480d90c9a143402081bb0a2649c41f483c7005e114480b87ad22260f0c8ff8890808306fc00180d9030e193400483c3005e01b404c80bb1a6a34dc80b804100f605f4851858506324b748538521059905f69f787ad22261eac8ca87a70f661ebc405851d025a00bc026820b0dd217c41e483cd24e22cec02880f509ae05f40bd830d00ba1a340f240bb800606fc00480d9030e193428683c3005e0fd403683e92b3e02ec0209005026e065c03881150f5a161488995a72039065e001800907ea567c06c9005026e127c18b8bc7009a01b40cb87af0f4e1eac3d6851d0f66465488992e90442073c2f886e92b4e03d42df94e1203a148416d404187862a5402041bf8012000c06c81870c9a143480a909b02b60fa40df886724e106fe0c380d90012000c326850d02ca1ee43f087b50f52426c1f48d31202a0f0c0368197022a16148508041099641a20cbc71f2379061e00180d900120fd403680991ba237f41e1864d02b614346fd812d0a4a575c58794df0fb621340c5818923e60ad434281be81b3000c00481c90076193428680d9030e065c22887a70f661b5c7e4824900de048409c81d504363ffa124c197025a08440eac5e9220d065e1de813900ca0c043d986d714de233482c418781b2002400181c90c9a14340cb83c3007606d40d29417030e385c6e28dd70b0a0c640a886c31c3614843ee81d515ba18b403d4187800600240e4864d0a1a03640d283f50492061c037424986ee0b220d2c2f91ba90366036800900060724326850d078609247e4858525ba12e4555804104220692020c091062e0fd45e3813d01b201049a580bd038e09ec26686308493002400181c91556065c1e1803b04920ce46ec8dd70b0a0c6496e849f1bba148425c84b70a9222dc6e7433995560f0c01d83f528961e9ca6f8e170b0a0c6496e8e1b0a42127425c84b70a9222dc03d42498c9a14345558e111c1e37542c292dd1c2a12e425b8533116e37ba0e4c64d045d065e2ec8003001223e40e48197299a05ac2ec81b51bae154412294270ad6373450f82090292083c5454197a99a)))) (q (q (ReplayFast.packedGroup 6 0x16bc00a40fb8166014c1e286ff048218e432986552c4200dc99a805307ca04947098dc905963884294933301f6053c16082f8812f004404b8259878a096204bc011024a007c04b90b71c160fa4063c15b24e1025e00f8125006e02641f28053266a0f142208e8b242a006418a93331fda38640a780df0e2e050406340118022000c1ef83231c02000c01b93351fb20ce42578053012e0c5485240978a6e0fbc04b4339800600dc99a8fd900a60f9484f93ed021a1e9c85283ef0a6212d458683bb1c010c8e01b83df266a014c00883f51b7e300c6008323095e0c546fe83ef087a0ec40658dff23361ebc3d38061102a479428e956f1bd645bc1da820b06710ec621a93fa864700dc99a8dbf00a60f940928dfb06464fb41f78531096a4ccc3d3814f104e0ec21fad38b07bf00446fc801107be4244001909707d634ac026837b1fa2018483383f5212a1d7c18a909287eb013400883df2122000c84b935504ae0c541da90991b761dda1efc0110006425c1f58125006e4fb406787a70f5a3f443d9911307be42546fc913b230e08840a782c10fbd0f7e32985cd0d6a10f436f91f321250ec628b84550af20e9a134c0e1085609a41a043a5917242da1cad0a51d164182097c81523ca1b7c8b7908281970b0c9844011825e466c3d388270706000c008805328520c545fc83b703de3862008c12f23361eac8ca87af0a3a0e0c0018125267a004470580cb117638242a8958108de2c9a065c12f23361eac8ca933d155602641da889500c900468cd87ab232a4cf4703801123361e9c3d98383000604942798a3727a20884705870b22624914a7a8e090b7e37b42a8863b1131004609785370022194c1ca83a5076a22ec20683d52792466c3d787e7077a378c7038ded01960c521d2d19b0f5646540928a39264a15546f143958022194c09783950c9607ba1cac053062a50a41c180031bce343c70c401180ca4b541da812f0a6e466c3d7851d024a0b542a88011164e0fbc25486ff0846071c31c84e90b7e2c12008d19b0f561f0c8ca87a70f660ddc092803700d60e5402680df146e0174828906d0aae08240084395a3361ebc28e83830006378c7058209223104be1ca92d5072a04bc98e83a50aa2155482943a5872a04bc214931d0a96466c3d59195024a00dc1d1804d01be01743a18340874714b4704412f872a04bc0324395872a466c3d3882725e60e8c8cd87ab232a0e94ade931c874b42bc29883ef0ca610341da8a391c090e8e8cd87ad22261e9c3d9815b146e536c9d98e04872b466c3d691130f4e1ecc1c18003072a056ca6d88b4872b0e0c0018099072a56f41d843958b9a0e0c0018037072a10f4a1493351b910d0e3548342872b17343af843d1fc6033c859438d8c7a18820d8d43526661e9c0a787b324c60b02065c00d040a15540d8409b87d64dd489d401180221eac40f87af0fce026c06543898af20aca1bfc525093e056c27f861927a10dee09280370eb50dce11082c0835310dc9fd40058f561f0c8ca87af0fce07a4102826b222206a400283b51f550dc69918ceb2bba0fca1b7c65f0cd60b842d8430184d60c021b6c65f083d0dae0448c0b107e1e421b2c0472be90d5e1f585c1072a49c212ccf7909521104745839321061a642fa825886ab217cab14349877207ba19ec4650956561219cc3ef1ef212a484181c70c721d3218bd1e32c190c3e2e0863b25b10c060d48fab00090be600f8df484df04cc13742eb842e1734a6e857706b50b6e2a587512602001457f85a315f50b3666f85648597007c70e42c9a412011c66f95f2855f2fe41db837e853b204c60241e580720792121c1371a110796104855310a601da0e7c49d17f651120dfc63b0bdd062e0c3900b07e219348e386d52b1a32cc0ed801b11c1061e1f8864d238e03dc2e9822d0c6e5194165818721be475cabf91c10876162c00d937a830f19341f885d303b607f41df9556820b0fa40ad82af146d03d629384e281df0f1490a83930936125400b86250d2645cc9268293063e11c2072c465101100260a8800881b34a649fd9474803f000c00f80b3878a193437f409787760c8200fc1bf003d00a60b682db043a441a00fc0290006028c93283c507e2193420685210166007c04b806f094a02747ab90331bae00dc2a48add00f61b7c37188d711a1027603783e9048a448493887a72876369204bc01f0166000c1e283f10c9a1034290816d0052028c93280d91eae40cc01b809d012e40ba04ec09d00050366014801f0166000c1e283f10c9a10342908b0b02da028c932849f01de036401780710f5a444c269842307260b6c65980e481b30fc46d280d9256e515a077c49f07e21934206852101ea03bc0178add0dc61a92077cda51bba00dc46f401f8166000c1e283f10c9a1034585816d005249948148f551baa43b4037801f2056025e16d8242803f02cc0148003078a0fc43268b0b1baa40a49328f5521da01bc01b83e919c2028c206816d24e201c40a787a70f664ba411080ef003e061c082401f8032007c04b921508e6111c1d685d105390416083810507b62bca077c3c507e22c2c2069209072e0e4c7fe801708e608241d6843f203d02ce00183c507e219342068521161600a40519265039e05ac0a380b301de07940c5827b005e4fbc3d387ab0f5a1ecc87791950fc2) (q (ReplayFast.packedGroup 6 0xc013846908ca40c4876806f0262029c81a4131878633c467683ed0b0a1b3435690392c1a58045a4902d093a108c91a40a780222c24001802708d240c4876806f07d201341fd82090f4e001411e87b3201e027e1108863230d004600880a7013e046400f8131206a06dc9829002836f004404f801f014e0464098924b00060f146788ced07ca3a2c1b2902d0cda50ec3d387b30d6644ea098c011013e007c08c80a7077601340db901b161210b42179003026240b410d900f0a6e194c6b441b799e233b45f9900322221e7c3d4943b04ca40b480781918a6e194c1634119803e4092001c0032035027e05381b728e220a440e8037077620bc3d29329013e0fac3de913b04421ea42bc82b326e2004415f819100d6088c112901520321164038900500c20462112c3c5044a3a2c0238ce1242a10dc2a642259ffa400412c85c127a618ec7ff84fd07c5088e111822517e63ff2112c3c508822eac90a4223a2623fe204fc3bb013d06de00880a7057e064466d901f0a6e088c32982c7200e06dc3da87a919fe09948098e8b1ff506de00880a70322407c11182bf07d644ec11081b684471e648118ffb299a3a2c80941b78a6e336c329957d259a0b1c898854b031e401c1698ffa83230044053943b0f4e0fac3d9913b04420afca1d87ab103e1e9c413860d28e2336c0c886532afa17341089131259a1ad42a586991ff6063c98e82d300461e4c1e282ea8323336c3cc90231ff6446c92290130bae03ee1e2836481c3053413140a78022007c6ed80a701c21cec6ec40e18022029c6ec801f1bb62fdc5fa803701c237441e28e8b06ca37543338cdf1b9d038600880a725aa374a053c0111ba6194c5fb8bf50132029c6ea8537058e0c2c6e780e10f6a1ea4a1a82651ba22fcc6e640e1814e375429b8bf50ca62fdc1638dcf21e6088489892cd2afa06dc6e640a780a60de401b806b28761e9c3d587b321de43cc1109131259a55f42e68dcd031e152c1b582d300de2ce46e74097a03a097480b40518b820642008c0e10022025c02983c5001600340538051006e110474592150726378c70380190a960b4c6f685df1116370204bc0e1014e014404b801101f6088c29b84411d1657a45cf83d5044a0c5403d82051bcd089674583c508820e4c2a586df044a18340928037013201dc22b87af00f6385c6f387e70c0209ac16d42258bb2170419f95732335088e008805101f605b4030417b8a6e472207dc09707d60dec07080a701d70c546e240e180220f140288441242a006c745809707d601341bd80df014e04949c5809b04420c540b690511fbe01e44fe8061259a0a0a053c05104b20042028c09707d618340088125006e03ec1f78051014e022c32a85310482381402993351b864ccc067c14f02f1029e04b83eb009a029c9ba8080814f025c1f5804d06f603ec0088125006e08849c583c50bba0c8a045c3c50dfd014607d84f3012e00441b78269077613cc01b93ed0f4e1ecc87982250446209c1f58053068601ac1bc80eb276601443d69113024a022c070817b0ffe212c2bc83a708ba1bf420a84d2811700dc9f687a7078a014c035837901d61eb43f087b1019e0fbc1f5816d024a022c2118425242a0e4c02380a7093a0aac26184bf038e150c29886ff0bea2ffc3508b4e814f0de41f79041107616fc21e83611b8e2fc4518408b89e600dc9f687a7104e0fac029834300d60de407587b321e601443d687e10f561f0c3d883ef024a0d04053808b055609bc41d86c50d0e171430b88370f1e0e9a155c7b321e60894111882707d6014c1a1837900a213cc1e68579074e115422e945b109614843ff82ab031909a601b93ed0f4e1ecc87982250446209c1f58053068601ac1bc80eb00a21ec45268c8b0c2e15fc41d84a109461174423884b106e09a43ff436f80220f1406780fb012e00441b7804d06fd0e9637f86531c110dfe0b68c091b821bfc0d488150ca6159441a436f806e4fb43d387b3019e03ec04b83eb002204949998081029e0884191c6ff0caa194c298952f07de18340b6881506ca05e47f089fd1f7105e625a82c1289d03ee04b83eb002205b401b80fb06464fb406787a70f660ce46a48fdf078a0dfc0a783df010208841b782c106ca01ec82883a502f10f7e0268e0686ff025c1f5812524e2381a19cc8310f660fac1bf432381f642bc0ad809707d604949388e04836f152c0db40fb806e4cd4029809707d6004409280fb27da043499987a7029e1ecc879822106460ce403d83a597e6194c1e2816d2afa1ad496681ab0a9615640c7801b0da20b4c90a8d0325310ce61e282eb0582332a191c03701f64fb43d387b321e6088404b87af0a3a049402983eb2666053c0868011078a4cd41918047241248542a5843706720c3403d82c11996153219ccd5d0a990c362e0820b220505e601b93ed0f5e202c092820500f209ac06f81791c2e1ba41864323806e03ec9f687a70f6643cc1108097024a014c1f59333029e043499a938b06460ce420d82c11f790ce616088ae864700dc03d86671c2d03ee30d80972716383a04bc09701f60c8c029801f06720c548614339806e014c1f2810d2a723862191c0fb012e007c1d240fb812e0044092803701f6007c85983c527da1bfc70587af0f561eb43298655009a037c28e9195222642ec85f935500ba) (ReplayFast.packedGroup 6 0x14c49918ceb00aa015c01380f529de19c433083f308a6295a03ec01f000a01348cd81250f4e1ecc87783cb0f5a444c00880ab044a098c0a7807d04420992137c3c319d6005c991846907da2f1c33480f52ac62ae48da8a4684d30f0c99183ed178e060432a835484cb0f0c675805700424c8c29894d5049649da131c53107860fb418d958b2af612747f4853523fe3fd2112c531003e00148cd87af10fa00441e1812506ae18e437f40ab803e026c00f800502ea466c3d387b3009a43bc1e587ab232a00447f680ab2186583428685bf0c724cf468883948157007c0ba8011015643340efc53d013902ae00f800502ea466c3d387b3009a43bc1e58fed0f5a444c3f080df024a14a4aaa8189031a0f1c0a7835d015644ea0bac01f02e9065e214852c82eb013418a8004814f00140ba919b0f4e20c400883ed078603d422a809b014e0fac0cb81c50a1a034432a8e171972387a0e2c09b000a466c3d38011038a0f0c1f694df012e385a0e2c0971c21065e8cd87a70f661ebc28e87b106ee049400885c10a9e12740cb863b2a261544688820b263a37946f781a51c1e53d411093d0832f143429b84e90c721b7caf5417580220f0c1f6809b247a02c4002803702ea0c7c33480d3000a02c404d919b0f4e37f419c8dfa82eb012c07540f5a7260eb2075c3151bf9026e00883c307da48f4058800509f6026c04b817481a3194c286409b89f601341f58125002200dc8cd9271062a1ebc0a791cb0a26034c28e809b21361fd4055c221058201ea053c01107860fb491e80b1000a026405380d10f0203ac86b85890522077c07883ad28a611cc0558b2501e905d614490a281eb037c026826326a903ae00883c307da0014058923d014e0344211804d024a0eaca75845508ea02ac59280eb01ea23c48cd83150f5a426c88993a50b4e19540ba40f5824a57e2075c01107da0f0c2ca8bc70a1a110c0c086770482092caa040d180220fb41e18bc7013219c4339866108a61434120824b23c607ea053c01107860fac00283ed0132029c1d683ab002e012c02b837b0b1253bc55c960d01d5029e23980a7015700441e183ed1479029e008847508ee11cc232842307da0f0c5e38005024a0264053850d088606043bb824b04a2093c2e7819702d6034427384dd028a58040e286770db20cb413380ab1b9603d46e240ab824a00dc04493a70155071600883c30a8a150c575419780220fb41e18bc7014e14340c0846508860c5a053c01108ea11cc23284550162026444e8aa908a6197c351801129aa00441e180050caa1cb40534175a19614b485340a78caa00441f6824b04a2093c0cb81c5161e029a058c011078600141f6923d004e1154234846502ea1104223847308ee11d4a6a82510caa194c2e7870f0162065c5878e1b0a52138a0cbce0f01ea3852058c6530caa00441f6824f04a2092c1208bc70a9a00441f6870f032e037c01b822504c60ac405890ca84c7098c50585af13e9098e2d585b713e1089606f804d006e02649aa885713ee16dc02e41978bea07ea0bac011004e11a4232845507da0f0c5e38005024a026490a8b49002e011c18f86692542352c1489397044a065c0ba80df04c6157c3569173028e278c4ef85b713d1098e06f804d0022065c1e19215002e0c7c0238b49024a03bc9268521268a098c82c841b2181098e02680df006e4fb49aa87ab232a01742da85b70e710896236846508d2161429e874e82eb00441e19215008e2d241f68bc70132065c0ba8e0f014e1ab413d417587d600441f68b0f1c2a05d4111c5271549065e1e19215008e143429b865301dd05d66e18de50836065a053ce171c1e379c3648e1a813b1954a6a4005800a02740088097014e3ffc80084690446009c7fc40a7813a029c15f801107da0f0c91e80370132025c1068175036e18ec111901701a6374429890151f8e50eca23835684470f0ca6685511bae4c741b88dd4836f37647e49018813b001415f8011036e025c04e9001203208340ba409d800a029c00883ed078648f415f81b704460fac01b80990c7608946e68ffd009a04cc04e943b16824ccc3d38ff70263053c3d98130844b029c31d801107da0f0c91e82bf036e088c1f58037013208340ba8dd1202a3f1c04e943b16821e9c80287b3110105d61f683c3247a2f1c013804706ca11949bd865f0cd6337c9ca876102e9088e008803701a714343298639049e092c12083c307da1ddc29b8bc72a8207ec0fc85bf07b617548b7833d09d2478c36f83270df21f6406991a9169248c48ab41b780220f0c05383ed06ee06dc28687770482194caf683bd1bba376412b85c11b9e334c5c0806e836f004404b8065077a37542f08dd8814f001480180a7000600446ed83bd199e40b4af6850c814f00441e18cf119da009c1b2846908ca197c33590311bb643b43b0806e800b029c00287eb1bb5029e008809787da0f0c91e86530fda4b3420683ab047611e4060400580222c2405380050d1e0f0c2c286532afa1fb435a86ff0d32025a002c0a7083600441f68099077e009c91e800500de06dc23488d0836f0fb4a34841d08d21734329879704be1ad2002c0a7057e106c1f5800500220fb41df8bc7004e1194356957c800b00441f695e92056013401b813328764ccc3d38005029e1ecc141813186e644ea053cb090022))) (q (ReplayFast.packedGroup 6 0x50d499986390caa1ebc3d3804b1b9621f4418871b0a4e067a04cc08700220fac30680990b8202c49328dfd180237e41e183ed01ce04340cb8dfb247a034a086d26500d60004003933b230a1ed46df87fb2bb65482073c0b124ca3742058c099002200146d88dab1b4a0f14002841b1b4e011c7459215210e36ba04cc0870022001404c8db31b6236ac6d68b2f1b4e00e404dcda501a2065c6d74099810e00449328dff1bfa37e46e885851c061c6c1f5815b0a4e03446fd849f032e141400093ac810f00140438099013637fc9328db2813702640298379002201ac2e0809b24ca37f46e89185267636fc3da95db2a4208da04dc011013200146d88dab1b4a014c002806b26761ed43d48237280e127c6d38e8b1b5d026696a808780a6004404d87b710562fe404d87b910ba026404380111bfa374432982f32bb636fc83f86f11c05026e0088653010e014c1f5808104424b34abe86b52262181a04cc08700a600440028db11b5657bc99d8da4810f014c00883eb000a49946d8800524ca2fcc6d3803917d62fa43298da5021a4cec6d787b90a6e422416387e11b6e132c6d440118136004400f8087013202c484f90c307d240b40ad92ff24e205d47f440b18022007c04d80870132039caed81211fda060403d811f286a1e9c3d980b12062228c9bf83ed0a1a034431c90c90e421ddc86641818022007c04d80870132039c0908d612bb6358c29b8445028649fc9fa819b2062228c3f9850c824314dcaed84450242050c2be93f50e1a060415d8ff10ad208242b38fc0830315f438692ff299a40d2090c3e92bb604847e682bb2bb649c4095806e82430fa40b092ff24e2047c80740e7abb642947ec83e902c2576c7ec92710226406a056c70d0af902660028f9b1f2a3e0c00280991e9202b40ad8f5a815b12bc0028537196e32d455f918724e21ed4087955b09da13ac1dc869b086a0c5c7c64099800a4bfc7ad40878022007c017804d000a0264008802f009a021c07383e9021a01bc008801f0136039c0568121009a0fa4017810d097a40d49ae943502eb08a41c04121809a0fa4017810d000502b6008804d01ce0fa4017810d0136000c008804d01ce0fa4017810d010e01bc056858507da004402680e707d200bc086801f0242127c81c85230a92403c049c653012502b6008804d01ce0fa4017810d0232004402680e707d200bc08680870136007c0ba800300de0ee4021804d07d200bc0868091040257b4216810f015a053c8918cf1054905d602683e9005e04340018121809a0fa4017810d1612400a073c09b0022007c02690a502ea007c073812d2061039e0218011003e026c852804d286a02c43d5919501ce43241de842d264a46cc85b854b03c20fb491e92d281cf004400f809b11f64292043c09b0022007c017804d01ce048485295fb0022007c017804d01ce026c852808702eb4b948304087805e013407395c10f5646543d390ef206203cc25e911d010e15ec06d82f481d700bcae087ab232a1e9c3d9800507ca0e7406491432a8902c61e1842d216d026e008801f005e0134002809b0162039c9328f9a8163004400f9265013600147cd8cb51f2a0f1499f85371d1611043da87b71ed648541c987a9232a501c7cf86db0842485c7c6409b800a029c04d92651f363e5429b8e8b088212bc7ad8f6b09d628dc0a087b51eee1ea41028b12814f49947a4409b805e0134002926501332afc7cd810d1eb501f68ce83f9089d01160fb80448023007c0028db524ca380470c8ddb25fe00446e495db1c2500460028db524ca380401d83e927da04343d380531c160fb41e194de800b00441f6801f000a0f0c5e3807d0132143429b81810caa0dc404d831f075a115423280a71c3238841f485272336483c3d68dc90fc25834265854505f205047ba40a78022026c18f801f07860264286837107da48f4120824b16de029a04dc011003e0f0c04c850d06e21954127817500fa001400b804b26fa026c1f580eb06f60c5470b8e1b107a37142e082bd1bce12bc408807a8137004400f83c301320dc403e8005062a386204cc07d0022007c04c809b08d202c40138e008163007c002809b23361e9c3d98011078633ac02590ef079614c404c807d024a00dc1f580b126661cfc6df409b813201f400f8005006e026c0588dfb1bfa065e9f683390f4d026e03e80110786026a04cc17500fa00441e1801f000a0fb48cd87a7038a065c04c8e1329be38620cbc8a11c21026600883ed0786089402583ad08da071400f800523361e9c3d987b106ee01f409280990a9e106c0cb8e0f034a37940ad93d1041a06541108fcb29ea05c4a96814d0416284a0cbc01f000a04940cb4225838a007c002919b0f4e1ecc0ba807d024a189c18a81971c2d071600f800523361eb488987a721de1ecc1bb817500fa00441e1812507da00dc234853119d6012c1e581c507d64ccca2d814f0b8255ec6e341c5824a14c423483ed013238741318dc9096a059c137851482eb00441e1801f0bb2034405581c500220f0c05580d100fa026e00f800507da00dc70984931c3101f600883c300fa026c055c6530dfd026e008807d01a205d400f800501be013401b809b21864fb49aa87ab077a4654852805d17e607a4830407d82ea007c03e80ab01364322055c0110786007c1f6809908d2) (q (ReplayFast.packedGroup 6 0x4724087808d018e3d4c9b88f4c811b3d9c9b88f88810701041e2865324ca008404380051e8a01bc3158f430ee608440b9844106b501ce017804d000a1e7c3da95de8083020c020808700220fac002808d00e628dc0ad87b524e21ea440e80f301a604ac75d8537095e034443d83b91edd03ce04180eb008101ce041804101d601ca072c43901c901ce04686530106010455580110c1a001406985cd2afa084435a807307a258348b58f5d0bfa3d4a039c083010e00441f581f100e5034e04180410122576c3298aab010e00bc00883eb0b9a55f407982110d6a06642a58221045644ec3da87a9103a01c41c78347021e286c21183b525d64d2c8b3853d074102360418041010e00441f58005011a3d5caed902901a601ec09b807281a700141148f56811b020c020808d010e00bc026801107d6001417182291a0a06c2046c08700220fac041807b025601cea1a87a70f6603f489d404186ee0084043802f009a00441f5800500d60104329806f00e601ec664812b286a49c4abe8211060605cc3d3815902aa152c7de818f164e0814874878d03c6079c0464073805e013403782450dae4c2c93887b50406043c8b09213103a0cd429b83db00e501065558021010e00bc00883eb000a194c10e804119963d142b78fe508a21e9c3d9913b0442173465f86b503564b340cc934b0f9d01063298021010e00441f5806f048a1b5c31592710f6a1ea440e810d0082034a086c653021a14dc62e410d821e08743298aab0042021c0178cc70b9a55f465f86b5033205d2041c021010e00140418fd5198a3cfc329810d0ade01bc3158fd2821b194c181957d04221942041c08700220fac041823d01fb0884079c21101e5020e043802f00220fac04180710f4e1ecc89d8221040603ce32985cd2afa0d9c35a408381d6020a049c29907a6024a075c6530b49020e002808301d63db41028f6081d7021caed80f300f603ac83440f3826e081482440eb8c564012041cc07021e00140418ca30cfe194c9718537257d020e043801107d644c4110913b0f6e20acaed85ad0b0a51c404140bba4ca3f54aed909a813741a49328f7080e718142a5838f068e108c1da92c080430084043804d0022048499f84a70f6a1ef43d4881d00e60ddc8de94350a9e4614101811f0b7e0a0c32986050a960ef41a34073810e04840b080eb24ca008400883eb021a01cc05d900480e700bc07992652a1e4cfc3da87a900e61f442538161023e191c04d82c501fa413410182cf00864ffc83b91d107aa08ec3b4407380e641a43c4909c821b021c090933f0f7221743db882b0f6a1f443d4802f2a1e03ac932802100220434a388180821b03440864181a0ce404c08f809b266e34948234121810e004401080eb24ca06043d387b30bce0fac8c380f3009a144c09092e51ffd04860438011004203ac93281810f4e1ecc07983eb230e144c89d8221226204820c0c41300f503ae01080f3010e00441f5800502d603ac03d8f57023e04060a8927081d703cc0a2802f000a4cfca8787b50f721ea442e80eb1e9e3dc4832907f0a6e3db403383c5088248cc3bb40eba67e1ed43e884a702c200bc08f82c501fa0bdc17782e9144a285c8b18a188043021c008800502021e9c3d9933f0bce3d5c0c0808700220fac08087a70f6644ec11085e7267e1ec40799265202e3394671902906ee573c075820f094a153c2df902103f640bc1e183ed10b2008432986b509ee097a0c0c537010e004408087a70f66179c99f80051eae49942be90170e1a0482080c181020214dc0438011000a065c15f8f57192a4cfc25387bd033e3d347458f5106ee50d42a7810f1eb24afc168419f800a0fec3b98f58832f1bcc0434181820214dc043802f0022183493284450c1215f4402870d275203cc0b58087009a00440909017203a144c80c871b0b8223fc8c241219f92021a080c087005e57040088101024241948de9435040640a4670810f15560ddc079802f009a4cfc8c287b50b7e170440e8edb197e55f40cc86530d6a05d62a5934b296e3262090c10124ca021c01795c101e6306c038410d8b0a405483f90a08203021c01795c101e600441f580051f224cfc0b084a70f6e1ee4415885d01a63df430694711f0e009c22a85090a061c6c290809d1f2d034e00288da8137081408f85468133127c608408781a6026c70b80871c0e026401d86530a1a53546eb8e0f0a4204b4073c859016308440e7409b8136034c04c803b010e004407392ff032e02c46e18e111c0a16140808e1481cf034c6ec80871ba603446ea85851bba148c24f809b013200eca87854900de08a46e7409b81a6026401d8087002200146d98db1013636b2069c0990076021c008800501a62fa46d88dad07860fb445e8da5032e36bc03087771b5214cc6db40d38022170404c803b01a6375c0738e0f167e3714114866700f5039e06980110132176401d8dd7010e381c1f683c30b82576c28687770c72093c70d883d1092379ca7f874481a70044043809901a6039c29b95db0b820e0c3068dd317ea2fdc03783c307da14344678647048248f40258dcf0b720c7c0a1854524fd039e06985c107d600ec0358dd505fe543c3d8806f286a08a43fe40d380764bfc0cb80b11b8608a41988def0416544a058d2ff02b600ec1f595db0a6e37045f794d50786) (ReplayFast.packedGroup 6 0x2a42f39013014e4072054c3ef1fa23f6c053c3c30a69027e00183eb005e11443d387af0a3a004429883ef0b8201341bb95cf2496516c2348fc50aa20c3200cd265002214c41f7800307d6183425a834521a60064938814f2536146c170872f0caa027c3258064813f000c1f59271005e01c43d38011029e55ec3ef809ba8e6000a048c0a91681006686984b501224994087812d026e301c975900501e6492c8034015802214c41f7802f000a0054172820f013612d407182d92372029c15f809f0f6a1ea403883fb021e034c7a6810b0456337c0f691e500320364376409f80060fac04f913a814f000c1f5812d27de49c409887a68137004429883ef00061704017804d07d6001422882a10f4e026c59f80a71e7e0ddc925945b08d23d02053cc8d07de0f1440a853506ca3d2c3648f3a813700bc22887af10fa1ea43d381d7002214c400185c107d60014035806f1922324c25295cf00e641047a883b51ea6022c31c8356802b000c2e0802f07d6004400281f100e21e9c3d980150136179cae78f4f1ea22d0431c808a813700140378c8f02fa3cf200ac00307d600bc0f880710f4e1ecc89d822124e2053c008853107de183400281792af6195404586cf1eda492c7b74003803e001400880030136029c29883ef0192032c00a83c308d24c8c07a86610cd615142a083f301e612d437f85351162093c084828f22e6291c24c80b514fd04261e18ceb00aa11a4298826902d21462079c3c319d6015c1f78bc708d214c4ac5851506b21cbcab1934b2355005600280110006026c05380cb019254642988015009a425c6a692e5077a3f2482a95ed0086086c2c6837d01e642fc08490b3088a0b0c963908282130ef4017804d289604b429487ab264a4d8c8ca92590b2e2eea079cd4d07a242cc09693250a960bb2065caab1a81032600280110136029c00a8f8301e63e32053d26507823e3204dc015005e000c00883ef000a4cd4298809b070649940538109096a032204dc0110a62000c00a802f01364cd42ec83ef000a492c7c18fd92bb612d484f80c9a7de52cc3d3409b8022001404d9265078a02ac7cf409b8006005400280110136032c9f787a7019214c41f790a91fb202ac25a83b51619032e1f7810924ca54646a18d412152427c25480cb038d04267c182591f29026e00a8011000a0d24084809b1f2904260018015005e4cd40088349009a546404d8d5b218e35647f4843d26124b94216844b20ba31941c0409b8006068400ac00300220fbc0028db524ca14c4700803b002a0b2c05583b50786382c99a81ef1b92384c25a95e5289500560028db524ca3804008800307de154413a8e0b078633ac991805729de0fcc709944b025a1ebc3d6851d2226005429a8e208007376c04d80051eb64994001409b81360044079c3c301563f2205dc3c306e1026e0028f5b01360464017804d08920f941dc924b25ca10b408785fb070233bc10d90ff00e5026e00883490231021e10592510619020e20d8f64808300ec3ad4021876a11fa008c041010e3f2401080830136576c0378445097a021c00880f324ca0fac05d8cc309b633149388869021e19940ca827929fe02fc82280ed03d9026e043801101e6170404192650082008401783eb0212045404d8667010e0424079801107d6010404185c10042499408a809b041646f43d387b3299a059204dd265005e0134002806b02420fec038810f242605543de810d0c563f2404d4115805e01340ac822908a204520acc7a70f6608a414d4155809a44ec8c3933b0442053c35c8ff6824301ac3d387b10f664cec086d00505fe4022084c087002203cc0418021005e042403d810d0cce02ea084c08701064994020802102123f247ea41159f923f4a086c08700823f22084c229010503f609e8333211648dc0b882a30a1503ce041926500820084043801107d63f247eb95db022903567b18b071e810236106819520ee0b841134083810601040438005011a3e647ac8f690c563e4c74580c79f923e02046c0830042021c002808d018e3cec03786d70c561ed47a1881d1d16446c79f40c7811a021c0088083009a0fac00280d5237a08f43d787a70f52088428e87b32676031c6488c931e9a01cca7b820d225e0ed47ae83d50a7a1e2a06ac08d010e0044041802f07d60014101820b018e1ed43d48071021e301c069822b01e63d347a78b0705b20352079c0050106080c1058087005e00441f5808d018e1ed43d48071180e034c115810f103a18ac07982d90dba3d9458380d587b6042406a810a81e73d7c75d8e8b22363db2069c10f16fa3d7c7a78c9f1d760654897853706da17548b793f4818f0134002913b230e4cec110814f0fe102360438011010600841f580051e8a3d5c7b3808d041601eca7a86dd04423e4483a913a811b0014043801101063d9c0108f4507d646f411e87af0f4e088428e882729ea01eca7b8f9d0a7a1954a6a94711f11020e0208011000a020c20d8f9881070044043802100820014584937108363e047c58f471eb20fb431595e91f2501060208bf302da49940438011000a020c06380d3011a3d343158f66811b0044043860d26e2025c063804117e649940438011000a118404640d3800a32ac7b2957d271e21649b88f86818f020c020865317e64994043801107d6001429b84af0a1a))))) (q (q (q (ReplayFast.packedGroup 6 0x9424f83eb0a4a056c05a8083013102d6001806b18b6210c6318ea502160de4a3b810f02ed02a624f83eb0006091405480830132398408b83052595020e04188608153000c739806f0a46166204dc09f0c1a0844329957d2b061ad404d859f0d3212f400180a9048a05ac06380b51ce5031e32986b52afa1a6425e86d10e260c7405495830422026c0b5809f048a18342cf80030fda02d47308097022e3a942bc8a20816b1c6c31f8aa0813f000c329957d2b06084435a809b1d6639b42948c4d0d32173430684bd0fda025c31f8e9f0af22eec04f80a9249e10041f040a98da20b64389409f800605ac3bc8a9e81371a642e6860d097a000c1f781d9087a0d84298808b0dfe1c4c15085bd29aa493c188939d013613843178e80813745cc23d91910a3102362e0838c80271544ac0400f811a003c1f58013011b12942e083eb052e153c00587d52239004e0098df6810f1a0c007954e81071ef49e840758cd602348944073a3c61ac433b405381be4de4139404187720e2a00cc05307d61d1c30f40158b821edc41587bb10fa15e431d82e6802319ac079826e801301ac9e9400587864c8a001c0150022000c1da80aa8007004400a85cd087a1d7c004800524ca06ec00880150b9a10f4004800524ca00641f780032bee4d8c7db81e129fe19ba001c015001200149328019005e000c1f5804100ea5704afb87a70f521ecc877913b01fe0884039913119f501d600a80110ebe002400292652029010600c800307d60402004c019077a005400487ab103e1e6a004c01500220fbc2e681c7093a10f43af8019009a4b94555800524ca00bc29880030c1a50d404b957d08a20a84258931b0fd200247dd40058032005400883ef0006001405583c5078601046508ca31ef64dc47b086532afa12c442040418022005405583c300320134002804125ca3d8c7a6875f2b6610b2020c0190006001400a801101562aac1e1804d07de0fac0ce80751ea61734337804101a901d600880190692005405583b5005e0fbc0018b5d085a15e40f0810f03e23f9c159821f096a10f40a7851f0b920b7200cc01500220fbc00183eb000a00646d280ab078a0f0c6d588071b5a343c0208da71b4603ac3374019802a004400c805b878602aa00cc01900b6004400a80ab076a173421e81b52961016e9328df90032005400881cd0345006600a875f0021005600c80150022001412c805b2bb601d46ec8dff1b8e019401d83b5266a05bc1d240759f92005400280110006006402d82590f42406428686ff073e42541da838880b709640638db28033005400c80110952530436f8335021e091c12c805b041601d40389435005e37aa03ac015003200442548335021e530436f805b0416091caed83ef0006170430687af0f4e147403a8f790eee05bc31c824f0bd6152c0f987110cc21a442c38aea80eb004412c83b50786035cab7906680b7000c2e080750f5e14740df40418226010200cc019005e004400a8259095214bc1f791b900060fac0028fc9194220548f281c722de4fd4087927100e2053c3d3831b104e51c47bd40198022005412c80030c1a00146d58065076a0dc414e8dac802b001400a80191c223e4c9328fc921390066008853107de0054001860d000a01ac2e0801900b6020c0438d331bf618ec20d904900860154848876b27a60f8c2bc849d01231c649f382b280ab0f0c67580552645021e00a8003000a004400c808300b6183403283b51f92303c96a841b1c0a379467593230086015602b805525421baa041caab1a61016e00280110006005400c8daf299a3df200cd265078a05b4655881506ca020a00ac015000600642e0801107de14c402d808701222cfc6df837700ca512c1da87a7023a000c1f586bf0021024600180190b82016c04383eb00de573c6e84087800600149328da3167e369202dc0110a620fbc00c8003000a12d48dc805b010e04b40489265011606a4120854d03ca369a048c003000a024414e8daa8123000c008829d0b82434c31d8d071bd5021e0028da524ca4b546e8405b802212d4002805b010e024202dc0110a620fbc25a91b9005a016c1e2816d0d5d016e01c803b005a0064008853107de12d48dc80e3000a224c02d8dab1bc2339c13b8345041a07b48e74091803200140488dad24ca016a048c0110a62000c1f583c319d655ec02585dc810f04b409b84c880b7000c00880051bf2374c6d6806521a604b46f68087070a0e8a00cc0051b6649946ff80650032053c6ec812d076a00ec008800307d60edc16a805b19d500660028db324ca37fc03283b50022000c1f5801907ae371c1db82d519d6012c02081b6803300146d992651bfe019400885312af60edc70440159f92006493280110a62005400183eb20320b5c09687a724e2209c0a781511fae55eca3890948033005400183eb0c1a004400283ef0a623d6409693ef24e21e9c0a781510f663d1c89d957b04423e2c0bc924b0caa022c7c04015802a006493280911f92000c0eb802f08a21e9c3d987af10fa147493280110a62026c054934f0d9218f42a58255016a411a048c00307d600bc22887a70f6644ec0eb88270f5e21f428e80110a620fbc2e0804d00d6027c06483792082516c252845501223f0a064c0110a62000c05494f70c7a419c05ac3c306ad02a600883ef0006) (q (ReplayFast.packedGroup 6 0x1b4c0e34009801e005402a85c107d6008c0268009000601ac0128e95093e01cc3fd87b52676399a039c0090006003c0128e9500aa005431d80731d3614f432a89b50a4a399a039c0090006003c74a849f00aa008c38d81051ccd0096007801500aa17041f58023009a000c0358377223615441de813900a2206c1ec86e30dd21ecc9b781e11d6601ec0408e7b0caa09c2007c01500aa1704011800300121dfc00f84bd07de14c4012881b001e12d4008863b22363a442bc83bb01220f8a008c4b50a620fbc1e184692af603d428a81670021003e012881b00aa008c00a911b001d0096011805507d61ecc8c3814f10660054039802300aa0fac3d99187029e01340408221104e0054004800328e23a44012805105821ba474240738a6217041e1863b23e1015601180030012005400f8e9922361544411881b0a3a1ecc7388a371d620fbc02a83c907ca234c75180a71d710156001801f002a008c0048e992236206c3d98e71146e3ac429883ef21de0ef48c38b1f029e397cabd84b5161a3a8a028c01310de446a007c0150012000c733800f1ca900960018e57001e39a2011c003001235f45ef801f1b0e1dfc00a855100a20fbc2988055093a12946ba8023004a21ac41392f31afe0f0c234932313ce339a011c055093a000c0288531002a00246be85510046007c6c387750b821dfc32a8073002613944358d73104e4bcc6bf83910e4603ca039c4a51aea35f42a884bd0dd2130c26384c11af62ecc53b8bb9027a227202ac00300a214c400a80091afa008c00f8d870eea0ddc2e083eb00d601cc3fd8d7f0f6a21e41e18ceb0d7647c2028c015000600246be855106ee007c6c385c11b06127c02880731b12077c6bf40259b0e4d3c6c440158012008c0018d851d2e000c01180151d42007c6278c51077a04e473e8e6f2732392c021802500aa3aba012c003004604e473e83bd002a3a841e18e6f2732392c02183ed006a007cb0d8af908aa078407a83ab0a82490200ac04d0006008c00f8eb5055e057c01a804d0006008c00f8eb517f24dc45ae88291cfa078440e8195041a010c91c80408013008c00f800324ca002475a8d851c96005473783c11031005601180030012499475781d51cdd0026004801f0006361c9328e4d002a3ac42678e70802b000c011801f0012361c1e284bd07de14c473885351d720f0437185291d460eec3f24009878a499400f84bd00060fac00484f307de14c4045853504820f04a418085093a129404380b5015230cc61b8e3d1cd2009401883bb002a037441740a98dc6008c00f808b07de0f1429a83c1048214c493284bd0a5202a43f240b58006520c1f58d7f1aea005406793b2815314a429883ef003e12f400183bb1c8a395c09480cf0491021e7528d891ce64e2c7274085800601ac04280871ae635fc6c4812920822222043c5c1000601ac9e98e45051a3a92042c00300d635dc9e98e68801317041f583c500060214043849f00120fb40ef8e730c7a1c6c29180a1106220cc5b185008013000c0438085001235da050c84d10d64d3c7d590e28013000c734849f0011021e04280031cd902162e083eb078a499400f8003010a312c6268d831c9204a4043938b0c76396c74f83ed004e11940ef8eb30a520a3415b8249093a1ecc0a7913b04424e54160854d072601ec73d854b10190216932801f000601ac24f80851ae6586c9e98455004e3912042c339109a1f6c0ad85250b820fac1e29265000601ac09484cf2c3e4a5c0c48d890846036c050853d242a126c24a8047050a11544a593c08107193c036c5cd042e529a011c0030046007c7388003003e008c6c380831d320ef462b8c550ca64e6409c8e4d1cfe086c0368eb10a621bfca8c94d51d460214302860b260e172c34e844b0df60ecc04dc47d14a102161f780350a9612c4344804080db00d451b806d0f6a16fc7b940838046000c00f865324ca022c7268eb11ce2133c6c3407386f20fac03593b125e500966bb94711cd1008e1f5860d0ca612f4001957d2b06173410886b50d32066404187030dde008c18181730292484c012801b03361614a41858f00e60214045856c810b12f40a48003189a39b472d86772a9e392421c828080e71834279824502d6288c51086130c2228549538a2680930eec15940238006020c2c29483097a183403985cd087a194c35a957d0d32152c10883eb0136008c1108049076a02a40ad80850f6a1edc40e882b252635fc5208e908153000ca4183eb1b063a7c8bb94708093084425e860d010655f432986b50d32173404d8023249e07d4115822100061614a41853d00e610f437786df0332560c1f5823b0102030421387b50f6e1af4427882b0552012421184d1027501260019483013e16f4024849508aa418c3e38e7a809303b402480cc813714f42e6843d0ca61ad4377870304220664ac1957d24ca0f142ac814d221a0f4c04d822b0476030421386bd271a4a64154809f88ce202204dd58303564b3416f80250036041c90a8c53012a4a62039c6530d6a020c377957d0d3208442e69583000630e42c28d771cd2026411092cd00e6008c00d843729d1026606294708107194c35a86df04221734abe86992b060fac001809f093e026c0d581ff044200940cd80a9010630e473988432abe1c6c2918e69029e1414a0d94768107) (ReplayFast.packedGroup 6 0xc00c8eab00aa18ec00480031b0200fc0308e6b0012000c6c08031009a037c1588a370f6e46542d1805c80c3009400f800900063aac2e083e90c3a1c6c0ef8eac807f0024001887f0f7a28dc735401980c2015403980030caa1434a41808100c2015432a850d00e6009401f808701b61ddc1ea85c10006520c29b83e90bb21dd46bb8d7f0032056c99d857929161eec3db87b91af621f441587e1024e18741d384f5031100fe0128003076a0f140488d7f1afa4a4c01f85512775021e030805500e619542868003010e0ed41e280911aee35fc0ad8388812300c41588090810f018402a80730006195428694830a6e1ddc1ea80870032020604a808101223a2c731409580624cec06f87b50f6e20748ca882b00ba0094001911b28e207a47488e8b1ced006601284f300c2015403985c10006195428694830a6e0fa42ec87751aee35fc09a8019267615e43bd82210f761edc4228d7b248a21f44158d790c3a0e9c13584f51695021e279801f0932126c21a8471053e0a8c954824d017101ce001801f1b0e00c432a850d1d460eec043406180aa007c00180611b0e00c40398e99077a021e1588e7080e7009400f80031b0e14dc27985d91d1611041e28e7f0726485407781e9002e4e5c7388af925420eec18f8ea280c301840018d7700e6021c04a83c30121025603980870e3614dc2798025003e000c04883ed0a1a094473383bd00a2173c5b587571735024601280031cce4d4473440878a6e13cc012801f0bb2000c7458441078a0e4c90a80ef002e4e5c950830f063e39a2039c0031ce5018602a800300c23624026803101be28dc3db919500ba4cf40f48e9b1d163a02030c52700aa1c6c012863d02b614dc279801f000613bc12884030b9e2a745bc816b246e0d74acd8a0902fe037c53d81411af501560308003003e39346b98073146e1edc41580551c9e1954a3888e680ab000c03080731ae628dc3dc885d003e3934615805506ba41fc0438e40810b0f1416440618012000c72340558012000c72380550006024472180611ae601cc0ad8025000602149e285571c7d02460018025003e39347458e3f1ae616ec030c00304a2239a02ac4f3004a007c004800300aa391c6158e4d0b8235cc026807302b601840b58e3b11d64612043c0611c7501560018e410006015471f8085804a000c0048e471d16390c03989011ae5015602a8073800638f202ac00300aa35cc51b87b50f6e21b441580030012391c01282070c76154ca3885f311ce1b9432a8e4e80ab007c0018e4c804b015400180091d5214dc00f8eb5004a01cc75083ed0786535405d8777049e3abc75b8e6f1b0a1c6c29385cf03d22b82039c0550006007c75a802526e2361202ac055004a067400480031b02013403981cb0f6e46540429265069e3a4a042c02500aa00240018e6b00e6360402681cb0f6e465401993391c8d01ce00480550006360400f8eab0ca6009429894d526e23a7202ac01f0ca6009400185370a1a0154aed84af00e6361c7518e4d006639c404283ef11760ed419040858006007c6c38e7101be3ac41dd944880ff0a9c14a80f1012901ce02a84af2bb6194c2868537003e0094001807304b20f142208b9f07264f7c383914d010e01fc9b8825d1b0501fe12e8e9e80e70154257853700061dfc03983ef087a0ec429c407380aa576c329850d004a000c0398e691d3e35fc74888e700660d32039c653003e009400193711b061fb410886f10b3e49246c440558ca6143400f802500aa0ed403980031b0e3a8c72f8e7100660742039c055076a000c03986530a1a14dc01280810ebe01fa040cd7726e239a203fc0032906007c378819d0b420fac001877900fe1edc8ca91110131015600186530a1a14dc00f8025015610341e983d527920204222814500aa13b48ef916b0132024404293710eb102460018e6d1c7a01bc08d8e648103194c29b840d07aa4f241e980ab000601cc286801f004a48cc9ef810f0122020204cc16b000635dc6c18d890ef22a72048c003010a35dc6be8d7f0ef215e442a408580064dc47348e9f1d0a179475240818006361c7588e711d1a179475c40738a6e194c4ff9265078a1104206810324660b1c0a2405580063a346c38e4d1cbe046c7584025804a000c02a8d850006015400f8eb500123aa40398ea11d163a5c979882f0f7a14dc6278c5101023abc1f784a9032a083440a91e5038e45bc9fa908321e608840fc8351269211ac9ce83530ec61d9c3be40818006015400f8eb500123aa40398ea11d163a5c979882f0f7a28dc73740739d163a5c29b8eb507da0f0c3bb80bb1b0a3adc7378eaf077a149c38d876e80ab194c004800317e6015474992871b02007c00480031d5601cc756858501323a72039c3bd003e00240018eab07d618fc03983c31d3a223ca3840738e6e007c00480031d561bfc53a871b1d4d015600f800300aa315c02cc6530a1a00ae10d85cd032a348c35a81990f2e1bd4047802a80ab007c3af8b35254a065410a85cd0006194cabe86f10d6a066404b875106261bd404787ef0057156c10a89e1032a02dc8b785bd0056027c02c40258012000c0128e7d0ebe39e2012c009000639f473d8e79003e39fc73186530a1a35e473b8d13146d008e2e0863b07c5003e1d9800f0a29005665f85cd0d6a196c0ff400f8966))) (q (ReplayFast.packedGroup 6 0xcc005812100b100ce005800d02623a2c08d810d006605949a8812e80670434097800d026202ec085850d0a6e002c745811b0b820ddc88d805110361b7c32a939b024e05cc372955302d100a62e380e8801b509c005c00d023649940ea800b021e07440948111035205cc257817a80170744014812f001a046c93281d501be002c0b2812f0182003408d92651f4204c405180b3030e0382014c00b02ca04bc02780c1001a046c93281d5007a0f1432981d10156037c08583bb03d23e8403181310f3e1e8c1f880a306321f443f081270a4249840c6817306ba00a40b4400d8182002c0b280f9025d002e060812f02a6046c11581a9035a04344fd88212226206c87788230fce15540f483bd03a2194c1fe8033001a05cc1e180ab022e042c9ac800b07b100ce060812f02a6046c4fd88250f4a07a4a4e400d83a204bc01983ed01b6037c0ea83c30156535408583d9001a012c0d783ad04ce0c242398169027a02fa0d6c9fb103643bc2aa81e9077a07449d081ad07b20754103804b001605a411483c319d605cca8b810a8457054c08d812f07da03041e18b0b01a2043412785530ad60ef4a40415387da0efc0a9822b11e604c2115c22b02a60efc1f6860d04b211049be853704a60cf400b83ad063e11b492692a1272e0ea2115c0d102a703040d4926502a6043411580a301c30434093864103521b8c059864d031607441ba80e0845749940ea83c10216127c11588712226077c0e88127025247fa115c1310aa64d3c0ef812682a70efc09783ed007e12342c2810b024e127c29181530262009c1f3871b08aa1194280885b0fa228f493281d5007e048423981d107264984356817282a7042c93281d5077e0fb401f81210632171c1d7858103a2054c0b983e11086111c5a4422781c6587c09c4225a8e20332110c12d0269085eaea93c684232294ac941fd8ba607f2100c12503ff058ca1a41538a4a49840a9867a8007000c3ae41fb80061a5a0fcc0030c5107de001888683eb000c1b141f180060c920f7c00305f506ce00181b283db000c11c41e78006320a0f1c003190907760018c7283b3000c63741d58006388a0e8c0031c4d07360018c7e8397000c6ce41c58006367a0ddc0031e4d06de0018ed8836b000c78f41b180063c520d5c0031dd506a60018e30834b000c63d41a3800631c20d0c0031d9d067e0018eca8337000c62f419980063b1a0cbc0031d91063e0018ebc8303000c760417f800631820bec0031e4105e60018f0a82ef000c76a417580063b5a0b9c0031c4905c60018edc82df000c6c64169800638aa0b3c0031e0905960018e2e82c3000c762415f8006365a0adc0031e3505660018c7482ab000c6c9415180062f920a7c0031de505360018ef08293000c6c8414580063afa09dc0031b1d04e60018eee826b000c7714131800638da097c0031ae1049e0018e388243000c614411d80063caa08dc0031c5904660018ec2822b000c766410d800638d2085c0031c6504260018f2e820f000c79b410580063bb2081c0031e5104060018f0281ff000c78040f580063b82079c0031dcd03c60018f1881df000c78b40ed80063652075c0031e39038e0018ee881bb000c6cd40d980063c4a06ac0031e49034e0018f2c819f000c79840cd80063c3a065c0031dc903260018f22818f000c79940c58006362a060c0031c5102de0018efc816b000c77d40a980063b7a053c0031dfd027e0018ef48133000c77b409580063cd2048c0031b41021e0018f108103000c77c407380062f8a035c00318f901860018c8880bb000c6404055800631a2024c00318ed00fe0018c26804b000c64340238e360f9c293905a803f000c2e090410fc60ddc787401980063662007c60d09e6149c3b24009801e071a001c025007e0fac00480190006008c0248e9f0e561954120824f1d6639b46c1801f1d2a446c1de813900a2206c4128e7b0dca1ecc3d2807b26fe28e4a7a94ff1e89007e29b8025003e1764745825308824df4026c0ef002e4e5c950831e80930e6c00c80030046002401f80250bb2012474a8e8b0f9639ea024c0190006008c01f802526a2360a011c009007e009400f80030176520c0268023076e0152011c04d0012096401f8025003e000c6be8803004608fc0244055a4520e1c414404d8006009400f8009017609643bf853709520fbc8dc803f1afe3a440978050807f002400c801f00063ac401f80bb1d4500fe0018025003e006475882591d32361c88d961d1035002600f800900063aac00c8025003e00240018ea71b0200fc73c804d1d3a00142b983c10c7607a44428e92809b0024001803f1cf236042dd8024807f00240018d81009a002400180191d4e14c41f78c49188e00942e083eb102a03ec749837726a2446c74e87411035006600c805500ba00fc004800324ca3a4caed8e551cce28dc3db87b91056217483f8e9b0caa1434a388e9080bb007c00192651d31015601f8025003e000c02a89011ce101560128377007e01342e09185004a00fc2ec8009000601547358a370f6a20740ee4055804a00fc00c95db120201ba01fc0090006360400c926507d2009400f800300d6576c6be8d871aea0ddc2e084a71aee1fec42d907f1b12195428694832309006600c8009000600fc74e80551b02007c755938b1cd500fe012801f0012) (q (ReplayFast.packedGroup 6 0x554011c0850291005600a8023005b05bc005800101ba499474580c50292190c104918e80470054048800101ba002c0768275004204ec0b5864302be193429b83ed038a173c54e40158122190400080dd0016005432681c5021a170401180ed022209d409d815f0a4e212429b95db07da055406285cf0282178a011c091002a19340e284af00164994745817b018a1cf40a440158002008400a80ec8043002c13a850d02bd00560398015018a01f40224015895e002c0bd814102aa0af412b85bf118a0712009c52502750006005801301da00040048065076a0fbc29a401380021954045400180020064009825901d9004e005801504ea02ec0af4001802a0714048800b02761b8c2948001041608240aa814919be0084011801301d9008e039815101f50086005887110ea444c3d8945102de08a4a1d80c480031b8c005812d0c7a1704ac982ad0422468443580c5084600040168111104e17dc90a85ff02bd0056005864d01661bfc1da80d68013008459a8215032a01cc0a88127001204ec32986b525c6023c34c86d10ab616f407b83d3054a098420c960f02de005460e80c30106008a07bc13b0ca64b8c2a586b50dbe049c01087ed17e603b410a85cd038a002406e812f01ee21640e3815f24920edc04883470106463441081ed10720062093c0210c1a07ba07bc02100124a9459a406d8a4e1c6c0368785001d01b6204840b173500860108148801300840a483ef0cde1d7c10f806d00322fcc076813b025e0544093812d01560ed49929377085e152c2118009018901b609d86530b8e0fc4a36932d253e51fc039801901da152c46a86df02de12940c180c500da5464117818480db04ec09780ed007604b406e852515b9008607b864f004201b40aa40f78016024407b813d003204fc06e85230c1a043431f802102aa194c27786b50fda1c24203825c827f0244010815501ee006401c83ef027604b42948653043a073c420413d827600e407b802102aa006404881c5043a2fb436f95d50a5204b48e6945101ba08cc0b740f780421dcc0aa40218042193c0058205027a04ec09580f7011603b209ec0210c9e002c10280dd027604ac07b80ed027a0064af387ad22261adc8f9413d8c9e14ec38091ed07a61104274413187da0efc20640f788fe0edc2c2815e804304ec01083f1001602441f780dd0b36006408683d305ca04ac1ae80f702623e9c9b2813f05264a941a58a5c8263024401083ef01ba149c1ae83f10016166c00c81c507da057c2bc863f021a0f4c172819d018a09ac098813d0aba4c0495e84e907fe37c209ecb5107fe2d5a098c72d2a3e197c33582870b0e2cf207bc0dd038a02440b7816b0c86008ca60853722d62a72010c091001606740108645027604c400c81a72afa03dc0c388ad0d6904c6af3859b0a521b9c3d680dd222608cca28816e804302440e2863f0016194c01080dd0b36006409d800f0b9a096a010c00b040a04ec095808b0156008407640e98a761c0407441278a62194ca6a815e80b7016c1de800b01560f0c0658159025a54d40ff932526ee058404f809b8a96108c004d5190a6202941f786530436182c9fb930704fa1bec04d800880b7049c02d80cc824f0f1405541218096347a08dc55122363304062411782c64842088c03b005e03b2086c09101ba1c6c0e2410b801600ec3298139025a042c06483c329aa1bfc29080cf093e03e2085c00b021604b404893ef009e4c943d392e50a96209c053929f28e2041a085c3b9012103e65fd86b4804702440e280dd0046031206bc0d701d903a69f58203046250643d583db103e0da430140e188821b6c1c940c1a82a230488340bf9556068a052caab02da068a050c0df23d5027606693d301d9015e1f7805707e20fb4084800b01c603aca4780dc80af0fb41f88525020a032c02b800b0276013c017957d0a96027409a889f0081027609d8bf300b34dc4054405787da149406583f1020a127c0d5800b00d24f4c09d40518772333a01ec0b72082027a019c16126e20512006c5850201002e09781d10016059400681310066046c932938b03a900ce0058165001a04c401e93510219002e006800b00b200cc08d8047077e4dec01383c108e6077c04e403380a2042c01981d080a30f0c0068131007a043431d85c1001600146758573025e015c442922525420784052403387860ddc02c800d026200cc0d4803d021a1494097805122361b8c40d81272a5214f44c2409d82160034098803d021a00cc0d481270dc61c6c291876c80b30034097809d004e016204ec3b5001a04c401e810d006606a422a84690216127c1f380bf01820274093871b23d2028204ec0bf0016011c9bd84730139030601981a908d2042c29281d0817f04bc02cc3bd023500fe34c870e807b00f409883f1001600fc09080590c8a065410a8b350426164c883882d183a023c0e1405980b2046c01e81310c8a0fc401981a9001600fc09080bf042a2cd4109960f03e6441c41682cf183a0c74384854b037a156c2de817304c210646a980c303a902fe2e38645281e06e43014063889610e42de93070cee180c10f852a80b300f40988033065e002a01ec00b17e6046c09783bd007a05941f683c30b0a049c31f8653024e183437f8771021500f60058bf3023604bc01a947110522074ade80408067) (ReplayFast.packedGroup 6 0x2a40408527172500260058005000e0004017800901e600340ad804f28e20eec9b88b5d271620a4417809903c206643d487a524ca017c04380db1f9250d410d810f2a4e07b2006c0050012000404b8fc90782021a004c00900021d7c7e482590361002612c80070002533400487a70176209c1124009834604d48de919b0416046443980fe800b00340048001001600bc00380150cce5334002805d039a020403d808501b1001600a800100160024a668007005e199c00282bf01ea008409a4005800e000400a800b005e4fb43d3882728e21eac3e19195025a0024a668667097a007c0a780ff019a08640d180050786004467585710ea605d400b804b02320224029401f800e000400a800b005e4fb43d3882728e21eb488987af0a3a04b4004808b078a0f0432a809f01920ad490440158016002420d8006801b0004003800b0012003400a93ef026a4fbca1d801e804703d4010c0a900aa021200fd265031d0056005800d001600543d383e7093e01a400f802103be03c2010c7ad22260884b0f40158f5a444c0058069093e1e9c8209265002a05840ef81a12aaa063a00ac3c5001601a43d387ad2226127c82081332c3e00542119215008e07940058069007a077c0534015801604cc27990110196077c113400d80d20ddca949536801300841da8001000e002c0048015001a0f141e1821d0ca6127c279802f00d2173404187ed2afa1ad42cf82f10d32075c0b5924f063a008c06488010199008e1f3849f06f251c42bc8829150a288427c8fb080430024006821d0ca60004003800b002a0f9c24f806901061fb4abe86b50d32097404b80c902720de4a38812d0a4a3ec4414400d80120004005802f000e0084011802b029a07a400680ff004a2d7408040258012002c932802502660602006d199001900ae00380090042008c015800b026e000401687a7104e51c42c28041819a045c04f402b801604dc00080090042008c3278015093e00ac02b802d0f5a444c35b84d480570024010864f28d2002c09b83c5005500b69f795e7015100ae000800b005e103429080b0804b193c000800b005e04c429080e680470084004864f002a127c000800b005e12f42e68bf3042a278401181d901fe583c1de81ed00ae0ae2011c64f042a17344f085930dbe127c01781370046583c02b8adc8047127c0ee8055077a0f72010c009001612f400380010042019c01185ad014d008e0f495e7040a1ebc3d387ab0fce209c3e1881f28e227ec06480f1077e499418081a080430054004800b000e00040108023029a009407f9199012e0402012c0010016002400a802324ca060404b810107764f8407a40238a46127c01785488043002425e85ac802b00240008021012e0052010c0010016001c01080010016001c05583c5009e00bca3888290f5220749f78055026a27ec157925f008202a404d818e804351c441487a927de038a00ac05b01d50026000800b005e001c00480b5002a034c0d593ed0f4e209c7e4947103620f040da401580163f240d881e303ce12f407d83c524ca0084336866b2412067c0da8587026615e41dd8a65059a175c03a814a8013001c000800901a60054010c00b1f9206c41f3849f005e077c013809508aa06ac294871b27da499c28040098002001c0048015a6e206d2004c001001600241e081b0801300bc0d5816327d9001e0058001005e01840128007021200240638653002a03bc13f9265078a02dc08a8105024a037c03c81790322040c24f852501f100560828001000e042400480c7012e05f4027865300c24b9405b80130056040a009c3bd005e4fb4096961080130024084801324ca04540ef83ed020e0414092919b0f4e1eb4877911324c2587c0b895e90205004e932811502fa013c1dd93550209001e0008105000e004c08a801501de0f04a9c817c802b53340634013818e4994004d4cd01dd001e00081050a62018432980ab01165354077817d009e50a49728115016e001c096812b020615bc0bc4007876a4ddc04d9324800300240e5800101ba005432a80070026006401080ed002a028c00581c50b8218ec7458d110291001e00a86550016001c07682751a32057a003c007005a00643748155041e005432a8001031614f40e2863b001601cc0a88b210412008a016c045002a195400580690002037429d802101da061c0e285c107ce18ec4da87f70a3a00b40aa820b0bda2c8410681f8805b005432a802101da1dec0164045800e1b7c00a86550002037424f84a7003205bc29d8021173e11040764007802a000406e800b008a001c1e6849d093e129c805801902de071429d877b089e18ec0aa80c5041600dcab440078016001c03e8019025a04ea03ec045002a195400580690002037429d8187038a17041f3863b177e26d438287f702aa147410585ee800f011400a8655001601a400080dd00e6054400380190a76061c0e285c107ce18ec0f28bbf14ee26d40a484e707321fda003c00b00d2000406e84d5109a01f400380392a5207bc0a4407d95ba002a022c0150caa000406e800b01da0444010813b003204b47d440158002037400580090122005400c849f0a460114076811100ca09d41e7824302be07140aa83ed0c9a07f2022c0910002037400a80190a461b8c24f800b00e6054493280c5006e04cc88b8d090412)))) (q (q (ReplayFast.packedGroup 6 0xc9328087077a00d403580a502b64b5402792e50132086c00c810328e220a43d4881d00e207b404980ae8033194c10d83f128fe4a7c060854b11aa480499240178016000c9328087014a0fbca8c80090392056c96a804f25ca061404c4003802e000c00c819901e6000400d8087077a002ca14815b02424d5200dc0030166002200cc0030032022c00d818f026a002c6f980008037000400180090032006c01181a10e4a00840cf85c70b0a0ca432b823521b1008601180030032022c08c811b104a1ec4010402380060064011401b8006006400d80238062037ca9a83ef0a62022c20683b507860334027805f0f3e1ea4010d3ef0015006e29487370032000c1f780170a62022c08c801b033e154432086e3177200fc5df401b800600640458119077a00d42988009002e08cc005814702ba21949f7932502c229dc3d585a925110066001864d0011004e01181b08007006c00180130232009c01080cd0032002c01b80710f564654000921703f5009e09481348027000400180270042002c01481610026063a014c429202201440654027801600840018197085e03aa010c0010786002c00180270b0a008401780030032006c03887ab0f5a207c8898029077a07fc1c5880f03e100a600180190036036408c813501e2123c8f9862d01fd009e00c800b005e193400183f10036005c7e480d9026a10340d89273093e149429e8add00471b8c0784003802e008c00d808701aa01ac0cc8019014a009c322800b01e6466c09287a721de000c96e800103fe0a9404c40278036005c01e80868047006c00b80870332056c00080290015006600d8017004600140438017001600640cc8fc9004e026410080f2804f002c00c8027023a161401540278436194c00c81030e6e3064013402b82b600a6a1480f2804f03cc1de863f00d9008e00b800501a9006e00b801b01aa001400d80a3019e065c00b80d501c614a4005802301420002011c0a3019e0d740c5807a8037029400b802300360664013800b002e0664079812501460474293800101be466c3d387ad21de1f84930818d06ba07d2013c15b077e0fb4079806b0032040c0ef80df07ce002c08e8223036e00a40dd8b2f0132009c03c846502ce1ab4366821d098900a607985270e3604941f38049034a170431e919b0f5e1eb443e87e1011a18740c6818903a60cec1af81570365006e00280010052002c05183f10c9a00ac211937b003608b48c991c68053008c0b080cb078a028c00580c90a4a04a4018849f20222b7421186e30726183c0da4023814a005c0148023008a06641cd80f3086e111c03585d1078a028c1f884230c9a000401987c1090206dc0e3857518c612e42c183650172449411d80bd0c69011601180290846002c015c3c5093e0004019802f0a42085ca2b818e804700a4052800b0846005c022802b033a008c023819900324e2c081404786f2127c292804728ae0452023d3c7109a149424f80692a52515c0cf4023802e03cc0c78105035600dc3338022805701a41bc8017008e00ac079818f020a06ac24f82090c2900ae00b802b002e0de40238039042d011e0348099016e02d405495290cf101161e28045072e108c00b85630056011c0a290110151011e1e284230072127c10b818f28ae015c291910d027100ae0158018808b005c0238001000a00ae01580068053005c0148001000a040c1e29215008e00ae9b88098805300a400b819901460f140d092150016006c02381450b3656340c04029802e028c1e28393242a011c005854b00020e6c307953901e604e40d580a90266082446e4017802e00ac014403387e21934206402b87e20f144794029802e00a401585371d1611040ef937d04a60344026402b800e005c000802b01963a2c02c402b8002001c00b80a50a6e3a2c1e2807f001600cc9c580df024a027c03c89fd020206440da4017809601140158017031e034400a810500aa002c15f800128e2064441480f50f5233fa025c00d008b00ac00b81ab001600b6a668000805704d400bc001002e00ac0168161077200a40cb819b02fe01140c8800b03ee584a022c017005600b40b083b900ca002a016c53729aa194c016402b802e00ac01ec001005b3f24005402b802e003400586530a1a0054a148000801b1914286800d0001005e01581b1000203440668017005606c408c80d1019a00049c580ee8057002c08c8029005603bc31d85c101b20f9c01b81250a6e0004a9c8071004a03343d7817507da0f0ca6a960d10fa1ddc12780f12c121c6c293806d15c2168c30e402b823214dc0009539019a1934a6a402987de12a41098008804b54149484021825a04cc0c7401f822604ac0bb4015819a194c00480eb000214dc005817d077a03a4064863f001e032a006c00d0016064c00a80cb020203340958041077a233200ac00d0ca60fc405f85c71192064c005801701ea01bc08f8014802f0eec02783f10b8e23240c9800b002e03fc0bb92e5022623340a640178ca602fc005812b002b069c1f885c728da002c0178029002a1eac0089195242e020200ad43500ee08140a7401187761eac1459195264a485c0a7400d8ca600341f88a3e801b05b43298007001214dc91783c524ca110403f80e107264224331866d0ce212ac8a681eb001a03ac12e80c8801b4dc42bc83bb014e) (q (ReplayFast.packedGroup 4 0x1400591f51f9100260058001299a000400192650a7a001c002945d078603340058009003610fc0fd40098a7a001c002945d07860fc432a81da800f005c0058019001a001c00a8009001d0056001844524ca1954000850d003a4f7c380801507b607041dd937101d2053a00ec1b125aa06d2007c00d000e002c00192650002003c7e481b0801f002c00080032bb614dc93280ad01a2194c00a947110521ea4007813500de0c1c07a400f803e50d407880d90c7e003a006c00b0006499400688f90361006600b80190042001c00585d90006499432688f90a1a0334000843f003900862ec800b0412001c00ec00324ca23e40fd4019802e002c034800324ca183400c8143066a1274000801d299a027200ec003088a14dc0a193f5246614341e1923d0fe5006600b800b0006576c222853724ca006c00c86df210613c408785c100020444ab080d9026a00940ba401b80064994105802d01fd006600580032bb6499400c88750f6208c432c40198b8206fa00bc0010016000c9328087077a01ac05280f3002e00641f68fc90b0a006c00e809903fe044c09581f4803b171c322804328fe4a7c0f986990e26152c00e8063080a09e453493248037040c00c83c307da005c06a800b0006499404383bd0b0a047438d863f2bda1e0a00cc0170016) (ReplayFast.packedGroup 3 0x9b407e80e5116d004617e8adc801f000c932800901e2001c00585c70c8a04d40968001001e4fbc11787ad01b2444c19b91cd0ff203fa007c00324ca0004003800b026a04b4066800d029e00e49af400d8b8e19141f88009014a000c94f81c1030a546445f4009800e12f40019265014a14f4004800d03ba06c432785850016033400783f128ba171c1da8001005e013c09a93ef0f56465490b805f029e036c10d929f0382061446a84390e9500360038005001a00f4324853d000e12f400192650b0a0c642e3800b076a00040f69435264a07fc2a59107253e08d40a68041002256d4040400f800a001a006c001000e))) (q (ReplayFast.packedGroup 2 0x1c32285c70016003c01d8001077a00540068011264a0e2c09688250196048c0544011801600ec003854b0aaa180c05380a90dbe04b42948010802b00041de80070016171c322822f002a07fca1a93250f5a152c08591130c064a7c36f91cd01010056322822f07860fc40058007097a029400181ed03ae) (q (ReplayFast.packedGroup 1 0xc005800724ca0882006c00324ca002c326800d033a07ea006c007000649940048013036212f42b5814f179e29f4104871506562ca2000c3f10012) (ReplayFast.packedGroup 0 0x38005000200240019265007a06c40788641001600342a981fa8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40087 : (runProg 6 (evenMask 217) (s40087,get4 s40087 0) p40087).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1086 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3938 := (m.poolC true [41] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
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
  have Z4443 := (m.poolC true [25, 47] [32] 0 0 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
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
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6109 := (m.poolC false [6, 15] [24] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [58] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h72 h85 h88 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u104 (R u88 (R u72 Z389 72) 88) 104)
  have u70 := (R u104 (R u88 (R u72 Z395 72) 88) 104)
  have u68 := (R u104 (R u88 (R u72 Z398 72) 88) 104)
  have u80 := (R u104 (R u88 (R u72 Z399 72) 88) 104)
  have u21 := (R u85 Z1042 85)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40087 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,(R Z7408 u80 80),(R u1 Z3 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5016,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u104 (R u72 Z2046 72) 104),(R Z5990 u68 68),(R u104 (R u72 Z2046 72) 104),(R u104 (R u72 Z2046 72) 104)⟩,⟨Z2797,(R Z6846 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R Z323 u8 8),Z3830,Z7721,(R Z323 u8 8)⟩,⟨Z1355,Z5183,Z1355,Z1355⟩,⟨(R u108 Z2261 108),(R Z6152 u71 71),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2950 57),(R Z6958 u70 70),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z647,Z4252,Z647,Z647⟩,⟨Z1514,Z5440,Z1514,Z1514⟩,⟨Z2403,Z6377,Z2403,Z2403⟩,⟨Z3198,(R Z7118 u71 71),Z3198,Z3198⟩⟩,⟨⟨Z790,Z4556,Z790,Z790⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5744,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,(R (R Z6725 u68 68) u70 70),Z2632,Z2632⟩,⟨Z3311,Z7254,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3637,(R Z7456 u80 80),(R u65 Z26 65)⟩,⟨Z1148,Z5068,Z1148,Z1148⟩,⟨Z2112,(R Z6025 u68 68),Z2112,Z2112⟩,⟨Z2830,(R Z6883 u68 68),Z2830,Z2830⟩⟩,⟨⟨Z475,Z3875,Z7758,Z475⟩,⟨(R u91 Z1389 91),Z5309,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u37 Z2281 37),Z6194,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),(R Z7006 u70 70),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z680,Z4328,Z680,Z680⟩,⟨Z1540,Z5490,Z1540,Z1540⟩,⟨Z2435,Z6529,Z2435,Z2435⟩,⟨Z3239,(R Z7143 u71 71),Z3239,Z3239⟩⟩,⟨⟨Z894,Z4616,Z894,Z894⟩,⟨Z1787,Z5776,Z1787,Z1787⟩,⟨(R u52 Z2656 52),(R (R Z6747 u68 68) u71 71),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3353,Z7291,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3713,Z7517,(R u1 Z45 1)⟩,⟨(R u88 (R u72 Z1237 72) 88),Z5116,(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨(R u108 Z2154 108),(R Z6064 u70 70),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u52 Z2870 52),(R Z6906 u70 70),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z509,Z4108,Z7834,Z509⟩,⟨(R u91 Z1423 91),Z5372,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2332,Z6249,Z2332,Z2332⟩,⟨Z3105,(R Z7042 u71 71),Z3105,Z3105⟩⟩,⟨⟨Z707,Z4420,Z707,Z707⟩,⟨(R u27 Z1565 27),Z5607,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2516 121),Z6562,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3269,Z7179,Z3269,Z3269⟩⟩,⟨⟨Z929,Z4680,Z929,Z929⟩,⟨(R u108 Z1846 108),Z5849,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 Z2703 37),(R Z6770 u68 68),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3412,Z7318,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3757,Z7559,(R Z164 u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5150,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2195 u44 44),(R Z6104 u71 71),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2932 121),(R Z6931 u70 70),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z577,Z4184,Z577,Z577⟩,⟨(R u85 Z1493 85),Z5402,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2367,(R Z6328 u80 80),Z2367,Z2367⟩,⟨Z3160,(R (R Z7071 u71 71) u80 80),Z3160,Z3160⟩⟩,⟨⟨Z739,Z4488,Z739,Z739⟩,⟨(R Z1627 u24 24),Z5704,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2585,Z6682,Z2585,Z2585⟩,⟨Z3291,Z7205,Z3291,Z3291⟩⟩,⟨⟨Z989,Z4910,Z989,Z989⟩,⟨(R u37 Z1969 37),(R (R Z5957 u68 68) u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2762,(R Z6796 u68 68),Z2762,Z2762⟩,⟨Z3472,Z7367,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7438 u80 80),(R u1 Z8 1)⟩,⟨Z1114,Z5041,Z1114,Z1114⟩,⟨(R u104 (R u72 Z2056 72) 104),(R Z5996 u68 68),(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩,⟨(R Z2804 u102 102),(R Z6853 u68 68),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,Z7726,(R u1 Z411 1)⟩,⟨(R u27 Z1363 27),Z5188,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2265 108),(R Z6164 u71 71),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2954 57),(R Z6987 u70 70),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4276,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1518,Z5454,Z1518,Z1518⟩,⟨Z2408,Z6394,Z2408,Z2408⟩,⟨Z3202,(R Z7125 u71 71),Z3202,Z3202⟩⟩,⟨⟨(R Z799 u8 8),Z4568,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R Z1734 u38 38),Z5756,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2642 u116 116),(R (R Z6730 u68 68) u70 70),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3315,Z7260,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3644,(R Z7474 u80 80),(R u65 Z33 65)⟩,⟨(R u88 (R u85 Z1175 85) 88),Z5078,(R u88 (R u85 Z1175 85) 88),(R u88 (R u85 Z1175 85) 88)⟩,⟨Z2135,(R (R Z6032 u70 70) u71 71),Z2135,Z2135⟩,⟨Z2839,(R (R Z6887 u70 70) u71 71),Z2839,Z2839⟩⟩,⟨⟨Z482,Z3882,Z7766,Z482⟩,⟨(R u91 Z1393 91),Z5323,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2304 101),Z6210,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7024 u70 70),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z684,Z4352,Z684,Z684⟩,⟨Z1545,Z5495,Z1545,Z1545⟩,⟨Z2451,Z6533,Z2451,Z2451⟩,⟨Z3251,(R Z7161 u71 71),Z3251,Z3251⟩⟩,⟨⟨Z904,Z4632,Z904,Z904⟩,⟨Z1799,Z5782,Z1799,Z1799⟩,⟨(R u52 Z2660 52),(R Z6753 u68 68),(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3373,(R Z7297 u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z3722,Z7525,(R (R Z87 u68 68) u70 70)⟩,⟨(R u88 Z1242 88),Z5124,(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨(R u108 Z2158 108),(R Z6080 u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u104 Z2893 104),(R Z6912 u70 70),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u27 Z522 27),Z4128,Z7846,(R u27 Z522 27)⟩,⟨(R u91 Z1428 91),Z5377,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,Z6275,Z2341,Z2341⟩,⟨(R u57 Z3118 57),(R Z7048 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u80 80),Z4436,(R (R Z721 u70 70) u80 80),(R (R Z721 u70 70) u80 80)⟩,⟨(R u91 Z1580 91),Z5632,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2537,Z6584,Z2537,Z2537⟩,⟨Z3273,Z7186,Z3273,Z3273⟩⟩,⟨⟨Z933,Z4696,Z933,Z933⟩,⟨(R u37 Z1880 37),Z5853,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u101 Z2732 101),(R Z6777 u68 68),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3433,Z7348,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3799,Z7691,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1323,Z5154,Z1323,Z1323⟩,⟨(R u108 Z2201 108),(R (R Z6112 u71 71) u80 80),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u121 Z2938 121),(R (R Z6937 u70 70) u80 80),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z589 u44 44),Z4208,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1502,Z5408,Z1502,Z1502⟩,⟨(R Z2376 u102 102),(R Z6340 u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3178,(R (R Z7077 u71 71) u80 80),Z3178,Z3178⟩⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4504,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R Z1631 u24 24),Z5714,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2589 u116 116),Z6702,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3295,Z7212,Z3295,Z3295⟩⟩,⟨⟨(R u52 Z1005 52),Z4918,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u37 Z1973 37),(R Z5962 u68 68),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2771,(R Z6803 u68 68),Z2771,Z2771⟩,⟨Z3508,Z7386,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3614,(R Z7443 u80 80),(R u1 Z15 1)⟩,⟨(R u88 (R u85 Z1125 85) 88),Z5054,(R u88 (R u85 Z1125 85) 88),(R u88 (R u85 Z1125 85) 88)⟩,⟨(R u57 Z2067 57),(R Z6009 u68 68),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2811,(R Z6871 u68 68),Z2811,Z2811⟩⟩,⟨⟨(R u65 Z437 65),Z3860,Z7735,(R u65 Z437 65)⟩,⟨(R u91 Z1380 91),Z5259,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2269 108),(R Z6173 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2973 121),(R Z6992 u70 70),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z672,Z4292,Z672,Z672⟩,⟨Z1530,Z5460,Z1530,Z1530⟩,⟨Z2418,Z6509,Z2418,Z2418⟩,⟨Z3206,(R Z7131 u71 71),Z3206,Z3206⟩⟩,⟨⟨(R Z852 u21 21),Z4584,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1758,Z5768,Z1758,Z1758⟩,⟨(R u52 Z2648 52),(R (R Z6734 u68 68) u71 71),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R Z7481 u80 80),(R u1 Z37 1)⟩,⟨(R u85 Z1189 85),Z5085,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R Z2140 u44 44),(R Z6040 u70 70),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2853,(R (R Z6895 u70 70) u71 71),Z2853,Z2853⟩⟩,⟨⟨Z495,Z4060,Z7784,Z495⟩,⟨(R u27 Z1398 27),Z5345,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2313 101),Z6224,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7029 u70 70),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z688,Z4376,Z688,Z688⟩,⟨Z1550,Z5547,Z1550,Z1550⟩,⟨(R u108 (R u104 Z2466 104) 108),Z6546,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3260,(R Z7166 u71 71),Z3260,Z3260⟩⟩,⟨⟨Z908,Z4652,Z908,Z908⟩,⟨Z1815,Z5788,Z1815,Z1815⟩,⟨(R u52 Z2664 52),(R Z6759 u68 68),(R u52 Z2664 52),(R u52 Z2664 52)⟩,⟨Z3380,(R Z7304 u80 80),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3745,Z7534,(R u1 Z99 1)⟩,⟨(R u88 (R u72 Z1247 72) 88),Z5139,(R u88 (R u72 Z1247 72) 88),(R u88 (R u72 Z1247 72) 88)⟩,⟨Z2162,(R Z6092 u70 70),Z2162,Z2162⟩,⟨(R u88 Z2900 88),(R (R Z6917 u70 70) u80 80),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u91 Z546 91),Z4148,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1469 u21 21),Z5385,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2350 u38 38),(R Z6306 u80 80),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3138 121),(R (R Z7053 u71 71) u80 80),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z726,Z4452,Z726,Z726⟩,⟨(R u91 Z1591 91),Z5637,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2553 52),Z6600,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3277,(R Z7192 u80 80),Z3277,Z3277⟩⟩,⟨⟨(R u27 Z945 27),Z4712,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1894 101),Z5863,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),(R (R Z6783 u68 68) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3443,Z7353,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z3814,Z7696,(R (R Z269 u8 8) u38 38)⟩,⟨Z1330,Z5171,Z1330,Z1330⟩,⟨Z2222,(R Z6130 u71 71),Z2222,Z2222⟩,⟨(R u121 Z2942 121),(R (R Z6944 u70 70) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z612 u68 68) u80 80),Z4220,(R (R Z612 u68 68) u80 80),(R (R Z612 u68 68) u80 80)⟩,⟨Z1506,Z5414,Z1506,Z1506⟩,⟨(R Z2381 u102 102),(R Z6344 u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3187,(R Z7084 u71 71),Z3187,Z3187⟩⟩,⟨⟨(R (R Z775 u71 71) u80 80),Z4524,(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u88 Z1650 88),Z5732,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R Z2593 u116 116),(R (R (R Z6713 u68 68) u70 70) u71 71),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3300,Z7242,Z3300,Z3300⟩⟩,⟨⟨(R (R Z1039 u68 68) u116 116),Z4946,(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z5968 u68 68),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R Z2778 u38 38),(R Z6834 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3569,Z7395,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R Z7450 u80 80),(R u65 Z21 65)⟩,⟨(R u88 Z1132 88),Z5062,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u121 Z2096 121),(R Z6018 u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2821,(R Z6876 u68 68),Z2821,Z2821⟩⟩,⟨⟨Z459,Z3866,Z7740,Z459⟩,⟨(R u91 Z1384 91),Z5276,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2274 108),Z6178,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2977 121),(R Z6999 u70 70),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z676,Z4308,Z676,Z676⟩,⟨Z1534,Z5468,Z1534,Z1534⟩,⟨Z2431,Z6516,Z2431,Z2431⟩,⟨Z3211,(R Z7136 u71 71),Z3211,Z3211⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4600,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R Z1763 u102 102),Z5772,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u52 Z2652 52),(R (R Z6742 u68 68) u71 71),(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3339,Z7284,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3668,(R Z7488 u80 80),(R u1 Z41 1)⟩,⟨(R u88 Z1232 88),Z5092,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨(R u108 Z2147 108),(R (R Z6044 u70 70) u80 80),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨Z2859,(R (R Z6900 u70 70) u71 71),Z2859,Z2859⟩⟩,⟨⟨Z505,Z4088,Z7790,Z505⟩,⟨(R u27 Z1402 27),Z5366,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2322 101),(R Z6233 u80 80),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u108 Z3090 108),(R Z7036 u70 70),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z694,Z4404,Z694,Z694⟩,⟨(R u27 Z1554 27),Z5595,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2473 108),Z6552,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3265,(R Z7173 u80 80),Z3265,Z3265⟩⟩,⟨⟨Z922,Z4664,Z922,Z922⟩,⟨Z1822,Z5839,Z1822,Z1822⟩,⟨(R u52 Z2668 52),(R (R Z6764 u68 68) u80 80),(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3386,Z7311,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z3750,Z7552,(R (R Z139 u68 68) u71 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5144,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2188,(R Z6098 u70 70),Z2188,Z2188⟩,⟨(R u57 Z2918 57),(R Z6926 u70 70),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4168,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1481 85),Z5398,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2355 u38 38),(R Z6315 u80 80),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3149 121),(R Z7062 u71 71),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z732,Z4468,Z732,Z732⟩,⟨(R u91 Z1598 91),Z5656,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2573,Z6666,Z2573,Z2573⟩,⟨Z3281,(R Z7199 u80 80),Z3281,Z3281⟩⟩,⟨⟨(R u91 Z971 91),Z4728,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1899 101),(R Z5882 u71 71),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2753,(R (R Z6790 u68 68) u80 80),Z2753,Z2753⟩,⟨Z3463,Z7360,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z317,Z3820,Z7703,Z317⟩,⟨Z1350,Z5175,Z1350,Z1350⟩,⟨(R u108 Z2255 108),(R Z6146 u71 71),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z2946,(R Z6953 u70 70),Z2946,Z2946⟩⟩,⟨⟨Z639,Z4236,Z639,Z639⟩,⟨Z1510,Z5432,Z1510,Z1510⟩,⟨Z2392,Z6362,Z2392,Z2392⟩,⟨Z3194,(R Z7090 u71 71),Z3194,Z3194⟩⟩,⟨⟨Z783,Z4540,Z783,Z783⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5737,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2600 52),(R (R Z6717 u68 68) u70 70),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3305,Z7247,Z3305,Z3305⟩⟩,⟨⟨(R u85 (R Z1089 u69 69) 85),Z4981,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u104 Z2042 104),(R Z5973 u68 68),(R u104 Z2042 104),(R u104 Z2042 104)⟩,⟨Z2784,(R Z6839 u68 68),Z2784,Z2784⟩,⟨Z3575,(R Z7401 u80 80),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z7409 u80 80),(R u1 Z5 1)⟩,⟨Z1095,Z5017,Z1095,Z1095⟩,⟨(R u104 (R u72 Z2047 72) 104),(R Z5992 u68 68),(R u104 (R u72 Z2047 72) 104),(R u104 (R u72 Z2047 72) 104)⟩,⟨(R Z2800 u102 102),(R Z6847 u68 68),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R Z324 u8 8),Z3833,Z7722,(R Z324 u8 8)⟩,⟨Z1356,Z5184,Z1356,Z1356⟩,⟨(R u108 Z2262 108),(R Z6158 u71 71),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2951 57),(R Z6982 u70 70),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z654,Z4256,Z654,Z654⟩,⟨Z1515,Z5443,Z1515,Z1515⟩,⟨Z2404,Z6384,Z2404,Z2404⟩,⟨Z3199,(R Z7119 u71 71),Z3199,Z3199⟩⟩,⟨⟨Z793,Z4560,Z793,Z793⟩,⟨Z1712,Z5747,Z1712,Z1712⟩,⟨Z2633,(R (R Z6726 u68 68) u70 70),Z2633,Z2633⟩,⟨Z3312,Z7255,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3639,(R Z7458 u80 80),(R u65 Z27 65)⟩,⟨Z1167,Z5069,Z1167,Z1167⟩,⟨Z2117,(R Z6027 u68 68),Z2117,Z2117⟩,⟨Z2833,(R (R Z6884 u70 70) u71 71),Z2833,Z2833⟩⟩,⟨⟨Z478,Z3879,Z7760,Z478⟩,⟨(R u91 Z1390 91),Z5317,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2284 37),Z6196,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),(R Z7007 u70 70),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z681,Z4332,Z681,Z681⟩,⟨Z1542,Z5491,Z1542,Z1542⟩,⟨Z2438,Z6530,Z2438,Z2438⟩,⟨Z3240,(R Z7144 u71 71),Z3240,Z3240⟩⟩,⟨⟨Z896,Z4620,Z896,Z896⟩,⟨Z1788,Z5778,Z1788,Z1788⟩,⟨(R u52 Z2657 52),(R Z6748 u68 68),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3355,Z7292,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3715,Z7519,(R u65 Z69 65)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5117,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨(R u108 Z2155 108),(R Z6066 u70 70),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2887,(R Z6907 u70 70),Z2887,Z2887⟩⟩,⟨⟨Z510,Z4112,Z7835,Z510⟩,⟨(R u91 Z1424 91),Z5373,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2335,Z6254,Z2335,Z2335⟩,⟨(R u57 Z3106 57),(R Z7043 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z716,Z4424,Z716,Z716⟩,⟨(R u27 Z1566 27),Z5612,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2519 121),Z6564,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3270,Z7182,Z3270,Z3270⟩⟩,⟨⟨Z930,Z4684,Z930,Z930⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5850,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R u37 Z2706 37),(R Z6773 u68 68),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3415,Z7343,Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z165,Z3762,Z7564,Z165⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5151,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2197 108),(R Z6105 u71 71),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2933 121),(R (R Z6932 u70 70) u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z579,Z4188,Z579,Z579⟩,⟨Z1496,Z5403,Z1496,Z1496⟩,⟨Z2368,(R Z6329 u80 80),Z2368,Z2368⟩,⟨Z3172,(R (R Z7072 u71 71) u80 80),Z3172,Z3172⟩⟩,⟨⟨Z747,Z4492,Z747,Z747⟩,⟨(R Z1628 u24 24),Z5710,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2586,Z6684,Z2586,Z2586⟩,⟨Z3292,Z7206,Z3292,Z3292⟩⟩,⟨⟨Z992,Z4911,Z992,Z992⟩,⟨(R u37 Z1970 37),(R (R Z5958 u68 68) u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2764,(R Z6797 u68 68),Z2764,Z2764⟩,⟨Z3483,Z7368,Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3603,(R Z7439 u80 80),(R u1 Z9 1)⟩,⟨Z1115,Z5044,Z1115,Z1115⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z6005 u68 68),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩,⟨(R Z2805 u102 102),(R Z6854 u68 68),(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u1 Z415 1),Z3854,Z7730,(R u1 Z415 1)⟩,⟨(R u27 Z1377 27),Z5216,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2266 108),Z6169,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2955 57),(R Z6989 u70 70),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4280,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1525,Z5455,Z1525,Z1525⟩,⟨Z2409,Z6494,Z2409,Z2409⟩,⟨Z3203,(R Z7126 u71 71),Z3203,Z3203⟩⟩,⟨⟨(R Z801 u8 8),Z4572,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1735 u38 38),Z5757,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2644 u116 116),(R (R Z6731 u68 68) u71 71),(R Z2644 u116 116),(R Z2644 u116 116)⟩,⟨Z3316,Z7262,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3645,(R Z7476 u80 80),(R (R u65 Z34 65) u69 69)⟩,⟨(R u88 (R u85 Z1176 85) 88),Z5082,(R u88 (R u85 Z1176 85) 88),(R u88 (R u85 Z1176 85) 88)⟩,⟨Z2136,(R Z6034 u70 70),Z2136,Z2136⟩,⟨Z2840,(R (R Z6890 u70 70) u71 71),Z2840,Z2840⟩⟩,⟨⟨Z484,Z3886,Z7767,Z484⟩,⟨(R u27 Z1395 27),Z5324,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2307 101),Z6212,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7025 u70 70),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z685,Z4356,Z685,Z685⟩,⟨Z1546,Z5496,Z1546,Z1546⟩,⟨(R (R Z2460 u40 40) u44 44),Z6534,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3257,(R Z7162 u71 71),Z3257,Z3257⟩⟩,⟨⟨Z905,Z4636,Z905,Z905⟩,⟨Z1812,Z5783,Z1812,Z1812⟩,⟨(R u52 Z2661 52),(R Z6754 u68 68),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3375,(R Z7298 u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3724,Z7526,Z88⟩,⟨(R u88 (R u72 Z1243 72) 88),Z5127,(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨(R u108 Z2159 108),(R Z6082 u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u88 Z2894 88),(R Z6914 u70 70),(R u88 Z2894 88),(R u88 Z2894 88)⟩⟩,⟨⟨(R u27 Z531 27),Z4136,Z7847,(R u27 Z531 27)⟩,⟨(R u91 Z1429 91),Z5378,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,Z6276,Z2342,Z2342⟩,⟨(R u121 Z3132 121),(R Z7050 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z722 u70 70),Z4443,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u91 Z1585 91),Z5634,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2541,Z6593,Z2541,Z2541⟩,⟨Z3274,Z7187,Z3274,Z3274⟩⟩,⟨⟨Z934,Z4700,Z934,Z934⟩,⟨(R u37 Z1881 37),Z5854,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u101 Z2734 101),(R Z6778 u68 68),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3434,Z7350,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3810,Z7692,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1324,Z5156,Z1324,Z1324⟩,⟨(R u108 Z2203 108),(R Z6125 u71 71),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2939 121),(R (R Z6940 u70 70) u80 80),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z590 u44 44),Z4211,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1503,Z5409,Z1503,Z1503⟩,⟨(R Z2377 u102 102),(R Z6341 u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3180,(R (R Z7079 u71 71) u80 80),Z3180,Z3180⟩⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4512,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R Z1632 u24 24),Z5716,(R Z1632 u24 24),(R Z1632 u24 24)⟩,⟨(R Z2590 u116 116),Z6704,(R Z2590 u116 116),(R Z2590 u116 116)⟩,⟨Z3296,Z7213,Z3296,Z3296⟩⟩,⟨⟨(R Z1010 u24 24),Z4930,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u37 Z1974 37),(R Z5964 u68 68),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2774 u38 38),(R Z6829 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3539,Z7389,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3615,(R Z7444 u80 80),(R u1 Z16 1)⟩,⟨(R u85 Z1126 85),Z5058,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u57 Z2074 57),(R Z6010 u68 68),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2813,(R Z6872 u68 68),Z2813,Z2813⟩⟩,⟨⟨(R u65 Z441 65),Z3861,Z7736,(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),Z5261,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2270 108),(R Z6175 u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2974 121),(R Z6995 u70 70),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z673,Z4296,Z673,Z673⟩,⟨Z1531,Z5461,Z1531,Z1531⟩,⟨Z2427,Z6510,Z2427,Z2427⟩,⟨Z3207,(R Z7132 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R u65 Z859 65),Z4588,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1759 u102 102),Z5769,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2649 52),(R (R Z6737 u68 68) u71 71),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3322,Z7280,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R Z7482 u80 80),(R u1 Z38 1)⟩,⟨(R u88 Z1228 88),Z5089,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2141 u44 44),(R (R Z6041 u70 70) u80 80),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2855,(R (R Z6896 u70 70) u71 71),Z2855,Z2855⟩⟩,⟨⟨Z497,Z4072,Z7785,Z497⟩,⟨(R u27 Z1399 27),Z5347,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2316 101),Z6225,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7030 u70 70),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z689,Z4384,Z689,Z689⟩,⟨Z1551,Z5550,Z1551,Z1551⟩,⟨(R u108 Z2467 108),Z6548,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3262,(R Z7170 u71 71),Z3262,Z3262⟩⟩,⟨⟨Z909,Z4656,Z909,Z909⟩,⟨Z1817,Z5798,Z1817,Z1817⟩,⟨(R u52 Z2665 52),(R Z6761 u68 68),(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3382,(R Z7305 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3746,Z7536,(R u1 Z101 1)⟩,⟨(R u88 Z1249 88),Z5141,(R u88 Z1249 88),(R u88 Z1249 88)⟩,⟨Z2168,(R Z6093 u70 70),Z2168,Z2168⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6921 u70 70),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u91 Z548 91),Z4152,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1470,Z5386,Z1470,Z1470⟩,⟨(R Z2351 u38 38),(R Z6308 u80 80),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3142 121),(R Z7054 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z728,Z4456,Z728,Z728⟩,⟨(R u91 Z1592 91),Z5643,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2554 52),Z6654,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3278,(R Z7193 u80 80),Z3278,Z3278⟩⟩,⟨⟨(R u27 Z954 27),Z4716,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1895 101),Z5865,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6784 u68 68) u80 80),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3446,Z7356,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3816,Z7699,(R (R Z270 u8 8) u38 38)⟩,⟨Z1331,Z5172,Z1331,Z1331⟩,⟨(R u108 Z2250 108),(R Z6132 u71 71),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2943 121),(R (R Z6945 u70 70) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z618,Z4224,Z618,Z618⟩,⟨Z1507,Z5415,Z1507,Z1507⟩,⟨Z2382,(R Z6345 u80 80),Z2382,Z2382⟩,⟨Z3188,(R Z7085 u71 71),Z3188,Z3188⟩⟩,⟨⟨Z778,Z4528,Z778,Z778⟩,⟨(R Z1655 u80 80),Z5734,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2594,(R (R Z6714 u68 68) u70 70),Z2594,Z2594⟩,⟨Z3301,Z7243,Z3301,Z3301⟩⟩,⟨⟨(R u85 Z1070 85),Z4948,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1995 101),(R (R Z5969 u68 68) u80 80),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2779 u38 38),(R Z6836 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3570,Z7396,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R Z7451 u80 80),(R u65 Z22 65)⟩,⟨(R u88 Z1134 88),Z5065,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u121 Z2100 121),(R Z6020 u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,(R Z6877 u68 68),Z2824,Z2824⟩⟩,⟨⟨Z469,Z3868,Z7754,Z469⟩,⟨(R u91 Z1385 91),Z5294,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2275 108),Z6180,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2978 121),(R Z7000 u70 70),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z677,Z4312,Z677,Z677⟩,⟨Z1535,Z5469,Z1535,Z1535⟩,⟨Z2432,Z6524,Z2432,Z2432⟩,⟨Z3219,(R Z7139 u71 71),Z3219,Z3219⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4604,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1765,Z5773,Z1765,Z1765⟩,⟨(R u52 Z2653 52),(R (R Z6743 u68 68) u71 71),(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3341,Z7285,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3670,Z7512,(R u1 Z42 1)⟩,⟨(R u88 (R u72 Z1233 72) 88),Z5096,(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2148,(R Z6046 u70 70),Z2148,Z2148⟩,⟨(R u52 Z2860 52),(R Z6901 u70 70),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z506,Z4096,Z7794,Z506⟩,⟨(R u27 Z1404 27),Z5368,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2325,(R Z6234 u80 80),Z2325,Z2325⟩,⟨(R u108 Z3094 108),(R Z7037 u71 71),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z695,Z4408,Z695,Z695⟩,⟨(R u27 Z1558 27),Z5601,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u104 Z2475 104),Z6558,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3266,Z7174,Z3266,Z3266⟩⟩,⟨⟨Z924,Z4668,Z924,Z924⟩,⟨(R u52 Z1828 52),Z5843,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u52 Z2670 52),(R Z6765 u68 68),(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3388,Z7314,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z161,Z3752,Z7554,Z161⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5145,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2191 u44 44),(R Z6100 u70 70),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u57 Z2924 57),(R Z6927 u70 70),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z565,Z4172,Z565,Z565⟩,⟨(R u85 Z1482 85),Z5399,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2358,(R Z6316 u80 80),Z2358,Z2358⟩,⟨(R u121 Z3150 121),(R Z7065 u71 71),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z733,Z4472,Z733,Z733⟩,⟨Z1606,Z5659,Z1606,Z1606⟩,⟨Z2574,Z6668,Z2574,Z2574⟩,⟨Z3282,(R Z7200 u80 80),Z3282,Z3282⟩⟩,⟨⟨(R u91 Z977 91),Z4732,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1901 101),Z5946,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2755,(R (R Z6791 u68 68) u80 80),Z2755,Z2755⟩,⟨Z3469,Z7361,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z320,Z3823,Z7704,Z320⟩,⟨Z1352,Z5177,Z1352,Z1352⟩,⟨(R u108 Z2257 108),(R Z6147 u71 71),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2947 57),(R Z6954 u70 70),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z640,Z4240,Z640,Z640⟩,⟨Z1511,Z5433,Z1511,Z1511⟩,⟨Z2395,Z6363,Z2395,Z2395⟩,⟨Z3195,(R Z7092 u71 71),Z3195,Z3195⟩⟩,⟨⟨Z784,Z4544,Z784,Z784⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5739,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2601 52),(R (R Z6720 u68 68) u70 70),(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3306,Z7248,Z3306,Z3306⟩⟩,⟨⟨(R u85 (R Z1091 u69 69) 85),Z4985,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u104 Z2043 104),(R Z5974 u68 68),(R u104 Z2043 104),(R u104 Z2043 104)⟩,⟨Z2790,(R Z6842 u68 68),Z2790,Z2790⟩,⟨Z3577,(R Z7402 u80 80),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3593,(R Z7434 u80 80),(R u1 Z6 1)⟩,⟨Z1112,Z5020,Z1112,Z1112⟩,⟨(R u104 Z2054 104),(R Z5993 u68 68),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R Z2802 u102 102),(R Z6850 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z326,Z3835,Z7724,Z326⟩,⟨Z1357,Z5186,Z1357,Z1357⟩,⟨(R u108 Z2263 108),(R Z6160 u71 71),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2952 57),(R Z6983 u70 70),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4264,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1516,Z5447,Z1516,Z1516⟩,⟨Z2406,Z6389,Z2406,Z2406⟩,⟨Z3200,(R Z7122 u71 71),Z3200,Z3200⟩⟩,⟨⟨Z796,Z4561,Z796,Z796⟩,⟨Z1726,Z5749,Z1726,Z1726⟩,⟨Z2639,(R (R Z6728 u68 68) u70 70),Z2639,Z2639⟩,⟨Z3313,Z7256,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3641,(R Z7459 u80 80),(R u65 Z31 65)⟩,⟨Z1168,Z5071,Z1168,Z1168⟩,⟨Z2124,(R Z6028 u68 68),Z2124,Z2124⟩,⟨Z2834,(R (R Z6885 u70 70) u71 71),Z2834,Z2834⟩⟩,⟨⟨Z480,Z3880,Z7761,Z480⟩,⟨(R u91 Z1391 91),Z5320,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2285 37),Z6200,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7008 u70 70),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z682,Z4344,Z682,Z682⟩,⟨Z1543,Z5493,Z1543,Z1543⟩,⟨Z2439,Z6531,Z2439,Z2439⟩,⟨Z3245,(R Z7158 u71 71),Z3245,Z3245⟩⟩,⟨⟨Z898,Z4624,Z898,Z898⟩,⟨Z1789,Z5779,Z1789,Z1789⟩,⟨(R u52 Z2658 52),(R (R Z6749 u68 68) u80 80),(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3359,(R Z7293 u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3716,Z7521,(R u65 Z70 65)⟩,⟨(R u88 Z1240 88),Z5120,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R u108 Z2156 108),(R Z6068 u70 70),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u104 Z2888 104),(R Z6908 u70 70),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z511,Z4116,Z7836,Z511⟩,⟨(R u91 Z1426 91),Z5375,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2336,Z6256,Z2336,Z2336⟩,⟨(R u57 Z3110 57),(R Z7044 u71 71),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z718 u70 70) u80 80),Z4428,(R (R Z718 u70 70) u80 80),(R (R Z718 u70 70) u80 80)⟩,⟨(R u27 Z1570 27),Z5613,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2525 121),Z6566,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3271,Z7183,Z3271,Z3271⟩⟩,⟨⟨Z931,Z4688,Z931,Z931⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5851,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R u37 Z2712 37),(R Z6774 u68 68),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3417,Z7344,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3763,Z7565,(R Z166 u8 8)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5152,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2198 108),(R (R Z6109 u71 71) u80 80),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2934 121),(R (R Z6935 u70 70) u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z582,Z4200,Z582,Z582⟩,⟨Z1500,Z5404,Z1500,Z1500⟩,⟨Z2371,(R Z6331 u80 80),Z2371,Z2371⟩,⟨Z3173,(R (R Z7073 u71 71) u80 80),Z3173,Z3173⟩⟩,⟨⟨Z763,Z4496,Z763,Z763⟩,⟨Z1629,Z5712,Z1629,Z1629⟩,⟨Z2587,Z6688,Z2587,Z2587⟩,⟨Z3293,Z7209,Z3293,Z3293⟩⟩,⟨⟨(R u52 Z999 52),Z4914,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1971 37),(R (R Z5960 u68 68) u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2766,(R Z6800 u68 68),Z2766,Z2766⟩,⟨Z3491,Z7383,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3604,(R Z7441 u80 80),(R u1 Z10 1)⟩,⟨(R u88 (R u85 Z1122 85) 88),Z5047,(R u88 (R u85 Z1122 85) 88),(R u88 (R u85 Z1122 85) 88)⟩,⟨(R u104 (R Z2058 u102 102) 104),(R Z6006 u68 68),(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨Z2806,(R Z6855 u68 68),Z2806,Z2806⟩⟩,⟨⟨Z429,Z3858,Z7731,Z429⟩,⟨(R u91 Z1378 91),Z5236,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2267 108),Z6170,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z2956 57),(R Z6990 u70 70),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z670 u69 69),Z4284,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1526,Z5457,Z1526,Z1526⟩,⟨Z2415,Z6496,Z2415,Z2415⟩,⟨Z3204,(R Z7127 u71 71),Z3204,Z3204⟩⟩,⟨⟨(R Z803 u8 8),Z4576,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1736,Z5760,Z1736,Z1736⟩,⟨(R Z2645 u116 116),(R (R Z6732 u68 68) u71 71),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3317,Z7263,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3649,(R Z7477 u80 80),Z35⟩,⟨(R u88 (R u85 Z1178 85) 88),Z5083,(R u88 (R u85 Z1178 85) 88),(R u88 (R u85 Z1178 85) 88)⟩,⟨Z2137,(R Z6036 u70 70),Z2137,Z2137⟩,⟨Z2841,(R (R Z6891 u70 70) u71 71),Z2841,Z2841⟩⟩,⟨⟨Z485,Z3938,Z7768,Z485⟩,⟨(R u27 Z1396 27),Z5326,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u101 Z2310 101),Z6221,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7026 u70 70),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z686,Z4360,Z686,Z686⟩,⟨Z1548,Z5499,Z1548,Z1548⟩,⟨(R u108 Z2462 108),Z6536,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3258,(R Z7164 u71 71),Z3258,Z3258⟩⟩,⟨⟨Z906,Z4644,Z906,Z906⟩,⟨Z1813,Z5785,Z1813,Z1813⟩,⟨(R u52 Z2662 52),(R Z6755 u68 68),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3376,(R Z7301 u80 80),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3742,Z7528,(R u1 Z89 1)⟩,⟨(R u88 (R u72 Z1244 72) 88),Z5135,(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨Z2160,(R Z6084 u70 70),Z2160,Z2160⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6915 u70 70),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u91 Z541 91),Z4140,Z7848,(R u91 Z541 91)⟩,⟨(R u91 Z1430 91),Z5379,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,Z6285,Z2345,Z2345⟩,⟨(R u121 Z3136 121),(R Z7051 u71 71),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R (R Z723 u70 70) u80 80),Z4444,(R (R Z723 u70 70) u80 80),(R (R Z723 u70 70) u80 80)⟩,⟨(R u91 Z1586 91),Z5635,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2544 52),Z6596,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3275,(R Z7188 u80 80),Z3275,Z3275⟩⟩,⟨⟨Z935,Z4704,Z935,Z935⟩,⟨(R u37 Z1885 37),Z5857,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z6779 u68 68) u80 80),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3439,Z7351,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3811,Z7694,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1326,Z5158,Z1326,Z1326⟩,⟨(R u108 Z2205 108),(R Z6126 u71 71),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 Z2940 121),(R (R Z6941 u70 70) u80 80),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u108 Z595 108),Z4212,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1504,Z5411,Z1504,Z1504⟩,⟨(R Z2379 u102 102),(R Z6342 u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3181,(R (R Z7080 u71 71) u80 80),Z3181,Z3181⟩⟩,⟨⟨(R Z773 u80 80),Z4516,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u88 Z1641 88),Z5718,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R Z2591 u116 116),Z6710,(R Z2591 u116 116),(R Z2591 u116 116)⟩,⟨Z3297,Z7238,Z3297,Z3297⟩⟩,⟨⟨(R u88 Z1016 88),Z4939,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z5965 u68 68),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R Z2776 u38 38),(R Z6830 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3563,Z7390,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3616,(R Z7447 u80 80),(R u1 Z18 1)⟩,⟨(R u85 Z1128 85),Z5059,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u57 Z2076 57),(R Z6012 u68 68),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2815,(R Z6873 u68 68),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z443 65),Z3863,Z7738,(R u65 Z443 65)⟩,⟨(R u91 Z1382 91),Z5265,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2271 108),(R Z6176 u80 80),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2975 121),(R Z6996 u70 70),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z674,Z4300,Z674,Z674⟩,⟨Z1532,Z5463,Z1532,Z1532⟩,⟨Z2429,Z6512,Z2429,Z2429⟩,⟨Z3208,(R Z7134 u71 71),Z3208,Z3208⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4592,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R Z1760 u102 102),Z5770,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2650 52),(R (R Z6738 u68 68) u71 71),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3326,Z7281,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R Z7486 u80 80),(R u1 Z39 1)⟩,⟨(R u88 (R u72 Z1230 72) 88),Z5090,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨(R u108 Z2144 108),(R (R Z6042 u70 70) u80 80),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2856,(R (R Z6898 u70 70) u71 71),Z2856,Z2856⟩⟩,⟨⟨Z498,Z4080,Z7788,Z498⟩,⟨(R u27 Z1400 27),Z5348,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2317 101),Z6226,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R Z7034 u70 70),Z3052,Z3052⟩⟩,⟨⟨Z690,Z4388,Z690,Z690⟩,⟨Z1552,Z5587,Z1552,Z1552⟩,⟨(R u104 Z2469 104),Z6550,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3263,(R Z7171 u71 71),Z3263,Z3263⟩⟩,⟨⟨Z911,Z4659,Z911,Z911⟩,⟨Z1818,Z5807,Z1818,Z1818⟩,⟨(R u52 Z2666 52),(R Z6762 u68 68),(R u52 Z2666 52),(R u52 Z2666 52)⟩,⟨Z3384,(R Z7306 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,Z7537,(R u65 Z129 65)⟩,⟨Z1254,Z5142,Z1254,Z1254⟩,⟨Z2170,(R Z6094 u70 70),Z2170,Z2170⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6922 u70 70),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u91 Z550 91),Z4156,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u85 Z1475 85),Z5392,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2353 u38 38),(R Z6310 u80 80),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3143 121),(R Z7057 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z729,Z4460,Z729,Z729⟩,⟨(R u91 Z1596 91),Z5647,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2557 52),Z6656,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3279,(R Z7196 u80 80),Z3279,Z3279⟩⟩,⟨⟨(R u91 Z964 91),Z4720,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1896 101),Z5869,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6787 u68 68) u80 80),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3449,Z7357,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),Z3817,Z7700,(R (R Z271 u8 8) u38 38)⟩,⟨Z1344,Z5173,Z1344,Z1344⟩,⟨(R u108 Z2252 108),(R Z6136 u71 71),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2944 121),(R Z6949 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z621,Z4228,Z621,Z621⟩,⟨Z1508,Z5417,Z1508,Z1508⟩,⟨Z2388,(R Z6347 u80 80),Z2388,Z2388⟩,⟨Z3192,(R Z7086 u71 71),Z3192,Z3192⟩⟩,⟨⟨Z780,Z4532,Z780,Z780⟩,⟨Z1659,Z5735,Z1659,Z1659⟩,⟨(R u52 Z2595 52),(R (R Z6715 u68 68) u70 70),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3302,Z7245,Z3302,Z3302⟩⟩,⟨⟨(R u85 Z1079 85),Z4949,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1996 101),(R (R Z5970 u68 68) u80 80),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2780,(R Z6837 u68 68),Z2780,Z2780⟩,⟨Z3572,Z7397,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R Z7452 u80 80),(R u65 Z23 65)⟩,⟨(R u88 Z1136 88),Z5066,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u121 Z2102 121),(R Z6021 u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2827,(R Z6881 u68 68),Z2827,Z2827⟩⟩,⟨⟨Z471,Z3873,Z7756,Z471⟩,⟨(R u91 Z1387 91),Z5297,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2276,Z6189,Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R Z7003 u70 70),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z678,Z4320,Z678,Z678⟩,⟨Z1536,Z5472,Z1536,Z1536⟩,⟨Z2433,Z6525,Z2433,Z2433⟩,⟨Z3233,(R Z7140 u71 71),Z3233,Z3233⟩⟩,⟨⟨Z883,Z4608,Z883,Z883⟩,⟨Z1773,Z5774,Z1773,Z1773⟩,⟨(R u52 Z2654 52),(R (R Z6745 u68 68) u71 71),(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3351,Z7286,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,Z7513,(R u1 Z43 1)⟩,⟨(R u88 Z1234 88),Z5099,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2150,(R Z6060 u70 70),Z2150,Z2150⟩,⟨Z2861,(R (R Z6902 u70 70) u80 80),Z2861,Z2861⟩⟩,⟨⟨Z507,Z4100,Z7795,Z507⟩,⟨(R u91 Z1421 91),Z5369,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2329,(R Z6236 u80 80),Z2329,Z2329⟩,⟨(R u108 Z3097 108),(R (R Z7038 u71 71) u80 80),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z703,Z4412,Z703,Z703⟩,⟨(R u27 Z1559 27),Z5603,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z6560,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3267,Z7177,Z3267,Z3267⟩⟩,⟨⟨Z925,Z4672,Z925,Z925⟩,⟨(R u52 Z1834 52),Z5847,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2672 52),(R Z6768 u68 68),(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3390,Z7315,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3754,Z7555,(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5147,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2193 u44 44),(R Z6101 u71 71),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2929 57),(R Z6929 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z567,Z4176,Z567,Z567⟩,⟨Z1483,Z5400,Z1483,Z1483⟩,⟨Z2362,(R Z6325 u80 80),Z2362,Z2362⟩,⟨Z3155,(R Z7066 u71 71),Z3155,Z3155⟩⟩,⟨⟨Z735,Z4476,Z735,Z735⟩,⟨Z1622,Z5660,Z1622,Z1622⟩,⟨Z2577,Z6680,Z2577,Z2577⟩,⟨Z3283,(R Z7201 u80 80),Z3283,Z3283⟩⟩,⟨⟨(R u91 Z980 91),Z4904,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R Z5954 u68 68) u70 70),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨Z2758,(R (R Z6792 u68 68) u80 80),Z2758,Z2758⟩,⟨Z3470,Z7364,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3824,Z7718,(R Z321 u8 8)⟩,⟨Z1353,Z5179,Z1353,Z1353⟩,⟨(R u108 Z2258 108),(R Z6148 u71 71),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2948 57),(R Z6956 u70 70),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z642,Z4244,Z642,Z642⟩,⟨Z1512,Z5436,Z1512,Z1512⟩,⟨Z2398,Z6364,Z2398,Z2398⟩,⟨Z3196,(R Z7093 u71 71),Z3196,Z3196⟩⟩,⟨⟨Z787,Z4548,Z787,Z787⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5740,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u52 Z2604 52),(R (R Z6721 u68 68) u70 70),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3308,Z7251,Z3308,Z3308⟩⟩,⟨⟨(R u85 (R Z1092 u69 69) 85),Z4988,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u104 (R u72 Z2044 72) 104),(R Z5986 u68 68),(R u104 (R u72 Z2044 72) 104),(R u104 (R u72 Z2044 72) 104)⟩,⟨Z2792,(R Z6843 u68 68),Z2792,Z2792⟩,⟨Z3578,(R Z7405 u80 80),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3595,(R Z7435 u80 80),(R u1 Z7 1)⟩,⟨Z1113,Z5039,Z1113,Z1113⟩,⟨(R u104 (R u72 Z2055 72) 104),(R Z5994 u68 68),(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩,⟨(R Z2803 u102 102),(R Z6851 u68 68),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z406,Z3841,Z7725,Z406⟩,⟨Z1358,Z5187,Z1358,Z1358⟩,⟨(R u108 Z2264 108),(R Z6162 u71 71),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2953 57),(R Z6986 u70 70),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4272,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1517,Z5451,Z1517,Z1517⟩,⟨Z2407,Z6393,Z2407,Z2407⟩,⟨Z3201,(R Z7123 u71 71),Z3201,Z3201⟩⟩,⟨⟨(R Z798 u8 8),Z4564,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R Z1733 u38 38),Z5751,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2641 u116 116),(R (R Z6729 u68 68) u70 70),(R Z2641 u116 116),(R Z2641 u116 116)⟩,⟨Z3314,Z7259,Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3642,(R Z7460 u80 80),(R u65 Z32 65)⟩,⟨(R (R Z1169 u21 21) u24 24),Z5072,(R (R Z1169 u21 21) u24 24),(R (R Z1169 u21 21) u24 24)⟩,⟨Z2134,(R (R Z6030 u70 70) u71 71),Z2134,Z2134⟩,⟨Z2837,(R (R (R Z6886 u70 70) u71 71) u80 80),Z2837,Z2837⟩⟩,⟨⟨Z481,Z3881,Z7762,Z481⟩,⟨(R u91 Z1392 91),Z5322,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2291 37),Z6209,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7022 u70 70),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z683,Z4348,Z683,Z683⟩,⟨Z1544,Z5494,Z1544,Z1544⟩,⟨Z2445,Z6532,Z2445,Z2445⟩,⟨Z3246,(R Z7160 u71 71),Z3246,Z3246⟩⟩,⟨⟨Z901,Z4628,Z901,Z901⟩,⟨Z1791,Z5780,Z1791,Z1791⟩,⟨(R u52 Z2659 52),(R Z6750 u68 68),(R u52 Z2659 52),(R u52 Z2659 52)⟩,⟨Z3372,(R Z7296 u80 80),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3718,Z7522,(R u65 Z71 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5123,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R u108 Z2157 108),(R Z6078 u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u88 Z2889 88),(R Z6911 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u27 Z518 27),Z4124,Z7840,(R u27 Z518 27)⟩,⟨(R u91 Z1427 91),Z5376,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2339,Z6272,Z2339,Z2339⟩,⟨(R u57 Z3112 57),(R Z7047 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z719 u70 70) u80 80),Z4432,(R (R Z719 u70 70) u80 80),(R (R Z719 u70 70) u80 80)⟩,⟨(R u27 Z1572 27),Z5616,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u121 Z2529 121),Z6568,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3272,Z7185,Z3272,Z3272⟩⟩,⟨⟨Z932,Z4692,Z932,Z932⟩,⟨(R u37 Z1879 37),Z5852,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u101 Z2729 101),(R Z6776 u68 68),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3432,Z7347,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3764,Z7688,(R Z167 u8 8)⟩,⟨Z1307,Z5153,Z1307,Z1307⟩,⟨(R u108 Z2200 108),(R (R Z6110 u71 71) u80 80),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2935 121),(R (R Z6936 u70 70) u80 80),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4204,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1501,Z5405,Z1501,Z1501⟩,⟨Z2374,(R Z6338 u80 80),Z2374,Z2374⟩,⟨Z3174,(R (R Z7076 u71 71) u80 80),Z3174,Z3174⟩⟩,⟨⟨Z766,Z4500,Z766,Z766⟩,⟨(R Z1630 u24 24),Z5713,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R Z2588 u116 116),Z6701,(R Z2588 u116 116),(R Z2588 u116 116)⟩,⟨Z3294,Z7210,Z3294,Z3294⟩⟩,⟨⟨Z1003,Z4915,Z1003,Z1003⟩,⟨(R u37 Z1972 37),(R Z5961 u68 68),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2768,(R Z6801 u68 68),Z2768,Z2768⟩,⟨Z3495,Z7385,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R Z7442 u80 80),(R u1 Z11 1)⟩,⟨(R u88 (R u85 Z1123 85) 88),Z5051,(R u88 (R u85 Z1123 85) 88),(R u88 (R u85 Z1123 85) 88)⟩,⟨Z2064,(R Z6008 u68 68),Z2064,Z2064⟩,⟨Z2808,(R Z6869 u68 68),Z2808,Z2808⟩⟩,⟨⟨(R u65 Z434 65),Z3859,Z7732,(R u65 Z434 65)⟩,⟨(R u91 Z1379 91),Z5247,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2268 108),Z6171,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z2972,(R Z6991 u70 70),Z2972,Z2972⟩⟩,⟨⟨Z671,Z4288,Z671,Z671⟩,⟨Z1527,Z5458,Z1527,Z1527⟩,⟨Z2417,Z6497,Z2417,Z2417⟩,⟨Z3205,(R Z7128 u71 71),Z3205,Z3205⟩⟩,⟨⟨Z830,Z4580,Z830,Z830⟩,⟨(R Z1737 u38 38),Z5767,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2646,(R (R (R Z6733 u68 68) u71 71) u80 80),Z2646,Z2646⟩,⟨Z3319,Z7264,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,(R Z7480 u80 80),(R u1 Z36 1)⟩,⟨(R u85 Z1187 85),Z5084,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R Z2138 u44 44),(R Z6038 u70 70),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2843,(R (R Z6892 u70 70) u71 71),Z2843,Z2843⟩⟩,⟨⟨Z491,Z4052,Z7782,Z491⟩,⟨(R u27 Z1397 27),Z5342,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2311 101),Z6222,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7028 u70 70),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z687,Z4364,Z687,Z687⟩,⟨Z1549,Z5501,Z1549,Z1549⟩,⟨(R u104 Z2463 104),Z6545,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3259,(R Z7165 u71 71),Z3259,Z3259⟩⟩,⟨⟨Z907,Z4648,Z907,Z907⟩,⟨Z1814,Z5787,Z1814,Z1814⟩,⟨(R u52 Z2663 52),(R Z6758 u68 68),(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3378,(R Z7302 u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3743,Z7530,(R u1 Z92 1)⟩,⟨(R u88 (R u72 Z1246 72) 88),Z5138,(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2161,(R Z6090 u70 70),Z2161,Z2161⟩,⟨(R u104 Z2899 104),(R Z6916 u70 70),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u91 Z544 91),Z4144,Z7852,(R u91 Z544 91)⟩,⟨Z1447,Z5381,Z1447,Z1447⟩,⟨Z2348,(R Z6305 u80 80),Z2348,Z2348⟩,⟨(R u121 Z3137 121),(R Z7052 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨(R u91 Z1590 91),Z5636,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2548,Z6598,Z2548,Z2548⟩,⟨Z3276,(R Z7191 u80 80),Z3276,Z3276⟩⟩,⟨⟨(R u27 Z941 27),Z4708,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R u37 Z1888 37) u38 38),Z5858,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u101 Z2738 101),(R (R Z6782 u68 68) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3441,Z7352,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z264,Z3813,Z7695,Z264⟩,⟨Z1329,Z5165,Z1329,Z1329⟩,⟨Z2214,(R Z6128 u71 71),Z2214,Z2214⟩,⟨(R u121 Z2941 121),(R (R Z6943 u70 70) u80 80),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4216,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1505,Z5412,Z1505,Z1505⟩,⟨(R Z2380 u102 102),(R Z6343 u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3186,(R (R Z7081 u71 71) u80 80),Z3186,Z3186⟩⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4520,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u88 Z1647 88),Z5725,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2592,Z6712,Z2592,Z2592⟩,⟨Z3298,Z7239,Z3298,Z3298⟩⟩,⟨⟨(R u88 Z1026 88),Z4942,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z5966 u68 68),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R Z2777 u38 38),(R Z6833 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3564,Z7391,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,(R Z7448 u80 80),(R u65 Z19 65)⟩,⟨(R u85 Z1130 85),Z5060,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u121 Z2093 121),(R Z6017 u68 68),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2819,(R Z6875 u68 68),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z450 65),Z3864,Z7739,(R u65 Z450 65)⟩,⟨(R u91 Z1383 91),Z5266,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2272 108),Z6177,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2976 121),(R Z6998 u70 70),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z675,Z4304,Z675,Z675⟩,⟨Z1533,Z5467,Z1533,Z1533⟩,⟨Z2430,Z6514,Z2430,Z2430⟩,⟨Z3210,(R Z7135 u71 71),Z3210,Z3210⟩⟩,⟨⟨(R u65 Z866 65),Z4596,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1761 u102 102),Z5771,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u52 Z2651 52),(R (R Z6739 u68 68) u71 71),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3327,Z7282,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R Z7487 u80 80),(R u1 Z40 1)⟩,⟨(R u88 Z1231 88),Z5091,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨(R u108 Z2145 108),(R (R Z6043 u70 70) u80 80),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2858,(R (R Z6899 u70 70) u71 71),Z2858,Z2858⟩⟩,⟨⟨Z501,Z4084,Z7789,Z501⟩,⟨(R u27 Z1401 27),Z5363,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2320 101),Z6228,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3075 u44 44),(R Z7035 u70 70),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z691,Z4396,Z691,Z691⟩,⟨Z1553,Z5591,Z1553,Z1553⟩,⟨(R u108 (R u104 Z2472 104) 108),Z6551,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3264,(R Z7172 u71 71),Z3264,Z3264⟩⟩,⟨⟨Z920,Z4660,Z920,Z920⟩,⟨(R u52 Z1821 52),Z5828,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u52 Z2667 52),(R Z6763 u68 68),(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3385,Z7310,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,Z7538,(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5143,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2181,(R Z6096 u70 70),Z2181,Z2181⟩,⟨(R u57 Z2915 57),(R Z6923 u70 70),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4164,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1476,Z5393,Z1476,Z1476⟩,⟨(R Z2354 u38 38),(R Z6313 u80 80),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3144 121),(R Z7058 u71 71),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z731,Z4464,Z731,Z731⟩,⟨(R u91 Z1597 91),Z5649,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2560,Z6665,Z2560,Z2560⟩,⟨Z3280,(R Z7197 u80 80),Z3280,Z3280⟩⟩,⟨⟨(R u91 Z970 91),Z4724,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1898 101),Z5870,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6788 u68 68) u80 80),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3456,Z7359,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3818,Z7702,(R Z272 u38 38)⟩,⟨Z1347,Z5174,Z1347,Z1347⟩,⟨(R u108 Z2253 108),(R Z6145 u71 71),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2945 121),(R Z6950 u70 70),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z622,Z4232,Z622,Z622⟩,⟨Z1509,Z5431,Z1509,Z1509⟩,⟨Z2389,Z6357,Z2389,Z2389⟩,⟨Z3193,(R Z7089 u71 71),Z3193,Z3193⟩⟩,⟨⟨Z781,Z4536,Z781,Z781⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5736,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2597 52),(R (R (R Z6716 u68 68) u70 70) u80 80),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3303,Z7246,Z3303,Z3303⟩⟩,⟨⟨(R u85 Z1086 85),Z4963,(R u85 Z1086 85),(R u85 Z1086 85)⟩,⟨(R u101 Z1998 101),(R (R Z5972 u68 68) u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2781,(R Z6838 u68 68),Z2781,Z2781⟩,⟨Z3574,(R Z7400 u80 80),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3635,(R Z7455 u80 80),(R u65 Z25 65)⟩,⟨Z1139,Z5067,Z1139,Z1139⟩,⟨(R u121 Z2109 121),(R Z6022 u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2829,(R Z6882 u68 68),Z2829,Z2829⟩⟩,⟨⟨Z472,Z3874,Z7757,Z472⟩,⟨(R u91 Z1388 91),Z5303,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u37 Z2278 37),Z6192,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),(R Z7004 u70 70),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z679,Z4324,Z679,Z679⟩,⟨Z1538,Z5488,Z1538,Z1538⟩,⟨Z2434,Z6528,Z2434,Z2434⟩,⟨Z3234,(R Z7142 u71 71),Z3234,Z3234⟩⟩,⟨⟨Z885,Z4612,Z885,Z885⟩,⟨Z1786,Z5775,Z1786,Z1786⟩,⟨(R u52 Z2655 52),(R (R Z6746 u68 68) u71 71),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3352,Z7290,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,Z7516,(R u1 Z44 1)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z5115,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2152,(R Z6062 u70 70),Z2152,Z2152⟩,⟨(R u52 Z2864 52),(R Z6903 u70 70),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z508,Z4104,Z7796,Z508⟩,⟨(R u91 Z1422 91),Z5370,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2330,Z6237,Z2330,Z2330⟩,⟨(R Z3100 u116 116),(R Z7039 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z704,Z4416,Z704,Z704⟩,⟨(R u27 Z1560 27),Z5605,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2490 57),Z6561,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3268,Z7178,Z3268,Z3268⟩⟩,⟨⟨Z927,Z4676,Z927,Z927⟩,⟨(R u104 Z1845 104),Z5848,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2700,(R Z6769 u68 68),Z2700,Z2700⟩,⟨Z3403,Z7317,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3756,Z7558,(R Z163 u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5148,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2194 u44 44),(R Z6102 u71 71),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2931 121),(R Z6930 u70 70),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z576,Z4180,Z576,Z576⟩,⟨(R u85 Z1487 85),Z5401,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2365,(R Z6326 u80 80),Z2365,Z2365⟩,⟨Z3158,(R (R Z7068 u71 71) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z738,Z4480,Z738,Z738⟩,⟨Z1625,Z5671,Z1625,Z1625⟩,⟨Z2584,Z6681,Z2584,Z2584⟩,⟨Z3284,Z7204,Z3284,Z3284⟩⟩,⟨⟨(R u91 Z982 91),Z4905,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1958,(R (R Z5956 u68 68) u70 70),Z1958,Z1958⟩,⟨Z2760,(R Z6795 u68 68),Z2760,Z2760⟩,⟨Z3471,Z7365,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3825,Z7720,(R Z322 u8 8)⟩,⟨Z1354,Z5180,Z1354,Z1354⟩,⟨(R u108 Z2260 108),(R Z6150 u71 71),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2949 57),(R Z6957 u70 70),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z643,Z4251,Z643,Z643⟩,⟨Z1513,Z5438,Z1513,Z1513⟩,⟨Z2401,Z6365,Z2401,Z2401⟩,⟨Z3197,(R Z7094 u71 71),Z3197,Z3197⟩⟩,⟨⟨Z789,Z4552,Z789,Z789⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5743,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2606,(R (R Z6722 u68 68) u70 70),Z2606,Z2606⟩,⟨Z3309,Z7252,Z3309,Z3309⟩⟩,⟨⟨(R u85 (R Z1093 u69 69) 85),Z5005,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u104 Z2045 104),(R Z5988 u68 68),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨Z2794,(R Z6845 u68 68),Z2794,Z2794⟩,⟨Z3579,(R Z7406 u80 80),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40087 ok40087)
