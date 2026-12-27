import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s43025 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 140203773386943) (lf 6493992585651732906004) (lf 57349)) (node (lf 10625612834976808796184) (lf 774711504212951080) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 8120639529) (lf 8486529186987256873000) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051161) (lf 140746079264856) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 110512261177481) (lf 3260681) (lf 1062934181703188506) (lf 110512261177481)) (node (lf 6641602578041397330052) (lf 1144037459983581280) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575583) (lf 9150666041026793046100) (lf 12953575583) (lf 12953575583)) (node (lf 7584145449) (lf 1152996279988125704) (lf 7584145449) (lf 7584145449))) (node (node (lf 117108525703317) (lf 3440955) (lf 8707628904894762926116) (lf 117108525703317)) (node (lf 59926672416781) (lf 1008901983707070510) (lf 59926672416781) (lf 59926672416781)) (node (lf 1794187) (lf 1062947927746248716) (lf 1794187) (lf 1794187)) (node (lf 9372026984762097385646) (lf 738667310608580620) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1286173) (lf 3383707) (lf 1071953475720052784) (lf 1286173)) (node (lf 132503030849705) (lf 8855401009271242670104) (lf 132503030849705) (lf 132503030849705)) (node (lf 66526426865737) (lf 1112518861070893088) (lf 66526426865737) (lf 66526426865737)) (node (lf 16443547861) (lf 87966299193358) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1335443) (lf 70927023611969) (lf 891794095449096212) (lf 1335443)) (node (lf 106113677893777) (lf 963864887586111532) (lf 106113677893777) (lf 106113677893777)) (node (lf 11585104751532957909018) (lf 8855401020266358947884) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287299617) (lf 630578720528236552) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 702640716170477700) (lf 3227925) (lf 7305649331493499338784) (lf 702640716170477700)) (node (lf 15503581351) (lf 711652313672171544) (lf 15503581351) (lf 15503581351)) (node (lf 11806492703664302850080) (lf 9150666050922397696102) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 13282196226605658472488) (lf 891789696731037708) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 10671562903) (lf 3244369) (lf 1153011673150914596) (lf 10671562903)) (node (lf 15906250925) (lf 1080981567977685078) (lf 15906250925) (lf 15906250925)) (node (lf 1728595) (lf 120958292295694) (lf 1728595) (lf 1728595)) (node (lf 8657969233) (lf 792710505600253964) (lf 8657969233) (lf 8657969233))) (node (node (lf 86322065875085) (lf 116557897359444) (lf 1071965570347958342) (lf 86322065875085)) (node (lf 8855301943827497287824) (lf 8264916049926136627228) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14967070875) (lf 1071955128611618852) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315284664) (lf 1062942977795899406) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 11074183301) (lf 141304359002305) (lf 9445723839029763080212) (lf 11074183301)) (node (lf 11208532131) (lf 1144009972192886830) (lf 11208532131) (lf 11208532131)) (node (lf 16980074677) (lf 8855337974269622157364) (lf 16980074677) (lf 16980074677)) (node (lf 15772459235) (lf 8781316786604770230280) (lf 15772459235) (lf 15772459235))) (node (node (lf 96767761850508) (lf 3277089) (lf 8191147090228696973344) (lf 96767761850508)) (node (lf 101716168319113) (lf 1134992877669023772) (lf 101716168319113) (lf 101716168319113)) (node (lf 125358554284164) (lf 98415418212360) (lf 125358554284164) (lf 125358554284164)) (node (lf 139104127639781) (lf 8117234002149041668108) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 84628054144109948558278664) (lf 3244383) (lf 8117360119431282688042) (lf 84628054144109948558278664)) (node (lf 61026049777679) (lf 1144050654458658936) (lf 61026049777679) (lf 61026049777679)) (node (lf 16443482325) (lf 990890334245060628) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 999876089399083020) (lf 2023669) (lf 2023669))) (node (node (lf 8117288054694580748428) (lf 1116976279800709144) (lf 140746079010896) (lf 8117288054694580748428)) (node (lf 12416622757) (lf 8855301933377975222302) (lf 12416622757) (lf 12416622757)) (node (lf 123709890928797) (lf 990890336124108848) (lf 123709890928797) (lf 123709890928797)) (node (lf 9372081034554964132026) (lf 122052099571726) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1122313) (lf 9482770506747171700928) (lf 765696604417376282) (lf 1122313)) (node (lf 88255274414894044026257412) (lf 1135012668542779456) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1135012671697354908) (lf 8265105225299742343240) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892455) (lf 765686708812726280) (lf 1892455) (lf 1892455))) (node (node (lf 46730922074131) (lf 3211569) (lf 990879885126467616) (lf 46730922074131)) (node (lf 102816082665643) (lf 900812294115098664) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852103) (lf 806241099718197260) (lf 48933703852103) (lf 48933703852103)) (node (lf 1648386740367253550) (lf 9445426597056309575692) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 828750302635278472) (lf 3482023) (lf 1153014971685863466) (lf 828750302635278472)) (node (lf 1450033) (lf 9150341748868272947224) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951430) (lf 1071941381091909658) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2007157) (lf 8781713105571002810380) (lf 2007157) (lf 2007157))) (node (node (lf 999887088878043286) (lf 1116978478823964700) (lf 1071986461069115480) (lf 999887088878043286)) (node (lf 1466519) (lf 8855220874082240544808) (lf 1466519) (lf 1466519)) (node (lf 140202833862875) (lf 120958292295760) (lf 140202833862875) (lf 140202833862875)) (node (lf 139104664527069) (lf 6272586620770541846548) (lf 139104664527069) (lf 139104664527069))))) (node (node (node (node (lf 286727) (lf 9445881518900173848766) (lf 8707601874500905631764) (lf 286727)) (node (lf 10625756967207516209176) (lf 963862688562855976) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12416622745) (lf 9150620980841263448104) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018385) (lf 1071977664975962163) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 7379454313395251101828) (lf 3195149) (lf 999883785980543002) (lf 7379454313395251101828)) (node (lf 8412526040113556504708) (lf 1135032459752079460) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325179) (lf 8855464093750886432854) (lf 17114325179) (lf 17114325179)) (node (lf 8121098341) (lf 8707854069482969071624) (lf 8121098341) (lf 8121098341))) (node (node (lf 117110136283269) (lf 3440961) (lf 792723700276658212) (lf 117110136283269)) (node (lf 97318390292621) (lf 1116988374764159022) (lf 97318390292621) (lf 97318390292621)) (node (lf 893009) (lf 1071933685114978316) (lf 893009) (lf 893009)) (node (lf 62129856946257) (lf 8781388846397831544844) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944730714125) (lf 3277185) (lf 1071953475720118320) (lf 15944730714125)) (node (lf 97318390276241) (lf 9150593950447406153752) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769369) (lf 806241101328810020) (lf 66526963769369) (lf 66526963769369)) (node (lf 1040503) (lf 1071944679626637326) (lf 1040503) (lf 1040503)))) (node (node (node (lf 1409359877) (lf 70926889525345) (lf 999880487445594132) (lf 1409359877)) (node (lf 123705863905425) (lf 1116987274916986924) (lf 123705863905425) (lf 123705863905425)) (node (lf 12550758555) (lf 9150620983040286703660) (lf 12550758555) (lf 12550758555)) (node (lf 106390194929471084095537184) (lf 8781280757807751200776) (lf 106390194929471084095537184) (lf 106390194929471084095537184))) (node (node (lf 1215997190170861574) (lf 3408153) (lf 8191093047033168429088) (lf 1215997190170861574)) (node (lf 2751782921) (lf 963853892805378072) (lf 2751782921) (lf 2751782921)) (node (lf 141300197744801) (lf 9372081032898448162936) (lf 141300197744801) (lf 141300197744801)) (node (lf 16846266603) (lf 999876089398542348) (lf 16846266603) (lf 16846266603))) (node (node (lf 14429642899) (lf 3424599) (lf 1071946878650351652) (lf 14429642899)) (node (lf 130303739076749) (lf 1080987065535823968) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 129750358917134) (lf 14295916691) (lf 14295916691)) (node (lf 141303419363565) (lf 8707655913298387664908) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 121506572230797) (lf 126453502009446) (lf 1062958370959065158) (lf 121506572230797)) (node (lf 417827) (lf 8855401011470265925660) (lf 417827) (lf 417827)) (node (lf 1810525) (lf 93466475036714) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 96762929217550) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1006706695) (lf 141304358904001) (lf 720660608143589402) (lf 1006706695)) (node (lf 15235080355) (lf 864793392365174842) (lf 15235080355) (lf 15235080355)) (node (lf 12953493677) (lf 9150666026733141884986) (lf 12953493677) (lf 12953493677)) (node (lf 15772442787) (lf 8117261021547782684680) (lf 15772442787) (lf 15772442787))) (node (node (lf 1543675923) (lf 3227941) (lf 891800693055733792) (lf 1543675923)) (node (lf 792726454291169416) (lf 783713206245113886) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1468220762355195910) (lf 1152996279988445192) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 139104127590573) (lf 9445399575458545303564) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 84628054252200188107194376) (lf 3490145) (lf 8117459198623085019178) (lf 84628054252200188107194376)) (node (lf 105015240155307) (lf 8855139800492854706200) (lf 105015240155307) (lf 105015240155307)) (node (lf 1098999269653364884) (lf 806232304564568090) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007219) (lf 990868890010189836) (lf 2007219) (lf 2007219))) (node (node (lf 18144022421519) (lf 756690508633669660) (lf 1153042459476590672) (lf 18144022421519)) (node (lf 16443154597) (lf 9150666011339979096094) (lf 16443154597) (lf 16443154597)) (node (lf 1008927827197329564) (lf 1071953475719815216) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 14020102025499227553884) (lf 120952453791758) (lf 14020102025499227553884) (lf 14020102025499227553884)))) (node (node (node (lf 79791760605869319544422404) (lf 9482761497348356702400) (lf 7305703371390492999706) (lf 79791760605869319544422404)) (node (lf 125905424130211) (lf 1117002668079775816) (lf 125905424130211) (lf 125905424130211)) (node (lf 1564735) (lf 9150593976835685220424) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 792708306576998408) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46732801187861) (lf 3375413) (lf 1153009474127724576) (lf 46732801187861)) (node (lf 8633913991695816810634) (lf 1035920282936459304) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166964745) (lf 76971183071244) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192090799) (lf 7305631306099873546252) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 32437673631771) (lf 3424633) (lf 8707863095373921501226) (lf 32437673631771)) (node (lf 35737416622121) (lf 8855211858086892765208) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348821) (lf 806237802525442080) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121131061) (lf 81369766199310) (lf 8121131061) (lf 8121131061))) (node (node (lf 999903581552459926) (lf 774706006654812190) (lf 8781713149551467921500) (lf 999903581552459926)) (node (lf 1368215) (lf 8265006128515753967656) (lf 1368215) (lf 1368215)) (node (lf 123710025097375) (lf 129754385449040) (lf 123710025097375) (lf 123710025097375)) (node (lf 9445872513900345131228) (lf 693635712381304852) (lf 9445872513900345131228) (lf 9445872513900345131228))))) (node (node (node (node (lf 1138821) (lf 70927023841393) (lf 8117333085738890510356) (lf 1138821)) (node (lf 88521357598865) (lf 1116985075893731368) (lf 88521357598865) (lf 88521357598865)) (node (lf 16711688377) (lf 8486313016404165951532) (lf 16711688377) (lf 16711688377)) (node (lf 53332689952801) (lf 5460866824533992112136) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155211) (lf 3162383) (lf 8191345245313766752282) (lf 1155211)) (node (lf 3154452519) (lf 1135033559263707238) (lf 3154452519) (lf 3154452519)) (node (lf 1581121) (lf 9150666047623862812768) (lf 1581121) (lf 1581121)) (node (lf 8120999977) (lf 8781713103371979554824) (lf 8120999977) (lf 8120999977))) (node (node (lf 7822230218758660702340) (lf 3162439) (lf 891802892078989348) (lf 7822230218758660702340)) (node (lf 130303739125925) (lf 1116998270368809024) (lf 130303739125925) (lf 130303739125925)) (node (lf 892941) (lf 98417028366350) (lf 892941) (lf 892941)) (node (lf 7584210993) (lf 765688907835981836) (lf 7584210993) (lf 7584210993))) (node (node (lf 51129505521685) (lf 86871083409438) (lf 9445723854422925869104) (lf 51129505521685)) (node (lf 106114751733905) (lf 9150666008041444212760) (lf 106114751733905) (lf 106114751733905)) (node (lf 103972048137830297584074776) (lf 90167940153380) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023655) (lf 90165859352590) (lf 2023655) (lf 2023655)))) (node (node (node (lf 2483200005) (lf 70926621089857) (lf 990873288056700948) (lf 2483200005)) (node (lf 8264866511433774596240) (lf 837765197531136046) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 138001260044443) (lf 7822284274044454305838) (lf 138001260044443) (lf 138001260044443)) (node (lf 141302345490593) (lf 990866690986328072) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1215997190170861574) (lf 3195163) (lf 765699902952259616) (lf 1215997190170861574)) (node (lf 2751766537) (lf 1143997877900525592) (lf 2751766537) (lf 2751766537)) (node (lf 17248559265) (lf 1112473779482869768) (lf 17248559265) (lf 17248559265)) (node (lf 16040943787) (lf 5682263784414951669772) (lf 16040943787) (lf 16040943787))) (node (node (lf 7895918115861830975622) (lf 3211609) (lf 8781641061171104284708) (lf 7895918115861830975622)) (node (lf 26941189349415) (lf 1080989264559079524) (lf 26941189349415) (lf 26941189349415)) (node (lf 981902380739747986) (lf 806229005626982420) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 140753663541484) (lf 891789697939456012) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 121506840682645) (lf 139647641542782) (lf 8781641079862801956934) (lf 121506840682645)) (node (lf 1466531) (lf 9298239962830412316700) (lf 1466531) (lf 1466531)) (node (lf 68725718556701) (lf 1112518861741981738) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114833147) (lf 108857020432398) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 2617368583) (lf 141304224751809) (lf 6272631660065350516762) (lf 2617368583)) (node (lf 55528894275619) (lf 1116994971498381370) (lf 55528894275619) (lf 55528894275619)) (node (lf 16980123821) (lf 9298167925027583557696) (lf 16980123821) (lf 16980123821)) (node (lf 15906676963) (lf 720650712538939400) (lf 15906676963) (lf 15906676963))) (node (node (lf 10403094675) (lf 3457321) (lf 8781541979780278698016) (lf 10403094675)) (node (lf 1400875) (lf 1080950781652107294) (lf 1400875) (lf 1400875)) (node (lf 127008023060679) (lf 806229005090111500) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135037413930598572) (lf 6493947545257412608012) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520954912905) (lf 3195245) (lf 999892582073499690) (lf 88520954912905)) (node (lf 131403384971431) (lf 8855148807692109463576) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106488855) (lf 84670381948954) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023603) (lf 1152998479011446796) (lf 2023603) (lf 2023603))) (node (node (lf 34636696870927) (lf 837755301926486044) (lf 1071986461069115472) (lf 34636696870927)) (node (lf 93696104730989123072213014) (lf 8264916056523206393896) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1826911) (lf 135802974306374) (lf 1826911) (lf 1826911)) (node (lf 16980599021) (lf 999920069864292366) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 92918464454791) (lf 3227907) (lf 8191147086930162090010) (lf 92918464454791)) (node (lf 99517413531813) (lf 1135023663659057236) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 9150620998433449492552) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846502) (lf 891787498916200456) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 83418980840616371454885892) (lf 3522869) (lf 9445723845626832846880) (lf 83418980840616371454885892)) (node (lf 26941055131685) (lf 1144006673993547816) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436416009) (lf 76971719942156) (lf 5436416009) (lf 5436416009)) (node (lf 140203907735727) (lf 8191075021639542636556) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1270046982634954770) (lf 3187075) (lf 891809489148756016) (lf 1270046982634954770)) (node (lf 62126769446953) (lf 7896107267041817853976) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769431) (lf 1112497970349654048) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 84667764260878) (lf 7852433461) (lf 7852433461))) (node (node (lf 53328528793629) (lf 864777999202385950) (lf 9445795937305731367006) (lf 53328528793629)) (node (lf 1515577) (lf 8486403086197690269736) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 135805658841168) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711704186634616894) (lf 9445426601454356086804) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 1204359) (lf 70927023808609) (lf 792714903646765076) (lf 1204359)) (node (lf 123708011454623) (lf 837764098019508268) (lf 123708011454623) (lf 123708011454623)) (node (lf 9150449853405299277976) (lf 8486403088396713525292) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313297) (lf 6272523563778688778248) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 1206988891270258692) (lf 3293455) (lf 8707863086577828479002) (lf 1206988891270258692)) (node (lf 11745435815) (lf 1135043454868357240) (lf 11745435815) (lf 11745435815)) (node (lf 11806492703664705568816) (lf 9372063005305799114848) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 7583899689) (lf 720652908340822028) (lf 7583899689) (lf 7583899689))) (node (node (lf 2080579607) (lf 3293511) (lf 990882084149657636) (lf 2080579607)) (node (lf 11879686309) (lf 1080973871396290632) (lf 11879686309) (lf 11879686309)) (node (lf 130856783569094) (lf 98418102239246) (lf 130856783569094) (lf 130856783569094)) (node (lf 7584194641) (lf 8707628891700623392780) (lf 7584194641) (lf 7584194641))) (node (node (lf 88521223397525) (lf 98965711314996) (lf 108857557385286) (lf 88521223397525)) (node (lf 7084346957107568115856) (lf 8855148809891132719132) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16846135515) (lf 1112510065246175268) (lf 16846135515) (lf 16846135515)) (node (lf 8658034777) (lf 891806189405683726) (lf 8658034777) (lf 8658034777)))) (node (node (node (lf 1122437) (lf 116061638510494949099438144) (lf 1153002877057957908) (lf 1122437)) (node (lf 8265006124671490523280) (lf 1026916381881040942) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12953542813) (lf 8855446057362144362542) (lf 12953542813) (lf 12953542813)) (node (lf 1153045214564941984) (lf 666607517010395144) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 97317584773257) (lf 3375389) (lf 7305703374689027883040) (lf 97317584773257)) (node (lf 92919941079177) (lf 783712106733486108) (lf 92919941079177) (lf 92919941079177)) (node (lf 15369674953) (lf 806241099449761800) (lf 15369674953) (lf 15369674953)) (node (lf 68727060930661) (lf 6493920523659648335884) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 48930482233365) (lf 3195229) (lf 9445804912619148918820) (lf 48930482233365)) (node (lf 26941189316623) (lf 1117024658647875696) (lf 26941189316623) (lf 26941189316623)) (node (lf 64327403610133) (lf 806237801720135700) (lf 64327403610133) (lf 64327403610133)) (node (lf 140753663525040) (lf 8781541968785162420236) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10537312397) (lf 774702708119928856) (lf 120952453791824) (lf 10537312397)) (node (lf 11363446580124630417428) (lf 8264925058224903012382) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 123709890977949) (lf 96762392371248) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816747) (lf 1071965570347876366) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13355786375) (lf 141303956250817) (lf 738675007189975066) (lf 13355786375)) (node (lf 55528894341157) (lf 1008911878976176192) (lf 55528894341157) (lf 55528894341157)) (node (lf 16980025501) (lf 9372026958916594040896) (lf 16980025501) (lf 16980025501)) (node (lf 134706081079461) (lf 738665111048454152) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 14161240211) (lf 3309867) (lf 999887084515360800) (lf 14161240211)) (node (lf 10994520702001000833058) (lf 774711504548495400) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1035941177416278150) (lf 806234502648332300) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 69826572574767) (lf 8117261023746805940236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 6789122479188201341064) (lf 3260783) (lf 990885382684606506) (lf 6789122479188201341064)) (node (lf 1071953480082866342) (lf 7084306412609045069848) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 103367511432038939215052822) (lf 1112510064575086618) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1859795) (lf 9445723834631716569100) (lf 1859795) (lf 1859795))) (node (node (lf 122606352326811) (lf 1008892087766876188) (lf 1062970465587003480) (lf 122606352326811)) (node (lf 1515671) (lf 7379481348182792060968) (lf 1515671) (lf 1515671)) (node (lf 1576329145255452758) (lf 1062958375723958342) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17249050869) (lf 1062971565098647566) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 110512261111943) (lf 3383707) (lf 8117459189826991996954) (lf 110512261111943)) (node (lf 125905424130181) (lf 1026943869671735392) (lf 125905424130181) (lf 125905424130181)) (node (lf 8523341871) (lf 8265105231896812109908) (lf 8523341871) (lf 8523341871)) (node (lf 8121016421) (lf 990866690986868744) (lf 8121016421) (lf 8121016421))) (node (node (lf 117108525670547) (lf 3506487) (lf 7305676355290286866468) (lf 117108525670547)) (node (lf 59926403964965) (lf 1035922481959714860) (lf 59926403964965) (lf 59926403964965)) (node (lf 1794255) (lf 990890333708189708) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017742) (lf 6272631652368769122316) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 8043492070650799079562) (lf 3416479) (lf 96762929479728) (lf 8043492070650799079562)) (node (lf 97318524526737) (lf 7896161310237346398232) (lf 97318524526737) (lf 97318524526737)) (node (lf 66526426882073) (lf 87968916897824) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712114357) (lf 738678302235164686) (lf 16712114357) (lf 16712114357))) (node (node (lf 35736342732825) (lf 1080950781316562974) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362543145) (lf 8855401018067335692328) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 122053777408088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358887647) (lf 720657310145576980) (lf 141304358887647) (lf 141304358887647)))))) (node (node (node (node (node (lf 155653) (lf 9445881521099734106334) (lf 738671708118220820) (lf 155653)) (node (lf 10625756950164884652056) (lf 783718703467708456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8120639513) (lf 8855464068462118993960) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051153) (lf 999920075568562268) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 110512261243017) (lf 3293449) (lf 1071941381092147226) (lf 110512261243017)) (node (lf 8412526040113757855906) (lf 1035953267949748324) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114341567) (lf 8412724221582542372950) (lf 17114341567) (lf 17114341567)) (node (lf 8121016393) (lf 990866690986934280) (lf 8121016393) (lf 8121016393))) (node (node (lf 117108257235077) (lf 3350935) (lf 9445498667844487168036) (lf 117108257235077)) (node (lf 59926403915789) (lf 1026916382216585262) (lf 59926403915789) (lf 59926403915789)) (node (lf 1925259) (lf 1112518859728715788) (lf 1925259) (lf 1925259)) (node (lf 9372022478413690945710) (lf 8117306059743079727116) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 18143888236565) (lf 3408255) (lf 1153018270220681264) (lf 18143888236565)) (node (lf 106114751783057) (lf 9150548914451132366872) (lf 106114751783057) (lf 106114751783057)) (node (lf 66526426865689) (lf 1071944679626792992) (lf 66526426865689) (lf 66526426865689)) (node (lf 16443547829) (lf 87966836064270) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 729663413244969092) (lf 70926889590897) (lf 8117459186528457113620) (lf 729663413244969092)) (node (lf 123705863938193) (lf 1008900883859898412) (lf 123705863938193) (lf 123705863938193)) (node (lf 12819325099) (lf 8855446056262632734764) (lf 12819325099) (lf 12819325099)) (node (lf 70925010280481) (lf 8117197971152999383048) (lf 70925010280481) (lf 70925010280481))) (node (node (lf 774698310208405636) (lf 3277077) (lf 738678305187987488) (lf 774698310208405636)) (node (lf 15503515783) (lf 756688309945958424) (lf 15503515783) (lf 15503515783)) (node (lf 12953575585) (lf 9298276037806919712880) (lf 12953575585) (lf 12953575585)) (node (lf 13282196226605524254760) (lf 76971182768140) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 10268893319) (lf 3260753) (lf 990882084149723172) (lf 10268893319)) (node (lf 130304007577741) (lf 1117010364996714582) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 135804450734094) (lf 5839167571) (lf 5839167571)) (node (lf 8657969201) (lf 792710506137124876) (lf 8657969201) (lf 8657969201))) (node (node (lf 10537361557) (lf 117657408987222) (lf 1153030364848586822) (lf 10537361557)) (node (lf 8855301943827363070096) (lf 9150359765465805717532) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14698569883) (lf 806241101731463210) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 1153014971685486606) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 1220741) (lf 141304358969585) (lf 6051252716781923729434) (lf 1220741)) (node (lf 11476967587) (lf 1026919680415924276) (lf 11476967587) (lf 11476967587)) (node (lf 12550774941) (lf 8855401024664405458996) (lf 12550774941) (lf 12550774941)) (node (lf 15369789603) (lf 6272586614173472079880) (lf 15369789603) (lf 15369789603))) (node (node (lf 96767761850504) (lf 3326241) (lf 8707655924293503942688) (lf 96767761850504)) (node (lf 101716705222793) (lf 1144000076923781148) (lf 101716705222793) (lf 101716705222793)) (node (lf 15302557828) (lf 990890333439754248) (lf 15302557828) (lf 15302557828)) (node (lf 139104396091621) (lf 8191020978444014092300) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 84628054252200188107210772) (lf 3277151) (lf 8707655929791062081578) (lf 84628054252200188107210772)) (node (lf 61027123585039) (lf 1144052853481914492) (lf 61027123585039) (lf 61027123585039)) (node (lf 14832803989) (lf 1062947928283119636) (lf 14832803989) (lf 14832803989)) (node (lf 2056437) (lf 1062926485121794060) (lf 2056437) (lf 2056437))) (node (node (lf 1302559) (lf 1134990678310223896) (lf 999920069864292432) (lf 1302559)) (node (lf 12416622741) (lf 9150449838557864919070) (lf 12416622741) (lf 12416622741)) (node (lf 139103322218653) (lf 1112510066051481648) (lf 139103322218653) (lf 139103322218653)) (node (lf 2072701) (lf 129749620490254) (lf 2072701) (lf 2072701)))) (node (node (node (lf 9740061028098481635332) (lf 9482770506747171569856) (lf 765696604954247194) (lf 9740061028098481635332)) (node (lf 88255274414894044227608580) (lf 1144019867797536832) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1135012671697289372) (lf 8855401035659521736776) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6913024071) (lf 8117333079141820743688) (lf 6913024071) (lf 6913024071))) (node (node (lf 29139004497941) (lf 3244337) (lf 999887084515426336) (lf 29139004497941)) (node (lf 102815948431523) (lf 963862688898400296) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436416071) (lf 1112485874379390988) (lf 5436416071) (lf 5436416071)) (node (lf 13503584177088541540398) (lf 6051252709085342334988) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 828750302635262088) (lf 3539315) (lf 8191345254109859774506) (lf 828750302635262088)) (node (lf 26941189365801) (lf 9371702677753190219800) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951382) (lf 1071955127940530202) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389599349) (lf 9445795892225754628108) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140627843104918) (lf 1134992877333479452) (lf 1153051255569743960) (lf 8191210140627843104918)) (node (lf 1564839) (lf 9150368779262130241576) (lf 1564839) (lf 1564839)) (node (lf 140202833862871) (lf 135804450734160) (lf 140202833862871) (lf 140202833862871)) (node (lf 16980549869) (lf 6493947549655459119124) (lf 16980549869) (lf 16980549869))))) (node (node (node (node (lf 286739) (lf 9408965512754617893054) (lf 6494019607249497178132) (lf 286739)) (node (lf 88521357631641) (lf 1008898684836642856) (lf 88521357631641) (lf 88521357631641)) (node (lf 16711622837) (lf 9150666016837537234984) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329689) (lf 1071986461069115443) (lf 70925010329689) (lf 70925010329689))) (node (node (lf 7379454317793297612932) (lf 3244301) (lf 1062934181703254042) (lf 7379454317793297612932)) (node (lf 8412526040113757855876) (lf 1144039659006836836) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819226783) (lf 8855473100950141190230) (lf 12819226783) (lf 12819226783)) (node (lf 7584129097) (lf 8781641045777941495816) (lf 7584129097) (lf 7584129097))) (node (node (lf 6641530511650192507012) (lf 3506497) (lf 8117360116132747804708) (lf 6641530511650192507012)) (node (lf 130304007577771) (lf 1135002773273673774) (lf 130304007577771) (lf 130304007577771)) (node (lf 663565) (lf 1112519959240359948) (lf 663565) (lf 663565)) (node (lf 62129856946225) (lf 9445471633052583362572) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 51129237069845) (lf 3309953) (lf 8191345257408394657840) (lf 51129237069845)) (node (lf 132503030833321) (lf 9371954879332323426328) (lf 132503030833321) (lf 132503030833321)) (node (lf 66526426767385) (lf 891811143516471332) (lf 66526426767385) (lf 66526426767385)) (node (lf 974935) (lf 765702099425329166) (lf 974935) (lf 974935)))) (node (node (node (lf 2483101701) (lf 70926889525313) (lf 1062930883168305172) (lf 2483101701)) (node (lf 123708011454617) (lf 1135001673426501676) (lf 123708011454617) (lf 123708011454617)) (node (lf 16845856939) (lf 9150666019036560490540) (lf 16845856939) (lf 16845856939)) (node (lf 106390194929471083827036192) (lf 9445363544462503018504) (lf 106390194929471083827036192) (lf 106390194929471083827036192))) (node (node (lf 148436083138566) (lf 3424537) (lf 8707601881097975398432) (lf 148436083138566)) (node (lf 26940786647049) (lf 1008889889079164952) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953526433) (lf 806221308240166920) (lf 12953526433) (lf 12953526433)) (node (lf 15906726059) (lf 1062926485121253388) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671546503) (lf 3490135) (lf 1153011673150980132) (lf 10671546503)) (node (lf 15906218125) (lf 1117015862554853472) (lf 15906218125) (lf 15906218125)) (node (lf 14698602707) (lf 135805524606990) (lf 14698602707) (lf 14698602707)) (node (lf 132507192107185) (lf 8781442889593360089100) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14832345243) (lf 131951060148336) (lf 1153030364848652358) (lf 14832345243)) (node (lf 417811) (lf 9150548916650155622428) (lf 417811) (lf 417811)) (node (lf 68725987057749) (lf 990890335721455658) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523849851) (lf 990888681219162126) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1543577607) (lf 141304358772929) (lf 720660608680460314) (lf 1543577607)) (node (lf 15235113123) (lf 1008908580441292858) (lf 15235113123) (lf 15235113123)) (node (lf 12953493661) (lf 8855337980866691924032) (lf 12953493661) (lf 12953493661)) (node (lf 1053968771944571042) (lf 8707556831907562078216) (lf 1053968771944571042) (lf 1053968771944571042))) (node (node (lf 1812111379) (lf 3260709) (lf 8117459193125526880288) (lf 1812111379)) (node (lf 828755251310133384) (lf 864777999537930270) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1468229558448218118) (lf 98415686041612) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 1135039063399416036) (lf 5903651734897633214476) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 88520954929301) (lf 3514795) (lf 8707755008982864412714) (lf 88520954929301)) (node (lf 131403519221931) (lf 6346391613663047041048) (lf 131403519221931) (lf 131403519221931)) (node (lf 1761367) (lf 806234503587856410) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 999876089399148556) (lf 2056439) (lf 2056439))) (node (node (lf 34636831121423) (lf 774704907143184412) (lf 1062971565098647632) (lf 34636831121423)) (node (lf 16443154581) (lf 9298239963929923944478) (lf 16443154581) (lf 16443154581)) (node (lf 1135030266232520860) (lf 108863664291910) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 14020102025498824900700) (lf 122052099637262) (lf 14020102025498824900700) (lf 14020102025498824900700)))) (node (node (node (lf 9740205152083657170950) (lf 3162371) (lf 792718202181648410) (lf 9740205152083657170950)) (node (lf 99517413499043) (lf 1008922874092453972) (lf 99517413499043) (lf 99517413499043)) (node (lf 4362592315) (lf 8855464086054305038408) (lf 4362592315) (lf 4362592315)) (node (lf 131407143526567) (lf 8117360100739585015816) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 83417800140907063963435012) (lf 3391797) (lf 8191345248612301635616) (lf 83417800140907063963435012)) (node (lf 8633913990596238000266) (lf 1080956279210246184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 4899528713) (lf 98415686582284) (lf 4899528713) (lf 4899528713)) (node (lf 140203907735783) (lf 720652911562194956) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 32437673615379) (lf 3449251) (lf 8781713122063677227050) (lf 32437673615379)) (node (lf 62126769446959) (lf 9371720692151699734552) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882133) (lf 1112482577186635808) (lf 66526426882133) (lf 66526426882133)) (node (lf 8389566549) (lf 990873288056143886) (lf 8389566549) (lf 8389566549))) (node (node (lf 1318945) (lf 783713205909569566) (lf 9445795936206219739228) (lf 1318945)) (node (lf 2023591) (lf 8855301938875533361192) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 135805524607056) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 8117261028144852451348) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 70927023841377) (lf 8707628896098669903892) (lf 1204357)) (node (lf 123705863954585) (lf 1134999474403246120) (lf 123705863954585) (lf 123705863954585)) (node (lf 12416524441) (lf 8855247897879028072492) (lf 12416524441) (lf 12416524441)) (node (lf 53332555800657) (lf 5682227753418909384712) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1269899) (lf 3211535) (lf 8707854079378573721626) (lf 1269899)) (node (lf 6912548903) (lf 1117024658312331376) (lf 6912548903) (lf 6912548903)) (node (lf 35738356162593) (lf 9298240000213807661152) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778593321) (lf 9445795890026731372552) (lf 6778593321) (lf 6778593321))) (node (node (lf 7822230220957683957892) (lf 3211591) (lf 8117459195324550135844) (lf 7822230220957683957892)) (node (lf 11611234445) (lf 1135012668878323776) (lf 11611234445) (lf 11611234445)) (node (lf 14966972615) (lf 135800423710734) (lf 14966972615) (lf 14966972615)) (node (lf 70926084202545) (lf 765688908372852748) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 51129505521677) (lf 92368641548328) (lf 8707863098672456384560) (lf 51129505521677)) (node (lf 132504104607913) (lf 9372062965723380514840) (lf 132504104607913) (lf 132504104607913)) (node (lf 103972048137830297449857048) (lf 990882084149420068) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 2023639) (lf 990882084149297166) (lf 2023639) (lf 2023639)))) (node (node (node (lf 9463472261) (lf 70926620958785) (lf 999880487445659668) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 864786795295408174) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9224227823600260169882) (lf 8265006131814288850990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345474209) (lf 1062924286097997832) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 88520417976457) (lf 3244315) (lf 765699903489130528) (lf 88520417976457)) (node (lf 3288670217) (lf 711654512695427100) (lf 3288670217) (lf 3288670217)) (node (lf 141300197695649) (lf 806232303356608520) (lf 141300197695649) (lf 141300197695649)) (node (lf 15772442795) (lf 5903624713299868942348) (lf 15772442795) (lf 15772442795))) (node (node (lf 1253401) (lf 3227993) (lf 8707863092075386617892) (lf 1253401)) (node (lf 34637904994347) (lf 1117018061578109028) (lf 34637904994347) (lf 34637904994347)) (node (lf 1744981) (lf 806232304161914900) (lf 1744981) (lf 1744981)) (node (lf 132507124990128) (lf 8117459182130410602508) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10805813389) (lf 702645114081869848) (lf 9445723866517553774662) (lf 10805813389)) (node (lf 1466515) (lf 9372062967922403770396) (lf 1466515) (lf 1466515)) (node (lf 12839492374438441811996) (lf 1071950177184931882) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599019) (lf 108857557303310) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4764852231) (lf 141304224686305) (lf 6493992588950267789338) (lf 4764852231)) (node (lf 29140078370853) (lf 1135009370007896122) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980123805) (lf 9371954901322555981888) (lf 16980123805) (lf 16980123805)) (node (lf 130307497681061) (lf 8117288043145546956808) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 14161191059) (lf 3162411) (lf 9445624766435030515744) (lf 14161191059)) (node (lf 25841543503907) (lf 1116979578671136798) (lf 25841543503907) (lf 25841543503907)) (node (lf 127007083520135) (lf 1112473779751305228) (lf 127007083520135) (lf 127007083520135)) (node (lf 1135039063399366828) (lf 7305604284502109274124) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 101715631349909) (lf 3244397) (lf 1062942977796210730) (lf 101715631349909)) (node (lf 131404458746027) (lf 9150296712871999160344) (lf 131404458746027) (lf 131404458746027)) (node (lf 52232641372183) (lf 135800021450778) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056419) (lf 8191345237617185357836) (lf 2056419) (lf 2056419))) (node (node (lf 52228882915343) (lf 864776899690758172) (lf 1153051255569743952) (lf 52228882915343)) (node (lf 1515699) (lf 8412490009113151242280) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 990900781685899334) (lf 53332690001951) (lf 53332690001951)) (node (lf 16980599005) (lf 1062970465587003406) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 110510650499207) (lf 3318163) (lf 8707655920994969059354) (lf 110510650499207)) (node (lf 95119098552453) (lf 1026938372113596502) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341807) (lf 9150666034429723279432) (lf 4228341807) (lf 4228341807)) (node (lf 1108012517094375590) (lf 8117459179931387346952) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 83418980840616371656237060) (lf 3359031) (lf 8707863089876363362336) (lf 83418980840616371656237060)) (node (lf 26941055131661) (lf 783720902826508332) (lf 26941055131661) (lf 26941055131661)) (node (lf 5973286921) (lf 98415686647820) (lf 5973286921) (lf 5973286921)) (node (lf 132507191861423) (lf 8707583855704349605900) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 1270046982769172498) (lf 3219847) (lf 8117459201921619902512) (lf 1270046982769172498)) (node (lf 11216124826914795126824) (lf 8265042148516679974936) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53332287348761) (lf 98417028759584) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980582645) (lf 84668301131790) (lf 16980582645) (lf 16980582645))) (node (node (lf 35736342749209) (lf 963857191004717086) (lf 9445804952201567518828) (lf 35736342749209)) (node (lf 4362543157) (lf 8855337967672552390696) (lf 4362543157) (lf 4362543157)) (node (lf 9371954918371161194702) (lf 140749501890640) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 115457101795695841518534718) (lf 6051252713483388846100) (lf 115457101795695841518534718) (lf 115457101795695841518534718))))) (node (node (node (node (lf 1335431) (lf 70927023808577) (lf 8117360107336654782484) (lf 1335431)) (node (lf 88521223381137) (lf 864785695783780396) (lf 88521223381137) (lf 88521223381137)) (node (lf 1531963) (lf 8855337969871575646252) (lf 1531963) (lf 1531963)) (node (lf 53332555735073) (lf 6493884492663606050824) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 95117487743109) (lf 3326223) (lf 8781713113267584204826) (lf 95117487743109)) (node (lf 15503532199) (lf 1144050654123114616) (lf 15503532199) (lf 15503532199)) (node (lf 11806492703664705568800) (lf 8855473108646722584676) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8120770601) (lf 738667307118739468) (lf 8120770601) (lf 8120770601))) (node (node (lf 5838675991) (lf 3342663) (lf 999889283538616356) (lf 5838675991)) (node (lf 97318390243469) (lf 1117002668415320136) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096337) (lf 12013142030) (lf 7584096337) (lf 7584096337)) (node (lf 7584194609) (lf 8781415867995595816972) (lf 7584194609) (lf 7584194609))) (node (node (lf 88521223397517) (lf 102264246198330) (lf 990900775847329862) (lf 88521223397517)) (node (lf 8855301943827497320616) (lf 9150296715071022415900) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832853147) (lf 1062947929356861476) (lf 14832853147) (lf 14832853147)) (node (lf 8120901689) (lf 93463857414158) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 10000375941) (lf 141304359002361) (lf 8191345242015231868948) (lf 10000375941)) (node (lf 1335331) (lf 1080959577409585198) (lf 1335331) (lf 1335331)) (node (lf 16980123835) (lf 9150593962542034059310) (lf 16980123835) (lf 16980123835)) (node (lf 140752589668512) (lf 666607517547266056) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 792721505079361672) (lf 3178785) (lf 792721500716531744) (lf 792721505079361672)) (node (lf 97318121824393) (lf 864776900026302492) (lf 97318121824393) (lf 97318121824393)) (node (lf 15369674885) (lf 98415418146824) (lf 15369674885) (lf 15369674885)) (node (lf 68727060930605) (lf 7305577262904345001996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 48929945329673) (lf 3244381) (lf 7305703380186586021930) (lf 48929945329673)) (node (lf 61026184060943) (lf 1135039057157390448) (lf 61026184060943) (lf 61026184060943)) (node (lf 14832804051) (lf 98416223453204) (lf 14832804051) (lf 14832804051)) (node (lf 1007733) (lf 9445624755439914237964) (lf 1007733) (lf 1007733))) (node (node (lf 121506572181645) (lf 864774700667502616) (lf 122052099637328) (lf 121506572181645)) (node (lf 11363716797751741530148) (lf 8486285987109820284958) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139103053766869) (lf 98418102501424) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816731) (lf 1153030364848504846) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 13355901063) (lf 141303956119745) (lf 8117306067439661121562) (lf 13355901063)) (node (lf 88253503491431971867082756) (lf 1026926277485690944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16979959965) (lf 9298276011418640646208) (lf 16979959965) (lf 16979959965)) (node (lf 15906676901) (lf 8117306057544056471560) (lf 15906676901) (lf 15906676901))) (node (node (lf 7748434236364146507923) (lf 3326251) (lf 1062937480238071840) (lf 7748434236364146507923)) (node (lf 1342097980676988962) (lf 783718703803252776) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 1035945575462789254) (lf 1112479277309526028) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 69826438291503) (lf 8191048000041778364428) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 720660063086346376) (lf 3285391) (lf 999892582073565226) (lf 720660063086346376)) (node (lf 1071961176731410602) (lf 8264898033328603856920) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 122609976631495) (lf 999897533902471194) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859763) (lf 8707863078881247084556) (lf 1859763) (lf 1859763))) (node (node (lf 122606352326807) (lf 1026906486276390940) (lf 1153042459476590680) (lf 122606352326807)) (node (lf 2023609) (lf 8264925063722461151272) (lf 2023609) (lf 2023609)) (node (lf 1576312652513853470) (lf 1153057307581481030) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304224653533) (lf 1071986461069115406) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 110510650499205) (lf 3178761) (lf 84668301574170) (lf 110510650499205)) (node (lf 99517413499013) (lf 1080987065200279648) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523341855) (lf 8855401042256591503444) (lf 8523341855) (lf 8523341855)) (node (lf 6913040425) (lf 999873890375827464) (lf 6913040425) (lf 6913040425))) (node (node (lf 117110136283283) (lf 3522871) (lf 765702101975515172) (lf 117110136283283)) (node (lf 59926403964941) (lf 1116987275252531244) (lf 59926403964941) (lf 59926403964941)) (node (lf 1925327) (lf 1112510063635562508) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017710) (lf 6493992581253686394892) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8043618172539944263818) (lf 3441021) (lf 990888681219424304) (lf 8043618172539944263818)) (node (lf 132503030849709) (lf 8265096191712208519192) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332287332425) (lf 990890335050367008) (lf 53332287332425) (lf 53332287332425)) (node (lf 16980549861) (lf 765699900402040846) (lf 16980549861) (lf 16980549861))) (node (node (lf 53328528777241) (lf 1116979578335592478) (lf 53328528777241) (lf 53328528777241)) (node (lf 4362543129) (lf 9150548923247225389096) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918370892693662) (lf 129754385449048) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358887615) (lf 8117288049742616723476) (lf 141304358887615) (lf 141304358887615)))))) (node (node (node (node (node (lf 286725) (lf 9445881521099734106302) (lf 738671708655091732) (lf 286725)) (node (lf 10625756967207516225564) (lf 864783496760524840) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 12953526453) (lf 9150611973642008690728) (lf 12953526453) (lf 12953526453)) (node (lf 70925010329693) (lf 1062970470351863900) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 6198790635083801870468) (lf 3326217) (lf 1153006175592775706) (lf 6198790635083801870468)) (node (lf 8412490009117514285188) (lf 1080989264223535204) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819325103) (lf 8855446079352376918102) (lf 12819325103) (lf 12819325103)) (node (lf 8121016361) (lf 1062924286098604040) (lf 8121016361) (lf 8121016361))) (node (node (lf 117110136316053) (lf 3375425) (lf 7305703376888051138596) (lf 117110136316053)) (node (lf 97318390292645) (lf 1035923581471342638) (lf 97318390292645) (lf 97318390292645)) (node (lf 128657491869834) (lf 1071933684510515212) (lf 128657491869834) (lf 128657491869834)) (node (lf 1974385) (lf 8191093036038052151308) (lf 1974385) (lf 1974385))) (node (node (lf 18143888236557) (lf 3441023) (lf 990888681219489840) (lf 18143888236557)) (node (lf 132504104607919) (lf 8486511163792654336024) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769417) (lf 1071955128343183392) (lf 66526963769417) (lf 66526963769417)) (node (lf 16443416757) (lf 990879885126008846) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1089541) (lf 70926889590881) (lf 81369766690836) (lf 1089541)) (node (lf 123708011454621) (lf 1026915282369413164) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325083) (lf 9150593961442522431532) (lf 12819325083) (lf 12819325083)) (node (lf 70925010214945) (lf 8190984947447971807240) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 774704907479523466) (lf 3293461) (lf 738678305724858400) (lf 774704907479523466)) (node (lf 8486285992611741450374) (lf 783709907710230552) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691323553) (lf 9372063014101892137072) (lf 106115691323553) (lf 106115691323553)) (node (lf 16040960235) (lf 76971719639052) (lf 16040960235) (lf 16040960235))) (node (node (lf 14429659287) (lf 3293521) (lf 999889283538681892) (lf 14429659287)) (node (lf 11611185293) (lf 1026943870007279712) (lf 11611185293) (lf 11611185293)) (node (lf 14430150867) (lf 129749620252686) (lf 14430150867) (lf 14430150867)) (node (lf 7583965233) (lf 8117360102938608271372) (lf 7583965233) (lf 7583965233))) (node (node (lf 121506572230805) (lf 123154967126112) (lf 990900775847395398) (lf 121506572230805)) (node (lf 434227) (lf 8855337961075482624028) (lf 434227) (lf 434227)) (node (lf 16846119067) (lf 98417699848234) (lf 16846119067) (lf 16846119067)) (node (lf 136905708437688) (lf 891809487940616206) (lf 136905708437688) (lf 136905708437688)))) (node (node (node (lf 1351813) (lf 141304358969569) (lf 6493974574551758274586) (lf 1351813)) (node (lf 15235063971) (lf 1080962875944468532) (lf 15235063971) (lf 15235063971)) (node (lf 16980074669) (lf 9150620987438333214772) (lf 16980074669) (lf 16980074669)) (node (lf 15772475619) (lf 6493947543058389352456) (lf 15772475619) (lf 15772475619))) (node (node (lf 792721505079361672) (lf 3178789) (lf 8781442900588476366880) (lf 792721505079361672)) (node (lf 6789194545579406164104) (lf 756691608480841758) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630279) (lf 1062947927477813256) (lf 1630279) (lf 1630279)) (node (lf 132507057823917) (lf 8707529812508821061644) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 84628054252196339615170568) (lf 3318163) (lf 891806190077001770) (lf 84628054252196339615170568)) (node (lf 91277957943850287122169894) (lf 5829873772398985314328) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 134705007206549) (lf 1112518860265586708) (lf 134705007206549) (lf 134705007206549)) (node (lf 2007267) (lf 1071933684510752780) (lf 2007267) (lf 2007267))) (node (node (lf 18144022454287) (lf 1143997877564981272) (lf 1062970465587003472) (lf 18144022454287)) (node (lf 101716973625493) (lf 8855446048566051340318) (lf 101716973625493) (lf 101716973625493)) (node (lf 139103053717661) (lf 1062947930162167856) (lf 139103053717661) (lf 139103053717661)) (node (lf 14020102025499227619436) (lf 130849266335758) (lf 14020102025499227619436) (lf 14020102025499227619436)))) (node (node (node (lf 9740205143286557491204) (lf 9482770506746634698944) (lf 8707628899397204787226) (lf 9740205143286557491204)) (node (lf 95119098552483) (lf 1026930675532202056) (lf 95119098552483) (lf 95119098552483)) (node (lf 1135009372759752860) (lf 9150548940839411433544) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 7449927751) (lf 8707628889501600137224) (lf 7449927751) (lf 7449927751))) (node (node (lf 46731190542357) (lf 3260721) (lf 1062937480238137376) (lf 46731190542357)) (node (lf 6862972516324592599178) (lf 1008898685172187176) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120453641) (lf 891811141905858572) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648386740300070958) (lf 6272613637970259607564) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1269787) (lf 3252619) (lf 8707854088174666743850) (lf 1269787)) (node (lf 35737416622125) (lf 6420241640352802766872) (lf 35737416622125) (lf 35737416622125)) (node (lf 1108003719927611542) (lf 806234503990509600) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8121131109) (lf 9445804899425009385484) (lf 8121131109) (lf 8121131109))) (node (node (lf 999903581619609754) (lf 1144000076588236828) (lf 8707863122861712195676) (lf 999903581619609754)) (node (lf 1564823) (lf 9150395800859894513704) (lf 1564823) (lf 1564823)) (node (lf 123710025162911) (lf 122057803939920) (lf 123710025162911) (lf 123710025162911)) (node (lf 16980549853) (lf 7305604288900155785236) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1161947396767268868) (lf 2105473) (lf 765693305882492948) (lf 1161947396767268868)) (node (lf 88521357631633) (lf 1026913083346157608) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953526441) (lf 9372062974519473537064) (lf 12953526441) (lf 12953526441)) (node (lf 53332690018337) (lf 1071986465699643500) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 7379454317793767399558) (lf 3260685) (lf 1071941381092212762) (lf 7379454317793767399558)) (node (lf 1368103) (lf 1080990363735162982) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 9150666042126304673878) (lf 17114325167) (lf 17114325167)) (node (lf 7584129065) (lf 9445723832432693313544) (lf 7584129065) (lf 7584129065))) (node (node (lf 7822122132367603810436) (lf 3522881) (lf 8707655926492527198244) (lf 7822122132367603810436)) (node (lf 11611234469) (lf 1008911879311720512) (lf 11611234469) (lf 11611234469)) (node (lf 893021) (lf 1153019920293822476) (lf 893021) (lf 893021)) (node (lf 8657969263) (lf 6494019602851450667020) (lf 8657969263) (lf 8657969263))) (node (node (lf 51129237069837) (lf 83572548526104) (lf 8707854091473201627184) (lf 51129237069837)) (node (lf 106114751766673) (lf 8855464059666025971736) (lf 106114751766673) (lf 106114751766673)) (node (lf 103972048137830297584173128) (lf 98417297195044) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2040055) (lf 891802890870751246) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1409392645) (lf 70926889394241) (lf 1071938082557263892) (lf 1409392645)) (node (lf 123708011454609) (lf 1144008872681259052) (lf 123708011454609) (lf 123708011454609)) (node (lf 16845856923) (lf 9372062976718496792620) (lf 16845856923) (lf 16845856923)) (node (lf 141302345490653) (lf 693629111150690312) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 148437156880390) (lf 3490073) (lf 8781388857392947822624) (lf 148437156880390)) (node (lf 3288670245) (lf 1080947483117223960) (lf 3288670245) (lf 3288670245)) (node (lf 12953460897) (lf 1112466082901360648) (lf 12953460897) (lf 12953460897)) (node (lf 16040943843) (lf 1071933684510212108) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429708439) (lf 3539287) (lf 8191345250811324891172) (lf 14429708439)) (node (lf 8707655931444491223180) (lf 1144037460319125600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 130853897093134) (lf 14430134419) (lf 14430134419)) (node (lf 141303419363505) (lf 9445525676248111906828) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88521223348365) (lf 136349106659448) (lf 8191345269503022563398) (lf 88521223348365)) (node (lf 1482931) (lf 8855446047466539712540) (lf 1482931) (lf 1482931)) (node (lf 53332555767837) (lf 1112510065648828458) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615675) (lf 999895880608120846) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4764803079) (lf 141304224751857) (lf 8117288053041151606810) (lf 4764803079)) (node (lf 8338730055520019054755) (lf 1026922978950807610) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16980123829) (lf 8855446067257749012544) (lf 16980123829) (lf 16980123829)) (node (lf 1876069) (lf 8781343808202534502408) (lf 1876069) (lf 1876069))) (node (node (lf 1812127763) (lf 3309861) (lf 8191246169420499304480) (lf 1812127763)) (node (lf 828759099802173576) (lf 963857191340261406) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1468229559387742214) (lf 135799081385996) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1080994218402152620) (lf 6051225687487578062860) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 84122774184073) (lf 3228009) (lf 93464394596394) (lf 84122774184073)) (node (lf 131403519221927) (lf 7822131139562495524888) (lf 131403519221927) (lf 131403519221927)) (node (lf 48934106587207) (lf 806237802122788890) (lf 48934106587207) (lf 48934106587207)) (node (lf 2023651) (lf 1062926485121859596) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165839) (lf 783712106397941788) (lf 1071978764487606352) (lf 52229017165839)) (node (lf 9002839869819446395028) (lf 6420241649148895789096) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1135028616763703452) (lf 135802974240838) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 141304224768221) (lf 129749620555790) (lf 141304224768221) (lf 141304224768221)))) (node (node (node (lf 9740205152083657170948) (lf 3195139) (lf 792718202718519322) (lf 9740205152083657170948)) (node (lf 125905692565667) (lf 1026937272601968724) (lf 125905692565667) (lf 125905692565667)) (node (lf 4362592303) (lf 9150611991234194735176) (lf 4362592303) (lf 4362592303)) (node (lf 131407143297191) (lf 8707655911099364409352) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83418980732527781374738436) (lf 3424565) (lf 8707854082677108604960) (lf 83418980732527781374738436)) (node (lf 8633913991695749628042) (lf 1116985076229275688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 5973352521) (lf 76973800554508) (lf 5973352521) (lf 5973352521)) (node (lf 132507192058031) (lf 720652912099065868) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1270031589472165906) (lf 3506553) (lf 9445795908718429044778) (lf 1270031589472165906)) (node (lf 35737416605737) (lf 7084333434206809341976) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106603545) (lf 1112485875721568288) (lf 48934106603545) (lf 48934106603545)) (node (lf 8389566517) (lf 1062930883167813646) (lf 8389566517) (lf 8389566517))) (node (node (lf 18144022470681) (lf 810734803673841694) (lf 9445804943405474496604) (lf 18144022470681)) (node (lf 2023575) (lf 8265042157312772997160) (lf 2023575) (lf 2023575)) (node (lf 122610245099679) (lf 130849266335795) (lf 122610245099679) (lf 122610245099679)) (node (lf 70927023726687) (lf 8707556838504631844884) (lf 70927023726687) (lf 70927023726687))))) (node (node (node (node (lf 1335429) (lf 70927023841345) (lf 9445498659048394145812) (lf 1335429)) (node (lf 106113677910161) (lf 783720902490964012) (lf 106113677910161) (lf 106113677910161)) (node (lf 16711622825) (lf 8265006130714777223212) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313305) (lf 5903588682303826657288) (lf 70925010313305) (lf 70925010313305))) (node (node (lf 1400971) (lf 3244303) (lf 8781641055673546145818) (lf 1400971)) (node (lf 3154436131) (lf 1135039056821846128) (lf 3154436131) (lf 3154436131)) (node (lf 70922862469153) (lf 9372026976508780085344) (lf 70922862469153) (lf 70922862469153)) (node (lf 8121098313) (lf 666609712007069708) (lf 8121098313) (lf 8121098313))) (node (node (lf 7822230220957885309060) (lf 3227975) (lf 8707755005684329529380) (lf 7822230220957885309060)) (node (lf 15906218155) (lf 1144019868133081152) (lf 15906218155) (lf 15906218155)) (node (lf 16040714439) (lf 98417296834574) (lf 16040714439) (lf 16040714439)) (node (lf 62129856716849) (lf 8117333081340843999244) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 51129237020685) (lf 94567664803884) (lf 8781713125362212110384) (lf 51129237020685)) (node (lf 132503030800529) (lf 6420178592157042720796) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967087323) (lf 990890335318802468) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 1062939679260966926) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10000343173) (lf 70926084087873) (lf 1062930883168370708) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 900815592314437678) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 12953542837) (lf 8855301942174068244526) (lf 12953542837) (lf 12953542837)) (node (lf 140752589668572) (lf 1071931485486956552) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 97316510998665) (lf 3277083) (lf 8117333092335960277024) (lf 97316510998665)) (node (lf 89462576903014139050622984) (lf 756690508969213980) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 141300197630113) (lf 806234502379896840) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846250155) (lf 6051198665889813790732) (lf 16846250155) (lf 16846250155))) (node (node (lf 48929945346057) (lf 3277145) (lf 8781713118765142343716) (lf 48929945346057)) (node (lf 26941189349391) (lf 1080990364070707302) (lf 26941189349391) (lf 26941189349391)) (node (lf 64327672078421) (lf 1112477078823108628) (lf 64327672078421) (lf 64327672078421)) (node (lf 1153054011731837104) (lf 8191246158425383026700) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 121506840682637) (lf 711652313336627224) (lf 8707863110767084290118) (lf 121506840682637)) (node (lf 1482805) (lf 8855193846986918133790) (lf 1482805) (lf 1482805)) (node (lf 123709890978005) (lf 1071955129014272042) (lf 123709890978005) (lf 123709890978005)) (node (lf 16980599003) (lf 990900775847247886) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 10134560903) (lf 141304224555201) (lf 7305649328194964455450) (lf 10134560903)) (node (lf 55528357437477) (lf 954868683447631936) (lf 55528357437477) (lf 55528357437477)) (node (lf 12148121757) (lf 9150666030031676768320) (lf 12148121757) (lf 12148121757)) (node (lf 15369789605) (lf 8707583853505326350344) (lf 15369789605) (lf 15369789605))) (node (node (lf 10403111059) (lf 3195179) (lf 87966836457504) (lf 10403111059)) (node (lf 32438747504683) (lf 1134993977180651550) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035945575865450695) (lf 806232303625043980) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1957999) (lf 693631313797922828) (lf 1957999) (lf 1957999))) (node (node (lf 101715094446217) (lf 3211631) (lf 1071950177185169450) (lf 101715094446217)) (node (lf 855780697969082534) (lf 6346436649659320827928) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 103367511432038939215151126) (lf 84670382014490) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056403) (lf 8707854071681992327180) (lf 2056403) (lf 2056403))) (node (node (lf 88521357615255) (lf 900805696709787676) (lf 1153052355081388112) (lf 88521357615255)) (node (lf 1564857) (lf 8855211866882985787432) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 1112510067527876678) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224719085) (lf 1071977664975962126) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 92919001325703) (lf 3514795) (lf 8781442897289941483546) (lf 92919001325703)) (node (lf 125905692598437) (lf 1117010364661170262) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 9298239987019668127816) (lf 4228341791) (lf 4228341791)) (node (lf 1108016365720617126) (lf 8707754990291166740488) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 86321931657363) (lf 3408183) (lf 8781713116566119088160) (lf 86321931657363)) (node (lf 59926672416811) (lf 1008900884195442732) (lf 59926672416811) (lf 59926672416811)) (node (lf 13490512009) (lf 76973800620044) (lf 13490512009) (lf 13490512009)) (node (lf 140203773452495) (lf 8781370831999322030092) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 120409073885339) (lf 3375485) (lf 8191246178216592326704) (lf 120409073885339)) (node (lf 11216124835161333678124) (lf 8855337958876459368472) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 66526426882121) (lf 135800424103968) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 990876586591076366) (lf 16712114405) (lf 16712114405))) (node (node (lf 53328528793625) (lf 1008893187278503966) (lf 53328528793625) (lf 53328528793625)) (node (lf 3825639449) (lf 9150485872852442087464) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 140754065293392) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358985967) (lf 7305631310497920057364) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1204363) (lf 70927023743073) (lf 8191147083631627206676) (lf 1204363)) (node (lf 106113677893785) (lf 900814492802809900) (lf 106113677893785) (lf 106113677893785)) (node (lf 11584834533905444192282) (lf 9150485875051465343020) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 70925010313249) (lf 7305541231908302716936) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 95118293082253) (lf 3178773) (lf 6272631663363885400096) (lf 95118293082253)) (node (lf 11745419427) (lf 1144052853146370172) (lf 11745419427) (lf 11745419427)) (node (lf 11806492703664705503264) (lf 9150621013826612281444) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 13282196226605658701896) (lf 765688905285615628) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 5838725143) (lf 3178833) (lf 1062939679261327396) (lf 5838725143)) (node (lf 130304007577765) (lf 1035944472192270420) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192777) (lf 16576544782) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186193) (lf 9445498654650347634700) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10805813403) (lf 105562781081664) (lf 999907975236288582) (lf 10805813403)) (node (lf 8855234388183685070992) (lf 7895963154052764991516) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967070931) (lf 1112518861339328548) (lf 14967070931) (lf 14967070931)) (node (lf 113643749955258445950812216) (lf 93464394285070) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 11074117765) (lf 141304359002353) (lf 8707854076080038838292) (lf 11074117765)) (node (lf 2885984291) (lf 1116988374428614702) (lf 2885984291) (lf 2885984291)) (node (lf 12550840493) (lf 9150666020136072118318) (lf 12550840493) (lf 12550840493)) (node (lf 140752589652128) (lf 8117233999950018412552) (lf 140752589652128) (lf 140752589652128))) (node (node (lf 87970662154376) (lf 3211553) (lf 792721501253402656) (lf 87970662154376)) (node (lf 101716705222821) (lf 963856091828633628) (lf 101716705222821) (lf 101716705222821)) (node (lf 14228717700) (lf 74774777298952) (lf 14228717700) (lf 14228717700)) (node (lf 13429788193594314358828) (lf 666609716033650700) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 48930482233353) (lf 3162463) (lf 792726998274670634) (lf 48930482233353)) (node (lf 25841409253391) (lf 1144046256412147824) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510330785941) (lf 135799618797588) (lf 121510330785941) (lf 121510330785941)) (node (lf 958515) (lf 76971720179724) (lf 958515) (lf 958515))) (node (node (lf 14832345237) (lf 1008889888743620632) (lf 129749620555856) (lf 14832345237)) (node (lf 11363716797751741530132) (lf 8855247890182446678046) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 121510733455517) (lf 96765009854512) (lf 121510733455517) (lf 121510733455517)) (node (lf 17114816699) (lf 5906235406) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13356032135) (lf 141303419248833) (lf 8707601877799440515098) (lf 13356032135)) (node (lf 88255274414894044227608610) (lf 1080969473014235200) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864793395117523100) (lf 9372062987713613070400) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16443547813) (lf 8707601867903835865096) (lf 16443547813) (lf 16443547813))) (node (node (lf 1220629) (lf 3440943) (lf 1071944679627030560) (lf 1220629)) (node (lf 1342104577880973346) (lf 810740301567524904) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 1035945575865442438) (lf 806237801183264780) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1648386740367253606) (lf 8707556834106585333772) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 828750302635278484) (lf 3309935) (lf 1062942977796276266) (lf 828750302635278484)) (node (lf 1071961176731410598) (lf 8486258962213521129496) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631447) (lf 1062947928685772826) (lf 122609976631447) (lf 122609976631447)) (node (lf 1728691) (lf 8781650055176219508748) (lf 1728691) (lf 1728691))) (node (node (lf 122608365609119) (lf 1035913685531148316) (lf 1062971565098647640) (lf 122608365609119)) (node (lf 1564851) (lf 8412499016312405999656) (lf 1564851) (lf 1564851)) (node (lf 1576329145255452702) (lf 12013207632) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 17249050861) (lf 1153051255569743886) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 92919001391241) (lf 3211529) (lf 990876586591518746) (lf 92919001391241)) (node (lf 125906229502117) (lf 1117015862219309152) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953575611) (lf 9150548947436481200212) (lf 12953575611) (lf 12953575611)) (node (lf 8121098343) (lf 1062924286098538504) (lf 8121098343) (lf 8121098343))) (node (node (lf 86321931657349) (lf 3359035) (lf 765702102512386084) (lf 86321931657349)) (node (lf 26941055082509) (lf 810743600102408238) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695883) (lf 999897532962947084) (lf 1695883) (lf 1695883)) (node (lf 8855513644349823500462) (lf 7305649320498383061004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 8043618171440365453450) (lf 3539325) (lf 999895880608383024) (lf 8043618171440365453450)) (node (lf 106114751783081) (lf 9150539907251877609496) (lf 106114751783081) (lf 106114751783081)) (node (lf 66526963769429) (lf 1112510064977739808) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980549845) (lf 792721498568917006) (lf 16980549845) (lf 16980549845))) (node (node (lf 53330676293661) (lf 1134993976845107230) (lf 53330676293661) (lf 53330676293661)) (node (lf 8120705081) (lf 8855446054063609479208) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 130849266401331) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358756543) (lf 8707583860102396117012) (lf 141304358756543) (lf 141304358756543)))))) (node (node (node (node (node (lf 155655) (lf 9445881521099733975230) (lf 8117306064141126238228) (lf 155655)) (node (lf 10625756967207516225560) (lf 900812293779554344) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12416622761) (lf 8855473075661373751336) (lf 12416622761) (lf 12416622761)) (node (lf 53332690051105) (lf 1112518865097424988) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 7379382255801213173892) (lf 3178765) (lf 990876586591584282) (lf 7379382255801213173892)) (node (lf 8412526037914533249156) (lf 1117018061242564708) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819325087) (lf 9150593984532266614870) (lf 12819325087) (lf 12819325087)) (node (lf 6912811049) (lf 8191345235418162102280) (lf 6912811049) (lf 6912811049))) (node (node (lf 117110136348821) (lf 3408193) (lf 792723699739787300) (lf 117110136348821)) (node (lf 11879686315) (lf 1080959577745129518) (lf 11879686315) (lf 11879686315)) (node (lf 761937) (lf 1071955127001006092) (lf 761937) (lf 761937)) (node (lf 7584211053) (lf 8707601870102859120652) (lf 7584211053) (lf 7584211053))) (node (node (lf 51129505521691) (lf 3539327) (lf 1062946276331159600) (lf 51129505521691)) (node (lf 132503030849681) (lf 8855446045267516456984) (lf 132503030849681) (lf 132503030849681)) (node (lf 53332287234073) (lf 806237802793877540) (lf 53332287234073) (lf 53332287234073)) (node (lf 991351) (lf 1062937480237678606) (lf 991351) (lf 991351)))) (node (node (node (lf 872488965) (lf 70926889590849) (lf 990873288056635412) (lf 872488965)) (node (lf 106113677861009) (lf 1080958477897957420) (lf 106113677861009) (lf 106113677861009)) (node (lf 16845889723) (lf 9371954890327439704108) (lf 16845889723) (lf 16845889723)) (node (lf 106389051217826615441096736) (lf 8707493781512778776584) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 774704907278172292) (lf 3375385) (lf 8117306070738196004896) (lf 774704907278172292)) (node (lf 1384489) (lf 900803498022076440) (lf 1384489) (lf 1384489)) (node (lf 141300197744817) (lf 9372081028500401651824) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906726115) (lf 990868890009583628) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671546515) (lf 3342673) (lf 1062939679261392932) (lf 10671546515)) (node (lf 15906218149) (lf 1035951069262037088) (lf 15906218149) (lf 15906218149)) (node (lf 14698586323) (lf 129754385448974) (lf 14698586323) (lf 14698586323)) (node (lf 70926083956785) (lf 8191147079233580695564) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10537361549) (lf 125353990381668) (lf 999907975236354118) (lf 10537361549)) (node (lf 483379) (lf 8486466129995403804700) (lf 483379) (lf 483379)) (node (lf 9224371956933029675162) (lf 135801095192618) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 140754200477880) (lf 96762392346638) (lf 140754200477880) (lf 140754200477880)))) (node (node (node (lf 1105927) (lf 141304358904033) (lf 7305631313796454940698) (lf 1105927)) (node (lf 11476983971) (lf 1135006071473012788) (lf 11476983971) (lf 11476983971)) (node (lf 16980074653) (lf 9150666023434607001652) (lf 16980074653) (lf 16980074653)) (node (lf 15504007331) (lf 693629114774667272) (lf 15504007331) (lf 15504007331))) (node (node (lf 1204243) (lf 3195173) (lf 891800692518862880) (lf 1204243)) (node (lf 828759099802173604) (lf 774706006990356510) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1468229559387750471) (lf 1112518859460280328) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 139104396091565) (lf 8781316788803793485836) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84628054252200188107210760) (lf 3342687) (lf 891806190613872682) (lf 84628054252200188107210760)) (node (lf 97318524510375) (lf 7895909108658213191704) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443416725) (lf 1071938082557026324) (lf 16443416725) (lf 16443416725)) (node (lf 2007251) (lf 1152998479011381260) (lf 2007251) (lf 2007251))) (node (node (lf 52229017165851) (lf 711654512359882780) (lf 1071977664975962192) (lf 52229017165851)) (node (lf 12148056213) (lf 9150593953745941037086) (lf 12148056213) (lf 12148056213)) (node (lf 1135030266232520916) (lf 1112518862144634928) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 14020102025499227619420) (lf 140746078945294) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 9740205152082650513412) (lf 9482770504547611443392) (lf 9445498662346929029146) (lf 9740205152082650513412)) (node (lf 99517145063587) (lf 1080973871060746312) (lf 99517145063587) (lf 99517145063587)) (node (lf 1135012671294636188) (lf 8855446071655795523656) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6912794663) (lf 8781415865796572561416) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801155093) (lf 3309873) (lf 1071944679627096096) (lf 46732801155093)) (node (lf 8633859947400709554314) (lf 1026913083681701928) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5973286983) (lf 1112497969007476748) (lf 5973286983) (lf 5973286983)) (node (lf 140203907735787) (lf 6493974566855176880140) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 17044376608787) (lf 3408249) (lf 8781641064469639168042) (lf 17044376608787)) (node (lf 62125695688749) (lf 8486276976612030644248) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553853078) (lf 1112479278651703328) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121131093) (lf 81369229328398) (lf 8121131093) (lf 8121131093))) (node (node (lf 999903581619609750) (lf 756691608145297438) (lf 9445732885811436437596) (lf 999903581619609750)) (node (lf 2023615) (lf 7379535391378320605224) (lf 2023615) (lf 2023615)) (node (lf 140202833862863) (lf 135804584968272) (lf 140202833862863) (lf 140202833862863)) (node (lf 16980484317) (lf 693635711844433940) (lf 16980484317) (lf 16980484317))))) (node (node (node (node (lf 1106053) (lf 70927023841401) (lf 765693306419363860) (lf 1106053)) (node (lf 123705863954589) (lf 1080956278874701864) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953526425) (lf 8264925065921484406828) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329681) (lf 630578715562180616) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 7379454317793767399556) (lf 3293453) (lf 1153006175592841242) (lf 7379454317793767399556)) (node (lf 2751782947) (lf 1117019160754192486) (lf 2751782947) (lf 2751782947)) (node (lf 17114325151) (lf 9150621011627589025888) (lf 17114325151) (lf 17114325151)) (node (lf 8121000009) (lf 8707863076682223829000) (lf 8121000009) (lf 8121000009))) (node (node (lf 7822230220957885309074) (lf 3547567) (lf 891802891542118436) (lf 7822230220957885309074)) (node (lf 95119232770189) (lf 1080969473349779520) (lf 95119232770189) (lf 95119232770189)) (node (lf 761869) (lf 1153057303689166860) (lf 761869) (lf 761869)) (node (lf 7584211025) (lf 7305676342096147333132) (lf 7584211025) (lf 7584211025))) (node (node (lf 18143888187405) (lf 85771571781660) (lf 8781641067768174051376) (lf 18143888187405)) (node (lf 132503030833297) (lf 9150620972045170425880) (lf 132503030833297) (lf 132503030833297)) (node (lf 103971162662587912732344344) (lf 135800692539428) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2089207) (lf 90165322481678) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2483134469) (lf 70926621089889) (lf 1153002877057892372) (lf 2483134469)) (node (lf 7084274890716363292816) (lf 810743599766863918) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 105015911211163) (lf 7084360467899201519662) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025212065) (lf 74772159512584) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 148437157003279) (lf 3162395) (lf 6494019613846566944800) (lf 148437157003279)) (node (lf 3825541157) (lf 1116976280136253464) (lf 3825541157) (lf 3825541157)) (node (lf 17248559281) (lf 98415417606152) (lf 17248559281) (lf 17248559281)) (node (lf 16846282987) (lf 1152998479010840588) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642887) (lf 3178841) (lf 8707854084876131860516) (lf 14429642887)) (node (lf 1433647) (lf 1035953268285292644) (lf 1433647) (lf 1433647)) (node (lf 14698569875) (lf 140749501890574) (lf 14698569875) (lf 14698569875)) (node (lf 141303419347121) (lf 891789697402585100) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805813397) (lf 138548129915004) (lf 8707854103567829532742) (lf 10805813397)) (node (lf 1532083) (lf 9150666010240467468316) (lf 1532083) (lf 1532083)) (node (lf 68725987057693) (lf 1062947929759514666) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 1062946276330831886) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1543626759) (lf 141304224751841) (lf 8707583863400931000346) (lf 1543626759)) (node (lf 1351717) (lf 1080966174479351866) (lf 1351717) (lf 1351717)) (node (lf 12953428125) (lf 9150593972437638709312) (lf 12953428125) (lf 12953428125)) (node (lf 7315693605) (lf 9445426594857286320136) (lf 7315693605) (lf 7315693605))) (node (node (lf 10134659219) (lf 3375401) (lf 8707755003485306273824) (lf 10134659219)) (node (lf 828759099802157192) (lf 1008893187614048286) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 127007486189767) (lf 806225706555179020) (lf 127007486189767) (lf 127007486189767)) (node (lf 1135039063399415980) (lf 6272586616372495335436) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 88520954929289) (lf 3309929) (lf 990885382684540970) (lf 88520954929289)) (node (lf 131404458762415) (lf 7895918115857467949080) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232775721031) (lf 98416626106394) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023635) (lf 1071933684510818316) (lf 2023635) (lf 2023635))) (node (node (lf 17044242358287) (lf 810733704162213916) (lf 1153043558988234832) (lf 17044242358287)) (node (lf 466967) (lf 7379472340983537303592) (lf 466967) (lf 466967)) (node (lf 1135030266232471708) (lf 108863664357446) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 139105067180253) (lf 130849266401294) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 8117360110635189665818) (lf 84122371432583)) (node (lf 125906229436579) (lf 1117009265149542484) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592287) (lf 8855473093253559795784) (lf 4362592287) (lf 4362592287)) (node (lf 1108016365720846534) (lf 891787498379329544) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 83418980840616371656237074) (lf 3473717) (lf 8781641058972081029152) (lf 83418980840616371656237074)) (node (lf 1417261) (lf 1134999474738790440) (lf 1417261) (lf 1417261)) (node (lf 48933703852041) (lf 135799081926668) (lf 48933703852041) (lf 48933703852041)) (node (lf 140203907735759) (lf 8117288045344570212364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1270046982769180699) (lf 3539321) (lf 891809488611885104) (lf 1270046982769180699)) (node (lf 62126769446957) (lf 8264925054926368129048) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287348809) (lf 891811143248035872) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852564533) (lf 792718200033984526) (lf 7852564533) (lf 7852564533))) (node (node (lf 35736342749213) (lf 837756401438113822) (lf 8781713150650979549278) (lf 35736342749213)) (node (lf 9076653869361316282518) (lf 8412616109902717845544) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 130853897093200) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634747966) (lf 8781343814799604269076) (lf 115457138711704186634747966) (lf 115457138711704186634747966))))) (node (node (node (node (lf 1138823) (lf 70927023808625) (lf 7305703368091958116372) (lf 1138823)) (node (lf 123705863954577) (lf 810742500255236140) (lf 123705863954577) (lf 123705863954577)) (node (lf 16711622809) (lf 8265042159511796252716) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 6051162634893771505672) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1155085) (lf 3260687) (lf 9445723842328297963546) (lf 1155085)) (node (lf 11342766243) (lf 1144046256076603504) (lf 11342766243) (lf 11342766243)) (node (lf 11806208975238511067168) (lf 9298276029010826690656) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 8121098281) (lf 693631310173945868) (lf 8121098281) (lf 8121098281))) (node (node (lf 1237015) (lf 3260743) (lf 90165859713060) (lf 1237015)) (node (lf 130303739125901) (lf 1035937875122503752) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 98417699536910) (lf 16040845519) (lf 16040845519)) (node (lf 8657969261) (lf 8191120057635816423436) (lf 8657969261) (lf 8657969261))) (node (node (lf 85837127537679366701088780) (lf 95667176431662) (lf 9445795912016963928112) (lf 85837127537679366701088780)) (node (lf 132504104607889) (lf 7822131141761518780444) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853203) (lf 990882085961695268) (lf 14832853203) (lf 14832853203)) (node (lf 8121131097) (lf 1153011673150554126) (lf 8121131097) (lf 8121131097)))) (node (node (node (lf 11074084997) (lf 116061638510497148659695712) (lf 1071938082557329428) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 1008901983371526190) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953542829) (lf 8855337970971087274030) (lf 12953542829) (lf 12953542829)) (node (lf 123709958095008) (lf 6493920521460625080328) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 97317584773261) (lf 3326235) (lf 8707628902695739670560) (lf 97317584773261)) (node (lf 97318121824421) (lf 774704907478728732) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933327044768) (lf 806237800914829320) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1941613) (lf 6272559594774731063308) (lf 1941613) (lf 1941613))) (node (node (lf 18143619751945) (lf 3178845) (lf 9445795905419894161444) (lf 18143619751945)) (node (lf 61026184060971) (lf 1117019161089736806) (lf 61026184060971) (lf 61026184060971)) (node (lf 51133264076821) (lf 806234503185203220) (lf 51133264076821) (lf 51133264076821)) (node (lf 140753663541424) (lf 8707754992490189996044) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14832378013) (lf 756688309610414104) (lf 8781713137456840015942) (lf 14832378013)) (node (lf 64324987297813) (lf 8855211861385427648542) (lf 64324987297813) (lf 64324987297813)) (node (lf 139103322218715) (lf 1112497971423395888) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 1062958370958917646) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11208302727) (lf 141303956250849) (lf 738675006653104154) (lf 11208302727)) (node (lf 55528894308389) (lf 963875882702389312) (lf 55528894308389) (lf 55528894308389)) (node (lf 16980025517) (lf 9298239982621621616704) (lf 16980025517) (lf 16980025517)) (node (lf 16443613413) (lf 6272631650169745866760) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161207443) (lf 3244331) (lf 990879885126402080) (lf 14161207443)) (node (lf 32438747488291) (lf 1144001176435408926) (lf 32438747488291) (lf 32438747488291)) (node (lf 963883583378350214) (lf 1112477078286237708) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 69826572574823) (lf 693631314334793740) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 101715631349897) (lf 3244399) (lf 1153014971685797930) (lf 101715631349897)) (node (lf 8781505959783715651750) (lf 6420223625954293252120) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 103367511405016791359471638) (lf 990890334647713818) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056371) (lf 8781641047976964751372) (lf 2056371) (lf 2056371))) (node (node (lf 105014166282395) (lf 954848892238331932) (lf 999920069864292440) (lf 105014166282395)) (node (lf 1515687) (lf 9150359772062875484200) (lf 1515687) (lf 1515687)) (node (lf 69825364418591) (lf 1112511167039520838) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719069) (lf 1153042459476590606) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 891797393983979546) (lf 110511187370119)) (node (lf 125906229469349) (lf 1135024763170685014) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 9372026963314640552008) (lf 4228243487) (lf 4228243487)) (node (lf 7584145509) (lf 74772696924168) (lf 7584145509) (lf 7584145509))) (node (node (lf 117108257235091) (lf 3424567) (lf 6494019616045590200356) (lf 117108257235091)) (node (lf 24741897609229) (lf 1026915282704957484) (lf 24741897609229) (lf 24741897609229)) (node (lf 13490503816) (lf 135799081992204) (lf 13490503816) (lf 13490503816)) (node (lf 140203773452463) (lf 9445453618654073847820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6862900449933387776138) (lf 3391869) (lf 8707755012281399296048) (lf 6862900449933387776138)) (node (lf 11216124835161333661736) (lf 9150485864056349065240) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 48934106505241) (lf 98417028825120) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712114389) (lf 1062934181702746126) (lf 16712114389) (lf 16712114389))) (node (node (lf 53330676293663) (lf 1026907585788018718) (lf 53330676293663) (lf 53330676293663)) (node (lf 8120639541) (lf 8855392010868080934952) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 135804450734168) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358985951) (lf 720657309608706068) (lf 141304358985951) (lf 141304358985951))))) (node (node (node (node (lf 1335435) (lf 70927023743041) (lf 8707655917696434176020) (lf 1335435)) (node (lf 123705863938201) (lf 954857688331354156) (lf 123705863938201) (lf 123705863938201)) (node (lf 11585104751532957909034) (lf 8855392013067104190508) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 70925010280529) (lf 630578719991365640) (lf 70925010280529) (lf 70925010280529))) (node (node (lf 6346382602072256233604) (lf 3195157) (lf 6493992592248802672672) (lf 6346382602072256233604)) (node (lf 15503515811) (lf 702645114417414168) (lf 15503515811) (lf 15503515811)) (node (lf 96718788228421268019740704) (lf 9150666049822886068324) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 13282160192310947151912) (lf 792710503452491788) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 10268893331) (lf 3211601) (lf 1071946878650286116) (lf 10268893331)) (node (lf 11879686285) (lf 1008923973939626070) (lf 11879686285) (lf 11879686285)) (node (lf 1513271053890756680) (lf 12013207566) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926084186161) (lf 7305703363693911605260) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 121506840682651) (lf 109960827592776) (lf 1062958370958999622) (lf 121506840682651)) (node (lf 8855301943827497320592) (lf 8855193845887406506012) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846151899) (lf 1071946878650048548) (lf 16846151899) (lf 16846151899)) (node (lf 140754200477940) (lf 990885382684229646) (lf 140754200477940) (lf 140754200477940)))) (node (node (node (lf 1155205) (lf 141304359002337) (lf 8781641052375011262484) (lf 1155205)) (node (lf 2886000675) (lf 1135002772938129454) (lf 2886000675) (lf 2886000675)) (node (lf 12550840477) (lf 9298239972726016966702) (lf 12550840477) (lf 12550840477)) (node (lf 15504023779) (lf 8707529810309797806088) (lf 15504023779) (lf 15504023779))) (node (node (lf 96766755176584) (lf 3244321) (lf 8117360113933724549152) (lf 96766755176584)) (node (lf 97318121808009) (lf 1116978479159509020) (lf 97318121808009) (lf 97318121808009)) (node (lf 15302459524) (lf 135798813491208) (lf 15302459524) (lf 15302459524)) (node (lf 132507057873069) (lf 666609716570521612) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 84626873552489231146975240) (lf 3211615) (lf 792726998811541546) (lf 84626873552489231146975240)) (node (lf 61026049810447) (lf 1135043455203901560) (lf 61026049810447) (lf 61026049810447)) (node (lf 14295916693) (lf 98416223518740) (lf 14295916693) (lf 14295916693)) (node (lf 111830139851395718072385586) (lf 990868890010124300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832345229) (lf 1026904287253135384) (lf 130849266401360) (lf 14832345229)) (node (lf 93091568007182266614972436) (lf 7822284265248361283614) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 139103322218709) (lf 135801497845808) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 120952453726222) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 891803995751907463) (lf 9482770506747171700960) (lf 6494019610548032061466) (lf 891803995751907463)) (node (lf 88255274378863047984037892) (lf 1116998270033264704) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1135012671697354924) (lf 9372081002112122585152) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 1099008066820260004) (lf 8781388844198808289288) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 29138736029715) (lf 3178801) (lf 1153009474127659040) (lf 29138736029715)) (node (lf 96218878664867) (lf 864783497096069160) (lf 96218878664867) (lf 96218878664867)) (node (lf 1646665) (lf 1112482575844458508) (lf 1646665) (lf 1646665)) (node (lf 1648379043718676526) (lf 8781343810401557757964) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 828746454143238280) (lf 3342703) (lf 1071950177185234986) (lf 828746454143238280)) (node (lf 1071961176664260774) (lf 8855193843688383250456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 122609976533143) (lf 1112518860668239898) (lf 122609976533143) (lf 122609976533143)) (node (lf 9224480056518695862450) (lf 9445732841830971326476) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 855771900802187414) (lf 1080949681804935196) (lf 1153043558988234840) (lf 855771900802187414)) (node (lf 1466535) (lf 8486285992607378423848) (lf 1466535) (lf 1466535)) (node (lf 123710025195735) (lf 16576610384) (lf 123710025195735) (lf 123710025195735)) (node (lf 17249050845) (lf 5903651739295679725588) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 110511187435657) (lf 3227913) (lf 999883785980477466) (lf 110511187435657)) (node (lf 125906229436549) (lf 1135030260728823904) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953575599) (lf 9150593983432754987092) (lf 12953575599) (lf 12953575599)) (node (lf 7584145481) (lf 1071931485487497224) (lf 7584145481) (lf 7584145481))) (node (node (lf 99516339658901) (lf 3391803) (lf 8117333094534983532580) (lf 99516339658901)) (node (lf 59926672416805) (lf 864786795630952494) (lf 59926672416805) (lf 59926672416805)) (node (lf 1925339) (lf 1112511163147206668) (lf 1925339) (lf 1925339)) (node (lf 9372026984762365821102) (lf 738667310071709708) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 8043618172539877081226) (lf 3359103) (lf 1062946276331094064) (lf 8043618172539877081226)) (node (lf 97318524493969) (lf 8265105198911463276568) (lf 97318524493969) (lf 97318524493969)) (node (lf 53332287332377) (lf 1062947929088426016) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980549813) (lf 891800691847462926) (lf 16980549813) (lf 16980549813))) (node (node (lf 53330676293657) (lf 1144001176099864606) (lf 53330676293657) (lf 53330676293657)) (node (lf 3825541145) (lf 9150593959243499175976) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 130849870561368) (lf 1843297) (lf 1843297)) (node (lf 140204578824415) (lf 8781370836397368541204) (lf 140204578824415) (lf 140204578824415)))))))
set_option maxRecDepth 524288 in
private def p43025 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4cde0e9816ca3f706dc0de8091018226744c6840f23f60f9425b5335842e088c4e353338126048407f81df13321204139899ca65702449958f2ca663024405f532f81822642996c481096e0f640ef532b8a16460a994c12d264f14942b2532581220302991c48b06aa0fa40ef5321922a259444a531f81564c76003816ca58b0254962531b921a243c4be531983d6024c00f8011002e13f498b81e10be2123c0ef8b7d134a07fc4c65317932207dc4d25315932207cc4c653138122020405f531192d623b295ac7750eee4ad2987c0e7077923f64c088fca61b07dc4da530b83e607fc4fa4a3188d611b4518530985320d541ea82c6a60f122c1aa52fba5f628b2982c5c325d3263c9748990a607024c0488ef11d96074c74c5301845a26b297fc99d135a206c4d852fd89164b1a97dca1b103628a297cc29b0ce54bde45483bca5eb241c24b52a788fe0df27f7d2a7131d155e0c28fee8a470474291855686fb0a641be8354a5e71e343d052f18e4e1c7c38991d0a5df1e3491252c785320d52955c48d0de20a641af52278f1a489a53dc48d0df929769558a7b152620cc52e52aba5564b1c4178a58a58f20c44198a7aa4bb27644e9883313c12a0692e92c715014bb64ec882513c54a9e95d92a69427284c4138a04a5b3208c51348f189124b6243bc87711e10ef61d283bca5d71e3c3d88802a5d307bc4ce4edb93a620c44ef4e97812607840488ecb1db63a5c0e68990a5cb278c41389d2a577037404980912576024c04892e4a5cf4b240a252e5831e060c0c88ed8a5c7038c4f652e1a5c2209c4118a5ca5c32a544188a60952307ac0f992db13f90a4e04a828d05260a445488a3f0dd612341af4961935e209c4ce48d192c2234296fc09506f64b1296ec4b707ae0d5296dc0930bd6078296cc09501264b5e1d787bd08654b567728f15030e3b3a969c9e31046277a4f9c11b023227ca53bc11b023229dc95289fc9503298c4198a80a5a324244b4c96b12d14b3e9678a81101e29fa967c82510322a72966c095070a4b12965c1f513e14b2643a896ca58f206440d8a58a58b1bc41ac52c38d8a0a1a960c44d08ae286c4198a22a57f4afc53f882714b14afe412883314c107965118825145507860f083e503c94aee95d81952553062c76552a78126024495392a8a54b123c95252bd90ee2432954c09301224af2953d2a725514af69538feaa577024c0488eef1ff6062482648ab92d622aa952c093025a4a9295cc78d0ef2102c3d052b78eea1ddc26148a991d622a295ac01109854ace31f8672a4370f4490d8496a563241c475c97911d523ce3de880690f321e447983d0a55f0a8437686749fbf064c7ef52ad8f060f32955ca5f106a29f2954cfdf03263ac2953c8ad1d66061c76048ad831a06147fd487590ea22b2952c5f103d14a8e1d7878f0f7a1d7a50bca1704aa094c5214a17944a095c50b43cd875a0f32950c01f00220a1c22b8284a5370254048929b253f4a748a183031e194a7617b82f91e512a6e54c8a9b102a297a20fc3a7083d4a6e04a809121ef443477d82fb21ed4a664168a98a52f1ec4402529586060bdc7325293812a024470b8e5705f639721adc011097d0d661ac83e306b54a46355928ca51f06c411c528d812a090c173528b88264a26092815e9147256c45152878b3605e2942c793024a14942b152838f1a1dd492d52818ea6197a93cc78d24f149fe236849f07a2486e90d8904a4ab1e3492a527d8f220a7c323867082c71d0c3aa854882b7058c1ec815aa4f71f6c43485c724f310543bb87a4a4ef314c64a8831193149d6209816107d20b2a939c3d507c60b2a938cc5519462054652526f8362150c2e44c27836a00fc0504c15982a206c613526d88260b32935c1ad24d3024401d80a0929f05840ee83ee90e721cc4a740a381220ca401e80a28ab31e2c2ac5267807606ec050526588221e9a931c03f097d497e3c6925ea4c3024401f80a2a4bf10543d3525d953629f44108a5e859f0a6c33a42c985920f5c167525b882a1e925bec121023e17d4280802296f72dec5be8b830ad22e2292cc7770f3d495e20b87a6a4ab105c3d24b7b96f22dfc2b58b7a96f315c42be8b78a4a70a8431f8670a4a31dd43cf524f89d648aa926c0910145492e4b888d291ab0d2c37e486f90de235416d52498636028a923c1c5248b014c0555243867e02b2920c02b0562019a46cc87311b148fe0a8810a919b2514466523d8b3a1d7a91dd20b05b548e64b988d4a46f0124056523580a648ce19d80aca463484c462522f815a482e90588d4a45b1684282522b809a019a914c33705b5489e20a92258ee61e8a911c413058d24464b88910a443019c90fc8c712e621f290ec3d111d2486e4c088f2a4330afc044521780a602b207ec48f0f6203f290ac887242725c44485211829e0fba907c971115d02a6054920d9162482e4b988929193259446452098b561dac3e352078c56242c4a4c94b1291481623583a705aa107a901c5230aa903f63c785eb107e201a07ac0f501fa008a900c5170e0147fe3c8829b07dd10761d382d5083909e61348279004547f620981250aca47d40af851300b2020c26c51fb881e08740ae51f988de07dc24f467b8cf632843468c088cf719dc33d8c0aa3ef0a6c33851f5824a158a139c3f30931099613282730045) (q (ReplayFast.packedGroup 6 0x20944d24fada5da27824ccc78d24c925d60e98990909f0d644f5447b89620df628184fd012a213c992837d12ea217423d835908fe0d5415086f888f707b47be8095215e140c27e86ff08f525d699281ed012a42bc049904526564cb496e8975096e11f44c88997133605a416a898f089e26524bac84f264a0df4208935b135d0df6478848325b60df44c8484f812203040f68f7d0126411442781d321822664478848306fb07b404a90af012641140488ee7003e00444cd8169131e113c225899505aa0bdc4cb909f06fa0a02427c1ed1efa0254857809313220784996930513321fe423dc997067e43120f6c47b23f626bc0f68453109d07b60f691fb109e07ac98c89751f5a213c0f5884113324cfa98ccfad08f6140499d89e29f5b47ec23d89af03da47ec42781eb10aa25d6996899083e327a416a89ee83db47ec427847b03d6004400e8fad26464c640f881ed12ea26bc4d2898d0c5a16fc20784b7089a0f94089815ca64747ec427847b08a626ba98cd1fb131d4c364e689cb05aa27428fdc1eb2649266628084fd0bf24b2c2f9484f88f607ac048884f018226ba4a8c97312a1213e8fd81eb13324d4c427930b012203040f580930a02078427e85f3025a077c24384690ba24d4c4d2899d1362266c0fe81ff0f121ebc4c7898d0fe205744c392bd26654c2e40692ef1501213e0f58091018211ec4d7930b1332024c0f581e10bca4c149a991fb0a0613f4986932b10a6213c37f89ad131a268c4cb85791f514c3640692ef25fd4c2e8fd89b1133207ac049812103be121c4cd87af0f1211ec4d7846907ce07842e8935302ba4c2c99587f10c5a25fc4ba8981131e2414999530b901a489497f5305812602549914999a3f611ec4cc930d26164c14530530ba65611ec0f5850109fa4c2c7d685fd26324c944d8531983d6206c9928793262a26b491289aea61707ac4ff89fd103627ec3c6922526154c364cc932b23f6140427e85f91f5a27d44f8882113fd26668fd850109fa26642fc933e933307ac048935513324c3298bd13f05f6461a4ccc80d08f607ac049809101824cfc99792e9135e18b423781c1109e037408080ff135a26844cc83fd0ece4d0a986c1eb261702440609314a3f711ec0f5809123f64b6c06089af107e4c128fdc1eb012203048fd530583d6024406093050c79489620b92249f53025489f8fa9067e4622965c093090204b40ef4a5993b2204c4f249bda596296498589bca5974b2c98689baa59707fc96551fba6322672424c483109212da23dc47b03d6024406089a523f64cf498b934b13194c5e99f933d23f611ec0f59349262d4cfe0f5809303c24cfa9a5c09103d60304049809503ea4cbc24081df089e10e41f4812d132a266c1aa89a3132e15cc16a913ea693103c5be810102b94cf604881eb018211ec3e18501131e4cee2e5897496fb007c008801709fa04945be531788f602440f580c1134a1f0c28085c7134216ac8c2862122f547ee23d809103d603044d2899d105a4c6498b81ff03fa4d4c4c6898f02424d240ae447b83d6024499d9355269611ec99d81eb267a12dc23e935926ba18f496e8091012a47ec06089971336263c227844b037a17044ca899913420b54073900aa6bb07ac04881ed018226329acc50108f607ac99e84b709060f9c1f2932b0f8602440ae9359030225d42e6854501821e8c9adc9ad101e26c29acc47b03d604cc99d863d23f702448fd80c1131d4d5e32d86d0a67b11ec995840d080a104420783f103d64b749a58fad267a0244060863d135a264c4cb898d13321e1c407829108ee07b408c83a513620f444c785e311f217044d1894b134215e44959202a6974d5c99752dd812a11fc96e447ba67607ac048847b26a925d6049809126963b440c9906e88f7216c42e884b101a4d5c0f5809101824cbc4d889ab135a4cf43c4847b0f561d8c3f8897f130626044bc897511fe1f1c3e286bb132a113c21b898f1336061c210c3a708414d5e99d81eb0a06024c04884fd012a4b6c0f085e526ae03044d889a3133a120442e885b03be26ac4d683e902420d544c689970dfe15e436c9188a6af07ac9a992db26764cac9968a63101e1e9c52f5355818226723d3c78d0f4d4d4e049934187b20f540ef532d81264cb299dc1eb01224cec995881526824b6c06089b0a6834d0499753518ef249529a7d34d101a024404a88f1108e21144f789f913f61eb41fe876309322434487897d0f8a1a5c34486b70d76279c4fb89e904ea0cb29a6c46b08e227bc47889fea67720349a0933b03d6024c04880c1265e4b6c0f085d113621e243d5934d08e21fc44c6897f07f626044828498a69b26c43d58789012607ac0f085d1012204840ef83d508d2121c0ae899b26921fc41d3898f130625e447f8421269706140c38f24a693024c09081df08d207842e889b126661e243d587f1268f24149a2c98112fd4d0699d849103d6024c04881c308de4d0440680c1262a4ba40e080dd01fe04044cc89a107e61dc49a1c3bd256212629a0d33b03d618f299dc1eb01224cec9a0862d01824cac98a8815104e26c44d6878f24ad4d0699d933f9f5a4cbe0f58091265d3eb6049933d20e207147d6533d8126071c0e68f6ea67707ac049809125b6078431680c1265620544d852598f1a496299cd2bf14bd1e863c684150f41) (ReplayFast.packedGroup 6 0x4d2a9d8c6650d39309e04880b7184d4ebe28b85950c5e17d29d6c029027601929d5c01901094ea604881b500660282442c9031109023e0488c26811b0234007808ea7430254358834b05cd4e2609e861704110a2e02693a085070a2c00a8282969704dc5a5490f8b2e1d7a457c8af12e222ec10248fb87a2243c47d48b192e622c2460d38911814dc63599370a74f0acc03553a590fa22264b98888a74709d416453a1827a13a4032539f808a12fa9aec09526b94e763dd87a2a73704f40324b0d962a2c3440c8b10a64f1e4c99345658f2615929ccc5250ebd4e5e32686a2a72b0acc92753938d621bfa9c8c03b03420344089538f8242122c0ef538d80360a129c5c01b05014e264ad8880913f21f443fc973113d01b64b2887f00d701b4000806aa70f150429d9374a70b123c3d153838a764dda994c793265122864b288a0925325ac49453818d6614129bfc6b30ebd4df61258022a6f722bc4b888ba939f16544e75379924e230e48188c2a6ef14149bac6af0d5a1d7a9b9c0930a094dc612582eca5c318c4970536f900217e29b6c7f90dfd4dae048803d061e029a9b4c6b1061e4a329b3c24305014d962a1810ca6c7238c1b9536182a2021a9afc95b1181234e469897111bd24e64b98938a6bb1ac4282535b8b2a1fe431685f8a6b31ac4946535581260344943534f8d620bb29a5c1b501414d261bb934391ce249299fc7930f1e17f299ec7930f1e17ca99dc3df0eb619c299cc1b7047122d64ad88b4a5c31fe42fc52cf8072022a8f3c05909ea13627bec30d153b090c1424a9b86320e62254c4a909660fba523c3b30762008a4ffc9ff0c26188487549ffa3ae186c87149ef9ea6184c7a549ed90d21bc443148e7928a239a4c0c98113da182430991e693db26048e48601239d2606305861f0c2a470a14bd1ff07de136426d829709fa144c011852d0ac525fe021854309792436355850491e70224043841302b923b601c84be8bf7104c0b045f78bf613e42fb484f89f613fc2fa46ef8f761e3c42385e110051b9e37786e70a09201e09485628f4b1e3c24488f28f471e3c40344a18f561e2440886d90fdd11ee0db81af0a910df611281ed0a020244008801d03020df4523847b0786118408588f102a6055420b92cf26a602ec53085cb26562a744c8447b844a07b404a847b0f46203425087a513e227f49a689fb093a24144c0897f11da215c9a789f913fe1e243d587ef0daa1b6442748ed844a11ec3d281ed13fa291c1be81810a0202442e589f5259e16bc1198f251f56461409981511cd6009c448c049015622444b8887b09e601923d2c4a10f4611ec523837d0302089428084fd02d22a742e587a50bf22a6a3d2c78f11e2118452883cb0f4912863d1847b06fa08943ca890d094227c40b48a9d11da2922486c7a308f60df411289fd02d22a7452988ed91e2218a250c7a3101a07b41fe84a1121a243c4be890912d623b43ca847b148e03741be82250ec60ef44f788f110c62a744f689ff078e10f43d589e90f8a1adc94d4a9d83da024454e8f7d259e074c31690c0953b18c43198a9b953606347d581d323152a6e0488e9f03a63c9a4f7c7a3101a11ec523837d030208940f68091012a118c23083c7065a1adc3e587c50b5206342d787ad259e3a7c52589ef03a618c479347a388f60df4112932b0f4640740b48a6111e22924531ca53104e2942530ca9b153a29844078a628f47291c0c08011003a1e343d183cb0eee044a54ec81b104e2a7254cd2e114be2a644158a92a66714fc3af49a3931a268c2bc89ac88f70df423d933301223c942838f20a6670634285917aa65f1e343d2532381564c6603292ed912225c443d5053a0a64a6295fc33f132d4a6699c92bf253229f2967cee7031a42fa23dca47030208940f685010122172c2e68545259e18bc31685eb1ada4cac060847aa59f14040c085cd148e15142e581c3044a024c0f08633042e4cac96781e907ce123c23d52cfa65608941f687a320a5291e1be8181044a07b42808091148e3b9c6718e9f1d72062c79285cb0b9a18bc3198f272656074c9679052a5c70f641ea81e8a59f024c3bb87a307b20f5420581e9082e4b8a829d01d042e41164b089aca03b27c44fe882713f5291e1be81890a1640624e7c62f0b9511ee3d192fe86fb02440499318844b0df4112822d0a0208842e582270022007425884ab265611ec4ec89e325da26cc4f092f30eee1de408689d7139e16ac073901a88f711ec1be84b12656089411685010442172c10a82270126291c80e86150b5e27f4529816920d9407604980910022025400e8f2520de45040c4901b02160f1c224910b05ee296650c816913d1291e04980910022025400e89f5149605a482f8ed120de06547f1810b078e112482982f7144511ee1be84b12656128c2558225045a140411085cb042a089c049801109fa025400e83af11e210cc21a85f9259e1d2c3a1810b08f6296453f89e31386291c30280e3203929669958a590b5e1e8c53e447b812602447d58f2520de462c80d81d30312271a112c37d0126025423d932b135e41141128219131e264425584a32646266c1d788f1086626c43a58743101e1e8c4d65323812602440b493199da2142c83552e3a5c626d20f8c1f113d5499604a92a6a15f259443f5045935e11ec9958999135a))) (q (ReplayFast.packedGroup 6 0x714a06d40d02d9534600d8286a99f4dd4916492d91f624b2a5ac5372969533619f94712997482c05754c9839a1834a63d4b7298b080ca61d35f112d530601b808701160afc06054bf80ba0fbaa5ec0bd02b62a7aa5dc1c5015552e606580eca96f073405554b5827203b2a59c243060a0a123f0c33f015d15163f085450b9952c6352922d812648b2a57c0930a261412a56c24b0c9552aea31875ea953196ca1754a78cb64d6aa52c2b1249d4dce352851726e5528e27a80430a860434089812108120582a50c13d293f0124032549d826e0192a4dc2e705d60a64a4cc48506b9525e01f80a6a92b0cd40565493806602cc05040df847a0bc412d80df10e15246194803d014d523e35293c2a91b13e4a2b548b816e0c8c0525489914222caa43c40b25e552062a79480868f0d1c173548583a602ba4bbc10b0f0a043214bc29712ed520e31985caa9031994263547f8d5251f6353875ea8f7032c0c49336a8f3070c94354778e5e1f6c367547589960cbc33086fca8e712441bb547185ee4fa2a37c0930b361412a36c8e706e551ae2a784c8a7d308f49f45469921e1d7c3548504a8cf1b3436887db0e6d51969f692ed00c5518e0698530a8c302fc1648ae0a8bf0084142545d8cb64e7aa2dc4cb022b4c8490b410f822a004c08754598d560c2c17354578ca2195c25c890f0b9a1b063608504a8ab168c3af54538312502aa17c6a5063a50baa28c1d30155513e022865b276d513649f85daa83700e4a0d544b93160212a24c7db0d95200627a865b11d90a5e39585150d4a02e402c803909ea506c25e808909ae055c0a79285052e20041a786fe92ef02e402c803909ea506c47684bd0112054432882bb0ce225daa0cc3352872224c444923928320262a23c86b288b221c04c5443816e51061919260a87f011432d84c2a42b485404c543d89121ef4405543b8c7e19c2a1cc335242d50de19f9236a86b13ec36654338a4a158aa18c6a5285f1cac366542d816e4982908c157242150ae12182ea92ef25dc26d54298bb6509e4a1891682eb05d42d185a505d6092c3af54258cae1b443be84c284ab1a8412a869ca84716542898970a843244443d541f8da21714261541d8076044aa0dc4f500b2021aa0cc00505b5505e3fc85f2a82b032c0c5816ca8270fbca08c1270256008aa07d2130155503645a88970155502e065816ca813224c0555407a47602c2a02c8c704bd500e11e82daa8030c249d042d785ae02b2916c51724594ffe25e93fd8f02197a078c03104c603c4326853309854fee02c8022a7f3032c9fb832f015a224c458800d27a608ec20d82eaa7ef0b9c174823b083621c44598170a7eb21ec48884c8a7e704cc07653f1a76602129f7c03f01414fb60249232846f12d405c8236a7d706649b753e9867e0b6a9f3c49b11fe241a266c7030bee19842a584cca7cb090401153e3896a1cb41d053e18086130a9efc6690c9549260cc9248a7bb195432e875ea7b7002c12f53d98ff221929ebc14f13154f1e02093c6a7ab00e402c84f501114f4e0658170a7a3199426553cf89964f3636f93bd92ba24629c0c037057e02129b7c0d102f14d6e021854309854b8602480aa8297052c0a983eea53b145426b524981a20432901c5970b3219543af51fd83a64cdc00380aa96f30024058498b85760b0c1f74989812a01649de4979852a0a3c1b9494f8242253a4bbc52523f925ce40692f292e30254486496b8a2e4b823c5c51726dd148e3c5852292cb0bc494e48ad831222b24b1c0912491256e2c48b788aab1e2c2aa47f38f16480a3cec7870f391fc63c487f08fdf1e243f944738f121fba1dcc3a507710eee1d283ba877f0e941df427388d609ca20ec4730839252e04a93809207145c9ad48f592d623d246dc90311b522de48188b69137240c44d400d92e60032463c973118d24ae4a5892a929b25e44bb48ff92f223fa4a2c945131524f64ad8988926b256c49a487192ca21c2499c965129924564b2893291f3259448a486b92e221aa47bc97112791cfe4b1873e87a323e41e848f591ee0f42436c8f507a10036436800c90e321c4006486b90d600329e5c09303c148963c69224a6e321644cc44a188f21282989c39526254be63c892f8900f14b440352978f1e4a5a957c791255d4ace3c892b2a50f024c94352578f1a495a928c78d24a1496e3c6925aa4a71e4492942cf8f220b3a0bdc09302f505de049817682fb024c0be417f812605fa175c09505d50b9604a82e490071e3c4014433875e10ca405c78f101520163c7880485d3025417442ed812a0bb2173c09505cd05e60498178814b024405240a78122029a04fc091013d1e7e3c6879e90131e3c40440db8766036a339c7910ce519be3c8866ea3ef1e448fb46718f2219c233ac7910ce909361d8824c8143024405051f58f2647d22b0c7930ac1158e3c985628acf1e4c2b3533b812a4dc23a8c75126754d36237934ca5230c4494852678122499a4a1c95b12854f26182928ca78f0fbc0a983c502154f1602285410cba130a9e1c5150a094f063f68ca4921f166448753bf8f322ce29dec0370486008a9ddc2c30576075c0ea83eea77313e42e4495d928a25729dbc4f7097d4ed63f686e0a75705449d553b380aa4eca9d4c0b327514ece02b83eea7574eac086534f812a4d3a9a5c091016e) (q (ReplayFast.packedGroup 6 0x4a40114b89962e2b843428b1a97070ec4125890e96f7049c5bd4b7787aa4cba171c5091e990b7e33484dc8257514c0c488b5111a0262093c4ff09f21e443c7870282131e141e6409babce166c2ca850101360424093848705c650440f441278212026caf38b770b361654280960903d20fb4095812716f60b7c011410981360424af34b778fae15042e741098b36165428084b10fbe119c23185cf075a1e1424381e907da04ac093937d121d026e2ca859b2bce4b8c00a8b77274212c43ef84670472173c08487850136582c1e64b77860e2dda5bfc777265d2dde5bb803f007202fa5bbc4b104712dce2458487269d2dc63d595b10f8e15de4a689828adf15bc2bb8b7116e615c45bb4b718af215cc63445778ade31845b8858918c915be2b7857716fe16145c145778b16161c643456f8ade15d42bb8b88ac1700dc05f560987ce122c5bd560786d20a4493f409ba6d6026c1e68466ac0b21a4432932f0ff60f640f456038a163c7ab00c053016157fe9b5900897df182428f46938d262fbaafec2b3055a3972afdc4ff0e521b2aafcc76d077a1f2c43b897c8d2b1a5c3408c708cff19fc34a86991811373e6e784e309ce37726e7cdcb09da373aafbc7910f1e1be2afacfd90c123f32af9c02b2be3012403355ef89fe029c00a82eaabdb142c7e14e718082042a63fc50107c2017c5234c7d98fa31fc27384eb1ced31fe63e919909e639ba63ec4e309e213b47384c79a90a31b6906933696f74d3c99d83b1121d1bde37b86ed10bd256e5bd895b18da15cc2b68c7e98db31f42bf8c8692b7160c4ad857918f131ae285851123791a4e63586930d321a2c602469398d6302c3498c9e98d71a5434d868f18052fbe5f78c6d18d61a446394c6d8d1a1a5c6364bef97e62fd43448beeabd73c9c2a78f22abd3070c2fa55e7896208caa9bc05309952de617a833506ea238446f923924262de4a9b55e5810e022414c9222aa3700cca8d55e38fda1772af0c1bf063e0292aefc41305955776256839eabb7067c94355d98a9e575e02984c8abab00fc25e55d38d560baaae8c54f1281573e0aa83c30215512e05c944aab9b05f4ae5c02105d5572602684c8ab8f04dc0c180cb01da22749099500814300cc05055c581a2570e214817cab83202440183d50e864bcaad5c2a10ce125be2d0817a853b008c523829d07dd25b60fb857d0ece56ac4b6896f12924af4315871523f156fe08c81f5028d1ed63d987b50a0911e623c8472ab7b003c00d8288ab7706d42e455b9a50649e426055b790ce21943b9925aab6b1ec441f87e8ab671ebc210476b8ed616c43e355b18f5611ca987c76b07f64c3a964c83d091a1bc494b473d8ece160c0a192c90f390aa63c3879d028e1cf41548878ab5f2054238849aab5b11bc24d55ab8afa1e72ad4c0e702854b4641383fd0f3a4b4424d55a78d4a1b3aad2c7b10f45568e2ca95a18a2e1412a06c0532819567e1849260a7ef032c9fb559d8cca566a900c7f92401566e34f88731231566618d80a69017123c4054963807a258aacbc4fb109e17cc2478804aa4354849b7559589fe1b32ac9c19f2b23166c2e4558f865e485aac6c62d282d562e01d81bb014d5276014949ca667151c99955898b4206849b75587836a522aac2c59b02f9505e28b9416a81f503c43d5583833207649b7547d8da61b343d9947cab03067cac04569899215a42b980ecab03076411a557f8b8e55f635486a70a8255ee29d875eaaf308f40065577827603b2abac89b124d49ae05b926aaae7032ca045571910a249aab7c5312a1d55b63ed85c6a9b7196ca6d556b847a097aab4c8f91241559ea319374aacb25dc3af556386e602bcab0d21311bd557e321863f0046136c26c8513100d557631685caaab7144c94255598a261362aabc019011555562d081e6aaa709f408755518d4a1bfaaa7c4bd09ae14ec2b1554d89ee498aaa5c97b0f89552690f825e851713a414555478b3e1ad42824b5585562d52aa2c59f0b3a543aaa1c59f0a0955060538323018554fe30681cd00a6153c2ed89472a7b226ca5b54fd827a53f2a77c03b12fe150c0dd94ef24cd54ee28a9376aa730cec05742d9866a0b62a9bc2f505b554d6358922caa670cd416d55318352028291dc23d066a48eca1c552f867e485aa96c1c500a6032ca06552b912622c40b6406580ca03b2a94c5cb0b921df43d9875e80cb001c03255278196537aa92c7bd09122012a91c1c302d95486243817caa3f0cfca8ed22f27d1546e05a951986464932a8bc5250a9123064608202a98f073430394c6aa2b1414a89c5a50b46543aa88c3092499543e32886570ebd543619f823d05f248ec90b550b809a00a427593d128425272a84c0290092527443d921329755136458944c8ad315ec2b484c8aa0f06a4a82c0c327dd540e27b84bcaa03071497054ffa98602baa7ec049299153ee33286dea9f31934a7bc7c30d7953d62a78c62a9e723e4459540980a607140069408a9e313d44bf54ef80fe0432a76c77b0cbd25060c281c70bb624fc4a088b111f205b400384c8a9d714f4a3f54e984860c4414254e78a5a1592a72c1a527eb03440be428b851601342a793f4a9c7034c2ad853084df09bc01154e184820fbaa6fc1c702d9537693e84dca9b70c7414154d9a8fe1412a6bc1c502da53569bd8202a9a7) (ReplayFast.packedGroup 6 0x87c22a899d132a265c2fc836f258a5b92b71c501012202544c789cd139e084411483591e9227644b586191ea14c36b7081eb01220254a298f132dae102425696e3261a5bac21e831908aa0f343bc87830ec95bae04880951e264c34b6c96eb043610fc4cb82d513355bae04880931dae140427e898f08c6084411488f1138e17e40e98f4aa61b1164220845726195b8eb7096d70122514c79e80931dae3afc06584090a0213f41978c791e965bacb718459131e084411480b9251217d2b75c37908aa263ab71c0912db25b8cb728387131e5ba60db96e78a0e3d22b72c9df043626aab71c5030a02024438286cf1e9a1c7435d87091ea2278c4d78f4f041a25aab70c0910126514c76b80951e263afcb6b84090a0605747768121030607144c889c70182116421f845513fa27a40f8838713f21b3c35d8f4ca8a7024ca2996df8a1641eab6ec7e70d9d41169799044adb702e40af5453812a0ed409996d728a6142c81256d9932a086c4e55453805a032c0c480eb113a228c907888d01320bbc288850b0a1e514c0b891bd229a46e40e2841b05e643548bc84ad0fce048ab6bc0911d4a5b562858fbc94e30bcca0c476593c2276c3b289d313c6274423592d08b5716ac2d685af14e116ae4eb85ab13c55b4e41d92eeada306a40f056cf8f322caab66c2a106b95b2e3fe81dd0bf15b2691a96c780a64c849e856c587ca158ab61d25724be0232b3fd67f0bb55b0644d8946ad7f074c99b920d2c015af6057956106e95aee01b83c105820a02b3ac033016659d2b5cc1bf2d355ade0d480a6ad6b08f491455c38b36570ab59c7e50ebd5ac62cd81ab2d615aae09d96aa819b033408c816cab8b068cae256b1885205eab57c1a124d15ab61558062ad5713cc03556a9a7da0cecb5256a7866a5254b52d56106e51b863f686e0ad3700f4b4d56a3a6ea568ab50d4c325c15a7e19a8372ad3b00f4192924cad370c9405356998cca0cdc9e6569787d20b12b4ac59b0a2a4d72a05c18328155a4e0dc80a690df08f41b9886f11c11b8637080acad23004c0be442f885e0b92b47c05327a15a3605a80a0ad17013c0e480aaa71b003c9c646e1913225743705689803649f426c568789d61994265891912ba1b72a52c02b29494f369e684caad0b1fb464c5683806e52ca4afc91b113602b246dc6df11b6257ab40c63f0cdd59fe4a3889b015559f6a108068acf70b94010817cacf300cc926524f809a13ac927942127a14ce62569338813f06cc18f809ea9ff0714a7f8204acef03540ea8178aceb06cc04f5673878e0a02b38c1af0962119ab37c2bf01720e8ab36c3270d56596232cc6590ca61d7ab35c33f263159a625884ad0e6d130601c84c0accf1024082815eaccb07342de551180665442b31c7250a3d598621482e8acbf0c44a15547580a6484c4889475015959761428283048a0f243af40a586560292a9ed5d900a654f448d565b830e05b2af4c9112426014caeb80ab0a9657a2b2cc24308520baa265c04d0995595e24a86230411595632886572ca7243c2e3565184860b92479c12511e5593e2d0855b2c9b036429856318c4213bc09e95a9ac62147aab6c7dd0da51fce2ca862d2ad90f3e2ca897082930fd4ad4411d823a1fca0a0c149079e0502a5fc3f70f392dce01080d516e6079a02dc05b297d56460d49590ac9701f42098158ac93142c713564780fe086c0ad56458c3e147ab21c03f098559060108015022158fe1218288ac7b142c8de563ba75a58e6ab8851eac6f1c9c28f563580924eb2b19c50b1de558c6ab8806aac5f04942b2562d89ae144c31d562b809a51aaa68c00f29a158a60108286ac4f00e4261562583a64b82b11c1bd021d1fa62df877d0fd1585e2f59613891e2022af6c5e3108e18eaaf5c397018218f4aacc1bf014d503e2b295590ac5040e3c38403023223d207bc10301ee008a5fac08309ed2fc62b1895a97134f7437bc04509851a5634a8bf50cfa2fc22dec049281e019a25dc3af075a585a093d5eb1e3d048e0db8462821304840f4409b820a042203ac0752c26026c27f961b0b76150409184bb024e0f6c207890f10d2218c37594ac824f586c5c496130b7657b42a185bd0dee026c0af8121017e12c411a4123ac36150c2a085bb0dee584c04d812713da12cc0af83ed1706048a093c0752c361504b0985bb0a86165404d92850dee165c2cd84ff0a0213e40938b83121e048c258815f01b621a443183d700461baca5684b909aa017a5c4d61b0b7a2dee01f8313014d048e280811f8246047c01146f7ac36166c2cb809b02a2053c06d803902ae01d4b0985bb0a821bdc25888628def14043c787fb17064ecc0114075ac26026c28083b3075e0ec43a48b7b2c4600e4011806f00ee01d402c84bd0b761bdc6e78b88ac470ecc1d6962107a60f840af809aac4306c42a1804302254c6602493190159587e6628509197550761d683b3283958762848cc486a70d441a983eeac3706dcb0cc7df0b9d585e0db84b10fbe1182b0ac2ad1805584eb0992550135584e3eb87772c2306dc2e7412b83a604aa8fed20f242647f2b07c50b2c1b14247944923916a248ab05c50b1d3d58262769170abdb12d43968868a8231ca4ad3409b836e026a9bec8e7055a1c941b94c87a90a31e4449800311120262095c02d025531a628895ec98c3)))) (q (q (ReplayFast.packedGroup 6 0x4cba3f7c2610326026444396d50122025476d844908aa10f44e989e314960cb4138827d07820f244e487ef06b227341b48fa88fdf274c4f189db21c6277c4e8846b0f5a1b543f7836903da4cbc3b247ef911e23644438093012a0b6c4e69063083e4b7c8fe88ff13ca260c3f750e38d720dc48c34a4b8a06024c27e809506320de41c7905921fa27344ef91fd067e20ac892912926da44aa130c1930132223c46c88cd110e5b541da85030126024427e8095049e096c130864d1db6292c224845513a6278c98a93e721c60cb484591e106f20e3c8fe86ff13be477441587f923c5438e21e845508925b540c9809506425b64b70918906b2438ab70c5030d96024439492b9018207ac3b256d9855a44fa9f3c0950daa51c48ae8321227e0d641b489cca62b024404a86b70d720cb41c789de94970ed404c888f119a096c130869114520ed404c888f119a096c13089cb262a193412780110816292c1e653158ef21a445145045838216a43e34ff98cb60c9c3684edb88b2115c4e54a7f88ae1732535c455087e2862525c107098507960f28a2893eb196c14249a188b2082e76d89e08327064c4c780ff0a060254105845508b2112c21f8995135e26744cd87ad08d6107c47f890713420c0417e836d22ba43f44c989dd84ee1b424d0c98d07f6126424b8815105a07ac98a89b125b6269246ec51122b90d1647a88dd068925de909923682d705ac055420b8326263c1058193131e0bbc17d82f305ee25dc893910908b2112c4eb89af133a44ac41392b9135925de17d80ff131a064c4c782f307821164225843f079226bc4ce899b0f5a0fec23589770932241c4a687c50ec64cbc4d64977901a4112105c4551329064e07f80930022025400e81810416064c4d09063210e06547f489772dea0f0c4c6899508ae112421e89af12c226744cd92f307f611ac3d6880d27ce10824d0c20b031a5bba315c193209606348704193830a064c843420b8416150c3154961933a26bc4ca89ad0ec610f4968846b133518ae105878501fe024c0a585b10c56113422484ad06fa0bcc4ca462b812616c40c08239045e16fc317863303864b8c979862b0312414c847462ba0a640e2105c18101fe14040498011003a04342e6877f089a082c2d8c5b1030a06247fc45b19fd2063c825420b830214042e685c9003a00440868093045e18bc31980fd25c64bcc105818925fe423a105d2ff2071052e0498095201e062483140ff81fe025404896e481ff5bac10580ff020a1404049809102963b5c776862b12c2268410882290b923d242d5844108ae29622d5c5ab14fe16c453549a192c2082c4ca81051342052c315809101263b5c22b96ed135e16c47a44961829618acb7580911dda024c76b820b08120bbc4ee83c71e020bc417c8f231e9a25844eb8f5092c320341e584ad25e64bfc4ce89ad11e220cc4b0899b134a03f4b7849dd85de052c315820b2dd60244776815101263b5c79e80ff020a10242808211044e08a405f85c91e920f2c1e38f0105f23d344eb8f5125e6186454089f511e205a452549d78a0625b639787dd0d9d18aeb7580911dda024c76b8ea51e7a082c07f81050812140427e89d7131e5b841138229138e274c2e489d903a63d2430c8f4b0b563d442fc96d3107a25ac4f089df1e9e0ff44b6414b84165bac07f83ad0a02024427e96df2de6263c31582f72dee0544b708229017e271ca29933f0bf223c44e882d5139a0dfc1c3848d1392277c0a582a10d022772315c20b01fe5b7cb7989cb0122263c31580c1017a0e3c1c4807f13be272434c89d48c575b7cb79820b01fe263c0828501045217244ec862b2db216ac7e4462b81225b7cb79820b01fe263c0a880bf06c2089c4e996e1138e11bcb7589cb071227241fc822913b20e3c4ef8835093e242c4a48501020a17240e996ef0a0e18aab6fc0932dbd5bd617b83c720b15bceb75820b031a5bcc17b96f72dea0f1c89156f7878e4292b7ac501041603fc08285c90452084c317945313215bce0c696ed2ddd5bc60b48990addf142c8dc56edadd6082c07f8105081214042e485cd0efe11043ef844d08ae4bcc50c816913d203f410992fb21d15baeb7580932dda0614b6f56edadd6082c07f81050a02024c0488f3d1dae061c7a485cd0fce0b8ab75c20b020a004404881eb01fe263c05e807f09795b9678996e38a164532467c8cf2d1621e2846c9cd0a06024c27e80951ee6418c19f82d5211a272c1c786feadc3082c07f8211131d5b6610580ff078e115c7c882f713955b5e04a8f9d03a6456aa29c2f7078e3e440e99124a61b45641e382f722454c2e2879086a59306240c69030a51302548598f9d030a07144e350e3866a27327c1d2b9253125d64ba8f83038e3f2a4bac1d3038a438a10ec30122b9082eb7080910126514c76b8ebf2dae1404105818103163d2410e89cf0b963d2c114821312e9087604894531d7e024c76b820b03163d24b7080951e263cf42048441089a1f9c3ef8f4d1ea24bbc38e821d05ea3c8c944899b25fe26ac16a92c9132d4a2628084fd042208a405c930b2512057c2fa83e52b49087622b8995145208a4960420badc2024404994531dae3afc06580951e263cf4b6b930d1e460cd463c8f4b0416263cb718227017e115c4e9807d2db20db44e4420b8a0213f410d821d0416) (q (ReplayFast.packedGroup 6 0x32494c845924b903260c9805101fe033410e880d2572024c04a9325070e18f406484410b86272c4f089d313a2273440d82d513ca418c96d92888193203431e863b264a0e1c1ca8a6111e24b6c2f1901d04c2170408e8a1114be28f44e08a51269a0a444f981f301910476406863b0bc64b6c47885d1264a0e1c1ca8787142604749a688271386294c1498a77152203261d380c8823b0ffc4dd8a491466295c52a89f3074e11d4148892d0239098697289e0843b203495c8011089611344f08fad2bd64b4a066c449019a051e1c79324819b203495c8457153101460c9828d019a01440a384551391051e138838908aa275404082c880a3033407f821d028e0144008801d035e275425c810c843b0a340f596d5032603fc04989c9136e088c110820d141628144f3934d07f6087448589490a16143c31381d320f508761308496828f127c028c51105ae03340c980ff0a0602541118221041a0a3c0a38a1d13720aa44f48a2314364c4c0b586cd1d0a01448ae41478326140c10e8395028d0b5e06681930a06275498981478d9a58f2066c2d7028e03344e582f707a20f1c4fa43d1819a0a344e484df0022127c25f40cd819a06dc1e8850f1d050f460db819304420b5c0a384df01264c2c013823f05f60bdc28791d928ba448a11fc0ff1372002c50d405187f60464b6a8093004e012404c80510016221c1d4823f1aaa484c43c8905292a47e20a3c0cd051a064c22a868d1391033606684df03d65b5407f8011002e0254030808b051e0bbc76d843d089211544f189d113a626cc4e3846b07f604640a388a710ea23f448583d1092e126cad78335105627944e692ab13bd0a3e0c9806103d603fc0498095051e08b4111933514ea274c4d989cb02320fec0a388751216125c1799063229a5b5c283862f22b10a3e0c980b900c207ac07f828f044208744dc82a9143627a4511816b07f656fc43a890b09350876281809508b206bc24f86d1262e0bcc10e449f880e1e0c13b83cc851f03fc28180950466272c21a926513a2273416a913f06020bf48ae90fd089a2772066c4df051a07ac0c9820d042e03344e489d9093e147403080b914de272c3b282f3051d29be07f89b307f60bbc76d843d13c627443d6882d0936242448288ab11fa0504210802d001514761468193041a272428e868d84e20e24164451d8326083410b89d9051a27240668215012a272c3468765072a453428e89de8ecb025489f836525fa2732346c9cb03260bcc17d82f70d1a0e5488482770792496c4ed868f13c11a364ec80911256277c05f851d2382275c8de449fa69a11ac238820d13ca23c44e842a993960884106934d14350a3624f828d03261d94154449f851a064c537849f0d1a0e341bc8d91269a11b410689cc9b2303344f88477146529d610b8223269a274a537c28d03262034346838d071e24ac11189d313be20c495c89e0893f0a3424f868d8a1645e224fc19301fe0e341c783ff093e36421ffc3ff07f226ea24fc193071a02e4146849e8a471de4997449f8d321a3434b86810fde07ac4f08a8714be29a4547820d093e13dc26889fb121212e42628a751252148c5374d9188aa277a154c1eb01fe26e44e583ff044608841068a2314364d344f4816b0232127c484890512d222ac1548d798fde28a23b2c2a7012a5b8c17d82f72c7a0bbc3b289f58a16445a3b2c01f002227d214ac65b0d990a3e17d82f7230e5174884428d854e0986b6a8095051a098417996e2851b004400b80ff06c202440c980bf01160d840488193017e142c27a919884c35064b7140cd841a08544e9400badaa0264443921300a2002400582950159002eb6a80510132221c909920f0012002c0b683fb019a07140e191fd07520a34b6a80510132221c907800b02da0744130828f083612440e28095101a35e46d4823d1b2209f41e083c91db6115497987649af3064c02883a92daa0264443920f001605b40e280cd03a20fec04888f510f22424453814700c2125c1b080be925729743f7c77914950f4620f8edb08aa1eb44f142d7812a5b8a147c099110e483c0058170851b02b42808095051a49fc6d48df91af2380419f896b1bfd0a362808095246652548af915b216625ac8b042618326014404c88872daa47f4907800b02da070c0e289cb051a09840b8428d8a020254146828f052a08fc5008a1522b642cc1bf835506b2088c3c5426193960fec0c996d50132221c0669213241e0144005816d038a0ea404a80c90446288c0b5849b0752002448488f505ae36a20b5c80d105a20cc5158a290efe521a064c3fb012235e447a88791212229c0a3806101760d8424b40518132222c443920f24265b5407f82610fde26e44e58edb089629ac5158a1b074e11ac3d683fb019203340b580070092014c02883d107820f2449581c52a4627a2495ca1b07f6051c453887510f2242c3c3849b12e628a21e8c0cd23fa0fec0498d9121c621e41e888a71256051c2ac81c503fe28844f485e5144505ae53596d502d621c2480d0fd078e403a064c3a72daa024c04a90631aaa108482c8901078e3fa40278871019223d419e80ac809f013c02888f4a24b1de492d40cda41e03323f7c7ef04c2026444788d92daa0254193832121fa54cc88450e3a0b247f489249bd83d64f2c4de4fa9841a088c2fc4a4b8816) (ReplayFast.packedGroup 6 0x4ae40a0805101920244049800b1dae3a940f28eed038a082c53092db2039082e00884492bd626520f2c0910016014406480931dae079421a8449043229620f2c1eb0122002c0a5880d2572050402880931dae03fc53088f108c64b7c0f28a3114c605a480e820b07f60ff44e0420b8fd617fc04880931d4a02547898cf119ea005c27e81c32c2e17ac952848f0dd63d2c0f484dd0bba045c798894700a6226c0588335067a486a0f2c80d2572298447880910126002c76b8a4902d2414a0a5c14100a217fc06480910126002c76b8ea519e233d407f8f510296211c42b81e503d618cc3188f491e96062c0e9820b043a085c4b0420b938626ec4e289c108e20e0a0a0c0510122024c0058ed71d4a03fc0a08f510296079431986311e923d2c0c581d3041626d410b898c841702440058ea501263b5c0a08f510c623d2c0e981eb0bfe33c467a821d042e2674048800b1d4a024c76b81d31ea203246788cf507f617fc4d7899512c210f4422899b136211ac10595ae843b07ac4f8934d07f6126c105c9091156013c0a1811b2cfd0796048809300163b5c75280ff1dda061c0e28f49051a4f2c4f881f91369052e048800b01263b5c7a880c901fe10d442d8449096228ac4dc8a2914323bb420187630f5a061c3ce87c7129a259a0a0c0c9101a4ae454c844914564b64514405181920244049800b1dae14042e58f490316061c2d58ebf1dda1e141e183c70282052c7a892b900a224aa0a5c0910016024c76b85010b963d240c38eed0b561e140c58ebf07860f1c0a084b1047d050600580911e02032475280951e2603fc0a0814b1ea212c411981c303ca3d3c0fad4cb27d1079604880950e521cb41968a4b13da28520a5c97300a24a620a0c09100163a9404a8f13066a0cfc7918f4f095a1cb47c18f508193002c04880c9023b3d342848f3c81930bbc28180c90d9e1f740a040c98016024404a8f1301923c8c1788f0107820f249978091012a002c7898ea501923c8c19a811d1d7e024c76b814b089a11643ee87e71ea23d240c589d313c2273440d92c513c9052e0058091012a3c4c0648f2305e23c04177850326ad03260058091023a3afc17780931dae3a9404a8f1313ae3d4495c81410e563d3c19f814b03ea07940c1818b1dda3d2425680c883eb02440058ea51e7a4ae47a880931dae112c94c8a612c2e40740e296e91dd9079613083851399052e048800b1e7a1f9cb734141a572002c0488f51023a3afc17780931dae140c367844d08b21f9c105818b1e910476048800b012a3c4c0a58f4d03ca3c8c0a082ef03ea002c0488eed1e7a275c7a88625023a263c1ff89a4823b275c95c800b01223d4410e811d01223bb479e8f510c4a3a9404a8f130e560e1c7a7833f139a28dc1ffc1bd0c79052e17c814a83eb024400580951e260794791814105de3a940d784ad13ae263c7a892b904161cac1c38f4f067e27320f2c2f102970f1c78041418016024407f81811e7a0aa4b73400b803a002c0c0801101fe024c0a0800b030214041e8814b032718cc16b414b87a2079400581810326025495c96df03120ffc0fa814b0fce0f1c23a89010606457223ac2f705f6449a0a5c14b05f61f9c81a43ff83d614042e58217045a27f44f889fb269a0e0e3b192d083eb002c0c083d12dbe06241c1851103e90e0e3f383d083eb4ae407f8011003a478c81a84570fa6043451487e92581079600581812daa03fc0e196df031a074c0f281f50706475c31895e6870718ccaf341f583ca002cb6f818d0386060407f809503ea5b5c1ff915883eb0794b6a96df03a6002c0c681890386060407f809503ea0e0c1ff930d25910ffe31789cf089a08ca1c1d453206507d695c81e52daa5b7c0e9800b0312070c0c0819301fe07d4964903920660e0c317823283eb002cb6f818d030207d4b774383845a01420fac01d002203fc9b241e58016060407f8093002200740a0c5b126ca18aa064ca6111e2048a028c449089a0792005c19301fe024c0488051019205044d9800b211e412c1ff81f303ea274c4ec843510962744060838321190ffe049800b00a2050407f89b30192423c82589c72616024c0f085010c5a27642e581ff13a6024c0f0850109fa4b2c42a88410be5002e00583d18a16051628791b88017050400580c900a25b544e58503012602540a289c703c20a348b082f705f644ac8f187e726ad0a3628087df2ab905162808093028a0a3416bc7df0b950aa6008801d26c9002e07f81411366032402896d50a02024c17784570892172c2e689d3051a002c4e3802d03c218b42a19038828311540a04145a1d207148474141819201442818095028205148b0845905ee0bec895935723c505160c98091028a275c0604145812a237417d963c8283116421f844b028a050211fd32f10d10506064805101fe024c4dc8a23143628641fd81ff08d6412c24d823f1212009c01688ab02810a4e3d787f0828b032402896d501fe024c4dc8a2b143628641fd846b0f5a05144f481e10bca4b6c2e88a21145a046c3f88983130a261c47f8929257a107c2ac94190931051650d80ff13720fec0648051012604640f9904b093608fc4848027005a22ac0a2428f839a4222146c975038a18b487440c980a2064c40692b9019a0874064811d93422a62064c19300a2033410e880d2572))) (q (ReplayFast.packedGroup 6 0x115c9928a4303d60fcc24d48a7849e21d422b883b14862a1c1f9862a90eb093c544878908aa215652183f310a31db41dd47898922276c1be846106e209c4506447388d620344d38091151611cc4c392bd0f121fc4060484b87e61db41de47f186c20e2424c83f914191e264d3880d151611cc4c392bd130623fc38284910f12276c111845b10c91e260f5846b0f11052e281814b0f5f1f743654789ab66126c0b483fb13ee08444df44738f5e11ac04a828d08e628e436a837906b11c2650682711485052e4d380910e5e03040a58709150d1d9698d87c48e131cbc04a872906b228e40f586b7101a1f74b348a8914b61d8c1fe846d0936241c4a687c50f5a1eac52688f11515052e39780950e520d6451c89a7012203040f586b7101a140c42c8843109a296c5458a890da211b43c487ab0e12496c35c8a0d149a0da4221814a8e131d843bc87c5148625f41f992bd09351ae61d3841b14b607ac4d3932f1496496c92a83f108c228344df820d2c0e04644fb468d8802290c50b862b8ed20eea313c85108224bba2eed3530bb911a6048801f00220a24771801f00220254512828908d1177609081608b631aec41587c88b5b2934521809301222a24230876d0f5a41122d5c909120a4c449a283bd05261da440687a7150d156674d81c51d99147628e830305ee42da28ec091012a3b9417c8ef28a37024c9c74469a1560bec84e43ff8b0a15ec543927914d90e0e2be8a8686f706dc16b433d8ee61e7a146c6d9103e1ebc23c4261a6220ef211fc48d1011087640a82198f561fc2105c485086507f60fe9125150d07f62b8857d0b1229cc53689bf020a020c94541f58122025494d832d144907463b483bb2562126a0b5c091012a0cb400f8011050e4a8422a814b86fa276a0a0c01f00224ae492f8286823b024404a8f5122c20bec8f140ff83b60774a2540c98cb60a22027c04f01221f743ef8f4d0a1a3d22027c091009e3c8c75280951e26203400580c901fe047442b872d10861cbc7a78f4d067e28cc5178a3f146e290450a83f30eda033417c83ba823b03fc0648091009e3c8c1cd8415256a4cba07fc091009e3c8c07f83211e9903fe0648091009e3c8c75280951e2603fc396838f257e3d3a07fc0c9009e02440498ed71d4a0254789880d0a0203fc0e181c503a2074c0a08eed1e9625ac7a7833f146628ec51b849d0e12481a07fc2ef019202440278f2301263b5c75280951e26140c27e80ff06323c0411e82db11b207d444c8f4f290a1bfc3fc8f4a81ff4ad4064804f01223a9404a8f1319e233d4281801109fa0cf419f8f4f0dfe1fe437e8845265e03fc1ec856709a250cc25e40ff901a024c92a932f2c0a26f41f889f1136a27cc93f40c98122013c79180931dae3a940058011065e03fc0648141023a0bbc1bc831906423c040b592b7029505ae0488ea5012a3c4c11e82db11b22264b008f31002e13f426c9407009213d4710414b81220cbc75280951e263c0411e82db11b22264b008f3105424cbc0a583d50cd20d7a0a5c0911e9a3c0432f864f134d047600580950126140c367845f090a10cc3a1875324b602447a680951e26002c00f801105023c0417c8a010cbe285a064c00b0122013c79180ff0192219207fc093012a1cb41bd845f090a10cc1af874307ae4cba064c00b009e23c4421845f01223c8c1bc8f3d1356146c4d24051830e53fa027c09101263b5c7528095101a002c28184fd06c2014407f804f10ae03241ac86d50df20a841aa930708d21214230811d13e205060e281d31dda18c47a5411d8122024c76b8ea50016047454a8a45152e27e41f995b1038a4d1cad6411d8a0602441b8811d25061b2c38d8f4c823b02440498ed71d4a264c4f38223038a3bb207fc091012a024c76b8ea500a20d8442180c906b212343fc83551e960fa414c81d303d227c44f3837113f1032604880951e263a9419a8503146628ec51f837114064a0c3658a390d723d32027c091012a3c4c752833506c2024c76b8cf119ea2034005886501923d3c1ac8a33148228dc5178a3f08e21eac1f9876d019a0eec1de803101960bc411e824f0122025450a93e9065a235c43886b7009e552a066c7ab08e223a44758877268a241c4be87f10936181c3e340c981221ca408e4051812202547898ea5066a0d840498ed70a0613f43ee883b109a3d3417a871b144e28ec222845b06b2293c4ef86f902d20a8498389f8801701440c080c908aa3b6c2258a6b1456286c235800b070635e2005c0ff01920144048800b08aa26e42258a1b07f629ac23580931dae3a940f581c503fe27a4511899503c24b6c2e88a2d029605aa028c0c90122024c0058ed71d4a03fc02889cb1366112421e89d313a20fec235814103d607140ff89c713b2263c0f092db019a17444f2816b8526050e4c380c1257a0d8424c414180a203244e5814113c611244e9843d13a211ac1c187ef13c1050602880c91db50146028844d0282014422080c90122024c0058ed701fe115c4dc8a23143628641fd81fd02d605a42358f51093627a43ef8909120a3d244559345031616b40a18a1f022e046c51092a50a4a28b42b181e58ba20a4a0a0c0510282110406480910126002c76b8457143205a44f480fd02963d443ee88531e9a289c38c8f3c8297203495c92fa82831134028c14b101a) (q (ReplayFast.packedGroup 6 0x24c0488a790b9620942d78f59212e1f1c0c4826112f507f61b88831265507ee34b8a868287050c54489a7071e2a141c48a0d0d2e2a1c0a5c04f0679050e4d3838d14b60de451c846d0712283414883f9071e2a141b0804f0f8620ac24c8909120a241c9888929268a253434b84a1150e2a2c95c88f1148629341d2876d0f5a0ef423080dd0b5a088c05c821b041a29e44df89f72412046453688f50eee1484664404f934e20340a5804f149a23c45458143088a2a240b5838d06f20e3c52d8a39150a11c42508987257a1fc20b5c8f11516111454487ab012202541968437088610f41278a5b13b6290c238837d07e61db41dd88e911d621dc9a2890712fa56c424d87c50d721c2c5424143809e29344788a8b029620344d3809502860d842578a5b08e205ac2208a8903f628341fc8499120a4d14ad886d503fa0e1c2428a8506be1b5c1508a8283fb05ac0278a4d087e276c40688f11516110454487ab134e052c0a18361095e296c23881fb141a0fe424c8907129a1dac5368785120a4d1410e85d12b6228e436d8a8314962a1c43187630f8e1a6c2d48a650c6e085c05c89f709ee175c2688a7283f7013c526844111e2269c1ca81f78fde21820b5c04f149a23c454589a70296050c2578a5b08e20d844068093012a290c1f9849912122414988934502d60e541bf8a851472128436c8a8908f21edc22387df0e7610cc4ed83bd07ca0f5407192bb01ba5b6c4df416b86c2296c4788a8b08e2203452183f3093224249888093012a283450b868d07762a1c3b68a890f6e213421984850735050e5128091003e00440a1828903ea07dc506836d02d6296a0fbc01f002228940a1828903ea024404a81f714b610e425892a713b60a3405d8a3900fa0d9c4df8a8503f6217453c41f7812a0d940f9d3091471050e04a8441086a10fc52d89db06fa0db41b28a0d14720a642428354809f269c048804f14b612c40a1416b896203020a1c4af0181013e20d814b134e12440b581fd009e07dc4df8143044611720a1ca4307e611ac4068091051a07cc4fb814303c907de027801f002205ac0fe8289148628940a5880d134e02441148273051a27dc0fb81ff142e283403e80bc83ff024c048855883ef024c0fb81ff05f641740e28f9483ff024c04a8f8b038a41420fbc093012a0c0c17b8fa1038a4192027c1fd02d6124420d89a714f207dc027821b08b9013e4d3814b083612440b58a2503fa29e40fb81ff08d6290c1f9880d03d6126c48489692622007c0088289137e08cc149804f077a0ee43b08769142e2a1c92d8a0c809f290c40680e714da0d6c50b83b7141a0e0c02794bf150d0e0e2c49279150d0d6e00f801105120244780845f0fb211ec2b9852514e50a4e48288fd12124c44149835b07761cec20f82f308ea4a6c09d80b925250d6e04a82fd06060bdc94d915d017204ec94a4293920a23f44849311077a0ee439d82f7083d07fe106845c83ef07f4521816b144a052c406828d03ee07fc4fb8273137d0a3651280950a3a11a2139c3f308d6024c9e593530ba2146c0908a3902ba077c1b280dd091e09cc2d58a8a83fb05ac512846b029620344d3809300160a340fe8a0d07f20db424c929b120a241c47e9345129a0d6c53c838313ee0ffc9e585d105262a2c952848f14e6077c2b98b7d137d0ffe10889bf0b1215521c1c46b092211cc1c183ff13b50e0e0e18a79030205a411995b30842102454587ad01362a24536883b070511ce53c81f7012602441ff89db02d23b2c827830320850ffe53c8491101a116454487ad241248145368a390f0a041c1c383cd081621a21adc46b101a024c048835b03ca27dc0b489db0446116454487ad240a28e41c38a850d7616c42d487c5038214d40838a6c83cb085c96d93cb03ca2a2a1add5b30e1210820fec28d02d62894235880d134e02440fe8a7906b6020405f80bd06c20dfc0f58223042e28e424e89db13ee24140b488fd083907f6203800b03fa29942bd858714da026c4df428d82d6269c00f8011050a148c146839526610a360b58011003e0a142918473144a11ac40689a7150a0dbc24c890511fa4d141ff933106fe28e414692050e132a2c3d6883f1511148e203800b134e020403e8a65137e162c2918a8687ff002c53c81fd07fe2992239c3fd07f62a1c9a889be82d711ac0a5880d134e024404a8473150a0e3c196816b12121ae424d83f307f21c2235cc38f23f505ae048814b012a269c1c7832d049e4c4435c8a8707fa18ac5218271141a05ac1b48a390d0a0d643768a828d7302440a58095134e0e3c196824f109a2a2435c8a0d04e2215235cc091029602544d3838f065a007c00882a7050e0f2452545558fde2a1a239c9a7029611cc3c489092622237454487ad120e25344948491083620340498091114e0e241bc8a0d14720fe434b8a87108a29e49048a6d0eee292c52184610eda0ef43e287c70a42037438c85a9038202e465e86b88a43482453689a7012602443e385a90b5e276c22a8a43077a03740e08549043608342908525137e27dc53989f30276174c2aa48a781220254453832c91bb024404a883b150e0ff422b8a430ed20eec34b824f141a0e2419648ab8b1226fa3c4c46b08362034048801f002202543f8832d11561e2422a8a43050e09cc1b58a39091a4b1a455c80d0fe2) (ReplayFast.packedGroup 6 0x47605b80a2820704940ae40fd90121e94241846281771eac3b295ae809f1dbc1de400b8a06024400f801109fa269c0278143144a002c05d8a8701fa28341c8839506fe296c54286cd147220c408182d5028e293409f88f105122a2c37f84410db22a2435d91f2820702ec543800b134e03f4506839114b60e5454288310a06050c3668a25009e024c048801f0022025478e906722da1aec1818a89027e0a241e38459202a06244ed40fd8286289402785030122025407e8103023a1b340a38f1d060645b20a3c2f705f23d8a08ec1430206285c07e80bb150e10040058361009e269c2818397070e296c51c846d093224149a2811d149a23c42208a8b15121b44ad886d50e6104760058361134e0e1c51c839714b611b407e80bb150e10040a18103142e289424c8905268a23f44848291028e29e43c3804f012a0e9c16a841d03ca23d47d181cf13ed040e07e81430022007c15382850016289402789a70a06025409f91031f2e50c43669139070e0cfc51c40fd828602ec54384010016013c4d38503023a1b343688397070e296c51c8833103611b41488a79151603f447889f7149a0e9c08187e70c79047605d8a870802002c0a18a25009e269c04a811d150a0e5c1c38a5b1472209c419881b08da0a445448a79151603f447887b113ee29343f483a705aa29b408195ed0c7a29cc2e1856b13b607bc859410381762a1c0058361134e07ac1148497137e040c484411d83f602ee0a18a25009e140c00f801125720a2405d8a850d9a047454486270ee64bbc52d8415141a285c09f881f106a2a2c53c88f12b6a170c22e413f8122025489b910305f63c2a08ec143144a02ec54286bb0a061b3400f8011009e4ae4144925f1332283452d8a17105644da05dc04f2572290c00583610286269c0488395072e0e1c5068a5b14720fe450b846d0522052c544876d077623bc47588d1120e0ad424b806103d602f2005c143009e140c05d86d100160cf4543400b8016290c4d3813f14f20474992413f809e050c512801f0022002c144813f02d6140c05d86cd134e0244419881914b62a2c47892cd149a28e416a80c1044207420b5c091265644ac17e8f50827f002c5218503028602ec3668a25009e269c99281f314b6047453c88330b0a4cac532836d2626283208ec1eb07ee1da404882170452088c05f89f7137e276c030811901c64bdc09f400b8286140c05d86d1144a013c4d3809100164ae4543811d14b64c940a38a79045202fc4df858b0af2160c5328a7314da02042df8a0d0c6a0db42f1932b10362a2a0a3c04f25722a1c00589a70afa16142b8858914da299453989bf024a01fcb33411d8286140c05d844d0da102ee0a189a70122007c008811d14b6051c543816b05120a14005852303e602ea0b5c147150e047452d8143144a013c4d38093012a05ac0058435080a11342258a4d1512276c0f9932d25ba12dc4fb8a39090605a416a8a8b101e419a0f9c22d044e22ac53c416b828e2a1c08e8a5b0286013c4d38011003a290c0b58a3925ba499411682270442283453c89bf0216276c50b858901c640120b5c143144a047452d89a702d610ec2298a4d05aa4c940e8c9db1486024c0088095003a089c10a89bf021627dc07181691fc105ae08e8a5b03ea050c5128363141a10345218095028e2a1c02789a7012605ac21c847d086612dc3d4822d03fd05ae08e8a5b0286269c23282212649051e08e8a5b0286289402789a70c4e104495c822525e61d0c0b58a3906c6051a0b5c093012a4b7423f82210866119208ec143144a013c00f8011023a2a1c95c828903ea0db40a3d25f141904760a18a25134e024c04a811d106220cc40d8a8514f22a2c992821711e24b1411189f7149a28e44ed82d506ca05a482f411d8286289402789a7002e13f404a932b023a0db41b78365141a2a1451c931305320d6453283550dda15d42c083e509b229cc9938a6c8287013c4d38091012a050c1068a5b028e2a1c1fe81f31512209c995821d065a05ac526846b03a228e41ac86d504c2261448495b109362a2c35c848d150a0d540fe8299141909860a18095134e083452d8147150e07cc5448827009e024410e832d02d64c4443a87391509074612783fd06d20dac5068a8504e21ae40e88a42843b013c0a18147150e083452d81f31512209c9958763134e140c00886b70d96087451c8369141a4c4c25f421d812a0d6496286d5151611c43d595b10aee1f120f9c20d14b6051c5438143009e024404a821d04c20cb43638a8510624cac1b581f284c30c9c0a38a87041a296c1fe824f009e050c10e8271148618ac4758907088a2934235845b13b6098454288312656126c1b581eb03de28e498289f684c3013c0a18738843b024404a8a0d03fa2a1436392a10659051e1068a5b0286013c0498091003e004404a801d2572290c0a392ef244a116c1eb83d5082a26fc4ed810b06aa283414380e314720cb41b487e720363f8c0c68eb8828f083452d804f2572290c1f98143134e024c04a8a89043a497c506879f24ae1e9c3a18777137e051c1eb83d514da07ac2198355261e28c451c88eb06d24bd210ec04f0286140c04880950d960504196420d809e08344cc8a86841b11245218143009e269c2288437089e2a2452687ad03fe08b499241ff93b62a243b483f70a02))))) (q (q (q (ReplayFast.packedGroup 6 0x2902531c34b2725297e18c81ab10ee4a1a52dd5c509fe598252cc4af073d20863f58b0d103620845954a5792fa0edcab54a55873212d43984a5392225722528c3af07620bb2527c5a70a0928ce0cc8a328f8f0c643e34a4d895a2a6a525ce47031238e2524c05909b5105605c8414948b0afcb414a43865e580220ec0b9083929060249322947f1e3c0a34a3d9ee206247b34a39804200540894a37aaea02ba519c0d1278d28c60d893aa945f016420a48678f1a1e3c433496f83b20674214896e945b28b411c4a2b9456173a516c121046928ae4348a258eee4952511c78902fd288644a88f92bb1287e0e18234943b05449474a1ba4224fc250cd3c30dfe568c2cc9384942f166c0d585ca91df0f1c4774901834a2402509c60d11fd28360de85ce941706f4b0c48dd833e2372502c4b1033a08ca501c1b10b9d280624a820893fb091401149f9875a0442290c71f0a4127de1e083ee93eb1ad417349f3880a0fba4f8c6250a3d27b617e82f3220103b609d818b01d927a631785950f15279e3c9878f0bed2796332869e93c7090c17649df90824a5a3d5c03702ae1eaa4eec1b92d35276e45894de93b310941f749d7818e51e24eac13d026e40924e9c0211ce127465878b3d139b120c40449cb8a0e42fa3ebc7d72d452726310861b230916262c4875e938f19b426e49c580760c4cb4949c38c5a17224e0c2450c9526fe0fc8b9e937b1f5c2e349bb8b2a55724dcc03d061e2a724dac62d0b8d26ce0d093f493632e3464f8579191126be06a8022934f0eb41d88286915b199445643f98e1e0fe24d2c035029a033c08649a18e4e14820aac1550786588a4cec9031ec5266e16082b907dd26560d1817c91ff153c47f498b86da0d945ed49838486260a4c3d68118dd260e186846a92fb0be4a0149738c2227fa4b5c5330b1925a620d817292cf188428f476b861a1daa4b0cb2100fe2e024a6c3c72c4524b62c2802292574e440d0859b14fe562a494c12101aa4a1a483c5071ce524160d489018b36173247fc1c70bb523f61898429034e57bcb4880a691df03440d18e7091d306a446ec59b02f523462148462916754a428248ad866e1b7a455c49506ed229e2cd94e484ff22b413f818f032a413213fc8ad1fbe3faa137c27f04dd21de009945e90eb05fc1d980d928fd21c6256846690ab13fc367484586421f9c36948078d560c2c36647f18f2213723f4c3212db91f6636584ff0b8d1f1e15e874c8f8b071c0b747b1875a0ebc23247ad87660ebc0be47ab858202123c4c5a528a91dd614484410da10a76355829c8edb00840bb476b80820f1cb1f476989fe1b423b2c7990b251d863f384628e9b0f04141473d89f61b42385c793025a0fba384c7e7036e273a380c12102b91bee1e38282810f02e404340bb902a02ea066c81301991bb63a6955e8db3061ca69417589fe05d236bc18729ad1aeea51897e81fb4bac07e46b996e6078234ac4030e79050692881408d1b18c4b65467f8052571a315c67f0d29178e01a95ce8b870f7c63f40758c6601d204fc0b7013d16d605a95108b630c34b2c42df8a2a0b7a2d7c6332c3516b60c593d28b571aacb2f45898d6652b204dc4090135161e09293268b0b1e4c40345818eea1e822bbc4fb0d9d0f263af83c9051115665a08b15104e2d0a2aac0b9095a0e8a29ac86b10f6019a291c59b033e172a290c49506e911fe23f835c8a3b1f9c221443f865e4a4214ec4292b9605da0eac0d1087e12b40cc80932b8a10a418384ff02860bac22e82e903aa006c00a83c30539146e438889489430d2cb30449d806a0544924449994f61be20b8c1711bd9125e04a9546891b18fc8fb417182e2142c682447b8b2a11e631785c888d70104b3942d9a9ee17320b8c2d902e2351c01d80a702e206e46a3417188d637b40b885071c1105c60c081a9036a35846c18171027237f223ac033014d11ce05a896288e302d4b3c446b85b2525a234c4ef27590e9e0d2935485b30b646e4831f074d111627a88ec85b30e9c18982d887571664a8742d985b20e9e682850b1bd90b666f682d91b3e0ca42848e0a85b30e946d982ef05b20e9c00088d711920ea4156825a874f0bbc6d982d911b22264a4a42d9874e0ea416c417187560e9c1d281711166228407580ef006214cc6cf943f1c1614246f644438b3606ac2e6443f833a10940eb8176810f10fc04393d7011110fe02b80552422262c046443b83b210ea211c30708460d24172443b8b4206740bc443986564932050c1b9014110de00388bd10fe03b221ac60d0a9e176a210c03526c1107e19780b0883b05449c04415806e4862200c41725e50ffeb3b83ee87f3199459a43bd8c420eee09c820287730c5c05343b79192235a1cbc5b70a090e3e35586cc871b0124a5b438392961d7a1bec1832a4d0de619486d086e31ac4174436f830652e21b5c33f15b50d6e5558579163d0a4ea3a887a85230cdcab583731192238a146c53b0b6a4dda139c043276d09862d09582844f165431785172bd10896ab896aa843b1aac17342158c121c1428f420d807213d425e41ff8556012401581fd83de019a0fdc0b727dd07d60e686072cfd07ce01d80a683df21ec909949483cb063ca7e41d18a4a15820e7c4e327a105ae27593d082970bf404c41478e0213ec37d414381a205da09fc05d27c9) (q (ReplayFast.packedGroup 6 0xbfc17885071c0a0b546d552ab87be0f741d883af05ca0bac358835ca53300fcaac85071b294a26272949c85ab1aac16a51098186498216ac3b1075e0b526e0c03f0652032216ac31705d505fe2a1929a82c3370416a817f02c135fe0488d7e9c07024401f8a4682c305842848d269bff42bc92041618a1605826c2c31b1bf9058695f92bb02c24a8495b416182c24afa6bfc033254905861ee83e107be0f4c95d850902c235145f38cc5196702d4af04be7aa1219fc26f910882c30f4c1f083ad076600ec0dd9267021602d40b04a6b847a0816018957283e30ec41d78a6a82ff0b546e083df07ba0f4c1f083af075a4b345f3817f02ca077c2858ccb19ba071467c83210fce119422f8181092212bc686862529fe081419788bb03e2484c6594d778086356e2a189f88f6306f43d84d3f863a03220bfcbe702fe4b02659d2e1015632ac0238ff48f5b0f741f083af076605dcaaa87ac82ff370416a8be719664b341ee83e1075e0ecc95a928b0b3606040bf81c303ce34fc6ad8d638a16332a6adc3dd07be0f4c1f0850b19ba341c19f80af112e4d7c1de8cf29a7f166c9b94d318d4a5682660c31d1bf932ce1ef83dd07a60f841d792c12556229c2858dfe81930ec41d680c897cf0b546e0951b17ce32cc2768cc0996713c45f3d51b17ce141c9448cc297cf2f9c28392891a412f9e1ef83e12a3600fc0488a4700be011c1919497259a2f9c9709501296e02b40e18507196606a46ad8d4d0b2a0cfca478d6299670ebc1d98d572532380a5f3c03f0122291c0238895112e42bc9af949d0a0e2f9c0dc8d4097cf06040dd81a9258a34fc6988621038a080a16acdc107be0f846888cd5012214246bf83232a3632cc024803f292e291c02f84f105aa02b444a8507215e35ec0dd8d3308d235da16accb3259a35a41ef83d3075e0cbc19f8d8529521a9439585151aca0b2c37e82b109a62f9c16a8bcea59b0ec41d7830b2ba537f615f8dfca59706040ca81891af64a2c6a452c98a1235fa66ac50b19a94b1e2858cd8a58b04dc09e8d3e8f631f9c3d852c18a1633e62838cf8a57f142495ec5071c094aee2848d00a56f14246ae52b58a163342958c50b19554aae2858ccea54b0ec41d993faa54306a4945529b8376507294cc5a102fd4a560d5928aa52701647fa407b80e601ec5235269837249a2947c3d307c20eb41d981b900760584085527f8656029a932c0cb0db1370693285071b81499693f928924c94a2e2cd87aca51306fc3f3832b0f6149fe2858ce0a4cb14246e2525d88b20a0a92dc4ef27354896158806a91832304035521b8a864d6c0de859529c614142e686411b21486645d8202932b03442168994a413010418c83c708d612341445207825a158a902c5111e5d47ee288908e8c8b191433851f9860e2e328f9c5091f2d4626167968124fa0a128b6c5071e05458628385091ea9457e2848f06a2b7143c8a7513f837a1f9c4bf854326b6515c89cc4f90b9944de32d8272a257137c4bf512989ee25fa892c5071d11448e18f9260a21314ccaea50e38e5e438a881c50f223143f62858e16a1d3142477943ab8b2e0eaa871c7db0da505ae026816aa1673d0c847c50d1e7d423628890898a1e4712833c90f0c5a171c432853b0fee1d7a831c50b1c29417e2838e52a0b3142c2838e22a0a7142471350518a1e39e2822c02b2089411e0688994a08b0ac49275043860e598281cc4eb009a0ac4b3e93d0971b166c0d58b8ca067142c79c501d9162502a80ad47f15090416a1f831d0cb6041414149b58fbe26d2807c509236d37262738dc8a00b19e4ab54ff58072291a7f4c5091fcb141c8d74fe18c9e2cc27efd1cb0a1a470a7cbc50d21ad30262858fa292af142c7cb4947928610d23b0c4ad06421d82499c6df04aa24cc4ab48b7916e251a129c25318113eb62838f329f47143c8cd4f978a1e435a7c5c4e72901236646c888f0131236e46d94029f0713eca3b46998d161a64ab549e589c6279278ed4030cca236a76dc54f1909382e09285669c130be4ab54e018cca1c1c36f4d459a8a350c1f74dff99a633441f74cdd99be33741f74dfd806e29da6fcc61b0c063bc26f6c7211ec9372630695d09b6712d431982389b534ab422f43a386420e8a52cc3210e5e29621d1c72f0745367e3f38a169b231f4cb594929835624a26c1cd83031e06147f24d83a08e06247fa4d79881e05726b0c1af078e11726aad2e3045d351e29e80d3021931be3158c7318de1a145f94d058cee54da67ac049293921de65e887688ab55540be411188aa0442678c61f0ec9332630a8764997b0af415b83ee885f0d242174c7f836e12b419087e708ce211424f855497b70fa41eb815c96870f5c5a14b8d885259ea5bec59b036e10a4091817d0fa61f9401080d926fe0baa521c1c314852dce912862704712d0e1ea835e963f15142e687cf29552a7619086d30fc651f223cc595036211e254dc1af095a08e254bc1c71ee12a56190956c952313fc2e64a31806a02e45184a8b84960484ab24a89838a596a543c44102252a163f386d095070cbc153839a94ff074caf14a7b839a491253ac34d14e927e61d989f894f3068c9b743a3895e0e8a53bc3ad07620a0246ac6b111a929d61a783ee94e706acae14a6f860e296a536c2b12ad527ce1d689f294d70d2c9a74a65827a) (ReplayFast.packedGroup 6 0xb92617c51100f12f3e28480789797482ca0141fd855607f24fcc3df07a60b344fc4bbd836652425ddc035247d2b8e0cd948a83fb01240fe4a478fce58424fcc3b1075a00f41948280936f55d4a4a499f833e4a2a2e0c6a52b450fde0a889f881430ebc1d6831f179501e603783ad076601e40508d432c424af2050c079257a0fdc03c899f1b8a02842e08cc5134637ea2e0c07900de4ea42e049a389de00a409d931881430cbc19a833b0141267e03c8bbd00de267c9a585c0933f01e4702806f177a027c2878d0080f32ef41fb80790a16267c02489b7177221ec90980ad00de268ca21824f1775268e4db824f1346267c1ef83d3058a291c05f850b07be0f741aa83d307c233746708335185d291e0378a11865628260d99496936f268c4cf804900de142c4db807b1b0e33646c48335292a226447382b30e4a0dcc28382ef2ab236524dbd4431a7e33624d1c99f00920ebc2d582d514a20cbc0568895215e4b1c0248bb8933f267c16a92b0933f01bc4cf94432561267e65b83df07ba32e41aa8335133e380c52380bf132d267e19a807b196a0bc4023949526fa226203dc3df07a60324668831d059901e61fb8bbd00f233f403d82d5258d01ee67e806f00f602cc963407b99fa01bc03d9443258d01ee6c3875b0e920f7c1ee83d3058e36241aa8725066a265c56d8b07254a19cc6c58b0509c65b243428da116121ca49794079977a267c03c850b07be0f4c12782c709ea1d741f085650e924cbc0378c310e4a0ab44d1807b016601fc5088a0919e615e44db49a389ea1d741f085650e920f4c997875b07be19cc1d883b315d6264c5748ae315da008c33c807715ce2a8c362857924c233ca03cc99f09ea1d741f085650e920f4c997875b07be19cc03794430172142c6728cf3179e01e404189a31fe92f3e6578799179e34343978b350d0a2baa657cb3715da19943408d070e562ce25e7c67d0d2e2ba258dc35f0731267e5de8bcf0a1601bca21899f09da33ca4cfc06f01721d6c3a483df07a6267c952867319ca2c5c3328d070e562c6433e932f16352f3e476824f00de0f7c1e982c70a1630c41568725179e13b467980b3249a1b145754bcf87be0f741e983e115c202cc5f986c5040a2f3c1788cdc986330c467043f7977a01bc6618d2707ee32bc6188d6299fb1d6c1ef865b287e51746688801010201e493c86731fea26b44d48679001530c6059843887ef34641ef83dd07c20184278850b1996380c6e082d500be345468b835518620aac01582f110fa220c8578725118e239c49083730a3e55ac1fb864d0d4a145493184d30dfa347c394861f1a5d33e617780c911cb0bbc10288e499a30ec41d6865b050d333e2a496429987349c03794431ac530c6657804717712ef601f8bbd1ac530be1558ada977b142c5de4bcb895a11725dec043008a00e401f806f1a0232ac6678049177602b444a90af08d233ca5ddc3dd07a60f841ef8b5519ba0cbc5dd83351a0e33843958321095a0b2c1cd4bbb87be0f741e983e1065e0cfc5288cdc977313c49204a518d5629424f5d229066e2686469837291cb23946c482f71b45239617e82f31b0d216e9a78cdc81430ec41d78daf269e3832037c0a100de14242e0c50b1a0112de68082f31b5d0fde69083370676345a0b0c32708bd028628581610e4a01bc67c816106c201bc1ee83d310b612dc0508d0d07ee0f845aa83df19ba34cc66183af075a1f9c23081bd199e27ac24a8625134230bc61988e50b824d7c61880e70411216e0378d3302c20d8442d8bb901822c1a5dcc06f07ba0f4c1f08b5507be33740b089eb866a332a42dc06f19f20f741e983e116aa01bc1ef8cdd02c21ca468383371a6602841b0929510b61884679485b8e521d44683885b0c5a0304580485b99a20f741f08cfd03c6071c3ae83e1177627ac5648665018a01ec2b18a4919c90fde1ee83d307c22d5403783df19ba34cc05086b702c20d841d783ad030234dc2d487e72516118466884b7030626ec67e81e30c22071c69c83f70e522174683833717710fde4068bbd178a2f2cafc885b07ee2f2269cc72502c134de0378cf89a6705841b083df16aa0f741aa4d2da686147a690cd2d066a36d266ac0492929330e177820500de05841ef83dd07a60f842858cdd05e233645cac045064e03225aac315040b0ec41d795d2814301bc66a407185560bc456c406f82c20d841ef83d307620eb4701803f00de5a74192828100e20b32037c16106c24adc01f8e0307be0f741f0820516aa0d543d681df00de330c6b28d371b0e34546a58335030607145ca809d159101be1d683b303720284037810a99872d543d68d7f040a0cac0b08361256e330c28483df07ba0f4c1f08daf1a8a37646938a6b1ab91eb60d387ac9a23482c4be43bd83060ef2661c20506564b225aac20506564b240b08361040a0cac5aa850707a60f7c162961d02c20f841e9928f02b20d8415580c327de2a8c0df81371a812d562848d9a840b4ad40b08361007e0f7c1e994972ab24a640dc8205058a141c1f083d302b235ec6a08cc3026e2d52102d4970372069c01f955902c20d8495b8e03008e35fc69c823d1a22141c6ab8d411ba608146904d11847a35bc6888d491a6650e406580310a3534e66b48d391b5635349328d16a56f0c4c95552b5807e058417795592532))) (q (ReplayFast.packedGroup 6 0x4e3e2818022a70f166c2cb80da9d9300ccaac49ed93da329a64ec5010b99090615c824098df386c1588efa980f1a943684ac3958606340c58ec895873d640c49040958314248494abf95822b0c4078abe938f141c28691528d3727fc4b9860921c11a5e122875e8c33142487646058c0a1862343c05d0a2a271a120c24105091a0e18296508d03292426b851524f918ae3c6878f10bd115622a8c6f0c561a0c34d8c0688ab31bc3158ca10d0e302a0bbc45502ed19ee34b867b193e1a0464e53858612029a9bfc4132c9601f4b4b40ed805214dc076519183a618048c85335830648660e291fd243135166a293348777483c45d83ba8d5f1abc282537d80564dee1589354886f0734a64843707754dde4a59322a6e7575c96e854b09fe505a9b2c2ef0d7923fe30688fea5b7014c96d53618f3e49443b986caa6af0734a9c52818f4a051a825c34b06e13dce10488bd127216ca3dcc7b91005326e2a7860b0b1927d614c835c8d67011412193c9060a27d435983c9a7ba0f224bac6330fb6173a147c97520960a3c7b942e98d560ba2131c02b00c50976131800504b93006536910b0566396a536c2ad056239aa4edc33f1c0123fe0e384e711fe36ac49f800713b51d0e3a192808ea71d643a985a6949f00ac5364649849a1d643a98649149d078e09085eb03c50e86adb83a08d031a0460246978d2e30046018679180d3006348868519351a5e34b867d0d123002323c29f0c8e09320f9c1b903e52f2e19a949505e22f2a9aac1d30b794d4e3889698a6a35514a6c534d8a7e151ca3e41db83b607744cd4d658a864d6c0dd86570ca2243c6b253478086543c25f534592fe150c9ad81bb291a35928cbc027051546462a79196a30751ec90696249e5b460c8c88f2ca32f5134a0a5191807e141c8c885091a96465a9a1c1bf27dd4a7eb639246a1ef55a428f4f2d8a163cb24c0c13906dd1f2e294852702f907ce19581f28f9309e4995473b8f921cec3e547c189f213ec3e046058ba226043024ca7a53e43da62cc81124e2329c62c533580b213d401c941b01124a142468a489a3f00e468f4535809a139429a5331807e0c5c1dc932da4c206d4061522b80560aac915532b807213d402c808aa5b3071c96c52bd85664af2408c7eb102101ee022807a92e707ac4b9429d862a0a7296fc62f25bd4ca617896b49a03194c68040a183660282965c0d12a411dc60c792ca8193011406443bf8ee20efa1fbc03507ed2a562ce94e293d31cbc54a45e583ba27a2250c6b1094104b609685e4825304a4a734d7380de35ca6f4c0791bd14c9e0c593f8899b145c266527b90ce49ea148c2f1052101960148064a64b269cb2e532389fe54a298dc7b90a094c5e61c823f19294c5609b8e0ca61f21cc4414c798196062c63c406d912a0acc036530d89d258aa985c4e72d914c160e28a40a07300ac81c52fd812200e418d8d1ea5f7083422292f78f02152297ac91d2cc54b960e9860918a549262cd80430a860e9c937821324914b7e2ca95baa5bb014c3fc851725b71bfc37c832f0cc2516a529c5d314a54b661be8611030604dca6a52d380025252968c1c5203a54e2964c02b0556019a680c2450cd23402963c72f0fb621546c54cb9865232e2962c2ab2be54b0606993dca57f00acaa495f0a57b1c94b1852bb8eb2197a95bc3290d994ad60f78062a5630bfc12f49eb8e2227aa24cc6f909324e72455c7231155487e034921f14d91d163ac87450a914a66928925927c129960138a64a03b407444946c38f322aba207c6c329d908c61188235081e057a2f2c5e52865128618384a093db0c044f6528f861a50aa91fc151035e08ba914d3212bad3806b4793bd1c01477e3008ca983a6314a170c46705c2118262dcca724e2315e6538ca8902320449388ca718ad204640b881f1022316a654c82b1951329e418881b194d315e40b880f18ad329e4138ca6a3b75a9405643bb8c1a0eea706c191298d24ae2a1892a9c0b07345204dfb89d20134b158dd9a8424eb26e9c1d3282a48349224db58b3606942e449958b4a265268fc44509ea01643768d1e963f243c58f4daba8d6509c21a4da1838e0ef49bd837c8d77034435d4d9b8072229e2a188a7088536560d48323292d362e3ed94829af71384a9e4d6f8336524a6b2d643292e1b242e64d63807223b425e87810c82197a6aec5170e061bf43fc87389aaf1aa427d8059041a33f429284d69a9b1684a574d4b865655626a4d57d0a093516289805909b21234044437591ce0dd26a1c54308f13506a6183bc9a7f0764aed4d398c624f6269bc0912baa34ce9c395a29a5f0cac693c7dd2821348601984389a3f11149fe820c9a33009c04c4d17834e5a6a543c29f0c8e19ca453c1bd01a22a1c4534a318a8628c2629c54f2852575a1fac7772a2d0efe1fa80e7077d20d66298835189e207c64c4835903a20d462e4c53906220bc40b8c529a2b01041e382888c0b18148ed8603238134364078b129a0f208459646058c0a183c8dc46199302477c8dd861923ad3406353864a99fb543c2224cf38b2a505c994890299cb55d428f45e18bce17842824cd18cb601141424cc58fb65042661c1ad292532e69309497035a030a36cc049038a1b640018a40940318745004cb78a5a04a406d4caf807a5662517c4f5145d30c61d883af060a) (q (ReplayFast.packedGroup 6 0x7c41658d8d05622b120f8c03d15a2017c03d8de90e0e37bc0f88da505f60c645634385935626a433e89ac85cb0b9402f83ad076658841c283e107a6057c3a4932f007a0f7c16583af03e22f3c65d8d1b1b1a34ec6ee8da5056208f417b813b09e64afc5af868916c10ebe5e783df07a60b2c01e875b0e9237bc65d8d1b1b1a0ac45dd8da5259a37a432f87070c9e300a1c2c07b19950b9602f8bcf05a3143c6f042058a9e3232050cbcf1975017e5e78ceb0142380c1ef83e100be056605a9122814302840ac82ef292e1eb46b98d1b1afe32ec6a78be7037234ea0acc0a11afe0c7ca4b8d731a3632ec1ee83d307c2069c0dc8d4f03be34ec0ac81c5169503264088c5b18bd00f601e82ef05ca0b4410280c911c90b9610282d1007a0bbc1728dc505f60e12172c205012e0b4401e82ef06024aac25b420585a200f417783df07ba0f4c1f08205075e11c417292ab19b90b9601e82d105de0f7c1e992ab1b4a361c03782e52cea0b32238cde905a200f417783df07a60bd46708d8905ca0b34b3a806f1b750ebe10286b700f233ac6e08d8c840b0b4401e82ef075e1adc10280791b760bc46d243af85a200f417783af1b8a0bc49558dae875f0b4401e82ef05f20bfc1c2d2ab1b450b961d883ad008a0a02168c03d0eae1d241ef83dd07a60f8416882e50d6e1cac39792cd00f21d446f7880525e637cc6d28d8d05ee33aca8d80a103e632ec1658d731a760564158813716ba2d8c5b086db10362d5c1c28b5885cb0b4401e82ef07620ebc6f4896308e2363417c8da505ca0e1c930447185de11c24b1c03d05a237a42848d8d060633aa238d42d00dd0b461688de90a1237a401e82ef07620ebc0228a7712c60e0467582e505f63692168c03d05de37f403d403d94a22f3c4d382d10e0a346c01e8ceb1afe36146e58d8d08e20c246d2833f1e3911c61688a51179e00f42388cea807b2f3c68d89a715ee369438282d114a20cfc5998d8d11b60f7401e83df06be199450a8dca966733046654af796660b42528cbcf134e0b445288d1b197633ac57b8d8d17762ccc6d24bbba8e2482ca1b4af7979e294467582d115ee2cce9668cca95ef0b444d38bcf1a3629446758af7007a0f7c1ee8da506be0cfc579804516652bde18e8cca94a30b4401f8963179e36344d38bcf1a36380c02382d115ee0c245284af7934e380c02382d107620ebc930838705ca2946a8f8da493f3014c0e749a7807a216e5e78dee85a32f3c6dd803d1bde0b44153870507be0f741ae8d1b0676476c02480531976372c6bf8a1519d50b465e7838b05a2216c1598cba90b700f4168838b25861cca347c3ad07662eea168c2d107172f3c6dd42d1979e0b421abc33b23b50b4601e8733007a37bc1ef83dd05a236941ae8a5085a300f43a8874907be0f741e982d1066e0d5c5e68bdf0d8a2f7433c932f17c500f601e86b700f2216c1c5872b13f236346dd93c705aa36949eb87050d1e193452788c9269e4d8a347c03d0d6e01e442d838b0e5627e46c68dbb278e1ca41e9874925e60f7c16693d705aa00ac6d28dbb07be0f7468d934f06aa1a3a01ec03d1bd11a3e0fe8bdd0d1e2f8a01ec38b10b600f40f889a700de32ec6d2803f15ee258e4b1831b16670e5453b4af79c06011c3ad87490cbe3634931802b0562193cab584df2441269e01e80a110b500f61e983df07160b3442d87050eb61d245998d1115ee269c01e93c70cbe2b9a01ec3b1075a00f257bc70510b60e2c5998d1107a60f7c16682b315b21424192875b0e92197c57b8d8c966734441e983df059a0ec41d68b33007b00f49f84b3387a60f7c166875b0e920ebc1d693c70cbe498c26f8e03008e587c2848d8d0c9e49045e9887d110602744a888e70d7a0ddc3e1849108c12bde3278ae68717333c9f38de90a12333c9f38de90eb60f7c42d8d7f0ce61d241e98dbb016a1cb46c292f30cbe36343278b2f15ee2ccc1c5868527b1333e42d8d7f0e0a30bc66786b700f2372c9a792c300a6476a667cd7f00660ec41d68ccf016601bc6e5934f00a64f948ed82a727e30c9414053e5a69e3634949c2ad23b5333e3ad874927de5a7493481bf0cbe333a42dc85b185f2f3c68d485b8e0a4f9442d8cab25260cd461793f527e2372a9fad3e510b632ac94983df07ba0d841688355066a285602c85111bd23fd422286c514294a4e9f2885b19562f3c9a78da5012a4fd49498dcaa7eb1c149f8c05323b64b0c6654cab979e33aa42dd3e50e0a216c03c93d7269e346c1598caa90b74f94382885aa7cb4f9c66593e51bd1332e2888de8996b485cab08520995701248ed485b87be0f741e983b107c20ebc2888cab1996012415991db065e0cd442d49a78c9a193c65a8045134d4f9e35b872b00f236ea961c6b700f20ec41d682a7055a363401b92c305014f962848ceaa7b32bb4574867915cd333e3a4875d199d4f5e03c8cbaa79306cc9f753c785660ab465a534f87620ebc197934f1a360cd46d24d118a1236ea43cc3351a2250e208cc477023221e29a8c65726a1411e2d0904695232a44b6e53b79ef20cfc85652a989061e8a77cd11f1e8a0bdc8aa427f84fe3be476c8ec103063bba3a7c74f0a91090601b82409df33be49548eb29df306440c38eb0994f329c17f8ef8a75714248c653938a1239b29c8d047132a515277cc2f51df1) (ReplayFast.packedGroup 6 0x4408546ff8b96058a150c6f905421bfa1c1c497070527b60e6956292cb329c4f68f1912ca3c1a653c9ed194d36be3ee83c7064e59c269cc3270da52f769ad926f278a480a2a2c7e70a892dce193901495234d6c29e93dc945716643da85cc9017150c64e913e8a8b5b742a28a908ddb1f443f1943f0cb614fc34b8cca8493070c11740899922324c4138c4c80e301c40c480890a16391a084c8032781022628581891b5e063c3a48181011242142d784b10fbe18cc6dd8d8b0b32042412488630eee1fbc997846708c20f545ee42499b16166438485af09621f7c319880b287a08cc2308123064e026a084c7290c6621a45158d390eee03a611992e3265d022628581891b5e063c3a48def0a16062483d907f0c162034084906b1b5e1c8c3cc80391d9602243f390810e720c046488c2b0b7e115c64080e9188d02266d7880d0a1606240c0818f0e92042483f80391d9641ec3cc906b0e46354c6a7808904923dc45b990770a02083428a85cb26020a32124d07f101a420c39b89cd278102266d7850b031206040c78749021241fc83d879920d61c8c06e808920ee2dcc51e4089901a00e476584f500b214042e58249011208a40454249888a203424f846708c209d43d28a6124e2347ca4787368213142c6d7818f03121d2483d8f711aa6353c06e8181049241fc3769077021242145b9c54f09ce576448b89350f32326c0728dc4821312b43ef81088ddb0a5c3764249807241ec25680b91aa6353c2ca862f0e12273c1bd85c9047208d45168b732102421429d815703ba1e6438b8d9101b64ecc908808704924e3c25c80230c962a4c33587308ddb00e405c84f500b228bca0d8d1f029e13f4aa74109817218cc11a85cf1b6615044e78109091e495443142df85be197a280c20d0a761504222805909ea00e427c85010b32135495286ed0ebd412637588629e3b13b430f96629d97494492c84c29c074b8c0af4dfd8f32326a038c0710a16062483d4df38ed2172a6f2c30d26b1351635583152db930b617e833510dd01c66d7850b031e06243a4818100e23792459c90f116513563c9879109a91dd618887748ebb13cc65d41fd87561da2038c02d00e207f483083151b7507f63ae90570a224204190906b09e607f23aec3271b7501c66a98d4f185a418403885110eba4202038c061012e415c5dd90830a2242043f38d8920d602fc1648070985b37cc83b80dd1bfa35146dd80951aa6353c3558709150a41fc32b8651121e362ca47908501fa494484187990fda30b26a2d0571a8a0c0c84087e70d561c249638d8910e22a1483f80fd210a0ac484192b9093e1fb43cc8c0c9bfb1dd46dd4df39bf641fc6f7c7091b75379628580dd147937666ec816a9b8b1e6430585909b7714448404daf8a1606240ca907c9b470bf44d54d898e56569a6c3c6691381361648793829ad742bcb554d6987b20f540f34d5b8fce2a426a2d06b05fa415a088c1110219229e02188a69a231f7418a941099c355146984cdd86265562667c5950c5a33cc2e34ca1898a1994b408ca099970c9c68a4cbb855600ac3ab4c7789e24892630c03b03425504b574c5f834e0c7ca4b4c5b87c60f5416645ed8bda481a5f1c19d05392f7e2308bdd862a10ca1bdc59506f52f4e19180a6979f04e42c940ed819603b25e6c5a102f12d8e0488d1e96c30c2c7c1897096bb00e46a24b59aafa51225a5cc6d2c49258e14c896305992cce02283c895ef1d24563d62503a6032ca95475b8f5a57c235ac3010eb6142c86d442b8d6a10ac9474a7785665aaa3adc2fd0eb6196c28590a28a7b034c29e4a158ab6137229ec041037a0f1c29e81128eb70bcc17e82ef0eb6285428790b4942b0bbc17e82f30eb6285428790a694a310a4175824b2721285617787748eb71d6c3558a848a8b13fc2a294ea8eb735a484e8d6b0eb51dd635585ab0486196c0228774937f1e6463949ab8e220accb5449a9986e08fc63b49a789ce53d24d0c7991815258e1ea835c8cdb306c9d18bf289b3017433684d89153199419b88da90ef0c5c10e483b8a4e1522402c54f0c12176a3d6d2ed01591dc64d093288eaf0124af892ed2465047e08f815c8e931d5c3a48ecb007e1dc46a5904e8eaf1d5c82447718a1241223aec65b0eb750fcabe8a8485271a9439587e8851b15041464067809a0a4c03347578a0e41323a4c50b209119f667e853f0419171602184c3152a4d4206ac0d510ed11be28b872926d90e961d2846f243a214225bc83b2b49120e241939c88e326fc5af44018916504a1dfc777080105261df88a90291102e1f482cc87631de420583cc825f04bc63043af8a4a503a1d6d4910cb650fcabe85c506f102960df80a4870b00ec1dc42fb81961b5a168c2b12cc907c61c581f101eb2f3c17d805f05a200e401e874907be0f4c1d883ad076625fc2a18d5b26b653c4089807f00ee4acc997838501e90bee01c805f007a1d745e782fb1bd20ebc95292fb0a061fa21d7d2cd1b4a33046c682f71a76377468d803d1b96373c1d788870a1e378463f802d0ee202621d7c053047a00b4925891110d651c4a3580cb1bde3794a588d4e85f7144402f42e5ad42080a165d2132c4907c61c582e500de07c416592951bc10b2e1c5850f00bd07c6172806f1a3632ec6b9805f012e02f41ef83dd07a60f846a781df038a)))) (q (q (ReplayFast.packedGroup 6 0x145c778854f1dd934de6fc8eee95ef073c6b68d7100c22bdcaa6864d213e529443e88c716960bbc1848a4f216d2d2e01f955895ef02440e78d6d1ae2139403785070c3242846be832328625294670887b1f0a43ac48895d921c11a0e2e995c8839f14240e78af700c2513cb1941cf8a1235b457b81cf2952011418d80a7030201840378d811f0e1864b5b81bb0e923ff40658b4b21e613dc69b41cf9ae235b457b80450636029c6b3850903020c6c02684e521ea3e1c3878665039e18649e689132d6e06ec197833f11621d247fe90b727a6106c3414d6795ee0184a274d35867e42d257bd0c91ada35c484e8f79217a02446b3806f064650c467090a91efe00fc5e981811b2a2bdc69a509d807e0134272806f215a1c3c33285070a124f3485390ab065e4edc6ca8d3506462f4c84e87490052060435593f6a19b3b94a978e98a193142c7714f83867e268a6b6cd6d1f06431628490c2a183165c29d964ca17f1654ac64f838a1635b48748d71009a01847c181cf0566553448c864d10e6279285ec50921553e0e6b88f831ada018403785091b0243d427b90e51a6e25fc7fe8dfb21e54296ac585430376554c9ad4d6d9f0635c46b690a5217e01342728091294a411443d90c512221704860946b217942966b68f831ae21394030850b24560aac8578921214a432477a87250d4a031428f90cd1dee1ca46628aeb27465122866c61f1dd9432665d8e98a14b3e0c84fc03f1a9535b67c190a5217e35b41d6909ea14b3e0c6b8804d00c24294062850b1dc6196c9ad8eb302b63bb4234813b1bf621ec4c68ef12426170477a92351d3142967c18d7100c2513c0378d3501ba024402690a52152170485690c910f6484c91a8f78a14b01bc69a8dfb21493fce32d86d29a6b3fcc19483ad2b1634d27f9c0911ace4d147f950c9a14a11a47f94f839f0618662838618a17f142c7734f839f0642e6283850b1ddd3e0e28390b900c235c47c1803f012213940378d7d217e48ac43d90af2426244449095c9280e432487584f7243943262e992e11f0942e60308507289e429a7c1cd711f06141c850d04521dd3e0e2838061214e030c0514f7f8a0e429a6b8d4271dd2141c865942921420ac42788d71217200ac0488d950b821d2486693551efd35c677490b921a23dfc0249429214235c4030806f012243242778509219e0c8c27b82b10e1e490493195d50a0e220c32686570ca2432c43986a3121e55f43cc85051f06434a85cd0b909de432285cd429214242e41558061059213dc0618ae0a89b332c959846a9dd3142c774544b8c2613bc28f5433848a0a22a14d4292857141c86554299ae2142c77483ad284f14248674771866e0aac1788770a83b0a1414182450f0a1d7aa0cc0d10086008aa0bcdfb1e79504e3c2840707994ace14d92b293e31c844f853ffa7fe23b2225c44b292d50463538504a817024c2d2953aa7331e049cc41218376562c2cd8120936714248c9412181a200ec4d981792596079c090843d02152056ac28441142d03ce40a881b167d03be079800301dd4e763f38900854754942e087a4853f0a7c15180228d2711549298692a6374e7498d87a297db2fb45f986330e7148ae272922aa80f13c4b3153fb89c613b488853f989ce314a9fac2ad1cbd0d160e9860b18a5015e02b82a483975a2c922921703960d12824d04910d11db6214819d0eda0bb29f8c2ed087a0b9a9f3c44108ae0baa9f2c09506b14f5e258886880cf009c03341f580a607d29e3c50723d14f06872813720690e46040839105994e467a0938f8a22472a9c1c507225d4db603c8d8ca6c7069c93f5359ada218da9a9c50722254c66283918ca60345bc3329180a5fb1e343c788608b5716ac19d83371f3516ae7d3833f2279102e1ec840a890b0d6424285aaa5f70734629522589fe565a6e0c6ab2449064e0db819292db0c844b6437b8c5a0dea1d6cdc107592436048890c8d03016434052f789d64d4a62bc81f18ad17b629585ec89b3145426c52f3812a02444b24a198a2a286206fc8c901bd486e289921a96fb267c5be52e786464bf262bc70518ad4b5e0c894b499e718b467949e58e1e2792678c4ed19e121d627f8874a59b074c3a441e3891e084c0f152c389121ef41898432a557122496b5297a642491a94ac02726314a3e2858f3a8f3b1e441f383eb0f1e0d5438146af8a0e46ca2cfc23d055614d22bcc2b30ead100ea3d94f32bb109ee2cf86ae84d709ac13d80228237046c201857925ce1e724efc9732372181c8dd48b38072167447692f70979062e76a8ebd03163cfa41ec151107a18bc947483d82a2053c0ab80391166144c28b88ed097a4a3c09485410a52036c0cf81d911ba273c2fb92a32da6122431f883d13be08d403e845491670ecc00e8151029e00e447684bd251e150429485950a0a036c99e8641033e22ca947c03911da12f43c092718a5215221f0c3e107a6057a937c0930b36523a926c5950a8214ec1c1524b8c5e2872912c429062a5732046c2bf0119488680682f320311be63908f2c85430a8495986f8a43b338425f520b82fa00841765207862e4932424c40d07262122901c243061a5aea41ec83d252d26be0498055135d19ce27a867290a30fcc12b8850a2470f5ca1d504f8b2a172a826c50922c937be02d84dc9b770124b534ca7803a) (q (ReplayFast.packedGroup 6 0xd842cf8c01862644222cfc4c5013e0d842838c010e4a01bc0e792f50062032c6d682f11152167c7448e8b1a5e3a344f8891f118e43a26d6c0911cc645946d692d9113e542c8b185331ae2459a97ac1b91c7a40f480892f7294a40fc8578d2f124241064f89040a283248cb31409f813e06ce0d99492813f142401f809f007e141c8a090c5212545062838b7b22824bd40658a111d124634014859f224e44ba97ac03f0372431481e5141807e43148b25065a0ca5172893c1b32d351c6638c870f23292dee0d98b7aa1d30bc4ab5864d2a9943160d9927e93f300c4abc46978d4a09ec28b86d10a0a11643f1859d0d2e0a2230cd213248e3daa12ec0530c3106e60dc912b04b920561d380d10376499c01d8211042e2054085425d837224ac8748509224e01bc26281cf04ba43140dc81bb24ce00ec048897f0a864d6c8a080b529de01fc6e390731f5e034c8c3810f248e4b943c18895232623e4b5189f92329450657b8e6ca24f097486281b900764ea49a5939284bb06e4495825d21d301840dc905d898a44a212ec50904b93de6874926684bb06e48628f7920ba499c12e90e906c206e4867c0c324cd097626281cf218a06e4ac582ef0376499c392897f0a864d6c326906500fe3e547e6810f055a43341da891f118e0972832c4c509ed41769d485091c653de628490c50372562c1779065066a433c4ee80531ef24172867d0c503724ea47258d43219e3a3a874c97f00fe429282ec4c5039e4174923872521d2449a832d0c5037200ec2629141039e1c9466e906522ba43a492352c3a96e184490992f4a2834ea46a18e8f1c66392c867d2e51d0943160dc90bd8076352a0dcc4e303710c7e18f9480a09b38cca528f94958301345608bb88373141c0dc81f321892b0643e8261918e293a0dcc9dd0a1209840f985070076131489781b9292e5a349c282ef04e63a248b2864d05db0ac4a41426193ba141c0f984c504c2330c0e782ed209a0684560504d8a0e07cca4b82ef138a45049d580530a1244bc8b282ad2d4d0bb68a092470a12433a130c50703e61314139864d04c206b40d080c324c20bb456042618a0e07cc26282730c9a4fbca4b80c327560bb428496c903e6141c74491e9212651dc1309663099b479430491d885db450460082ef209a4eac85e82ef00a6476c19785092d92059417780531d1247a40158bb9257e51dc35885bd10f608ecb3181c303a6244417685ff23ca4b0c26651418e321c948c6504d80a6450439291db066a413282dce4920b64114724909520b635640158ce1056259948485487838a0ac42de54858e4a2baa8a0d10b1cd64504a41c23d257d52060dc9496a8f3396c5e58e62a8ef24744909213215e485ca1c922b065e45949b4912e9f97184c3018fca84f7145c13d545f8a0e3f4aa2dc5072215515e2839166a8ab141c8c7489f809a00a409b889f251130ce2848fae86c70d8c61952018e5a480237dc3270df5514e832943920e5227e44f836ea8573c6ca1c8f2aa853141c8ec533f87da0f9c0ef933ea84f18ec55553b79d3635ec78253459dbe0e9c76352938b364a4a993c6250c223d7a96ec6ab062a2a12949c1ab1b813da609b8f68a47b030c9a1523baaea50e287ac6a5289143ae1779558a1d355d486650d389ee2a9a868c87f01dd42ae85592c8a19f484c48e91d9219b13844b34bcb80a62f2a865cc5f034e5412864c5091d1143162848fd2a17b142489750b98026555a854c5170f6a42a285bc91d0a3d42b6015828a930300c44c050abaae258da854c5172bee3ba691e850486e30c2c36741cf86e2073c7744df98e5637e2850c039057e26da66bc72f0fe6335c5acc4b916b142762f087c1885a1f02831c5c10c753b9e3cc8ee384aa30a2636c05318d9335e3978987930e23b24dbc31d287e196c29d957d0da21f3ca0e41cf839e0dc44db850b19ae43a4352872b0fd242e26fcc3210fa2569a66bc50b0072335c77a8e990cca27e438784e31232246c47c895d1136248428490b90dbe433428f8ef3065e0c2c35594591dda509430f8b8316c23bda0e7c1cf06e2418a4dbc50b136d35b619386ed0da126de28489b690df0bfc43749b786e23bcc6b683711dce1c942718df91dda3a640298f7f1de2360477b87751e3a26dc7724df99ada1a941b88ee7039e385439280391dc637e477280951a220c5477b94251d3203040298eed0f3e187c3cc8f7f16563bc4ad1863c9bf30dc4156872505e237e282fcc1d01022bea6fcce991afb014cb534d6d86e23bd477384e32d923a62636c33f279d272e543870286e30dc46be93428c3331b4a2843719afa35b401986191ada0dc44e54619aa3218626becd7d1bf22d2e18f8b4a9bf335f405a8d6c9afb030c0198d7d1bf2352c8624df99afa030c01996b91a963374aac82ef284e37e485e8509247642da7bfc4e10c1243dca354f798e4a4a4a6fcc5091f0d35f64e580c306e3186401981f3065649fc0c081a70e9235f4697850721963e147fd90f106e23c748704371923e2474458921327a650e490b841b216a0cbc1b84d9580624c9a6c0c6a50e524b726bed42b0a0e3e1487784e32d9135c667096429adb417c0e7c509039d359e3ef8cce947f1e4451f4af7863e55620e7caf72c662bdc0e78d6d1ae2142c2728e99294a411443d8ef512221a9439595c928ea) (ReplayFast.packedGroup 6 0x4a8404885531b8e461c310953d2326167c8ca87190ba743dc9e84553813e0b5c28493a9098a08240d48033014e0bbc0e780530e4a5b2496185d3226a0ab46be85528ba71c940d480a705de4a8404885d3055a35f447e91691b62167a2e9cd9d2266167ead18d330d5a130c1d4d4ed08850b5e04f96b90a12027c10481a9012213149f7954d018613dcaea93fd0c820b5c1d4910d1cda167c82295a323290b5e262809f2a9a08240d4859b09ee525c17782c92bfa1c945f6866d0bfe0b5c39c459f9cda461c6fd919288db34fcad1862f03b204a4427409f89c6027c68b846c8ae30cd44d1446d89c608242368507007e14249b18fd283f7066c0fd446d8412317c262846d039e141c2cf85710412174c8c7870f2d1e23e449089c90a3d174eb648bcb11fa459a2cfc5710a0e1424104859f18be174a14fc29f0ce5174e2e994b123162f2c47e91628ba746348f28bcb2a6a45922cfc507098a11b40e78053041254f49618c5f230915c62838509098a11b40e78209037244bc8038571225a52c489896c92a16442ca8d8e5a8ae306e48038509225e131423681cf00a629ec9618895221642bca8d92891cb5154e47e916a88db08240cd81fb0a1208240cd855308da15c4a2a904528b515c610496c905661c94a4b82ef1afa23f4a2b45538412066c236803f292e0bbc2a990c52631154e10481b905661c946be85530a0e459481e912f28ee54d4014922b2cc647942de8a5310f5154e1598209037252c41dc8507202243fc8b18029245616f443d90af12222484aeb85d32cc511b61048d6f224a08240cd8d6f007e0ee4236850728f111b62838e6a8413142410443fd8d4a1fa2104c46d07fa08247b78553037208241fe8fe3005241cc04f8091098a15c40e781371c0a41c4a8585c120e915c610483fd20e6027c2b8870920e115c61fe82090aa606e47f18dfb20d9154e1fe85710aa638b4a8d8f768aa715c404f8cb3013e08241fe8553098a014c2b881cf00f2392c65883230b3e390c3c38e4d27a223e4aa686570ca2248448789f116c2393a3c3c6ab06461cacb6e459f8b3e3934314c70f14d5167e39586a52db915c604f820907fa154c8398209013e0ff426281cf01223dbc2b890710b8241d4387968f11f224844b3906c8ae354f48364553a75206d4722948b1c950ff628483fc8a6b34cc96f43fd87fa11b65a5809e87fb11b410481b907fa407c8c38faf248e07146a0451b8c220df4491851e89371c3c28f446d8412027c26281cf2d7213149d4954d0c9a06d4a4b82ef184e00fc5bd8d4b228639b4560910c875313149d4954d0c9a06d4a4b82ef184e06e41d49001203e2b04998900a87534ea471b95871c7d0826284803f041213141d481cf06c2027c39283fd2116433448e921319ba514c7bb4209813e5ae426283a9039e027c392849b07fa146c23681831f2a3f6401885951f9a04e431090cd123e249c43f88c306de08242998495037e270c7ee451b83723db224dc7250372491c44f9213123a259c84f903488db18448a0837c8753142404f83a907fa422c7bb8d5f03723fb49d48e4b00f202446fd89a321320cec96f8d3321350ff601f8d4b013d0ea604f96b9213e146c9d481b5292e1314aa6864d03d616a40dc8b7b0566013417787250b3e032c01493950a6a220c43d90af0752239c439891112420dcc1bb89790d461324a03846d0f0e20cc2b883fd0936242448588f51292154c314459f8b3e3db228dd3a9037238fcb5c80cb27522dec72e8e651c6600c411e943900a6146a30cc2ab0b79167e71f900903fe404a04fc507013e167c30c81b902b241bc26281cf2036227c7d546198a12131404f806f039e00fc28380910c32348c6ac90931eea014c96196c9212242546708d810986425c299908713e218943cc8139124224542c94d238c32131404f87250b3e073c2838183113e348c7e9943f28ba196c05183290a6602047e48283027243341da90d1123d348e69184c5013e073c30c889f0b3e05642838fd31f261aac18b82ad1b5a3f546e1887313ca193436686d10fba1cda6e1c725124a259c7e44dad830634447eb89f1092a189449388c3041204e47e44d238c32131404f81cf0a0e227c3928fd31f263e7c15682f111523f546978fd713e212549a4489fa48e071480e4619898a027c0e7850703723fac81e8f6b00a6491c96196c9242640ec81f891d1b0241022cfc5090b3e131404f806f039e141c0dc80910c323fac8498e4920de0c8ca8590951eea52a482d94308c33167c262809f00de073c01f85070372024430c8dad113e0c6c6578dc325b25424a858fd11fa6348c7ea8ce10d2d370e262944f1d1136b6262944f207929ae3328c6c8c33167c262809f00de073c28381b9012218645358dad113e43a426281cf1d1238c4355896d248e3a349098d71923a27c244fc0911cd646346e192d9113e542c8c585331ae2463a535c1b90a0e027c26281cf0c3201bc0488a6b21d34b6444f95092a163f442998fd31a4635c47ea4a6b9cb629ac71846199c7a401ca52861910f5167e28484c5013e073c28381b90b3e3fac8498e49009a542c9449095215e24844f88d2f212d167e04f859f06c2398e061969c9b3351b4441459f898a027c03781cf0a0e06e4048859f1cb644bc6cc900725b2227ca85912d0a6635c4898459f813e))) (q (ReplayFast.packedGroup 6 0x3a340e786210a3e247c492891d124221cc9098911122a491490b92472d165a3caeb9537038611dc9a281711a1634242a5854d0cc6199c09c8b871eca33c429985390986193415781cb11f627e439f80c70f5255ba5c3c72f0c5a319c5c3807f1af93a360298f7f00721c244e44e4d8c3e5b3a6bec72f0fb61fcc58c862b16b1272628584e3013e131428c8f5d19fe1994b478c6d12323c5c4ae86df06161aac4b8832f284a2e0ca2c496b8d6e01e428584e3013e13144b587050e1e1c943908ce31e563cb46c090f51e4e195c3288d7b25ca243c0e789231da125ae029850b013e13147bf89c912d6073c6be8f2703da17026bec4e30c42147c48e9213248e014c7bf850b013e50e46be8e4d0b8252c404a8ece92d7014c7bf850b013e25ac0298f7f0a16138c04f82ad19ae35f43848e4d855a3d7c3cc8f1d124a21cc351864d138535f66c08cc5062a3c5a4e4c50b09c6027c26289c9039e188428f891d2426244492292472d1e070c76f96b1285527260298f7f0a16027c4e487091eb92726985896b8e123c9a1fec50b013e3d2411b896b13921c3c382850b013e0ff47a749c98e4a142c04f8f2292d7011c11b896b1392142c04f82931e91279632b86510972594a4e4c0530a16138c04f84c51e460ab466b89e5039e24244e48f4893cb027c2858f231e920ab466b850b013e27944e4cf4b13923c4a4f2c2ad19ae142c04f89e51e25335e1788d7c93cb014c28584e3013e279428f891d24264914a2881c317c63b5a4f2c60f1a223d424b5c047046e1adc03c850b09c6027c2628f4f0cca5a3cb648919123623e4791895d1136248436e92450a3e17544b581cf13e23d2467b8f4b19ae3d424b5cf490e123d2a023c2370a16027c402896b1d4e011c38787211d5a3abc352896c808f08dc1498039013e142c66686b700f2138c2628ead0cca393c7548cd71d5e187c3cc851f124a24744908873122224549d886a127a2193415380472c4e4d6c2998e9519e204cc09c80850172073a4b5c50b013e25ac3928e9e93874b7478b496b89c6131474681cf0c42147c492887311ce142c04f8e9f1d4e0ab43f389c31d5a39344b583771d5212546678eae93870ab44928873123e48e499489e50c9a270a746c50b013e3a7c1568e9d0a16138c04f8ea71d1a0bbc7268cc510e63abc4928f1c9d1b142c04f896b1d19393615682ef05e233144e18e4d1d5d3a76285809f1d4e3ab47278e8d8e123aa250fc70f0e4a3caa402c50b08df027c75242378a0e08da171c5170bfa13fc38142378a16138c04f84c51d1a0b8c2848e271eaa3aac02982370e1e1c847b08f63081e3d6c2378d7b25ca245c0e78edd1286201405c8587896a18cc0cf8a1e881f240c85f81c30a9648a492242378a16027c75580531a0601e427184c51efe3d6c2ca82371ec2145c207851f124a24744a29213122257a492295d70c5e18b40e1854b039e3d8c2fe92470f321fac76e883701261f0c6998442881f187c3108f6306f6073a11bc09f0a163aac0298f7f1eb6165427184c50cca5a3c48c891b11f2257444d89210dbe1b74922851f065e1fac0e185ff0c3e18842fb8f63039e08dc05c84b50b0e58bc1d096270b8e1d6420742af855e1e6c3514e8d8a16027cb06850b013e14247aa850b013e0b8c2848e270e4a3a3474e896525e61ac4ad18f5b1efe014c7554e9d8a16027c156872512d63d6c28b859526ba3c646be8eaa92d7138c3048f7f0a9e147c0048001123e247449088c71222245412f84c70c9a19e44b596269d1b142c271809f0a123d8472dd6c91d55393e271860921ee3e2a171c50b05c5339605c8ce48f7b1a94395834b0616201c10e8d89198a1dec543824b0f7939363cc93969c971f9c39784af12da356c97e957c9c8b1f6c31988550c5655fc3674e438a76543c3fa885f10ca12ce259932e9c6f18cc6cf4b1f8cae194458f4e2d8e5255b23dec0950696412c85492808f471aac4b644a58e560d2c18593a120960e7c54384a5096a23540a385170f7a1e8a6e1c1fd0b9936b62348f009b3b027c6afc5071ead0b8e04f82e29ab314247b04683a426244434192449a83027c691c5071d4d252604f894893af014c270809f2bb24b944898e1318a627e40cf89d68bc7178c9d94ce5895a492a659c3212bb932c604a913e97db1f9c04a86ab0a3207f42824b218a8616ba529c59b0325272604a85c093874b7474e49798a9e2c823c2c7850a9125262848eaa9247067c6c5459f81b2576a237cf4d28d63d6a236c1c327d50b5e352846e8413141c79241b9a70a0054a00409f813e2d2c271809f03720b5c84f8c328373027c01f8d4b013e06e416b96b9013e08240d4949705de1c942848f951fb622a447e8fa08373027cb5c809f007e352c26282d7013e11b49d481cf041206a4a4b82ef007e4a840dc80911292248c2848d2b0b3e3f62491c7250c22147c48f891d1242231c4888915124614247e68f951f4204e42a782ad0062131c8028590929323f4104446d813e00fc6a5809f041206a49f780c3098a024404f820908da0b5c0dc8923129214247ec49498a123f346fd8e32924714247b6490b8066352a484d4b70c2233923c3c2b327e90b5e16b909f013d0dd61ba94388aa7183c28f42d7813e5ae416b437591320cd41ba42d78a12027c16b93a9098a073c104803300a6) (q (ReplayFast.packedGroup 6 0xa42de42278a12089a237d3c5008a130c4e0957a844f17e423780530afa13140e7809f00f2272427082271e521c947bf8f5b0a2e1654317840f2bd23d8c48e8f1c844f138423780530bf215f426281cf008e027ca2e8a5519c6072c79686670e4224747bf82271e4d295627080530afa027c3928f7f14aa247478e8a7b1a1e360467f41cb8e52072a52ac57d098a073c023809f2426244490b92452872575c19781c30a964a449d78f16939301e42fc8047278a027c7a68cf713ad11be284846e91f7027c755446f88de13842fc84c5039e011c04f8eab0cb650fc3848ea90c123a7cb31891d1242244448a853309c213142e8854f0c120744263858d0cf21e6464186331d5d17e604f84e30afa35042838f251e92458404f80530e4a3dfc7a980471b023d643ba8f1d24763c5221fc43f1e2915f604f88fb1ab223ec262857d039d0e7652a839c8afb14245c385d501721c3c33284e3008e027c2628eab2d1e31b448c88f91e3221cc4908a45060a147c326968113923d349d884b90afa2c722eac5090e1e19942718047013e389c755816b18da246c47c8f192d0e4f3444d8921060a1fac19792450a3e4a340e185d50bfe13ec27f85f91eb52e1e04f84e30a122b0672d8f2891f723ec5604b378a7650fa597d0a1289d2b066ce809f1a161adc03c8a7b808e27969e289d78cb650fc29d8b7292473c347918f831d7123ee26281cf11f6248c4b549c9806e02e48c48b169247011c18e86b700f21314022944f0cb6462405c82bf21421e34491496b8e1e199427186b700f2011c04f865b287e25ac6718e9f2afa31b4a3383111e1925ae023943f0a76196c9e284e30d6e01e404f96c9199a2dca47dc4c5039e011ca2784c5008e00dc47d831d23120afc05c865b29b61fbc491c66527b22cbc3488b3691f7213c023809f28ba137c47d44e5809a1394023809f0cca1c3c28393cf1d4e0cbc19f92911e2923eeb648d22909f027c10448058b2a35223d4c0132c511a0e35495428cc71a9c4e044cb83a23212023c09f0a16011c8af84c50996073c285809f008e198c34193b71e011a0e26284cb039e142c04f80470a0e3c0c27194b11d9a3a6c923840f242635c47854663813e011c2858f090e1e131426581cf09c63c04310851f123a2444b478e9a8997142c04f80470a0e3c0c27184cb1e123a6c3418e170cc61c143908f0b1b023c1466d8cd903963c044bf8dfb1d691cfe2a995752c491a0e04f850b008e132c78485071e06336c66c86630e0a1c943908efb1e161f6c31984b510ca1fec01c81cb010d198e04f850b008e3a6c2658f090a0e3c0c27186631e0a145c2ca862f1b0257a4785891d0cce3c02331c09f0a16011c74d80531efe3c02265c50b013e011c2838f0309c619943878e9b2d1e246448d88f912ba226c49086dd248a147c2ea87091e090ff65af808116e9011e28584e3013e13140238509208a529443d90af2426244449095c90a960ff492281c30d06141c2658f611eb63d5420793af0cc5132e28386830e7e011ca52887b24260ff490b832f09c6244426586610a16027c3d486a50e561bf428b87e91ea51ea602394a509c642bc49090450a16027c3d48f650cce3d3a3d4c09f008e5294822850b0d063d742838f570e7e21ec90983fd248a070c27189112b92152c397862d0fb6213c36786cb0c9a142c0238509208a027c7b0873f05de0c2c5608f1a8d07011ca52887b24260ff490b832f09c624442658661215e248428490450a16027c2628507261a589453d85530d06073c28f87051e9e3d3435286fd09f23d2476b89231ea10ff602384e3294a21ec48895c90a9642bc490850b013e0ff4402930d0a0e199c7548ea7217e3aba39fc4e3008e018426284f70562027ca3046df817e2b82333c7212c89154e39085528cc7073c4f88f6288ef13dc57043fd808e4114285809f1d59011e283804687f314dc5e742e3a532323a11bcbf524be0d6c59541718d560c54b304047846e142c271809f098a011c7118e2109ee05c41718e2907f238942e08d81002238ac765879914d10fe6023809f0a16131427b8e2312fe38440b880531c4208dc27186091af64b947bf81cf1c261c9439089d70b36386c7158b611c310b8e28584e3013e1994387968f2616393c63688f91c36389470c89210b2a147c5b0861f1c5505c6023850b013e383a023c237008e0ff40b8850b09c6027c262803905c63c941fc8f570e5611dc3908f591b023d4c304854f2bb235ec97289171236073c76c8c531286226c05c81c30bb2485c3f5832f028e55449f184f925664be49f5854d8e8a130a23bc6a500a6142c271809f1efe3d4c6c085171eb251d430f90b687f3142c271809f098a1994387968f18da246447c8f1512ba248436f830b0d56147c19782e70c3e18845438f59039e1cbc05c83f885c700e4285809f02e233ec02986b700f2138c39282ad26163dfc66b8f571ea63c543528d81012a3d6490e8ce10c3e1e6478e84c3124a2474490853324b221cc90989150b1a1a8492292170a9619840e1832f05c61784726808117fd05c64b5829302e1072e3ed90f50c6627920b8c96b0d6e01e428584e3013e13140b887050e1e1c846858f650396073ca9e8f5d0fe60abeabe896c83970c84722417192d60d8402986b700f2142c271809f098a3dfc01c89c90b2a) (ReplayFast.packedGroup 6 0x11c69790c526c634e444c88e7191e19243458723006240ba69cc047242e50e49a78da71a7131e601f86b726da363c87d900315820cd488d8c7926c6415a52fc053008e0bbc52f9261292e02cc0d38d4905e2369c6d28d39958234e26a4d0a324ca415a6a0c2fd05e643ea1bcc3610d4a517432d8d092922028c1948379224e030c040925c9a73011c80690611ba64542684cd0506c2143c0c54d058d6e181c0238a508f5f3e3c7cd956b0c9a1eba67bc79918e62ce40408c0a991f455c45590b094a3143c7df4649866a0bc48ed452f8b4e19242978022928b062c30345c38d4a33842e18504907f23041568e1681a7034c06885a68ea71d4c2824477907e56920c5c6a5008e13147908945017e387c27582b3031644dc16484768317011c7908e1f056613ac05f80531d7a00a4af8887b2426485ca1c832f1e224a44164818b062a2b620c5c2ef031525160238f3f1e42251479e84e714a2323c78887751dfe0ab467b4cdf901a337a67bcf3d1a220c547a38cdfa5321e6482f8bd6991f139c0238ceb19de014ca4a8335112a23e4aec8f411b023d1c39191db055a323a528cf3d09ce00e46758cef0d4a1314177942519be3c4404a8a511daa477c7a08ce10b121b3454392af0439337e6758cef05e2323e21f8efe928b323c0238ebd1e421a9402989451dfe0ab4018868b1e220c540c58d11065e3d1c39191da8d170ab40299495066a224c44a88c711f255ac8ed868b1a0925161938944991f0bbc0238ebd1e421a9402989451dfe0bc40188f1103160cbc90b889511f2323c2738f3c991f011c3528039284a33ac67795370cc216247a095d91e79162604a8d3119c209ec2ce858883173af4b308ed503164fda4a2c0471e42349c7a387230d4a00e4a128f3f00a6517432d943f0eea137c36882410a921d1479e8f110f86149c29286730c2a1e64a4a8899112a251447c88372bb21fac7a085170bfa4c1c381461da5223c42303c0471f86187402386a5179e0244647872b2a360c8cad386cd0ef6193402f94a92886525c32886071c5e3e047c78181034242a401594a505623dc47e0887d038e22c446393db02d9323e5e781f3008e3e9c6478cdb807e22be457803f0871323e01990c5008e323c2738fbc991f3d9c7df8f811f7a28046978fc69403185c09c81910f32280464783f899b30a843654cd781265452647c915117d320ea44941497eb2bac573868915d9274e4e98e69055a396230ec61d008e3f0c0f98ea293a70acc158910691830acc637461d85de011c30e89d31f86181e02f80470d4a1caca188d890cae19445e78091285a525ca8d90a91f0206047df8f671c5e3e3c7e0813709d60ac430388c1038e317c7b84bcf808e3a8a4e9c04729523f0a30ec2ef008e274c30e8061179e3aac7b68fd3209a525c43e81a710fe3ddc0768fcc979f0bbc7519261007e22be86280c28c3b274c0238fc31f4e011c75186a505de00fca129497030249847df8d1b1ece38bc68e8f8f01660bc47c08f9b11fa34bc7b88fc70c3a12545608fc106fa071c4574ac1812234c413d859d19c21d7c3a2964294bf400c178900c94730bc470c49d3808e274c03082ef1d4649844f8d1270185274e02382ef1d4638bc7e1949724c2517432d86a5010249741bc496b8d4a0c9c14a49498cb627a247dc65b129123be3928e6a884f36443af83ef084e11922eac2bf0ba9174e2a185d28c530f1c0d78e708bab02e452645d3863228e2023c50b008d10fea1f85470a7e51fc32d8d6c844f06bc66583c702a2274a04fc15111dd011e04f896b0ba6011c262944f0ba9027e4b5809f044e07ac47d843f00de011c2628d0b165e35622e9c50912d6027c21f804709c6297c02988fb044e07ac03789f10c523d34310870f0ba518a6271865b214229143148cde93e3342c8508f6092d7142404f843f09c623ec4f8896b15812e1e0e181c5074e3b7252fc509087e011c9e2822703d601bc04f8ccd13ae3aaa4f8c43f008e4f1447d822703d601bc04f8d0b13ae3d824a4c7e71a7123ee47d894913e214245c343c98b36011418c81ab14be4a1c0bd86550042036421683c8970f089c04f8f5b1af63d324f8c50913e12c662ca8b1893e3138c21f8949081e165402393c511f6089c0f5806f013e340c7b189f1123a484c48892472bae3b742a58b198126533c699964c929323ec4a44a3988d606f41e38a38950b150c48795670a0929ee0de854314562a4252ac5bf287d23ee21f84e5008d213e1938a8489cb1a943f38ff8887f027c8b0843f1a82138c023809f0a0e3d5c332870f2d921394636884f1c463c5432d8a44887f027c8b08d4100a6089c2718047013e141c52a8f2525863d4c6c08f5913e224749099217287210fa2c3c4f7018a2c62215c24308561dac96080228afb0c9c71642278a1223ec029857d098a073c04f84e3170e089c53d85871eb6145c2ca862f1a8657a4762887b08d23d322c3c09f098a2e1c1138a7b00c23d348948dfb1d89089e04f8047098a073c2be822709c62e1c47d94a91c4e3d3402280b90b0e3d6c317840f1ec63b2c7264587813e011c26281cf0afa089ca5484e3170e389c05c8f4d11f6014c7bf92e50c121c8476e8c530b0e3d8a5c3c09f22c229ee113857d14ab52a402348fb808e15f411394a911f5272675881d31d8517e639490f489c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19c02384c50d4a145cad183cf002235043f38ccf1d9626b4252858d222e1e64890458d808e00bc2c6868b0f32455a2c6c0470d164532252cfbd0f323f1a1ffc947112d0b4602382d121760924033917909ce00e46df81f1098a1c248be854f07fe24bc2369019094a166c0cf96771b16159c7968ecb0f32182c6e2858d0b1303945d544a5808e41ac2018fa688db00e40a881b11a8e150c9ad8561163d0ffe8bc84e71222575c7d342d1808e019c8bc84e70d4a07b4ad1917d2a7a3e9a0a0c14114d109260338047049239a427584c50d4a513c88382c913a60b4443d891122f213dc9868a072b4645f2173c0952b450926124824f012e011c26282e71cee0b244e984f709ce1b7a173c249049e025c26282ab059213dc27586de8493011c12490651cb10a8609785668493019c02384c50d4a092427b944f0592445c80189d309d237ec50395a32235092682e806683eb0c9c31480211a2906660ee878a831718344ef40df855652540f7889501be018a08ec19d1b81019e3528047098a062c0fa917b1bc21cac0cc8e79009a13ac0339027023a009c68282e722320ac4a5285bd10f60a8490991c303a652dc83e846d21ad04760fa804700ce409c0f98f3e80cf011c0fa81991cf213ac0c5917b0e561a94014811d1f7e0b9c88c82b1294a019c2de887b09f2145c0e192131222470c90b953723065994197866120fa435c1ff8146823b011c0fa81991cf200a4275818b22f61cac35286b70c0e3cfc08e9119056252942de887b28ea145c8e181d32cca41f457190d6823b0c8c6c494310ef60244014872b1bc21a9408e865321ae42a409b8e052385066602381f51f7e014c0cc907d2372139c12491c305772884a28424983ea011c1739119031645eca8d8f3f098a3efc0cc907d0576435c05c84a5229e0bdc12490272372139c6c091c925321e641908afa857700bc0238185248e07144498889116202640b782ef05ee106c825914e849307d4023818b22f6546c79f82e7223200bc0cc907d1f7e014c26280710196092486b80b9094a453c17b823d288d09260e2940c833307d4023818b22f63efc15d9027296246e48e184e72bb254f448d90d7113602e40a88199248a12b412442e7808e07d40c594a922f50aee02381f5031645ec7df80532a363cfc6f18de1295252c488c91c305ce128415d90d6894300b40c79215296d0b9e17b84a1229d0b4602394a51cd107d628781f48587428ca9f911683eb07d40c581f105ce131416191370b121cac16882a1008e131463e85c328863b5470f8eff26fa3d022e1c0470b86178402385ef1ca24df43a445ef80a6011ca5b8895215e52940f98e1e8bc307cc77f45c3808e39ec83f911b21b200ac2759486854309cc32880430d4a145cafb82a10ffe4ccca8142d1898a44dca58872b0d4a011c16894431c3e3bfc27594a508da21ea168cc611dd6387c77f8f41005613ac16842c385ce1a9402382c30b121caca8d8f3d1daa139c8ef8f410a2e360496d8f4726c218543cc85c301722cac4d685e08b873bac31e81c514fa2f1c2f78d308b1307d435b81f312890b0e0fa82e7008e52c4161951b1e7a3d0427386012a7a314c77581c3017205440cc84ad045d0b0e0fa82e703161adc023894522f245f466184e72a7a42ea0fac50f031607c417386a5008e162439594a903ea0b0ca218ebd1dfe387c27594a510f651d428b94171e810ffe0ce896d14bd0b0ea548053008e13141618cb30b860c8ca188c7d07fd170e75e8eeb24ca3b521ffc04707fe3bac7fb8d750e9202446e98ce121b10ffe0298047098a0ffc01892651daa391c6a98091026e3384702907e87ff34f475e83ff012200fc28b85c29967352480142c380a6011ca588c5f05850ffe71c902900560b42161cebd1c3e3bac98a8f4083eb52a43958047098a546c75e8eff03ea3bac05c84a51e220ffc1618ed487ff014c06589f91126563c65942c3808e546c67782bb81721cac1908555033a32cca1882bb05860d3ca8983fe83eb011ca8d805324ca3b54a588f4103ea31e62a78f3c8b13062c17380530d6e011c80c8945007e1622236d21328ea491427c846c983b014c02394b7248e41fa52fc7a502f5162686293632176499483542e78d6e143c30342d5950e51320c5c18b03e60b540c58d05007e011c862936305ce435c83e88b5112e491a173d027007e378c6f086a5065643149b1942521ae41f4560837d2385062e16a804705ce409c6828361031613148dc8a5f229e1dd488c82fd055a139c18a8d1123924a643cc8cdf09ee3072173cd0506c2062c16a8047098a378c8dc8a5f229e1dd488c82fd055a378402986a5062a34448e4872323b60cbc1739661002a2a1c83e8071284a032c12e85892385297e27380471bc63784029949514e20bcc19a889511f251ac8e194b11b0201c48e490270e46476c21f82ad22310de6017868a85ab34240f98d09007e297c1bc8d0506c222bc352803f062e509490382d5016631e49b1803f240e02cc3528317284a0b5402980471a722b046478d950e92356683d953f20fd31e602391171b1e428c2738ac12a7a446a52fcd0903e6342401f83791a0a0d844578a5f18f1323e02390251fee54fc8144a5f807e1a94195942514be323a63cc03f0d4a011c63c832b284934e669e8d951aa5323e156803f00a6) (q (ReplayFast.packedGroup 6 0x73c3ff86df220a3e3488893fb20aa43e439286210a3e071419a8a368dbf0b440e787fb00261b7c7d28fb31f3218842768725055a0bc428f892511ce142c4558ea11a5e3eea36fc7ff05a2073c3fd8013111e242c497803305e2352c36f492f85a21fec3ff888f039e004c156890b006634841958d2f1a96189431e8bd101024c2460b8c0f09da0cd48a3490b855a1c944978f31185a451a447c1cf0d6e01e40098db722e207b483486b50b8245d46d0913f202d1ffe16887fb00260b0c3c580130586131c3ff852e898f131c78f82f11e1d1ffe1618093039e004c485892f0ffe170444747ff8ffe24be15687250c4213b4b31850b124a3c3c47384a69217024c00986b51b3e170431d8d2f2c05223e8b89147234e1c94156833513d91ffe28391a48ff7004ca8d82930f5f0eac2f0478b8a163bf23a6cefd0a16443a312c6250c4246aa297c50b1d4114ae29785a70a561a1a168c2d10df300cc86246df8a0e452235ac50722e51a3e27686668c0f0cbc20d82e88bdf1c9437c446d8e560c2c82587a514c50e7e395834b06160e7a168c46d05a213d402c8515041a4a7426c84d50a7617bc384862a8bdf03d414b42d188da00e400985ef05a245bc8878fb11e5e372c6e6919905fa0ab414e81cb2042468c76587230f3230b48a281b725260c540388ba285a3142c16841cb8bf21ca40e586330fb6195c72184bc85a31adc03c8ce71d423bf478f8f31055a1c9427682d11e763c743cc892511ce21cc25386a31e1e193496e45ef852611b623685ef09ea01641068445253a136432b85250a92181c0a883d3058e4caa345c4d90c574a1499582c707b2158a303c445041a13d402c929d0ca2145426a93990a4a136401c816302a2108499582c707b2101c2b1921d2a8a1ffc7d48ca68bdf004c2e185e19f463cba2e1c013075516362858ce6898f0bdc17e913a894f0bc4b4f44a189ea506c9ea84d9244511b600980f508da1284797801301ea3e8c250c4f50a2a135414b446d81ea1cac00986a508da57dc14b83aa88db14541d5c5070743142c79943798c2e4bea1a2c34f0ff6129c1d042e783a215842cb85cc85a30eac2fc429d9a8611b2145c3270e99097e2858e0e80cf3b547a383451e79004e00986a50e561fa403342518a864e72124c02f005a400a078c25d23fa000ca22401380ce13940338013008e3e9c00980471f1e1a94078801304922f3c04895a3008e38bc7e08fbd009a4c34274891b110a4b22124c01301e2242c5e7401381e2011c35280131e42441c04895a322fa09241618e69005645e41458dfb2176205480c4249808e004c35280f11e420244ad1917d00a641aca28889511f2242c734930d22f1004e078804704be52c412882491cf6446c8dd8f4100560aac27481a90b7a07fc0e19151250e004c1dc424980a6011c14e82d102420922168c053008e2054124d33105a2092488b42d1898a0b44a1c889511f231f4aec42d1808e39846fd900c849339dc8a6824920490a7677f8e1f1e7a00ac15584e9261a5084af84251a962011c128911b1e8200cc0d483b917964542128c251053a0b0e0199362853b011c79e953f1dd509460238d6f1dfe4a4c128425f81e21a9412f829d0586030c05242c38d4a03c412f8a11053b011c77f8e1f1e7a3b5427482bb03fe3d041738f1084bf03c44858053008e3bfc79e8ed509ce0ab415d8f410a2e36041e78f471e221c8c324425197963c42124c02b01bd06260e692cc81e3019c27280f08257139c15d40f185860a74168824900ce011c262812b1f7a347468d8fc11f1e153c01c846d09ce0ab4078859b033e59dc6c58567094a3b2c6328b2301022fea078c0471ece0ab417e802f1ee228f40658099111e221c44588e7119a483c48888a127a6132426380f1083600241da825f036e1f9c230867728e504ae03382d1053a0b0c0c485c30256166c0cf8d8b04a2011c6a084e72bb2245c48d8935113650e487d91570a3a16342998c9a84a3011c6a0911706f24532095c2d105860924033829d0312170c02384c502560944250912b0575170e0238d4122360de48a8412b808e0b440c48d410492019c14e82c3025618cc3ed85f90e5218ac25d83ab8756064a0c4c24900ce0b4414e82c3008e13140c482fd11ca363c88d911708da139c94990030806415a0c4d293008e13140c481b10d1e0944250912b0576379c23642bb80a60aea250c1b10d1e354c236425183621a3c6ef846c83133444095c053008e04ac88d91bb20fe40a48e7802f055a1e6427380cb031200e43918099111e221c44588cd10e621ac45080f104a21a8a095c0470256128444385c3005a01c404c45c39fce40bc2738344825741ec09590248943153c48884e72bad10d682b945122350b0e14e870900cd0a7603384e505a2019c02386a50586428c35a8f8121aa00bc345805309ce42c404a95a321b25764489891b1112226c04c9451248a06043a481c305390b0e02385c3086a446c1618f8e886b170c168824900ce011c01782fd0bc2024c2f780530c0e0734a5b84a11126225c44489430132060421a928b1bbe44fc812460785fa00bc023868b252645422f7c2fd005e1a946cd82ad1ece063c04c888f11ce23344558fc70e5234443d745e1808e178460e8893111202640c28d588bc33ef47e08dc91ee1170e04b80c105a2) (ReplayFast.packedGroup 6 0x54009801d1cde3cbc15882d7059245bc17e83dd23363ec405f899315b20c54024916f005637346e5914501be44fc81043dd8026072c00e850f1e5d0b5e0e58013003a3cbc2878293233500760e58015003a0b5c6758e1f19de00ac15882930fce0b247908ea3017e01244c9948f227e07f475e831501be3c421bbc97f1d790b5e00e81cb002a0a4c3f389d3059202fc4c9948f05ae0bf46df853085af0a4c28a86a515b20c543ce82d707ba0f7c0f8934f06aa2b6a16bcad9062a264ca4785970b3217043f38aef052600bc93786a506ee543c89f85f90d961c1416b8071147a4064616900c85af2b6404c8ab5110e113c2dc82d715be20b4572453185de23940fe43779c8e353c89f8fe720f601c4b5593a501310b5e7e391fd239d059e6b5888a803b072c00a801d13a60b2416b8e1f1e7e3c840158ea3017e01240b38ed51e7a13ccaf881ff10fa3c4443f8d1101da014437e8ebc82cf1a9428a89930a0a33bc6758cd702ce1c143248f11062a10a417586d104961f8c3c442d7802a007416481cb13a6414405f802f0a1e3efc8bd82fd15b20c548a78335185a07fc34c89771189059e57386a515d62fd436586770ee60b5c574401d8a2a072c00a86a506c21cac0f895f702ce387c01582b106ee0bbca1886510cae199c67095451e7a00742798d271bf201449b0875f14d2156c298466783961a9428a836103e21cacafb943119ae3b5400a8e1f1e82199c75143778396059c28a86a50e5657dc1bb836103e21cac35283211a4e50c40289361145233821bbc1cb02ce005470f8f411d460ac401583771daa199e0e985bd09e63cf21bbc5150d4a1cacafb836103e20dda0b3c1cb002a41440e585150d4a1cacafb836103e2059c17782f70cce50c46fc8ce12a8a543c00e80170ab64a74298c4b90a61199e693846d22b5059e0e586a50cce48b40b384f30289059e158802f0a1e3efc83e80492be216f443e887b111202640b3886b064208ec11e93a1229d199e0e582b10a2a143c8e18fbf0cce13cc8dc4667805e1a9439595f706c207c42de81d320fa0dde66b832128610b5e33487888397004c0e5878b05ae49bc0e5850b1d9a005470b84f10f7a3bec16488c11d3602fc1bb89930e521704785873f1e090dde15994848397005400981cb06ee186e2858e1c86ef142c0e580150f7a386c392883f05920b5c9378e1306ee170438480bd13250dde7128e0f017e074c5758ac50e524b8c7108e2b0f4e199a112cd2d06ed072e0e5850b00560b5c00a801309e20ac475095f1215e24843de8f1f059202fc392899315d617043948f350aa63cea0e5c4f10c360b5c937850b005600543de82c9017e23044c9948f0b32165c0e58ccd26aa334a0e5d26f00561adc03c81cb2a1e1b7c9ad85530c1e089449090ab215e01243eacc771d4a04ec74a47bd85260b5a36fceaf26aa3b820e5c5d124de17e432b8651121e523c00881cb017a078474b8991038e4c0a112cf2d1d723c8c11285528c3713c428582d70d6e01e400a8293059202fc4608993291e17042cc859719fe3c9c754950f03fe270a16bc2d70c35199e3cc8aec85af142c16b45c38be2137216bc5c3002a141c7118ea705ae3d4c024802b19f6145435b80790d4a13c41588bb90b7a21ec85781d32426248476c80ad0aa6024c1978f590a0a335c39495fb0b4a168c36f42d7809213c45dc887b215e484c49080ad065e0b5c7a486671eb11d363048f488dfb4a6457646df8faa1d7c33486fc8d17143c8bd4625a2063bfa30dc5070a163c0a244c72509da259a23bc43308c10b46287917280a33cf43cc8f46802b00540288d7f0911014623b801500b20b4401c84f500a207c407a934f1fea0304af289968bb7186c3108fc88adf22f445d88b124264c7a23bc4770d6e01e42448014896f073430885da8913024401984890a2a13d426a921c89131a9404893c32a36016410684f50a4e1a2c94e44778d6e01e4028439f8272163a0a3c3a325062182028c0150a2a0164168820d088a13d4328929d09b213549cc8df90182506c91193d4802b0b440098051002a443c00990c71f6246640a3803319ba07cc161919b204241dc1a5c61702720bea0a3c0131e5e051c8b780c105fa0c5400991990d4a00e4693942523461e7c3cc8afa828f004c6e587bd1f4500560288013002a051c0198cdd26a5051e009874d002b0b440e780150d6e01e40288013028e00cc18b83b906961c9466e81f305860e7c23b80330d4a509456044778a0e46948d6902320f213b428d439f8a0e37521a5c317012a582435a85c1198a06a4ac591750bde41a428d9016828f0b4400a8051012a004c35280c1062a0d2c1cf82fd1e6200e4a128d270f3e3cec0a38e4c873f004c78f888f0a1e4a4c8b9434b839e004c693862515ea051e831863c802b1adc03c805100261caca8d87bd06960c2c8259459002a2a1c46a81470a2e15dc24487a508ee210425b839f073601f404084bd03a215bc7d6850f2349014616880130ff61b7c8878fb122de45148cc90c7066a1ffc83b88ab1e5e00cc6978d4b2346466c24a862300a122ae00982ad066a0bc43528185185a321c3828723233a468c28b87f90fba33623ffc2ad066a0bc400982c31e5e00bc61687050e46468c3ee80130d4a48b4365919d0c9a0734ab59231015d1b7e3fd82d10026))) (q (ReplayFast.packedGroup 6 0x1134141828907222a1c3de422f8cb6011422682830512103411b840b18b6538206bc0370fc61f4422684a32866035a00ec6b70026003c16084e5002a16e400e822f0122028ca488329285e1164141945d05aa020411b422f89ca1f9c3528015295200743ba85170f3a004c00785b90d6e0b04272896b0d8e0d8c00a945d0d6e004c00782c109ca16e400e94a9008a145c3ba896b0d8e0b3420c808301021a943ce822f0b4a09fc3768fee845f076c1174363808a0b5400f845905110b56022869685a31bac4e0427f8d4a145c282859d0d0652c436387e30d2e1d7c4e092af05aa09fc55b8abb06ca2ae2166c5170d4a0a0ca7482850efe1e7400f82450d063ba211bc3db07d60b3200ec00f002a007411b80a328ba0204a2742378d6e004c00782c109ca007491385b9002a1a94a1f945d046e513c3e785bb0b7e02041e087ff0f1e11bc37586f514ba141211bc015003a004c007945d287e513c04081d10c6a181411b91a50a0e466200ec5b909ca00542ae86c705061f9c00e845929210076009800f003a0054272855d0d8e334400f943f0b720a0c95c877f0d4a1bec22c844105a218d430285490a4e1f2c37385050de60d8c5d08c25182a1fc21b1c98b06c62fa22f9c03725724bbca688417010915764b58014858301e46e541318a163cc206bc0d70ebd03ee3d480fb0f09035e16082b91336076c9d992110aba035c09845c3839e431a272c015064e13922d2c6b522dd15f635791a289cb16e460342d185a23c7a255c6a50bf20a2495389ca8833003c27b863887834a3c8d14221844208b42e5400f801e139400a400f802a2004007428b83122a5c7c0407b85820f04255815708310046648872b1925003e00a83271a021a9403d801d0b4a16e42be84990d9a1b4401e87e30fa2003c2d38010801f1454007855b0b3a1a1c9e182cd0d3500463528015064e1b443e887e30d9a00f4a588d010a2a0f6c14583c10ebe56f42ad859d0bfa135c9e180110bd64c4c97f45b18dfa16c44158831167d16c658888231625169600e807b002a0c9c68085150d4a16e436686d1007a1f8c3e885a50b62003e3af83eb0cce19dc166800f1ef916c628a855b0b3a17d49e185f3002e170a2d2c03d0a2a0f6c1e0875f2b7a156c2ce85a50bf9169e206828a8b4b170c2f94499a572497c141436795ea0d9c580407b803a126400a83271a4e1454352807b0b721b443e8844d25520a0c2068772893300541938d270c6a007424c8015064e1a943d085b90da21f442d380118d4a005419386d11a4e4f0c008801f012202fc66582890fe211644c74499802a0c9c68086a5012616c4a4786670b46169403d87890cb212623d0c01d002a0c9c69386a50b721b443f187d10f421fec2d3948e8fff2c344108d0710662d023fdc011003e2a041428c5b2b491e8695c87a105051fc65618ee100e23fc23decb25165619e4593477398b6102c16691ff05321c0a3adcb39167a203c59d473f905e20745a042698566154a045c51500b219dc01b808b253a09a4097899a8e57203c64a46258c4a1cac418881f16811cae59c881b16791bf659d8b39104e2c3a2d3c5a70a4e50fa36fc50f1e411a6e008801f05091a6665b80228ab313442fb40898112156464b883118a1156641588291046313a079c55901e6343458845d796822b4c2eb8b228bfb14542ad859d09ba1bac2fe45c38a2a1bac2e140418082024c068813f146519de3c987f08ccf14543ce4639a8ba0052312cb0f1622205c58a45f984860c4414445b98cb6005223ec78902f111b641a92771922206c626444f968a2e5c2c18b9a87bb0364a9d40c99022032462c8c571046317202dc2bd00b609e200ed4a9002b113c00983dd003a024423685c1233a0054737910f00560ac47d88c7d2cca431cac3916f03fe4cc48a2446d87ba113c009919b002a00747d88cdb089e005400983dd1cde012400e81f320420cac6e59443218e064409b94c708da46721eec01d213e0f72232c40507aa11f49568466880b11942318405255905fe0bf8d6487bb007400a83dd19b5154e024875a87bb00741b081f107b9113e00e909f089d146e25c8bf2889f004c2279353003a1adc03c801519b60f76195846d07b912663f186d0889f113c35b8079003a0cac00a803f115e11b635280910a2e14142ce872b286257dc9a8444f802a004c2368907002a007423681f30d6e01e41ee85071d0e23bc71e803f218a4d8c7298e49089e137c28d446d803a34bc009846d0a0e46b48d9802b09e20ac42a98921215e57c47da446d803a34bc19581f30d6e01e400a86a507ba0b2401f9261292e50948628639089e137c30296470f3e141c2f78a6d0a3e2d6c5ff8921215e11b424c81372d56438224cd031257a3fea236cf2d0f324612227c03f06561a94a128091291e07cc22743dd8122523c28a8d2f06561a943958df91b1211b4afb84990fc619a43c4875f007e149c1ee84d32ba914aeb1c8bb8889f20ecaea43dd8a2a14aa16bc9ff0c061a6a149d261292e066c06141cb8076068405340df912a42bc5dc401d802a004c35b81cb003a4db48878d8f1dfe396428a802701be49bc14991071f1e01243f382d707ba0604038880b200510d62a18c9c87bb441c6c780991a8214c44b842d7910e484c21a83cf292a43ea149c29301bf072c312801d8396) (q (ReplayFast.packedGroup 6 0x1f4941849f031a2e941fe857581c631020c6c03f0dfa1acc8cc818d027215d45c846fd9f7a139c7d846878a1a1a1a143c28708e34fbc0df82d98c6e1bf45944287abaa137cb21864d007e020414386b50eb6027423885c321aa3e0415d95d90e92244c2cd895105b111c6aea807f0102137cb5c84708eb75adc14581e1176d11c639f82ad17aa1d6c04e86fb08e2043c2248bea8eb72fdc5af8bd501ca02745cf46fba042323c7b34287abaa137c31b86fb050e2ff4156875b0b8643547c090a318a6345c145475b8e7e111e1928c2305ea111c68b81e117891cfe88b910f2a7a3e3a275c4eb018a144470f871b05662bac2058eeb1c3e3cf42fd813d155913ae28884eb211e1cae27a88ed041a0304329822e8dfb062c14390d6894309d425044eb8dfa13aa2c3c2c927461bda275c5111c3e3cbc38d84eb0b0d1bf600986fd0e5607442a185111dd63cbc79e8ebd0e36139c2a7813918c62e0425c8a2501063224646869117f11cae01c8013097a137c2888eeb1e5e3a8ca9e8f3c8e1715843a387590e16197a394d59d1f151c2e705856707b204bc997826d1856160c5b44701983e31ec136892c8dfb004c31b80c10df60a1c38d8b288df746e48cd90d72a7e3efa343c71b0d0d1bce97693ac8ddb0bbc50446eb8a1a39e220bd2850215057e31981b709621f7c516823910d2105c0af46e793aa1b3471c46dfa15a465c77f46cd8272275473b46cb9ad21c02364d10f0a9e445a359ccdd0d6654fc851887921611ad61778ec88d67445c43c914c8d0f18dc34391b88d5f3cf401c818d0d4b074425e458b8c6632120c6cc631702162c64640f1831a03c234dc30105ea3c42343d0d72336062c76d46298a223cf2313c2ff06023bfa143c18b0c024352009c6271366004c3138687050e47c431491271d1e13c402391b522663f6465d81ff0a0e47bc8b4860523c919b633692628d2f4dd46c340138c4e1a1c31480b324c24ea4023869700264f5413a84448d2f4ea40238b6300251a26a4d84fb0c8a479a218c4f500b200e404a8989254a161494e8a4909ae1e4427d84bf097a18fc32e848d24a650ec294875f2656278c1f4843102a2036a343c6290c4e0a1c87986871d1e4af48ee4687808e46d45b185072d724792333d3dd00b21e0494e940b0cc701649428cb70f9115f627a80c10afa23b2329c03900b213d4a0d94f111e64a7231cc63705ae2ca2314c627050e142c7ad42878a12189a122c7df278a011425881930b5e18cc2cc8597121e21a49ee82450fde49e414346279fbe4e4401f917d23961c6c66e96b922a2446c156886f066a3f02302c5150bfb01d49ae45f982a218a22f9c36103e20c749e2865b166e51f22f7c00f0b3916e6b2a87d88b4b003c7a2859d8a1e471a2c0c4450afb08bc106417b8f6e05ea243c0490c9111d6064822d0eb511764068c95139a4bacae0808888b3142c6af444d8a0e46c2223c1cd051623f47cd44418f72200c3dd850486570cd461a40a5814a06fc1958475018508fea1e823f05d10fbeb1296c114fd0f0616489d315d50e3e00785b101922a6405f88090f72200c1f183d50d961d543dd943b058e141428c84f5265647d452443678bde16e20becbbd071e05f4007836728ba200426f83c0871f16942208367071e0fbc00792eb14aa1672220c5a506ce0e3c1f7800f25d618d42ce43ef87de489c2f943ef806e1b242c092ef257217e21c7c8fb06ce0e3c040945c871f16941c78327089a196c141439b8dbe45ea1c7c5a5001e4bac2d3846c86cf0d9c188865b071d0d9e2d287e702fa02fc2d283670d92169c31a860516522c943448b2a86cf05f40078359017e169497585a70c6a1674796860506ce2ca2144c19d02f505f62d287e7063a003c2d292eb0cb651742d38295100e137c35384ad2cde11b40be8f4722ae47547e38e81004e0e6c19f82a70aa505f600785a525d650fc2d386350cb6201c18e82950f661a9c256966f08da1f1ca1a9595008e0fbc15b91f70bfa0a243878d61008e1df42208459251e05f430287f117591106ade857d2a2e1372144c7c7095a011422384412b7a0a24010845d02f208cc21983e507ce4ccc0af445d856e121c385843309ba59dc6ed8cbc87df0c74007839b873656ac33d417dacee1174220817d02f600640eb867707dd1176ade845d0cee2762236c6050c6a11b22fec50723d917e69c587aa8b770c747f943c19e5a0f0402391d52d923f1a2dcc70d0e464602242d291090a27d22d3d259287d16961938ff28b3b167439f8b3910322cf22cecb2d1656205c594429f80720a7a1fcc61707f1157638888ac8a8b330485045278b2a22ca1b2c7b106c90b5617882d48933494424c418b8ba2062a21fcb95087d13963c9939889574d3c0f844a38a164582151c8f1054510660499418881b194c33143a5a5fa419a1c8c6d519410d960de854486c70fcc1d242d58e2222a2166c00f1ab909fe0079466845f12e45ae40d798621aca00ec4f51aad00561f583e706aa28fa009c5072359003e009800f09ca007435280150e5216e495b87db0f5d007613f86a5002a52a428b87750f3a196c022801d0d6e004c00782c109ca25ac36382cd045e113406b8849095509fe27287e70026003c00a94a90cb6007435b82c109ca25ac363822f048218d430286c728ba196c02286270b4e) (ReplayFast.packedGroup 6 0x1d400290db033611240628b62833701f40098075000a031473e90db237a447415584f3005659947e140c5818a5ae40cd919f21b646f427391c506f23f0a0cdc03f0122111427a820d0cba046cb5c89dd0a91046e02c85290a4a1a0401140c5a1b639f415991bd027a13cc035887d10fe0314b5c91c4818b03144ee902a818b04f4014853706de345c840400580ea01f40098005198635bc05993a9205642040c691c5233e3f0c8c891bc800b01d403e80051cfa44748de84f31f8607fc5bd9152800b004c03e80751cfa03141778004818b525c0c081ad03363f0c8158ac72101001673e82b3237a13cc7e189ab23a203140248553015a00140148893205648e40d6936b05b6454a062c32f066a4da48a9407580fa004c1fe8075018a0f048cf8f4321b64474156850f238a46f408d860d0a9e139c4a090811b3640ac0c7813903562e7455e937f168d0f06062919f21b639f436f91bc818b1044395911d1cfa0aac0628f4321b60bf416483c115b2264c388832d23a21ac428a85051f86166c0e680cf83c22b1203ac07d07fa474c06780752389111e31981b709620a242d78a25047101d6223919f237a139c7e196c900ea4742223c44708ab14040c94447a23a39f47a182fd237a111c590902a888f18cc0b380710fbe148a215c2c915b10ff603e801307fa436c21584470893467c8de84e72a7a3f0a223cf4321b61cac8de8e7d027a13cc0138e051f8510ae03e8411a1123d0a1fec07d23a60ff420891c4884b139caec8fc282cf0acc0b38d1887fb01f4067c50f1e8501f6067807d224e0ff2089c1b5292e023c022935b0a86429494d827d022608a45ee8019277219da1e1c3350785105e27b866c882312ec25882458c66219c12243fda3f6033c03e851119d63d1c677824487ef320c07643c385663664b55426f90d221943f787f508ed08462c2841702250526022842a819f1c6c067407589620a243ef81b703261fbc23380750659033e06789d3059201f40a482110dda2dec1e1826f09e62fcc1fb90fb1b763e3a1fbc09d097216bc7e381ff22ad0f0e72c8e611c5e0d4e19a886e8423033c03e814916f61bac286821084df445c7de8487229908468dc9119229e3efc0bdc4f303fd052606789d3059201f48fd81b7173e05242888f471e7a3bfc2d784f30a3602720a4ce811c3e064c2d7859b0a86292a067c71b019d046e0e8856107fe589a067c07d019e046c097813f81660632097c44509ea016401c86550cba04bca788501041a14ec0a48a49253a135c3c88751091a19c411784fd0ebe4cac1f4813f0452086c10880db02f61bfa0a4c0590b0a4a14078932a825f197432a84f500b200e40978a49253a135c246867109fa4cac106813f02a249c2097c4f500b200e42c280f126564a1425e411b96c6189c08bc2871a3d033e03e81b3019d039e01c95d50e8a4ffa067d205002601f41fe80cf00aa045c8fd86290a9e3224073851119d609147a340e78f221e340734117a3f612e431492050a9e044409989608223153c2088b8118f649442bf858a80ab00e40f581d10ac2159c3ac83e900aa19cc26185610e8e159c1ec932f0b0a03c40888a8d141e1a1454941118ace045c705858503a2152c127812f04de09b4121869b0e02304c5b4870b029103c613c8275012a1a6c51340cf87fa01f40098627019e034c088811b065a0d4c07884b123f6589c31984bb0512064c2a08867265e13fc487807517060f5c33a864a86a7027488740f1a38203c489042898c661f7c9eb411181060204b13927902224664887864f136104464bc8fe1222d03c6327854f1911039e64686791915034e0e89626819f0ff401c807d002612e41ff8561019e020c06991fa819f0ffc2b0801301ce033c069c5af2382468c890854f055a2fe2067c01307fe158407383ff0ac21d0c313801302360cb4144811107ee127421280cf01a603c43c183c308ae112421e865f25fa4cec4a583530a310a2600983ff0ac20a2208dcbd518420ab436440e78c4e0184941811b093e039c2d782898a220a242f040e7a382468c817854f170231ec0738c42823703742128783080e197c16386430c820a649f8832d183e2da46158c210ece046a212c1af021d10462a78b81191a160c63d43ff8e8e4aea1fec3fd00250a2679e82890a9e31ea1fec0390d4a144479789a71e790b663578c791e5d0a2e01c93fe85133cfc75e85371e79075e0eb842505110a1e04a832d144d03c67a391a323923f1c078908480fb1c6c00984eb00fa0a2c72890d505660a1c16c854302b63fdc09d8b5f2d720b2216cce5105664354061926124ce161c0ad8ff702762d7a145c4eb00fa0a2c16c926702b61b9c55642d980fa030a145c01300fa0a1e06182d880fb1c6c03e418b87fe491203ec4eb002601f45b1828703163e5a143c44509ea016401f809129e21ad43ad826d04ea008c9958585023e292494e9122831718dc0c58446831b0834222926127aa1284117407d89d6004c238828703a201f42e190d51f02153c27395d918c6246c25c808111360274a1c90a3137242c203ec28703a21a1c03e84df0972020404e96b90e7d0276327961480fb0a1c0e886870a861becb5c9263007e1ad43ad809d0a8615040e8865f0c7e01f422a8a25265e42e46b48411250e0a2c5cc8b5103f22f0203ed263054e)))) (q (q (ReplayFast.packedGroup 6 0x4a411a88410bed05160a8866c824f14448e940e98a0e034e02391b0817706cc009800f0d6e07ac01c814501a601e407484f5041a160416085250a02086c29d8f2d1ea21c947b28d0f1d5e3b2c67e84ed067631cc3e789a90f2e1e6c63a82210176312a074c0130d6e034c03c8145001e15740748f2d1e4e338c79181270c661f6c50f8609099503a61fe80e91ebd0ff62d486b700f20ff438a80471e76339c79884710fb6182427685b98b722d6463343fd8b521adc03c8d0b1e9e3d941fe8f390c12153c3ed87250997132c2dc455d828a034c26dc0471f590b3e0238f3881a70514009800f1e8e034c2c082c104361492160c15109b5034e7a0800f1e8a3c843888f3d1e5e139c3328f8b0a9e24644ae855d1e221dd477f82ad0e5219340698c8b059e2fe20a2c50b028a0b040748f2c8583051416080e9239d0b0600981450d721acc00782c1088a20042c0864d04921c4410d8fc722420cec17e82ad23b60dcc004940511c1086e28086330fb6362c110821b24f64caa160c14500261ae435986b70d6a0b048108fb123460cec31987db1c8a148c1778071190e41da35ac6b90d6a4c2c0748fc68d73003c07491d48d6b03a48e046b382a253c46bb829d0f1a0a246fa41458d16004c00781450d2b14942ce866f8a1e1a547df4525807213d4106844500b2195c2a48525023613f426b454dad0215343374145802605142f7800f02a2136c2878fbf2616466a26dc4f5041a1114995880100b214fc32891f709b6503c315c3e90c551a969858f708d2b466c98591b88d0f0bf415683568cbb1214a7442939f4e074c835418d9236226cb0040138026001479681f1052645fc32e869521861a1c0c691870d4a41cc6d090cf203d1a96149800500263cb40f8917f0cba1a5486186872a0e06368c3804722ee53c480f8da120e606a40c64695a2fe07c434393a91cda3ebc023804922ee461c30484ef0d2a41ccb128895215e4eb480f81131772443234ad3a91cda011c8bb918709de3ebc02486330122371c495859b2b22407c29d854108d254ec85789210e32147a343d31922fd1976002829322fe0c962858f288233069408c4313a2fe011c8bb42938cba0a4c00280130626142485d8fa722f21834192916f0d2a39a4061813d0d0e4fba34ad1790c1a3e9c0f894f1203204e4343818d831a18e2343c181035248648354325a17654fc8bc43138a12001434342938026001432e85090d2a0a4c17783250626441c89e823d1f4e39a435291071cd2274c32792be8d5f16aca8e42939f4e39a4a4b8293030206b48358ac72031065e4a884b9032d1a9627991788d3700ac2de4695a7521a1e286917a8ce7011c78f40e98b5e0a243bb84b10fbe06dc3198523144a03a2108c05909ea00e431c83c70572084494e84db287623b2336c1af0471199e27c81928cbb001428486028c871e4426d4639888a13d401c8d1f27fe13f431f91e68c07144479045e18a1247ea247c1b70c661f7c2588235145a219424781e8890f121cb58458ba4aa08ca2b9c5731751121e35c8a72882f06240554339808e3a820f3c32d2556118a08cd36f259626940f34005800a121c08c84170672128402384b3ad72122688a804723524ea40e780390e4a0ab4244892511ce33748a584a71f6d105e08c8487000a0ce439284a1008e39d427882b3082e073c95e91a8882f06d4a4b82ef082d128602383fb8a163cda19cc119000a04d60238fe88233128408c81352d722d8a0c6c091007e083427a811b031a02cc4768059292e4dac13682750672008c9958585023e448c5244135812200fc10684f5023623b43c0805916c6152409a949704da09d407b932a826b016407c81010f9104662508119090e001400981350b0e1c9429480c30a3e499c49090af07f63954742815b1c7e04e4b5c82c92bfa2d7a1fdc2b307f601aa09ac725036a525c177858b0c1204d474986332d7212ca09ac5290a3e2484857891d2426249443981b5292e0bbc2c581eb0c0603740898543059257f403581350bc1180e3018049258a335423495ff2025180e53b8f6c8b173a148f18fcd056601244d591db23c20cd4302915c8233001408c8725018618e2259c2c92bfa2ff21fdd3c1257a04ec7fe4119800a1c940028487002612840f585290a36147c49288e7224e0b24afe84b317fa088c1148217045a525c5cf8b5f176a2fac1778373012e162c06e912507f6146c28f8921215e2474909850702323f4a2f0d64317ee193434a86a28b17146c28f8921215e50a489296ab0a0e40f2294c4ed09e23a1228dc6090c064762250c51b0942121c00280130e5613d42858f631e9a1c9427686330c12319a250c4a1000a121c2948ef31c4e4af47a645878c12184487244a1800a121c28d8de9002614a47138f631a061c9415984f10c663d34304966317fa248416490af17ba1282294c50b0009146e251800489d712348f344bb9de6389c1c68eaa89670b24afe8aea8943389c7a68a771d8912762839164890f142400244778e821d3a19cc20d088a13d400a8666832f590ca7c85ce8233589419c92c5032e365c6c98119117111c679d86331e651126156864f25610ff67b286331ead0f0675786331d4d0b6e259885e8337388470a815b1c2204e455640c58c2234da03ec6bb074d01d626f897f09da38ea002c01300fa) (q (ReplayFast.packedGroup 6 0x1be42d280891e5e4c2c79e40898b4a3e8c033c33b246a22644ae94fa80ab0154033917f011204fc192408980aa0c4c033c055007202ec4068067027e13d404487271d96142c1118f4c813b13d41d2408980ce13d402a8de9007202ec4068deb1f861c8c04e80890a0223b49e291bd041a3b2c29d8799152654ec8e8833b187a0d643498299048609d4344409d817601540338723027e3d0c88e82fd022d022602a8067027e1042033c1b300ce0154250406781761c8c02a919f007202ec4068067237a3b2c3cc8b39237a139c01c880d1d961e64639807f01023f0c5c88c0b00a64c2c8e88089192218bc11691cb18aa10941b4895e81132a4c6f58de90c1615fc8e58d331901019e0d9841100ab0274893809d007202ec40685e1278a3b2c02a838b011213d42808445041a195429d86030e3a036c0db80670b960884114847526564a8c13a812281b7083422284f500b2506c9ea822f05724a743c992850bca4842044c0bb01b61c7402a85e10072203404e8ecb036e038c3e189cf097e022419e880d042e011c23a91710f4a1e6462488dd175e2f240b4906881c702ec38e8039101a3b2c19e880d008e45c430f82230f3232440cc807f194616fc5c8894d1902039480b40db807202ec4068ecb00aa1c5c8bc87991672178401c80bb101a027476580550e2e45bc8bc84e70f3231cc03f8081172206dc5d780db139e45f4173820481b736fc1c587d31522406407180e5188e320422b853b09725072033c7d31b2213943c88a4880ab142405d85e1013a01543e181b7139e1c7c09787c3036e273c38f8039101a3b2c17385111e7a3cbc02882051e81015606d80bb0e3e178401c880d013a3b2c9e281b700f6015402c941b27aa11141068431029e0ae413b827501e2195429d822f07660054213405588b6178405d809d0072203476580db050e1f4c38f851119d633bc7518f3d1e5e014464884e70c5e16fc2db8c731e822e2403380552c99036e05d871f0bc200e4406809d1d9604443e181b7139e12fc0448217045a11d454c87a50246118446e83c704fa09c4476962700e614ec13580db07ca4c6c40486f50cf5022640685cb0112120c00844bf8f8620342ff8825105a204c2e58c5509063292088c0bb0e3e178401c880d013a3b2c0888445041a195429d84bf0a2233ac6778d908223481405d809d0bc200e44068ecb08b61c7c31484e30c5e08a429385bf097a130c2888f4100aa0442293c71f101a12fe25f8ca289c71c7c01c880d1d96324425fc51100a1116e05d85e1240a06dc38f8039101a3b2c314860b0a2233ac6778ea300a23d049858a9308f634cc7a2433d808e2ce43cc917084471e642768c728333066419e8c9104462eba1d2d257074910c627a8059007202542188989254a25bc289867709ae052465b43a589524caa16cc4ed09c63cc2143c71f167502760d985090c06142405d871f00722034286828709ea0b6476585111e7a3bfc0288377013a12e404181b7101a3b2c26183ff08f615843cc8b91190215b464643778f32193c64f42d98e3e20348dc91190f32027492f83a4850f143431380bb0e3e00e44068377050e144479f84bd05b20efc0288c7285b306dc5d28039097a037405d880d08b62dd43e180e3139e12fc6208f4128264cac16c428781761c7c31382870a22347c79e84e71e5d12fe01c8eca86ef143428883771e7d116e5ba8c1b08b631d204ec2ad013a494460544a9807256e222dc45b08ae15d45d243a581022ce210dc33512f902be2cd96b1038610a4057832f241506665d88223192502ee0d980ba824f011c7da40bb824e02ec0cc800f04363cb402387250a163abc79d8f651ea2144c27a91e7088a0cec2769253186d086e0938199001e02ec1d2821b095219ca1d2c0bb0332003c1d2821b843611121d2c0bb024e066400783a5008e18c439284a91e6211c430987091e6511c679c8ea106762ca46338c3901020d645fe8775055a3bf21d2c0470072137c25f821b0a1613b4798421b8a2616048f3821b091a14940a8932a8333049c05d84710ae63cb41c58631074a3ebc6e3804722ee01642899187007213d48f381990a4e135c8ca868d0ab65b3438c84ed0a0e30dc533918d067e0b6c2829143033e4dda2b9c471024e02ec1d28de9008e142c79b8eab1a063d8c392851309ea479c0cc8f4d0a4e3d84346833b2d9a13b461b44a98a16049a238c1270176350c25143a58a12049a16dc4d72d121a62093c1b30176049c2388f2d071636fc318839b0fe61f6c2a0853b2afa5124328950f074a1fdc16d4471824e02ec2b98f47095202ec0938709017615cc7a38631024e003c7a28ea306761f7425888650fd63cf438884710a4a3cbc27386652d1e4ef437144a9830218c43ee84b110ca21a43fb87fd09521fbc5ef84668ae7049c05d87090ae517be2f7902c8ae7049c00785730d2917be7b39021261640922b9c0bb024e003c0a885730a26479c995848d088915ce33785ee89b341dc84186a520f512a62588631087607642658a0500fe20f20ccc63109ea12a426c81512422149c0cc41278176049c7a18f4706f647ea254c7f900b218c427a932b253a1364adb855f095115762738e00824f049c05d85110a1e0dec8e244cb83b2067411a447182a206bc1198b49175a17c42b943fd8c62076469f819f0a46) (ReplayFast.packedGroup 6 0x142c70d437197124f742a3869726650046009880d0c6e11b4008845108a6525a0bac03f07720c5c355890d284a05d2188c0fb13f905e62c285630b4605e2174c0452522196c188824312c60a1214ac50b1c51054e0a983d707b20ba414a43518ade080a19ec96d13d2195ca3f411d88521aac08e8be305d613e42f6801b29b907de19087dd0e5e07dc23343258e5e18f2189c6ab06e10c36289849683b7076c77942e9808616142b180230eb214fc12683c52c81079e32b81e6852b137433886450ea50a4634185c528224cca138c53f1529097618586ab008a196c9488295070252ca0a4c4af0731016e1218423060e02543b5814908d6006402d42339d2a3abc09d8cf0844302dc9e44211827a31da102d575286d079ea3f8cd683b704f47a640d5863216840eb80d508750666a1f865b269904be7dc800f1f6d04ae7c3800f1f11027e17c951e81130c2c174406796aa0c54355817108520bac010824704960d7423f83e707aa122c51187e31b521b4202ac1b70b2a273c3178517267a364201ec1b300aa00f438280bb0962019c095812f033206dc3ef81930c66148c1bd84550112003c11080e905b2027c7958f1f1d3e29ac786409f808e3cd47508ed31dfa40cc19d81d3055a131cab140898332015405d81b30e66027c0444199825e04ac03381b309b614940cc412f80aa02ec59081af02a2015405d84b1007a04bc318823303ce016427a85132656135c33b84a903b617c443187dd0c7104be0d7815103ce4cac108800f025d079e03381b30256136a0ccc0670366128a095c50b00cd03a618a92dd03fa119c1ed92ac813f12c401e81b70fbe199c2d7819306f6066427f85990a7618cc291879d0619022625880e880cf015405d81b30e0a019c0448f211e5e115404f87331e8a200409784451dfe3af432682ad025600c41488f10813f02240d980671e5e015405d8455013d02260338055017602248b784550d15022603380550176022439981e7100208147d141e780aa02ec04487330fba019c0f387091c6e064c31982870a0217bc8d08dcd1f62467426c80710a620cec64341e780aa022439980671f4604bc292412b841a13d401c80950d560c54a12811b0a91022603380550176003c13881930a020222074c1b70fbe199c3198523050e17f40f340678366019c0748f450cca015405d87331e421c14751825d02563bfa12ec77528ba3c4426f8c6c825719943ee82ad05aa3c4435583150da2193479e84e72b365a3a088c2ad0c9e00c452b40e98366019c790805501763a8c07487df0cce18cc29185fd06f63cf476a8f111e82153c27381d3066a0634aeb40e980ce06cc04fc00f2165019e02a80bb013e019c8be837b0d15019e04f805501d21ccc03387091f8246ec98591cc80cf294402a80e90e0a019c2ce40e9813e015405d800f04e20dec9c7409f813e03a48358fa7025645e2074c09f098a015405d803d06261ccc3ee81110b5e08140c984d90a8617bc03880cb04ba34747c78fc503fa0b54074411180aa02ec1898733013e131438283250eea36bc08884d90bde01c406596bf14a10c962878fbf238e446402986868627027c2e88055017612c40d9803d001e09c40db87df0cce16bc0c986330bfa150c29d84ff0b321e740f3830da7ba4e7c237822320924b8c5bf41e783ce0cb443183b108cd027e02a80bb007a294c186809f04e21cca04fc09f14a6067425887dd287e196c193847704821da423381d72cee27da186c0550176294c34580550176294c0ce84b104e21ccc3ee830d1a82143c7df91c7229e446402986ae861b0c5446842e7808e3cca097c12f0889082628582088583003c25142b989ea016452483af04190a66285814e850f150c501427d819609deaec94f3266d09c6007908c84d7074c0658a7f116e05b2116c6bf0a09088e119807f0469088600782048333090c01b803d1bca480c18686f1033108163ed8633007a0c9c38496690326048ca1e85990b2e1da4431878d0cb106661a881b7012a18cc3ef84b110c6119c3c687790802162a0b4c047029f142479b413f866a0cec78d41179e120cec74d4111801e04447e2800f02220cd48aa40bb8e72003c39b40898a22467a02ac055029e1c2405d880d011201540a7809d0a0220040078581027e045a0a7c08900aa11140078525025f0544160932b0a2613aa08bc7e7101a08841c740e9862a3e6a044c1b301d20224b01804701d302247d380e9011201540079301230245bc05d880d06ce00e408b91791d96139c3cc8c6d07224b7489e411781120e6a088c32f252216aa074c6f900a9038e023852e8113038c02a8089008e1be429740e380aa1adc0448079001e02ec4068367008e1be4071945d02fa137c074862f0a163cc430f847081d320342d380470df203a419d850b1e621dd43cc83591879038e02a800f0176203404480470df200e40788ecb01c640ca078c0470755036e02390328113015407888fb00aa00e405d880d1d960224007836701b600e47658fb11f1e129433286fd055a2ce46058081130d03c6044805514a21be4751408980aa022447d8055011200e405d880d1d964ea4007836701b6038e19d800f101a0d9c6a287090fce06dc1ac8519187e0e3c5838a3b088212fc116801081b7468488f91bf055a139c67b408980aa003c05d880d06ce))) (q (ReplayFast.packedGroup 6 0x3fec12e8d35134502ae02481db21da43847fd90a713460ac4055833f21e21e8c85a41dba85a510c1778309225e547c8b2412dabaa06a4474904f1376561409680192c590036285800c82d312b43968244801b0034007816903e20b0413780bd0a2a003c27882890a12340c0ed83c71d563d347ad8ef31c0a12ec0e694fd005600a444b81811e0e3b149af8943096e4f149ad82070a9619542488a8527964ba2144c4f1001e16542848d0303b63aac7a683b11de618842a1935b04e22e1c9708a41112e484c015935f123a3c1c101868f27ba06047b187cd0b9909be1608515001e0f3c25681b70a1210b438287211ec617f43198a530b5e1f7c144826f0a822dda1e7cd430a120ec6278800f1d563d34762839b027600a48578a411242070c347899c875f42bca4f4393895a104219cc13b20710b9e19087e7036e370a06fc7db0e5e18cc2dc40abad5655c4347400d8a0e02ac00682e70a160ce41c985090a16011c0248f391e6e3c3ca27943701be3bf21c9c5090a16011c02485951e6e513c5b08efd1e762ee485789210d1e3cc21c1c2a70ba5003628380ab0a1607c4284800c857b144c92682b7836e11ea006c513001a3a9c6668eab1d4a165422982b7018e50fca5380bd1d3255f40ad813d131a141215bcea50e123a6422b845e818b076446e400d8a2603142ca800d056e3d846858f4f287e529c063957d1d8e056c05e85050276263215bc4f1278a165428982b7017a0af46818f4d1de61c3c310851f076224741389213070650dc78c42bd89e2165428983cf063a196ca5390e302b6126415e8ebf1dda3c4c01481372cd50af632d831d21c62cdca53943f278a11bc310813d155626342df85050b76116cabe938d0f1e343c1c980f2856f16542898d430c5e4cf40638ec500521c3c1d883d91e99031e3178045063a50fc32d89b70be655f4a0f839507260adc15e8235129e08e2006c0490a260ebc7b08f4f1e120f3c277802b1e3608f43848ef5027a5284520887d038607140068edf018e06ac5e643af875e144c278843b08d23d347808ebf1dda0f3c01581372cd63c4a234c46d079e11a4237cee51f063aca236cef308d31c3c22fc621074910ee278854326b610ec22b8f191e0e076c015966a88af4d6c2a182710b2a144c12886570ca24cfca34875f002e1f3c0de845488771654289942312963c1c77981db29da00ac5208901038a3b721d7c70f1a860e941d78f011d6a00a41ec43af9a8600ac1d783d90e123d321ecc4f10c5e1654289861f134604ec19f8a41038617d42ad83d90e123c621ecc5950a264cf4a118383249a26f47b143af8e123b12062cf5719f63d547a480c504ba0c7478a83d9067e484c4d1891d1d821a3c0cc872f1eb103162898f0309de33ec02480e9075e490430f887b1eb2484c39783d9100e0c4c04a95450d8102ae28381f1018a142c284833905ce01240238f351e6e513c77e802b0156073c1c68895215e496c79840ab808e339c28c83210fce10940fe843b12e202aa173c50b05cd031628381f10a120312208c30716f9100659b93c5063a50fc32d85a728fe1b4497585bf193103160628401082110c63c9864288031c14200850b08ad100619088fb0fd221143f38d4508d213ec35484310a3a356c0db81bd017a18ec105c321095e2964200820b08bd11a636985770d9e215421885c688af1c3c7b044538e1e3ab2218c4312af910ee3878dec886b1c3c7ea44118a1603a63878f56818b10d406280e9094610442858453114e0ec221ac0c501d2128c285842d88a60f1c92483b08803127c9568b43073103a6074842d017a10ec28581bd03560c8420083a5008a2cdc9e2865b283e51fc4f48434880317fc200896d095e1cbc1d184ff24f510ee3f383211c9618ec1d9442d864206dc963850b01550ece21d8df28597492428e842d0a8214ec1e683db2a1e4052055c1b70fce0ecc05582cb166e4f1432d8b73086b115c66943b38bfe0ecc0fe85ca859706dc3f380ab074a10d416540e98a1603a2230d43d01fa1f7423140e987b2484c278891d01d1116e368873d0cee51fa22bcccd1a1633fc1f78d0e88ab173489c8677121d0a1e31987db050d0ece67f860f1a1d03a61d9851e818b0314074850b08a510462c384110c4243ca229cedd1d563d6cb129213123a13c41e3851e81d3142c074443b8b96173c27c81fd086312e426a42118a862832074c6ab12da097421880e908020842074c7e704ba025425681b7059617fc14380e90b950b2e27883a50a3e44fc48e8ccd19a60b2c67f4431875e3d4c3078f58818b142c18380c51eaa3aac4538b8d1d8a0cbc4d18f4c818b0c1c949825d023a0312108c4f10a3e24744909213215e08447548f0500924902108c4271d363a941088e98884f062497040c5818a0eba212c72f1c89108e27886091dae3c049be8ea48823161c8ee4401a64e3bc43078ef6818b03147a942338a8636d2055c16509e2147c48e8921242642bc48a83d92492067c2cd83a51b1650fc29980ab1e263a94a1b8f4e815708cc02480ad015611a40e18eb7067e4d121eccea71eae50dc78a43c79e9a18247ad43c5a8b20084aed43b38e9a27ba1d8ceab1e9a3b1402484ef2c750ebe7538f0309e2012429543a589e2147c49090af074a01243ea8e9a874b2ee46d68eb487373aacb1a8ec4871f) (q (ReplayFast.packedGroup 6 0x2fc0078aeb166249e459c8679166a0a6c8fb926d03ea1d1209fc50b027d1006006800f0a161004691430f86c2259419682b308550b36166813d02763ffa166d037026e439a142d27d23ee0c9c142405d801a0d8402e82cd061e49845bd80c288af29dc7e644558486144c18689e70bea252c229c55b16650b3602e803f19ba0b3221ac7330c0a02ea1e0c00d06c2144c2ca935d0e661c9457580c30c5e4b7c99e924c859b0f04166800d077a14a4211851f124242bca2f92c527050b36006805d07820d84159803f0a5210d4024843b278e1ac49c192c508a621ec93184bd24264ff40568669065e0b32229c04906c200ac96285bd10f642bc28381c3242624848ec80ad280e3c7419785ff23d60b343fc8558887732ec9c144359f9a4af45bd8f86885b0ef47ca8fcd2bea3db415584ef027656a2211c4cd0a36184c8ee4411ab165adc65b43c180ba0e96006836119b50826014875680bb003403c836100ba142c6818725056602fc75584a3074a08243998f6115d60cec4b18b06874b003402e850b06c202fc75584a309e21c9404a8f07051e4b1439980bb10f61ac4ad18605242612ec7ad428f86c20acc1648aea80bb01e41e0800d06c2003c17482c9056602fc285872515d61cdc20887db28461aac2788ae1074a0bbc02e827f0cae194425c84550b5e14740de81e102b62b14551828f027627221d2c2b3001e1c945758ad92d521b147a78f5d26b618241d24411801e10062788d5f197645b21e0c00f001a0d842858725017e0ba415982c915d61cdc4068ea52c623a642838ea70782508c3ed8ae50a46108c75443d98a163aaa1e7c50b1a450ef61b087050e4e001202ec6ab00360174175949904390c5e35583170da1037e04885130b2a14143538683036a18bc6c59225267a037a0a3c32108c21f74397814713d10ec6007832116350dae2ca8517267e18b485f89030e5a1fe42af855b03be1f5c1b5438f8fb61cbc189436b8902219210ad165001e459a032ca7527c500360068065042a00fc28488af1cd908560068065071d08269e285150d62090c9ae85990b2e243c9ee93de81bf156c9914065801a019406f836b04120dac007850909e2461c10a96b922190856024800f00560ac45dc85bd215e070c490868f1e5a240c8c9821500250dc608990ce86d700fc1b58509115e3eba1b5c04706d600fc28488af22ed0daeb5c803f06d60b2428488af0e321ccc8c3910d00261e64158880d1d96302a1b5c5130a125ae401f88af059201240f891951b8e1c64399910d05622ee4575887b0186484c96f9437249a450a122d36b061e4cb206fc00d0a0e019401f8509115e4632032c00d01be0192104c00f1865037e007960e80cb0034b058065001a037c284850b1e563ca4a5382e91245037e06f850b009200347938efb09e2287c92090af12422fbc79140df801a582c0068065008e037c284850b1e3e3cac79494a72846248a06fc047017e14242858f1f1e563ca4a1183591e1a31bc164836a80cb0824006c00d0a0e019406f8b4b001a019412242898e122fb2135c0471ce90916023861a81bf011c7394065801a141c032803f15ee037c00790c881bf3a2c06f831f1c7a394c71885091d123a0c387803f17a60604310813909da147c49388c30406071462f8e48833707141de40dfa8864322032c00d00ca142c007905280cb0034032825e80eb01c45d9406583e2003428380650a12037c28580bd00ea389c71482451c320cfc03a80bd1c52091470a8e1102b6388409c8aa516861c3c0cd872f1c561e9c36142459c2a508c712870f0c223854708815b1c42066c09c872f284d037e28580de834b0e4c03840df995a389c7148e210e1e13b40d28e19067e1c24712860901be38ac3cc87ed276a10044aa89591c2e48e449e823d27d20b7441b883905de106c3e184910245069671080751c523844a11830b1c4a10943048e2b048a060413581a51c2509ae06581d314fe24fc45884ad0fce25a409142459c4a38a47158e1104d6384c0cf81a58b36370203ac25f0a16069403e80bd0a12037403a935b195a389c7108e151c52384c32b86510c421c3c0e2890f0a3e247490987e11c32508c5b081e10c762b3a0d2c5090a16150c65682e71c4d01f60d2807c80cb142c711400d80ca003428385091696003c7e984f1051244bc18d942d21da0c7c81e950904890a260078fd300922ee443d9213044243b4a80824598be424a0edc27106e10196006850700ca00fc57b803f024e012402391b1234a142427791af03b60c8c05381cf0302188409e826f20f231841229022840f1844af141db83d650b40ed820680cb0034283806484df0714a62950080cb07c401f850915ee0192102c13d1ed105d60158029201102ae0c48a4080cb00fc27880ab02ea3f242ed84351fa604f428f8bd3123e24840c0887f215e31dc0358f93054e50fca6d8533020e01947b54175815605d418f903f17ce317c84a4175815613c418f817500520f3c81e903104ba1c3c3109011040a147a0bac04909e205d44b9828904dd05d62788513076240c46fb91d917ce04dc843966b02ea45621e7c02b0052401a1d8c621051301249cd90af1242126a137d1d70e1e2422055c31f040e02ac7c294431fa5076e18d81da848b1c3cb1d4207a1de510c8f440ab81560c6ca1690ed21c2) (ReplayFast.packedGroup 6 0x3d54292934711da1a0c18684ed24a63c5419f8a3481f70f5c08f40f7801a13d402c8431007200f407a80b9010e10849ea83e507c60ae4a1d91f70e8a1302078c4f5016a498c11795d481c749f41a3943a819f13d402c851309ae156c8f384310122498caea863f0f0212343af8549259e125c08080f7292e09b4323405d96f63002025c361061e10d41474041a24e398a006c509008200341358047001a0104025803f0a0e352c739404b801a010430d400d80ba033cb5c800d0082012c067805d008e445404891a909de038c8db812f03fe4b148a590af0d622484ad191b5077a2fba071c4ef008e32ec7db40cf8096011c02083fa80bb011c0208fe90097017484f804a80bb003c0238041206613c4020800d289e011c0718cbb0f15012e0238041001e1134025805d001a011c02083610a0e1dd48d291491f6a32e42b8902280bb010400682b3008e141c889802b09e21d5c7da404b81e2010602e80cf2d72012c020805d019e00fc742800d1c66397407d8e8f077a182429495fd0a3e249447384a719ba399207dc0cf0082012c02e8cc700f200341b080fb1d22013c91e40fb819e0174006804b008238cc03c83610daa1c5419d8733059257f41e080f986b22f82067c04b0082592202ec0f900970e9408b804100f2012c59b93c50cb6142c6568b7280970104007829500f2010408b800d06c202fc2d4800f0e2a097c19d804b06b201745838af30d8a1b1c5818b0b05921cdc56d880d0e7625ec988869116121fbc42c8afd10a22bfa025c00d04be003c1b082c91a8a0c54949873721fa1f9c006804b06c202fc07d850b195a384c0fe82ad03a6064c06740fb8a163892025c00d06c202fc0078513284616541ac80fb287e012c14a825f0676265c58385050e6e55f4316933c81f7003ca11800d0256012c07d412b801a508c02e800f06c20d642ca8513017e1c5412f833b132e2c1c1168af2822f0e94020905881f738d47148e5f0f0e30b473340f980824492066c23d05e227aa02ec05d1472385a02ec2fd05e6395a025c7250019010607c804b2d7203e4025804100ba01e400683612686030c0da949705de0acc164852901f60124066811723b60cd46d8910122ba013c9629169215e18244909406822f02441b08705077a005429a40cd86c20d64399872517c25aa406640fb836a525c17780791a563e547d087250ee23f6c027842d2bea4d6ca03864d04c2247a027c0910a69012e07c804b0122010402e800d00f214a4a2f872501f6013c66a9213123a147c28384231c0e476413d857103b640f2027c6d5009d03ee006836106b21ccc24e833513e22c1a025c04100ba003415985290e4a012c024843b009e19249c1404f8a0e0852025c72505663f4c7ca8d251a523e847e6802b047a0bc4a258613123e24944908225118e239c8578a4f04b60dcc5dc845707e60cc4199804b10da23ac02740f98082017400680fb0a520f6407c8cd5112a484c857891d0a163d341cd92bd280e150c7798479078d03ee02084a281f3142c78c40cd866a45aa020c00d06c2336c020805d001a0d84007835900f202fc06680f9056604fc07d40f9819a01040068361017e0174007835900f20acc07d80f9257a045c09581b7064e1f9c1d9412b801e18bc319873702f9045e08b812a81f7529ca2e943f0cb600341b0899715b608dc20592792afa0fd413f84cf09a614149c38264819b00341b080bf00820174007835900f20acc164872513262bac56d8737027e033495e80fb050e344c89f40fb801a0d8439b81f5036e294c1bd86332cd228b411a8e03047103360668fce808300341b08cdb008103367c887711f3901060068361017e01740078359019a100432d943f28ba0acc07d840b24f201042fd863705ae2c945958b010cf204fc59380f909a20d6a020c401001a01741b080bf019a003c15980fb04ce010207cc0f91f9d0106a1f92790cb6011402e800d06c2003c1ac80410e8a0a141fa404180ba00341b0800f06b2265c62d840b046e517432d807900820fd426784d302a647fa07dc00f28ba1c94a1f865b008a0d841ac899315d62b6c39b813f081a3f2c572885727b2133c93e84d30622008c29f80fa81f30cdc7ce40cd801a0d8405f805d001e0d6403c8161019a196ca1f82b301f249e410283f504cf04fc1e74205a87e00341b08237001e47dc21f874481f3003c14d40cd801a0d8405f82b3059203342788ae0819b00341598361017e003c1ac82c915b6264c289813f03ea09c406693510a163332066c00d001e0d8405f82b305920d6456d8725027e07d406e8aeb0e6e2b9c9f0854701f24f6442b93710fde210c426932f15ca2b7c56e8af115de0fc4425876f019903e6021800d001e0acc1b080bf06b20b2456d813f132649f426980f9004507d61b0835915b6056c55182cd040a045e19b8f7a81f300341598361017e003c1ac82c915b61c9420c80f9156a142c96a81170ee23ab20b0c513001a0d8405f800f00ba01e4200865b287e1c9415981f50e6e18c414d823718b60c9c6d787dd2cd21d140b184cb23ee10cc0b0840704ce114c6f7440d8a163a9a1facb03161219e4582429ba87e196c022851313260c4414d87910f1a4f62188c745050a4f643f783f529a2137214dc5130d065174a1f865b008a09c4999840d09a60c420fac00d06c2))))) (q (q (q (ReplayFast.packedGroup 6 0x42600692670a8633ac67782e7001a499c7a1870726b61d0c6a18f410daa07a40fa8f4700a24a6408441f5a492350c24741e98a861cc43198a0a83bb0d642d58bd882e7003479f93c921ad02a60e980a9019605cc20d876083b700346778392839f003467782bc833728bc31c417d8f3204fa0b4c29d2251058617789aa82a700347288ff721aa0ce4851414f801a33bc59780e91dd504fe158864f00d24c3c3514135801a46e48bd8f3f1f7e466c8e285b509ce276c8a7412f801a3d0c2ae8ea282572034096812f02565b0c01c88ed15ee003436a87311e86014438383908257003440686d50e6204ac01c8ecb0b6a3d0c0288707072229141bb8efe8263003486f808f1e8d04be00685c3011e3cba095c4df025504b6006803d217504ae006811b011e3e0485889db21b5046e0068f431d46276c78840ff890a260a069c4ad143901e6004800100df231c22440478c5e5602006c00d008e034c01e807900de03fc045850b0255022e28a91e70cd2016427a929d0072024493195d509ca046c13d92852d8a022a095c507008e142400680d3007a01e400780c10ca63d52023c50900f2003c02383fb00f2003c28480471fca0034069850900f2003c02384b322ed03fe03c800d0a2a479c33484f5001e0a2a06dc0b9095a48fc0d7815103ba036c07f41038632040a069c50b01a5049639684468207016427a929d024a14548f38669086253c49e2820d02ba361400f96ba81eb14dc1cf40db8032178a069c0d301b6003405a926100f2003c973813481b7034c160807881a7003407a80790072036c9e282bf01a613d402c94f10a02083428a932b253a135420a853b020654ec204801f06320a0203dc2bf007202e42ea8169069e0d34765807b1435049e3cc8dc50b12326a06dc079001e003431c80d3801a00e457b804701a5002e25c800b1a65034e03c800f029d01e628580db0256003403c80d30072352c16740db80f204b4023812701b614448db412d80f2034c09396b9059e036e069800d01b600f4037803909ea0164a788501041a111411780fb086214ec13a848d01824f74b5b8a49012204b433140db801a04bca8d812b01b504be006803901a62bdc03c8131008e04bc15f903301f753c410684452656195407d4131801a02e40938a2f01a64ea406dc07901b5049e00680790c72011c80740c587fa34fc0ec80c52a4a04a42fb4079808e01e2091d6272afa1b4208fd681255a10245c740e986421f9c38484ad036e048c23382cb01d20fb41ed83e70e8207a491f83cc81d30c843f384ad024606dc23382cb053a0b9c2a0812680f3034c074812b023e150c35b8079217a1f9c0de8c9d0b1a44fa08fc0e9025604c406986b700f2003401c8d4b023e4f1432d8b370b1a2dca08fc00d0072352c387813f0a160c5496e87e7001a00f40e78f310c42047a09fc50b1dfa3c7c0668f0e826303a409880d326b6195c0068d9b0a8604ac35b80790fce0c840de8155042217347258d5b134a4cbc2cb859503fa1bbc6ed85650c76375c1f38dd10f3202e40f485d682630034074951b0256034c098858d0a8904c607480d3025604fc0a98131039e195c35b8079061610943cf86b700f20c2c0698425001a02e409587e70e1206dc14484ad01fa03cc6ed413182620034a8d830b0fce3514382850b023f3cc416c8ea10a3e4de408f413f82a600343f38321027e073c05c81b7095a21c423292ad093e0f5c1d8413f8e1e04c4006951b027e147c4908927122a230c2858f311d763a840b0819b0a3a3b4a0b0c533001a546c35b807919ce3cc475d957d027225b46788f3a82630034a8d86210261054e00696272a361adc03c87e706421b442c6957c82571adc03c800d01a600e427a805929e2140410684450b022004218957d0a76194467e87cf022e00f4060812d01f64cac2468a490c560ae208bc4450ca2160410680b901f64cac1ca83890d9d03ee27a8039022e03ec081812507ae19c415c40fb80b2292426b943b09fa03ea074c0d301d204ac09785092d720fea09fc50b05b104be074812b01a600340978509091245da097c0e9053204ae006803d01a60834222822f02565ae4060412d8122144c3da82db0a0a1efc096412b8c720032093c4ad036e21c44e7809b1aaa0f32074c0e901a6142400680390a162bdc79b411f9d76066c769842903561012057c1ab015d03a600680d3041a111411780b909ea016407894f1007218e4a60831901d1045eb44955b0d0103a607484fd0a264a1434096bb023d03a602c84d72d125aec08140d3808e034c00681b301d20eaa069c50701d2049c06980e90a0e011c08b83a1039e011c0959173001a07cc161902325a241e2095c047001a546c1d0411781d204d2080c1470c6903de4c2821881d3040400680f70b0203a406081f30a49040607b810101d2141c28491e9231a43b48f28fd326ae073439988970026250c10340cd855a0332080c00d01ee01bc067857d01d3142c2838101001a03c407b850900de13d402c84311ea63bbc7538f571eaa073400e80e301d23c5419f87e1113225b44ae93b51eb1038e27a88ed0cae19442c0820d00b210c400e8039012a0c2c08d80e30ebe292494292cf06fe0e5404487b70625040600680f108b2141c285800d09ea016428984d70ab6479c07880f70a1201bc2188ea71e92) (q (ReplayFast.packedGroup 6 0x3465f44d1801a354a267c00d1bd513360068de28997003467444c7801a3d12260c00d19d912fe0068f428977003479e44b7801a41ea259c00d1b9512c600690dc8953003469d44a7801a3772251c00d1c3d12860068eea893f003476a449d801a3c4224dc00d1e8d12660068df4892f00346f8448f801a379a246c00d1bbd122e0068d748913003468e4485801a39f2241c00d223911fe006919e88f700348a94477801a472a23ac00d23a511c600690da88df0034815446d801a45fa234c00d23791196006918088bf00348bc445d801a45ea22dc00d1b7911660068db888af00346df4453801a3cfa226c00d2389111e00691b8887700348e44435801a470a219c00d1e8110b600691ce8857003486c4425801a46ea211c00d1cf51086006900c882b00348144411801a40b2206c00d204d102e0068e38880f003475e4405801a40ba200c00d1a790ff60068ff687f7003480c43f5801a40921f9c00d237d0fc600691cc87c7003473f43d9801a471a1ebc00d23a90f3e006917c879b003485d43c7801a437a1e0c00d21ad0ef600690d4877300346d343b3801a3f9a1d8c00d20c10eae0068f70874b003484043a1801a420a1cfc00d20ad0e76006907e8737003483e4391801a42121c4c00d1c8d0dfe006907686ef0034835434f801a45321a6c00d1cc10ce6006913c866f00348a74331801a4512193c00d22a10c6e006915686230034858430f801a3e6a178c00d22a90bb600691a085b700348ce42d9801a408216bc00d1cdd0b3e006910e85830034797429d801a466a14dc00d23310a66006916e852b00346e6428b801a468a144c00d222d0a060068e7884ff00347404279801a394213ac00d1ced09b60068e6884d7003488d4267801a441a132c00d2241097e0068e5884b700348514239801a43ea11bc00d223108d600690028463003477f422f801a447a116c00d1b1908a60068d8e844b00347904219801a33ba10ac00d1ecd08460068fc4841300347c04207801a3f02102c00d1f1d07d60068fbc83d300347df41dd801a3ec20edc00d1c5d07660068ea2833700347e14197801a3f1a0b9c00d1f4d04263178595033e59dc0ec823081bf012437993ec809b182c3f6845c804b01346ec4009801a002479f8fbf21ae009473c80df035a49ac0e7917a81bf003400491b9004a39e42798fbf0092435c79f9027275a21ec909923322f602dc0b94025801a002486b803d017205ca004c00d00123bac7c090d5004a499cac582ef01be394406184f306460c2418d90db2162428c32782ec81bf00340dd968d21764c2ca7885c2804b003486a8f811fee2d2c85d8025027e3942012c00d1f0242ec98585c30daa00cc01290a300b200cc048844509ea03ec32a827504f247dc2088a48804b00340668cdd2161002606f81b102124ea4935802506e20034935803b00123e9c7c780cd19ba3e6a004c00d275249ac4e9958b05de06c400489ab22f2441c279802b0b7a070c1d382931a8645f2004c00d1cd2396419d8711019a0dcc8ed8e6111c200240008385118e112473e4109801a3a8c79e81091e4200f470f84f31976065c77f4109801a3a8c084812b1c3e065e0068ceb19de350c9248bdd1e823b542ff863307de3d1a095c2bf146104260068ea31e7a3bfc0848e1f009213cc01582b1248216f443d81c324260e9c76a96251a863d02084c0b90211037e09596b9001a309c9d480df1f1e00347d380cd00ba3e6a06fc00d2752309c4e981b501be065c0cd84f322f2073e0b09496833700340cd4197801a04c42799179007e43ac4d54131801a39a472c8e7d05fe04c206fc00d2752309c4e981b5004a065c0e780df0eae32ec014900281bf003436a81f1203245e406f813b005245f4520855303860a4c19785ab2bb6008443b41cf801a4ea40cdce691cb203349988e60832f00349d489d3059206d436a873303364fbca4b82ef026201244d5901922f2441c8bf813b275a1c1c3278b5f10fa300c1148196826300347348e391cb239f419d8711006201be1ab8373001201bc4704025801a1b5427b8c7d004a52449b5873306b216ac0988c36804b003416489d303b600947178fb1208a3e3a012c00d13a60b24006819b039e0ee4012924f0eae45ba0edc00d0daa07720e7c00d1cd25b24737419b801a1b543998bf302631c1c388917e8257003475e8ea31e7a04ac0a781310172387c00680491e7a13cc9d6887b242602b419f8f11029e33ac0ed81cf1daa58947a0414f801a3c8401e8e1f027f0acc2798208826300347518f3d1d7a04c40a7813f1c3e012427993ad10f6484c056832f067e18720a7c00d19d63cf46778ebd0336387c02484f3027600a49d68a4110f6070c90980ad065e0cfc78882bd01ae3d04a28859f1da904c60068ea31e7a3af477f8031026204fc70f870909e604ec1588f411482154c0e181d3065e0cfc76a83c51e2104fe36a85808263003477f80311e7a3d0c383819b1c3e0124279813b148204fc0e18051096a18cc0db82348257003479e8ea31d7a3cbc985805309ce3c849e8891b110a226c9d692171c3e0cbc098812b0baa3bfa098c00d017233ac0a7412b801a3c8405c8f2f1e7a139c751805327a22464439895d1226254433286d51e8604ac383864f02621b749d8869f096a18cc3f58795054e218c1ce87c326c9) (ReplayFast.packedGroup 6 0x6c44bf84df26b653c451881510172146494182a91536588c6d984ad088217fc39883cb247e197c0e18641072e03241458c53085901d61b081f126b619344bf84df04be08a412d94f1146233940b482cf054e09ac24187070e51011e288847e8043008402385a9001201d4205802709e615e41fd4075808e00842d48009005a0b2436a80bf09e201d408d84f30eae04ec01285bd252a0a642759423079e019c006411b84be09b417e80cd15b20c541a6407589e20b2436a873302622bac27987570e0e11b2010c047004215cc03a85a9001200bc20583fd00922eec27982b1208a490421085bd05b221ec0e194232426105491b81d3065e0f141d940758ae6011c010836103e216a400486d500ea09e40ad80bd02a62eec158813b1546170c188927328460e3c404842b078e1fb45584075805e01d402484f3248204ec43e887f01d706dc19084ad0fce119c1da8463059601c407780eb0a66032c26882e680eb134c36a81b70fce12b417383210e12046c07e846708c64964211827f05961fb43cc80748ae715cc2d48571001115ce023802106c207c42d480090aea15bc5dd90450a2211fc267847b07260e948c182bd08ed15be2888484804316a4004825b0ade08d412f8249009213cc09d8a41275a4a540e1887b065e484c288833f090608e4a11945904d60084b1295db073d15be11a825f059e31f40124047808e00f40c9c6d5079a030498585810b85011e2b7857306c207c42d480090daa011c94987e70a3a0c842bb848b0622048c08b82f72d0212e422a85c2808f16a400485750072166c36a80b903263b2c39884ad008e1b542cd81d71012144431284748ae715bc2d4800906c207c436a85730fce15dc3a4848b07fa045c06583210fce0d840f8848b0b86048c02984c10c9a244c4fc850186220e3c6a283c70e0a14022bbc0b90b0203a22b9c5730aeb144423845738ae202e431c802f00e2144413bc3a508fe032c26084e704ee244c23b887f056e18bc29993f3267115c6288846e8adf0d840f885a90012096c05c86d50b0203a428884828acb002416a83188ac700ac02482ab28c913e609e95090cfe15ec13744db89b613e4205456184da0ddc5f383fa8abf07341ce42d5ad720b522adc389076601243d68cf48a57102c1c484230272183490c42d5969614ac16a81eb0daa05cc0ed80c30ab61c44399828e85ab08140b9803f1a9600fc31c81dd05aa3374187452b969613ee0f584fb0a56156e16486d509e24cc4061835909d62b6a295c4fb0a55156627480248a570b2401f81eb0daa13c439980c315d6499ca9887070a1513ee01f8d4b0a550ce614c84fb067115260e2837e8a6b0a641bb8531a52e1302295c03f0a5618e436a87330a62117c03784688a6314bc332930b098211b448989190e0e193c875895112ba132c35e86dd0f2a1e643e187eb1e5a004c316885e8a5f0a64037847e8a57427c31c852984ce0a2498582ce8a4f136c448451f869a0ec409e802b2609146e210834d17ce0ec2285c48508de2f9c1d24509846a0e7c5f3825e8a0f15740c681c5074906360c684c08a031e6426543198632114a265c4e70996130227ec6230ec90d5e5828adb0d0a2c220bec02b02f901be156871105fe01bc000835680df0ab419d871105fe01ba08cc59b0231132e48c887327611306273968e88ab19942738c18863301b40044149838607140a442b5ad62290c8fc4149874e127a08dc7e7095e26ec23081f680db12ec0ec81eb0daa046c060822526160b042c084a309e64fb409e806c8237052425d81d903d6046c05e84a3027a0ad432d943f294e0c74871925902b60b760288aae856b0ad425d84a3027a012427986d5097e1c1c16e849d067e02b444a90af19ea01ac1c1840685bb0c6425d84a309e632ac10c805b080e0b74a84859b093d0b7625d84a3027a13cc65581eb080e056c0148aad1c0a29043988433038618b422a42b589460b04894950b080d046e1b08149049e076425d8219099613040f586d500c20afc2a280fb097e0b04383866509ce5a3c097811b1232246c1a18341148a21cc44d864d0d3e4ec43cd88cf056908ee49988da829308c425d81d903d61b540a480c1044a4c2c160858104171d742514149846232ac25d81d904321b54105814905ba1f9c11d849d022e0b0427dc4e706c9045e00e94f1022d0d96b4793212a5d08ee3f38cab043202543558d45252644fc1c3849f080e045ca2c80cb00620b0411d940885bb08c410581d90c720b04273968f00a604bc08d891b065e47e444d94bb093d082e0ec84a309e60124015813d2942290443d81c52426127c056832f067e47e424e4149846232ac25d81d904321b5401c81490fce1604190812305825a0432b866509ce5a3c4898919123648e4439889b09f6127419f823d05ba31b4b00841b0e0a1c340e187e909360d943548875041513ee190838f1a8a014476587051dc5052611884bb03b212fc31c87070c9e0b0433284e72d1e04bc08d8919065e0c1c439869f0d3a0a9c0a4805082eb11bc241817502765ab2149ccbb046a037c144400d801a0a4a27cc00d0d9913c600689d28493003412444a5801a1292028c00d00a113be0068d4089db003498044eb801a16aa272c00d244112ae00684aa89c7003477c44db801a275226cc00d1aa1135600691d089a7))) (q (ReplayFast.packedGroup 6 0x22a002c3610009058e123834680fb492403e415f8b4659320a7c5411b09031e3a5940a818b083c9ac4069a4b2494437b405b89ce29aa012c0690042009401e80bf0a1e00f402286d500b6009c062945d05d2137c2759237252a225409d90af2be2031ca5382b308b9031e1fd84e51355031636a8733031203146a18013101a0d9c76593be818b1b54399803d02be3b2c062846d1e5a1c1c9df40c5a7da2254857851114ee11ba02dc03d0142134c14089e50add0096012836103e201a4010805b018a143c06394a7099a10fa063d45d09be09740b18049018e065409d9295067e053c19b419584ba0c7432d8415081a108420085f321c60cfc38286e10809031e0b1945d09be09740ca813b252a0cfc19b83b9018d06562068401018d058ea1f865b09a60a04abe884e818b02e45178295165e302202dc02506c207c403480210a1e0314288848508fe1134279805b08f60cfc94a8133027611bc2a1894c80b7133c15e847702c6016c2374163804e133c09d918314824a541d281c3065e576c06c80d6829f04ec01681b707720c9c279918314820ec40e1859b03ae59dc65e83c88257143423f40c5817228bc0234025898a0d840f8806900421b54012865b063a0974a2e943f09be13dc29980b9057e09042aa94db149a4e34113835f0e0a0ed49c083e702662cbc2608665122631b443f833708420654077402580d20084062850f098a13dc63e8511090a11344bf802508dd0316062814f0256064a0a7c51108de03542608913116211dca3d83a50a9e133c33284e7098a011436a859b033e59dc2b3814f06ca11ea0a7c305034a46245d340c5818a107400c85f8818b144406280d58a1e1132062c51108de00b405c84c50daa18bc062807104ed01a601086d500d200f4112814f017e128c19d8711056603543998b0712c62baa06ac219087d01a66558219063216a436a806908661804064865b063a50fc06a811d033214fc397925928fe126c02886350da21fb49758c9881ab03240d78801094650fc18e865b086618042d486d5080e035424f84ad033a27a4230849b00a218d492c968481ab074c1fb406984320c6436a8257035e20042518049087e2004251945d09be50fc18e865b195608642d48045080e1d140b1828500d2035424f4069805204ec28980ed1146220403482a7271a285499241af84ba127419f945d09be0c7416084f700a6199415f93cf0e0a15520a3c4f30af105162868f28823b195c2a393e0820304ec94a4021804204041e040e3861a038a080c021078a051c08e803d0451036e0d784ad006a02e406d8101028904760a3850f0239075602484f3248105be0a880b9283504760a383c5023a00841b081f1099a05bc1408049177613cc1588511208a490419b844d053a21ec0ea86ab24260e6c4b6945108764a6421a8799043905be2568043099a054405c941b01b648fc54d829d086a070c2ff93f8828f0f140a3803d041608920a3c319078a0474010814704ae0c840d784ad09461b540b7849d067e13cc1589045058208ec21984610c0207dc24d80512532092a11dc21919561b541388513067a126c02892990e1a185411d866104b21f8c3e8947f2a1e1d7c54e864b0036007c26e82910bbe30ec1c08bfe84b30cf419081af095a21c423183cb2a4a51fc53093510da105be0218321094632ac10c86d50d5650944b6879f09360144158870d0c2a05bc10e843308c2092e31a9684843b010c19086ab284a09c4186950f0ebe201c368824b043a4f9c1c08be5180a09645eb416f858209cc32684ca8163484c90780b10c0e05ba0a3ccab04321b5401a8151017212b40d780db153618d40a380c8878b008411b850f0461047608e802107830f041cbc50f09410b2e288847a852f1784226425781920c6208ec021023a00f40a781690453143c22e8da30501053e0a78406823b00841b081f1023a05a40c9850f04510956386879904a908a62068229050201245dd813b09e6490419b929510fa0cbc458808902e2106c03893d3073508a626686d5052e00e414e854d098219942738913123248e44399471066e1aac185942512da10ec3cf870d1dcd064e28781898a2211320b4c50f046d047601086d5063208c4203803102d2012409d84f3056201a481c887d10f60b0443f921301da127c28684bf06420474921849c82d3128c05c84070a6e08c436a8039019214942a682c109821994273891910e6054c1b28b1d162e127425c880682a71994382872f18da014424e93b104aa1a84185825718524ae460840c98a1a12fa03ac1c3004e2902010c02100ea25fc26f85430b5200240648061004e13c42bc85bd079a11e4924800d079d032601080750b520024064819304f103262a18479249200f4211838904da13c412f81d306761c4417e956280eb0d840f8897f09be16a4004807500c2009c27b80c904b615d403e8bbb05620c442de9423031210aa064c02712fe137c2a18479249203242888131050e054c1738a47093213442ff83ee82a7150c23c848f05cd04c623b937b07490326924854308f206c44bf84df008609ac1cf81d3148204cc086810f0b0a1fbc4ad85ff0c660fbc132407586c207c49ad864d0b52002403a80c904f253c42ba85c30982244c91c94710a0103262a186d5019215dc26982e681931b542b7854308f2) (q (ReplayFast.packedGroup 6 0xd341c7942304fe4a6431d81e10c461e645e3409d80b6011c04e80ad015e001a04ec36103e2001c035897f09ee366c04e80c9052a0dfc0e294cd19620cc2064c97f09be0d840f8806b0a620d941d884d11961016e023800700b6032429280ef8a1e0a02064c00700d6025c01286d5016a056c12f84db017a102c0c78a9f0356001c035840b031e0e2429581c5284653341a640b586c207c410684f500b2111429d84312a1e1f3c08b405b800e01ac04b802500b6056c26d80bd016331f4869405b800e016c05680af9812001c27384c106ca246c44d850f242e0cdc19786ab208502b60038c09000e01ac298850f0735016e01c800704920d840f886d5015a02c425e88ed0a6614ecb40805b012602bc14a957d03ce543c28c87cf213a285a057c36103e2139c33284c106ca246448d887311360c840d582b508aa392c12a831a80b7001c0358025015e139c16c837f1b0604e40e2836f299a2274190805b066102c60568007049201ac26f80af01620b640c79293066251c417b88d88163137c1b081f109820d9448d889b242e0cbc1908b8d0fce14741dc84b9024502be003806b004a02bc16c837f1b0604e40e294cd06620e3c145862306a102be003806b0a621994260836507660ec44898919031e0e3c44488730722095404c40ad859e027427384c106ca246c11c889b0d5602ba04fc05f01aa001a04ec06b059e14c41cf4047813a001c2b78639000e011c27383650595027604a80070ade347c003806b008e14c4260891b1136143c90b8511065e11348fc83a481130454260406b800e025c010802500d6017c23894a712ad01ae01283fd00d6022400380970042009412e945d0622137c19f81008113009413c802500d6001c04b8021057e011401286d5063a097432d880129b6462418881f70b8501ae238805f8a22001e00380b1027a027402f80b50112517426f806b0db2027c32d943f0646525ca20811d0396041c29f84d129b60e54a3e409f816a02240038061016201ac01290cb013d01ae05a80b105aa0274044945d09be50fc12e80b50646525c00380b1027a012419b833f015a225485793ad00d61034153810729b5022600380b1016a022418f804900c203bc01580c901e3009443d9213015a0cfc865851a81df012411c8235067e13cc3d693ac811302d418f80070162027405a8323292e0604a7e86ab169603c409e861700da5104030802502b6041404483130f8603bc1d984151a9a411416c40898daa1cbc1c3863d011221dc5b7952524fa2e2c36d8b84820b0e7c13582351a9a156416740f1827a08dc21a802b09e64114520829d038a35341cd40ef8c2e04f4024853703223dcc2d98491126e24ec90990af015a2a0c13140b581620c6430b85a9013a017c003813d0092018401280bd043202d418e825d28ba50fc24e84df0a660cfc0568895215e245467a806b0b26163c20382a70a960664082832506b502d60588007009208c401580b5093a0cfc0568895215e032627994a0816b001c0158319016204f430b806d093e027435584f3208a38141608d4d086502c6058831f0162027400480070092018401283fd21961d24076889d2426483c05685ad065e0cfc20d8089062102c601284a0813b095c18f8007004a0274238825700c2432c285409d84ae0c7c0eb82570a1a027204fc13d0c2e32bc0c082e50392093c03680610766136429b84f30ab633d41a0887d110224e443f935f0b6603bc1b19388813b001c0308025013a432cb5c840d17ce0e6a04ec0070092159411b840d013e2f9c19b88fd073501b60c3826e80b7483c98e80b0803b15941404007803a001c04e836103e2009436a84730942086403680b5093a0cfc06482c1025e016c18e87050331032615f932b029a0ae493e9208816b11cc3ba813e803b04d4003801d013b0c7c251401d804a1b5400e951b016a03c42da96af039e04ac283833f138d00761b081f10b52009436a80210432185c0648153093a0cfc0c682c1003a19f42c0832112da1f4431e8051013a1b3c1c38c3a831b0cfc273818d06f2070c0e28433093e168453c4153819208641b081f10daa054c071867c82a70324355830b02c6008430b85a9004a1b5416086750cca25b431e805105c5001e00381a5004a054c23982bf006e16a436a850d097e200412e865b29b61534160849d03ef1fbc02d87050cf50696004831908e60b541404007826a00940038153894609e420584db0c2e09e486582fb0711001e2d486d50072001ca8d8525004208c4203854d0582185c29b81390322130433284e71226246448b893912ba21cc49a85b302a633242c987c309361e5418984af10c212743f5833f0dc9001e0d28159000d073e12d831108e254342e14007804212fc1188407093a00c419f897d11ae228496b8007013d06962d485b5027f178425f41358aca0c641b086d5050203c4a8d8134809b1b5402640f98e0a4bc4002402581f2284401240f981f200940f58097001207dc286813f035a073a09fc13f08dd03e601281a5224e1b5411082c909e211b43998b7b0e0e13ac07c420b8a1a11b20fbc025034a07ac04b81af0011075e2868008835f1434242402583d600920d2c1eb036600920cec061051d019eb368066832b00a4abb40cf9afe033a07ac61701e9034e05c80d2818f1d54063408b9afe) (ReplayFast.packedGroup 6 0x1b404b8023000e09b40238007067223f429a4011802201ac03680cf003a031406482d501bd036623780d78a1a103200ec06d012e008c242850d0039033e2e8806d0046001c36a826d08b2116c1fd846d0e0e031414c84ed09ce13044898919122e24e44ae89350dba033c2ae80f507f2185c0c8853706820d0c2a887990f3616cc47a80f6819f0b5422e40c58daa2d8cb5c80ce813f143422e401180d601b404b8007004a1b5400880d70676031402380d10272027c051945d2d721dd403f863701be0d6430b8b6e813f0344036800709f6037c29b930b013d035e03680970046001c13683cf008e0136a9f8298808f011c292401180d601b401f8007004a1b54026833b01f21ccc002880d092a188c31d9317189a30e43f5899906b23374008409f853a0b64167809f05b503160368023000e0094061815b09b6108c9f7860d039a2aac0628aa0809b001c01286d508da0f3c39980130e0e203431d804c813f0644018806f827210da036c023000e009436a80c100de0cec03680d90072160406b831901be0344016818f01c603bc1ac8ab90356027c4498889013233e427782f30cb64f1459b83b916e503be068818f027200b400386d51a8a1dd403380bb013e1fcc4498533111221fc1b7809905fa0e7a071c0d70632001c012806f00460cec03680c10daa03642c080d1031e037c28c80e306b22ae40d581e100e62b22071c33b000e1b544b8877516aa0c543f392dd03fa5a041ed83e707d61e34163835d06ad037e985829c81af01b4003802501821b54011806f0676035c06cc0c10daa128c0ad84db154a0d644b182e909e2046a036c06f0676001c01280c100461b5403687330e222c1c2c080d917b60d741f283d502b90366556813901a34c2c16c406f800e009406080230daa0894136851108da160429a8067067101ae03781f300de01ac36a80070676009406080df0046034418c80d90b024c2c14e8295096644fa06fd3e5132d036614094a726b6097c27882c905fa1c4457586c515b1034600380250182008c36a80d101af1604985850f0581034628784a280df035c4ee80d7012e01ac02380d1046e01bc22640d1812e011c0118007004a185c0d78b6301a2027c44a88f9098214bc29440d18e221b5439992690076024419d81a101a2525c4e28359187218dcac485a1208e17a421e8505021601fc6b140d780d6001c01280c1004601b4056831903121b549ad94f10e661c44b408511166a199423f40c98a1a4c2c23f40ad8b52143c09f409fa46a1524a9c4073838a157a036c56f094501ae03681f300d501b6035806d000e025c2b2845c80db001c105406b80da01ac00381ed0716115c89f845c80db001c287822480d7001c011802500d61b54136846d08ba0304a78935b0e6613b4b408707166901ae003850f028900de061926708b9008e0118061000e0094061803709420f340b0926080bf14342384037804613cc0238061000e0094061803700be028c112821901be10fc203405f806e04f4030802500d60a4c2b18231046e318402f406b806e04f40308007004a030c024845d04ce089436c802b007e481c1bb94a118c203c201bc061000e00dc0208256806f04f40308007004a030c01b82930ac608c411b96af00bf1b641cf40478b52159201bc00704161172011c027000e009401181470799008e0118027000e04f4279929514820cec27581c3038a5ac41bb4023804a255c003813d09e6143c94a833b08b9001e01b8007278a0d840f880470046134c4eb805e800f011c01180ef000d017e023802300be1212023c00700d604f40368073008e01ac09e8007004e00dc27994a1148221ec0e2891102d60ec40138e0506c207c49e283b9064e0cc46a6851108f62cdca3f4073808e03240034047806e0974035813d000e009c2798a41038a011c28883a4808f001c035813d008e13cc94a832f23f1011e01b825d013d00de02f80ad06c207c4003804700d604f40368037004e008c23d83b9047213cc8228e050a3e0cc40398d4d015f55f428e406d867e01b2056c037008e001c0648bbb02d101ce1938bbb04d501b62799294806f017c0358047027a001c0138023012e009405e803700da056c03984f31c0a290455381c509ee0e94a11839c80e75ac40e1852680db25fc02b84df09ee3814520942300fa07141ce4037804a001c04b8023017a017c0358047027a01b40ad80d50d5625b431e8037155501b6003806b008e01b41b081f1004a010c18380d12b8a29bc4ca81a3085213fc2d1834902ee050c17583ed151501b609e802709e6143c0718a4080b7185c036405792fe137c52081c3038a0e9c1d240378c46185c21d402380c2011c02d8023000e00dc19b833f01120a744008188806f0afc01286d501f6017c01b833f011211fc14a8544806f0ee42a2847a8047008c12e805f0899008e01b82bf060a4d9c121809500d6009436a825d01f6462402f84cf08fe14c404483a5065e10bc4d780d700ae27cc29d80d9073212f40398022813b063ca96405b8a1e001a023c047000e016c04e80ad01de0d840f886d5041a13d402c84450a7e10c4328950f015e041420c8647049a0fa415c4105800e01ac0b480c9299a143c071c1c5073503262878336815f0d840f880e2815b027402d8047000e01ac01294f100fa097c1c481c5299a)))) (q (q (ReplayFast.packedGroup 6 0x134078861705f6432c020805d0712142428d804900520aac95a40f185022f9c865839a80d7000401b80030bc20244045850d053a01ac44f839a80d754d419b8bcb1a2e08da000c03700d61134000847680d700dc09c800306c201ac0ad80c30c6e2aac3068617086901ae01b8003009a0244045806b000254fc14e406b827210d416d861700d60bec1ce406b91fa345c193887904d501362f08037809a00dc00183612479013601b815b000601ac2ca8517009a121425f818f26ba11ec1798166809b000c01b815b00d6145c2ca813906c2030c026871b155901ae0018361018604e4064859b01e201ac05840f1890a12fc0f2847680d7145409c804d00d5032603981e11541013609c898d26ba14143748aa5066a0132035c0050e3e2ab2026c511093900de01b84cf1bd20134048808b08fe040ca9f8476809b04e40018361018212fc329818f08fe014c538809d299211ec1d2953508ed00de01b800306c20134035810b012209ecad185170b2a00cc26f9263097a00546b1853b267e373c9ee406b800600dc02680330216139c09c82db0c1a1c6c09496b705de045a026c4df06c2030402685950a2e00e432984bd26ba33cc28882c1093a126c17a806a809b0d8406084df027200e432984bd03a2013408281cd0a9e2b343658aa880d70cd465a40378272000c1b0806b0122046c2ca851726ba022c00a803707620cc40e28183081e0324311831a806f0bd419a8037081e50e443c889911ce1484b5c8264806f044408a40158122568c35685950a2e4d7495080f1006e34cc05d801482230bd4088411b806604e4085811b00e604ac16d839d00a6491c065818311262254064887f11f215a401896b904d504ae09c860d2a7a04a699a837e823706a4b5b82ef02360b6c09488fd064d04a643c969b04d5046ea9e871b022f045c47e8330822f073419a9563055a0456b5c82ce82170244045406b86c2030403580390ca601342078ecb020f14441b080bb00a21c6c59c406b86c20304329806b020b1444219406baa7a013628882c0806f18b46799590804315c42034011802210ca001c00700d61194001806b0042013401b95070ac100de2d48036809b0084001806b03da0e2c22b804d0207165407dd5a30d5a03d66999643037e5ae4a7685cc81e3590c0d489052d3653b2026c02100d607b41e7808b009900860358021044901ae0018b4b00d6008400384c680d701ac5a5800281a32d4c5a6856b169d01ae001802101a207c4035814912fe53c426f82c100a603d4a788219006a359c078813301ef150c0de96231a8e0aa41e596a281e3145c2ca88a729e20b044bf84df26b6150c10c849b25320144311806f0a96518c07881810b9217344d281550fca364453a93752d4618fc15489fb03c61c0a078c5950a8606f42e689e10fca5a8a035c0d103e2000c078806b0c7103c601082c109ce008416080f101eb54f421940f180420b04001840703e203c444f849e81e30b0402980390432024c9168d330d5a589c25e80f10e5a42fc316890302524dcc0e1829f1236480444d841e81e308640498d330272126c028862300de152c58c877b088503be2a7806e81a3000c068912b01a2000c01081f10946086405e8149027a44a428a807d01de10cc0f08e05132200ac53d823081df01f405e821901de486c2ee899081df2a844c6934106d61e9c16e40e38a7a3642068c021097e008406884f30945034601080d102b6000c0f884a3080e086405e80292a1233d44c68e05093e21f421988c72a6a09ec699849d21a6593c5c4823101bf193c17c8a4e81a304e409e8e108007000c22e80030415022e0458d1e819f13cc38b817c8007008400180cf02b2114a067c003004214340ac84be819353149224003819211340648021097e1214279813d0c2e000c62f83a4800707140c386d70406000c1d788be81930084011850d08a60c7c2068be718be0e6a062c4f31bfd028e00380898a1a0f62036c1c514c9015e16681391c8100860f880070042015c288846f09aa11b4267813900da143c22693c500d611fc273953f00a611dc20784750c461e64037809d0a962c641d2406f8992245c49a859080db11bc03683a5013a18e423f406d88de063c09c84cf000e1354049850f089a18e423f8053299211dcad18d330d5a0ea4b13406b857e040c995405f88220bb404e83a080af0084288846d00ae0afc28785d30899015e00384d5090600bc02b83a5030a143c226897f0c72137c23f953d248e11dc44985170b2a22249ae809905ee11ea02bcd9b01a9008601084db02b6025c05e851108de12140c784f30a1e2a7ca84844d03560e92012c1850749008e28682808043064c2b7813d004e144402b40118a2211da003c02300d6017c00880070012025c010802510024c2c2e1405f804a004400385750011001e0088007004a008c02f83cd067601b42d485250112170a011c0250022008c13c406d80da07cc02fc0250022017a036c011004a0e5a035c011000e00941e6404785fa2ada00ec3591571000629b819102723834000806e802301ac036803f012e001c01286d50022007419d80c5008e034409c808109f6032406f408181460ca4a2e865b0eea020403f835905062d945ab844b06da2db2064c1390c2e0bec98582c306fd0316061815b09b6481c1ac8aa4803b) (q (ReplayFast.packedGroup 6 0x16288800480974f14860875e808700f41364017933e01b2002c003000a000401e80bf094632ac112821908661c6c27980170c6602ac203912917ba012a00bccab000200f405d8016800b14340024035817200d200dc64f05620be490f40058a22001200cc0b90c661cb425a886706c207c40cf82231b6628b49dd815700c9001622980050946012402f80010032006c20340198946126c1b081f112fe4d6c2a18043036213dc02d8231019e04cc087810d0f0600642c282de80b7150c9ad8219278a195448780e30b99006e2798051009210cc24d860b043200041b081f1027600a40678231278a03bc1608a410386074c24f80930b360f74aed401789361c5c02884a3009210cc30580010036033c00b823100d2324200dc051026604ec2038543008606c494c8c81021a15b42c28c8c802f128c279849b0e2e014402482190002033c118804500d2016c5498b9109ee087c109851517920a340e984c31456127c2cf93dc800b10cc02f849b0c16000401c80b9006a3b2c02882c10e2e014c2a784e72bb201bc4898919122e04cc4588873126a001429996270c9a1a8c1538a31010a101c00b801b01ca038415093371756067c24f405f8866017c25180010c6608641b081f109e602ac203823317ba127c9be823081570864000813b005237ec52082c103a6145424f806d8126564ca3786ad029d017e00080b90249016e38b89be80af0cd402b40038a1a114a000c0070002000c258405985fe08f470483b72a65015e1b988df11c6484c85792d32be1000e0018001001e47cc23840358a2a016427a8a2f2836135c22283ff23e9000e00080350006015c00080912b461ab42ca85c11ae6122c07a405780ae000400181212b160bbc933935b0c9a06ec02d80610856030c2138caf0372224c12d82610621015e02d800107fa04ec014842b00c2000c01f84f300ae030ca9880aa80b7003c02b80030122000413c842b025a022c2e180530a9e139caeb891b1136105ca4a84870621015e5a58002806b001c2584003800e000400184b0800b139c6fe4003801e000c000857480071284000c00100ae001401a800707420f6402d83e2800300140018001000e017c24b817e80bf000c4bf84df00ae001401a80070742131c03683e280af000402b80c9000a000c01a8001000e529ca78805f092e216c1d084c7045e0bb40e28185005e49144498889013232c4271405b827a016a02fc00100af07cc001c005006a001c02b805f037e000a02fc0030302001401a805f000e10441d084f907c5017e01a8003038200140008007098e00ec02f40038002000c01f927e800700d40028003000e015e20883d906960e82001c005006a000400384c70822000c09c805f007652f2001c0030aad00d60008035009b00fc9b14035800e0014057804d006a001c026800500ae056c26380bd0822063c0d58a9e809b0134064c005000e02be263807d8a1e0f62026cd9b000a001c000804d098e10440c7807d10b6125c6cf87e70356147431692590bce14ec1eb8abf0f82543c0608321024501f642d84970b36024c0578504809b0014000800707e254fc176803b816a15f2002c00f0001000e0c781831dbd0006000800701920014248800700021354001807d037e01341d081c501a200ecac58cdd08a20bc45bc80f925e226ec1eb40d1800e0e840e296b9045e135420881390306080401f88bd19ba48e410d82f0809b001c00084d5000601f4b5c822f05fe013447e83d705e20cd4a0188d30a410016000800306c2001c06880050e6a0f5c24a92f1161e0304061803319ba0d6419582f081a3001c00080c981121352002c7df000a01f40df89ba80fb0004035c00709aa14442634005901a0012026c7df101a06ac4dd80058002000c1b087330009009627993a680230124026400180060d8400880c3000249a4035401180020044001806b0122022c4e289dd004a143423f847b1796120a039c30105ea1272012c44d004a0a72035c011015a0a5a026c2ab03de098a012c33710f208da008c001004a25fc27b85a9004a000400183610186499c01a80110b2a010c2a1851526ba01ac765804d092a041c25f83a508f60714391833505e65af2035c62d1415004600183610186004201ac07d225100960008003006a25fc2a180730a2e1654453933f004a499c94d807f01ed009628b859526ba229ca788543006a01ac765804d019206f41b080bb018216544d285c9004a077c2f584810c49032624a81c502920e9418080c8804b0d8405d8ad115a62acc38f802500a10136026847480e74d6c2a1897f0b52000c08c807303c2035c0dd92671ef253bc4d2807f07fe161408787ef17e2113c068863b03f22034002885d177e160c5e140d780060d84060801081930e941bf83b10e3e0dd2035c62d19e6282a026c51109350046026860d002101360f080730006001c567863b101a0014406807303c22b3c42b885310ba211c5698ad515962b5c3b1849316e100de159802185ea5a9a000c001004200dc06c85950952100404880fa806f000423780d700021054010803f00060d8401b815b0186136ca9880c8806f0734048808b03160b62010c0210003013400080370272000c226861705f60e94049850f097e54d423d806b08fe022c865406b9796345c241404d806e04e4001836100d6) (ReplayFast.packedGroup 6 0x84117801307c6006c23280110822001400081ad070a05ec17840218006001c000800500260044208801b003e0f6465c8018803f11941f1849702fe529c14380bf01760f5c1b3819c8037001400180070022104442d8497000249ac263807d002f150c1734011800a00045088003000e02bc001800700260f8c09d802901ba0124002801708ca006c11782ab0022018c178887d2662222426382fd0132019c038401b800e000c00983e3002e119424b8005008a0eb432d945d098e197426f82f1066a040200bc0050006001c00983e3027600a442d84970002309c26389e5045e03ac451888103a9004e0038003000a000401e951b098e01f40018007000200f442d8497000a15142bb40058006001c26a8003000e02240098049000e000c00280170002309c6a184650822006c17684e9275a21ec9098cd516f60bc200dc017000206d4a4b82ef000a000c0038d430822309c232801310b6125c15e871b07860bc2009c01700060004003801f0111001600280030145001601080170006000400383f1000a0bb42748dfb0576104440a83a0800b001c001801700020fc4613802100c20014208892b12fe044c1d084df045e13c400d4005804204ec00180170002001c613846501f2008402480610e6613cc1598013000a033c1788245045d008600380010006005c010801f07c60fc41ec82ed198635bc2089191074100861f180b30b01007e9d483e28033143c263401780d6000e00780028017496492896428007000c000800b0042002c00b84830002000c00c926b08da330c0bd84848033002c00c844d00060004237801f090a012400b8023074a03b44518881044205d42364023890611bc09d800103f611b4008802196f611ea00fc0030366000200cc00b1bd2133c0018001275212140278c2708ee11b400c846f2492007c4bf83a50906137c0e9802b0c31006600580030002133c6f4804f08ee309c23693a9090a00a409d8dfb08fe13cc1598a410aa6074c19a83a52d2a11ea006c0b72b3d002e00b8003001600340008b7b003200842868237066e0aac38d83528043000400c8221013d00665bd822100c2145c0488d430b2a179431792df267a34cc1e983df095212ac0f8822d07c20b141aa813b05562d5a00bc003224e0002006c001001a0d8401e80030016134c050804f0045003600180010442010a005c019006e00d401080030002002c00b8b7b00920184278800c806f002c00c809e806b1c1438f80128043000c00b806100320102006c0210a1a0cda005c0190006005c0308001001625fc26f801f001a09ac1e781ff16f60c9a006c00100062dec00b80190002000c047800b1256018400f800d0a8616bc39c80130c161c7c03082c909e200d45fe81d3042e2ed2006c97f09be0184006826709e21a6a00fc3712251002e000800316f6002a00dc1d30d35002e00080030032005c893801f0002000c00b80190036449c01f804900c213c4005880d00261c1401b80350042589411c80c5112900de00683fb09e6138201ac71b009200dc1d8401b8002000c8938a530035007e193826b079e105409d80108037000c00c803f002e002e0248061059213c405d8ecb0026002c38f89a080170fec00582668033000c1108000802f000c00b8423004600fc0488001184e06d4053804305de1c6c00c838903a65ae416484f12ac60cbc19a834d003631f415d82d680371ac430280bb14322ed200cc001184e010c495840b2d7213c412f864f006201645bd834c802f000c0488001275200f46b78cc30116524c23980e70302137c2868435053a0e6c13e840c801704ec067400585ea015a001c003097e03540018001002e00f424280bf097e001428b8d430b2a0424237935d074a032c005847a802f000c02d8003099e12fc00285170002350c2ca862f08de4d7400b847b074a032c00580190909002e038802d009213cc9d6887d10f60404435888905a63462001c0050016006c288822500061c6c28b80011a861654203935d093a01cc1e1401b8bc2002c02480050002144428b859526ba350c203849d09e600a409d801b04620dec24d8051008a3b2c28b85950c5e4cf41b081f1095a0adc699853b0a0605045408a5d00aa12e4168400b8002002c01e85110945002e2f085110015006628b85950c5e4cf41b081f10bca00e404380b9095a0adc0db93391a6614ec516815700ee4844041801f00aa29d433582a48017000400285170b2a18bc99e85e506c207c42518039010e0064118864f00160ada00cc5170b2a18bc99e836103e201ea002c019000a11dc00084f3006a11fc6fd82bb08de0e94924805a806b006400284f3097e009c23b8001006a11b415985530b7a0cbc19a81c303a611ec1d286b10ed900d600c8005097e016c28a84f3004e11dc6f484cf000200d424182b1026216f4049859b033e01b4a3781c3051a59dc2e686ad02f2057c6c84035804e00d41d281d3230616f41c1846e806b4f1428a8de9099e000404992490b36067ca3780c708de54ec356804b027614b403a847c803300140008477090a12fc01e803508fe139caec8917126a017c00c83a51952100c2ff80d308dd006601e803508fe02e401c8de9099e11dc6cd859b033e11bcb3b856700ca1cb400c8633068a021a032c4e70a9e11d4765812680bf001402dc0ad0899))) (q (q (ReplayFast.packedGroup 6 0x229c00ec001035607d41048173042a04e40c78a9f12522f6c0ae8d7907aa10242098abb156a12541b4819715721f7c1708354802b00040fa8011007a08240b98091006600340f48017040a00741d596b705de02940cd8cdd061e08f416a864f0e360844495808b042a077400a813900620444273820708920ccc306854f118a232c46488f7126a254c2ec8dc50b1e1af429c8b70803f0eec1be401d8002004401e8209003a081c00b8205001a07a40fa817305aa0844007819b003e18e40ee401f838e139c5098dab00f224fa00ec001001a07a40198091091230bc2ca8d4b003a03ec108401d800200340f48011007a0b54104401780020034b5c81e8801b00042d4800c8023000400b819b001e08440ac81d90022122461781f50032151405a820503ba139c332801d042a04e419087e702465a0400f82f7061e0e3c92884a5171e047c6388c450106094a00fc001002e066c0078019016a30bc19084890fce048cb408657002207d400e8215027208440ee866516ce1154041807f24aa0e8c2528c28803b000400b819b001e084400c80b503ba199424481f502b207640088c2f1b36150c9ad83ab2d02061447f82070fe649442528a8f227d005e00081590045004e000818f030a085445383aa8023000410480b9002e065c009819b001e004425683210fce06dc38480fd10e21fbc07940118002546c00840178002082400b80130335005e0008209003a085439780168027000400993a90045004e00081e9001b0034009401d8002007400f81e8804714440ec401f8002143c66181d8803b18cc06940178002082406e8c7f001b00040078018800f00040094005800207a2001d61311b9000600380030002111a001c00500020fcc00380030ac9001e00180010976007400083bd0056009c0118001001a001c00b80cb038a05b445a889725c209d200bc027003d001e00b951b000d00ae011802a804f317c00bc0170047000428681f308d1001e0008006803f000425b40178002005c1de801d8a1a00045088468802f07ac2868023002e0cec002800108d20fd40c8801d096e032c0e28a89241a54e200ec2c3018623f40d3801c802f000422f40038002005c13a801f07ea000c0118027069e2eec144850f294e111a013c001002e007c1fa8003004e143c22394232251005e011802f06c207c400f800107ea123401b80b902a205bc14d8039069e00d4234801707a100d6000950d13b600d41444039800231ac000802f0daa007c1fa8037007202e40b7829b0cca0c2c35581630cea2be201cc48d06c207c401c8469002e036a01cc2ef06060a2415f824308d500de0008c6b00020ef400f83f5005e0f4400086d5016a366c4bf829b096e137c94f403589be0232017c097000200141f9803d0182117c19d80030b0200d414d82890e220ab402982fd23b500a6017814a804f009c0008274804f000c011803700720004212802709be25fc014402780020a245dd834f0562009c2bc85530b7a117c19781d30616296c25b4039806e529c0144037803e00ae00083f4805300041e84023800a008a00fc005003e037404b8001000600a413a802b053600ec292402b8002000c0148275003e0ef401a8289000a0fcc029809d005612dc1a7850f2526111a01ac001000a0fcca2e88010eea137c14d8365069d00ae19f922f28e100a602480610006007c01680dd000200a444a90af077a136c67a806309be517415882888053001400083f3003e025c03080bd00060004a1b850f069e018406e8001077a04dc1c6844702b61094a1180b0803f001400f802380020fca00fc023067e00041a7800300460cbc00f8049000205c403883150d5600b49fb84b68047000c0118001001e0fca011c0230002143c223801f246e225447c816b03e20124000845f091a0a6c4f2828917760d3ca118393036e109405484b68047008c26f801f005a09a2011c00f003e00041f989ab05fa5174144402193a22cf424892eb2b8216c200fc00104ea000c007800107e600f405c8003001e00042c0829b0cca12b4190801f051251743ba966f09be0d3c3828c6c803f00f400080b9001e16041b081f1049e03a41e8401983ea07a400c8011063e056462f8221042a076c1d582090a6e04ec07688a310fe2204498850d033613ccb5584fd0562065c4a482048037143c0f4401983d2004400c804d002500660f4801303ea004400c821503d2006c10481390a6e00fc0b982110872030c29281dd0cca139c3888a01032e1f7400f84eb061e02040668204803f0eac3ba8317040a19344c082ad0d3e21cc452401b9422004a00cc1e903e6004e286819a802307a428781d8801b064400840078a1a11a2002c001000e144400986b1012a0034ad180010009003600c800109760004212800d00ba004a006c03f000209d40098309001a06e482583bd0302106c1c68893116214343e284472d6e12da00cc00109760014009803919b9004e288801b003200041a784bb051200040028001094e123435b93a9184e013c13a845f006a004a00dc019000212ec002809100020a241a786b71696117c9a188790036030a00cc50d0031006e045829a8033000425d96b9088d004e15583528023061c1d94007801e11a2002c50d088d000e6358001800a000c000800700260044208801b003e0f6400c80070006) (ReplayFast.packedGroup 5 0x26c5b54017801e00340028007005600f4157800d000a001c3ed800b0c66148c0168015801200d40148015002600dc01d80cb004e01c40078533003204ec0ca88a311020092009c00f001a150c002400f801e001c005800d000a00ac01e82e6801f003c00a80070016002401a8029004e00340028019005a004c4ba82870302059c01b4013801200d40148011017e0054018801b0e261fb405d8020801f001c0058009001a001417781b70b5e1cdc6ad4007801200d401480068017002401a8029004e011c007803b001600540068005005600f46cf851d0a760cf431d400f801200d4014804b0066009c018800d000a05940e3818503c22acc0de80168017002c0118361001200d4014804b0066009c018800d000a00ac01e8013001e00ec0f081c7132244fc00bc037003e00b2007c00d000a094400e400b801200d40148048801300340028009004e2d2c0048027001a0014b5c8009004e006400a82b3002e02ec007802300361c5c00882c9001600fc6054017801e008c02480170082003400281bf1696010a020c019005e0ac40068005001e008c33385af0bfa00e406f88cd0a86220c01b96ab005900260078046800f011c0134001806a00040048027008e00d40008009000e012c0028007003201040ad811d294e150c92a802f24ea1fcc158803f15d901060038033003200b409e802b007a26340588513100a50fc3f9802f007e0ac4557925f1545001e0268045009a0104003404d800a0134013803d005600240278034809b1c24023404b802202f200fc1c7003d01262888026808f144401140458a1e009a020c029001e00d2014c6d5001200062d48000801300a401180050012561c0204009800a025c0df800900870044a82400983d60022020c2d5006500a604b81d70a1a0b540024019802200a2000c001003100fe00084a4807b0004244403b80020eaa01cc001061d00de0008214806b0004108403380020822018c001040d00be0008204805b00040fa402b800230ba014c00103b5009e00081d8804700040cd401b8002065a00ac00102e50046000801503b2006c0008011007a00540ec81f5041205cc01183ab030a009c10a802d0056026401482f3061d00ae0008139110e222c446920f11424d7c1be836f2cae081c29981970b2a26d2014c001002200540ec81730a2200a40cd87750409009e000801503b2004401e820900460eac0c280c1037a009c634800102e6003c07f8315008e0812013c001002200f400a80c103b2082401183ab030a06f44c78173091230bc18782f3156e06f489f854326b60cb432a8a7b01c644e2011c001002200f400a80c103b2)) (q (ReplayFast.packedGroup 2 0x2ac42df83bf045603ca00ec02d002600dc00c813b001200d4018801700361fb40078007001a0014015803d00222794abe802f003a00e41858163047e496401f82b11726577c606401d805e004c01b80190276002401a8031002e006c3f6800f000e002c0148027001a001417b84ad036e0c843f3846701fa) (ReplayFast.packedGroup 1 0x4400180090001000e0068005003200440188009006a00a40058007001e004c01b801700361fb400e80bf005a04ec00a860b003e0a8c001401f965a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43025 : (runProg 6 (evenMask 217) (s43025,get4 s43025 0) p43025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2133 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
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
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 46] [58] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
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
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h94 h98 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s43025 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3257,Z7203,(R u1 Z3 1)⟩,⟨(R Z798 u8 8),Z4254,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1403 27),Z5403,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2436,(R Z6651 u108 108),Z2436,Z2436⟩⟩,⟨⟨Z186,Z3355,(R Z7374 u104 104),Z186⟩,⟨Z930,Z4670,Z930,Z930⟩,⟨(R u91 Z1585 91),Z5811,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2654 52),(R Z6862 u104 104),(R u52 Z2654 52),(R u52 Z2654 52)⟩⟩,⟨⟨Z498,Z3593,Z7498,Z498⟩,⟨Z1111,(R Z4819 u8 8),Z1111,Z1111⟩,⟨(R u101 Z1902 101),Z6090,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2857,(R Z6952 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z671,Z3881,(R Z7665 u104 104),Z671⟩,⟨Z1234,Z5032,Z1234,Z1234⟩,⟨Z2237,Z6340,Z2237,Z2237⟩,⟨(R u121 Z2980 121),(R (R Z7074 u71 71) u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3274,(R Z7257 u104 104),(R u65 Z31 65)⟩,⟨Z817,Z4338,Z817,Z817⟩,⟨(R Z1470 u30 30),Z5484,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2453,(R Z6724 u108 108),Z2453,Z2453⟩⟩,⟨⟨(R Z295 u102 102),Z3415,Z7402,(R Z295 u102 102)⟩,⟨(R u91 Z980 91),(R Z4734 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1632 u30 30),Z5863,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u52 Z2672 52),(R Z6892 u71 71),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u91 Z544 91),Z3691,(R Z7545 u104 104),(R u91 Z544 91)⟩,⟨(R u94 Z1136 94),(R Z4879 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z2064,(R Z6146 u71 71),Z2064,Z2064⟩,⟨(R u52 Z2876 52),(R Z6974 u104 104),(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨Z702,(R Z4014 u8 8),(R Z7774 u104 104),Z702⟩,⟨Z1252,Z5095,Z1252,Z1252⟩,⟨(R u101 Z2317 101),Z6394,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3100 u116 116),(R Z7104 u71 71),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3294,Z7282,(R u65 Z69 65)⟩,⟨(R u65 Z859 65),Z4418,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u94 Z1533 94),Z5613,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2519 121),Z6762,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3472,Z7429,(R (R Z403 u71 71) u104 104)⟩,⟨Z1029,(R Z4766 u8 8),Z1029,Z1029⟩,⟨(R u98 (R Z1762 u97 97) 98),(R Z6002 u108 108),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨Z2784,Z6911,Z2784,Z2784⟩⟩,⟨⟨Z587,Z3753,Z7572,Z587⟩,⟨Z1167,(R Z4902 u8 8),Z1167,Z1167⟩,⟨(R u98 Z2160 98),Z6210,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R u121 Z2930 121),(R Z7011 u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z719,Z4110,(R (R Z7802 u104 104) u108 108),Z719⟩,⟨(R u94 Z1344 94),Z5264,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2368,Z6470,Z2368,Z2368⟩,⟨Z3155,(R (R Z7147 u71 71) u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨Z141,Z3312,(R Z7324 u104 104),Z141⟩,⟨Z908,Z4546,Z908,Z908⟩,⟨(R u94 Z1549 94),Z5761,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2594,(R Z6810 u104 104),Z2594,Z2594⟩⟩,⟨⟨Z463,Z3546,(R Z7468 u108 108),Z463⟩,⟨Z1070,(R Z4789 u8 8),Z1070,Z1070⟩,⟨Z1823,Z6054,Z1823,Z1823⟩,⟨(R (R Z2830 u39 39) u53 53),Z6931,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨(R Z616 u108 108),Z3830,(R Z7617 u108 108),(R Z616 u108 108)⟩,⟨Z1201,Z4949,Z1201,Z1201⟩,⟨(R Z2217 u108 108),Z6285,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2946,Z7034,Z2946,Z2946⟩⟩,⟨⟨(R Z772 u71 71),Z4178,(R Z7830 u108 108),(R Z772 u71 71)⟩,⟨(R u91 Z1385 91),Z5336,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2411,(R Z6606 u104 104),Z2411,Z2411⟩,⟨Z3201,Z7175,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3262,Z7212,(R u1 Z10 1)⟩,⟨(R Z803 u8 8),Z4282,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1423 91),Z5409,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2440,Z6665,Z2440,Z2440⟩⟩,⟨⟨Z190,Z3373,(R Z7378 u108 108),Z190⟩,⟨Z934,Z4686,Z934,Z934⟩,⟨(R u91 Z1592 91),Z5824,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2658 52),Z6871,(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨Z505,Z3616,(R Z7505 u108 108),Z505⟩,⟨Z1124,(R Z4823 u8 8),Z1124,Z1124⟩,⟨(R u38 (R u37 Z1908 37) 38),Z6095,(R u38 (R u37 Z1908 37) 38),(R u38 (R u37 Z1908 37) 38)⟩,⟨Z2862,Z6957,Z2862,Z2862⟩⟩,⟨⟨Z676,Z3890,(R Z7671 u108 108),Z676⟩,⟨Z1239,Z5039,Z1239,Z1239⟩,⟨Z2242,Z6354,Z2242,Z2242⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7080 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3278,(R Z7267 u104 104),(R u1 Z37 1)⟩,⟨Z821,Z4358,Z821,Z821⟩,⟨(R u94 Z1481 94),Z5500,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2458,Z6729,Z2458,Z2458⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3433,Z7406,(R (R Z321 u5 5) u8 8)⟩,⟨(R u52 Z999 52),(R Z4743 u8 8),(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1642,Z5872,Z1642,Z1642⟩,⟨(R u101 Z2734 101),(R Z6896 u71 71),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3719,(R Z7550 u108 108),(R u91 Z554 91)⟩,⟨Z1140,(R Z4885 u8 8),Z1140,Z1140⟩,⟨(R u121 Z2100 121),(R Z6159 u71 71),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2887,Z6979,Z2887,Z2887⟩⟩,⟨⟨Z706,(R Z4030 u8 8),(R Z7779 u108 108),Z706⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5168,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2329,(R Z6423 u108 108),Z2329,Z2329⟩,⟨Z3105,(R (R Z7111 u71 71) u108 108),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3299,(R Z7299 u104 104),(R u1 Z89 1)⟩,⟨(R u65 Z872 65),Z4470,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u94 Z1537 94),Z5702,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u121 Z2532 121),Z6773,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u1 Z408 1),Z3491,(R Z7454 u108 108),(R u1 Z408 1)⟩,⟨(R Z1038 u116 116),(R Z4770 u8 8),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6027,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨Z2797,Z6916,Z2797,Z2797⟩⟩,⟨⟨Z591,Z3762,Z7599,Z591⟩,⟨Z1176,Z4917,Z1176,Z1176⟩,⟨(R Z2166 u108 108),Z6234,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2934 121),(R Z7016 u108 108),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z729,Z4126,(R Z7807 u104 104),Z729⟩,⟨(R u94 Z1351 94),Z5307,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2377 u102 102),Z6485,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R Z3182 u30 30),(R (R Z7152 u71 71) u108 108),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩⟩,⟨⟨⟨Z165,Z3316,Z7334,Z165⟩,⟨Z913,Z4578,Z913,Z913⟩,⟨Z1553,Z5771,Z1553,Z1553⟩,⟨Z2632,(R Z6821 u104 104),Z2632,Z2632⟩⟩,⟨⟨Z478,Z3563,(R Z7473 u108 108),Z478⟩,⟨Z1092,(R Z4794 u8 8),Z1092,Z1092⟩,⟨Z1827,(R Z6069 u104 104),Z1827,Z1827⟩,⟨Z2836,Z6937,Z2836,Z2836⟩⟩,⟨⟨Z621,Z3860,Z7624,Z621⟩,⟨Z1206,Z4962,Z1206,Z1206⟩,⟨Z2224,Z6298,Z2224,Z2224⟩,⟨(R u57 Z2950 57),(R (R Z7046 u71 71) u108 108),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z776 u71 71),Z4194,Z7840,(R Z776 u71 71)⟩,⟨(R u91 Z1390 91),Z5366,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2417,(R Z6618 u104 104),Z2417,Z2417⟩,⟨Z3205,(R Z7181 u108 108),Z3205,Z3205⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3266,Z7221,(R u65 Z20 65)⟩,⟨Z808,Z4302,Z808,Z808⟩,⟨(R u91 Z1427 91),Z5438,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2444,Z6714,Z2444,Z2444⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3382,Z7383,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z941 27),Z4702,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1606,Z5847,Z1606,Z1606⟩,⟨(R u52 Z2662 52),Z6881,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z509,Z3642,(R Z7532 u108 108),Z509⟩,⟨Z1128,(R Z4856 u8 8),Z1128,Z1128⟩,⟨(R u38 (R u37 Z1915 37) 38),(R Z6110 u71 71),(R u38 (R u37 Z1915 37) 38),(R u38 (R u37 Z1915 37) 38)⟩,⟨(R u52 Z2866 52),(R Z6963 u104 104),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z684,(R Z3982 u8 8),Z7677,Z684⟩,⟨Z1244,Z5051,Z1244,Z1244⟩,⟨Z2248,(R Z6375 u108 108),Z2248,Z2248⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7088 u71 71) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3282,(R Z7272 u108 108),(R u1 Z43 1)⟩,⟨Z825,Z4374,Z825,Z825⟩,⟨Z1493,Z5533,Z1493,Z1493⟩,⟨Z2471,(R Z6742 u71 71),Z2471,Z2471⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3443,(R Z7415 u104 104),(R (R Z326 u5 5) u39 39)⟩,⟨(R u52 Z1005 52),(R Z4750 u8 8),(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u94 Z1648 94),Z5968,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u101 Z2742 101),Z6901,(R u101 Z2742 101),(R u101 Z2742 101)⟩⟩,⟨⟨Z560,Z3726,Z7555,Z560⟩,⟨Z1149,(R Z4890 u8 8),Z1149,Z1149⟩,⟨(R Z2112 u97 97),Z6170,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7002 u108 108),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z710,(R Z4046 u8 8),Z7785,Z710⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5188,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2348,Z6440,Z2348,Z2348⟩,⟨(R u121 Z3132 121),(R (R Z7137 u71 71) u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3303,Z7307,(R u1 Z100 1)⟩,⟨Z892,Z4502,Z892,Z892⟩,⟨(R u94 Z1541 94),Z5736,(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u98 Z2573 98),(R Z6785 u104 104),(R u98 Z2573 98),(R u98 Z2573 98)⟩⟩,⟨⟨(R u65 Z437 65),Z3512,Z7459,(R u65 Z437 65)⟩,⟨Z1042,(R Z4780 u8 8),Z1042,Z1042⟩,⟨Z1799,Z6038,Z1799,Z1799⟩,⟨(R Z2804 u102 102),Z6920,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z602,Z3811,(R Z7607 u104 104),Z602⟩,⟨Z1187,Z4933,Z1187,Z1187⟩,⟨Z2179,(R Z6263 u104 104),Z2179,Z2179⟩,⟨(R u121 Z2938 121),(R Z7021 u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z738,Z4142,(R Z7815 u104 104),Z738⟩,⟨(R u27 Z1377 27),Z5320,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2382,(R Z6576 u108 108),Z2382,Z2382⟩,⟨(R u94 Z3193 94),(R Z7158 u71 71),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨Z173,Z3321,Z7338,Z173⟩,⟨Z920,Z4614,Z920,Z920⟩,⟨(R u27 Z1560 27),Z5780,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2642 u116 116),(R Z6849 u108 108),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨Z484,Z3570,Z7478,Z484⟩,⟨Z1096,(R Z4798 u8 8),Z1096,Z1096⟩,⟨(R u52 Z1837 52),(R Z6073 u108 108),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2841,Z6941,Z2841,Z2841⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),Z3866,(R Z7653 u108 108),(R (R Z643 u5 5) u45 45)⟩,⟨Z1219,Z5013,Z1219,Z1219⟩,⟨Z2229,Z6316,Z2229,Z2229⟩,⟨(R u57 Z2956 57),(R (R Z7060 u71 71) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z781,Z4210,Z7847,Z781⟩,⟨Z1394,Z5377,Z1394,Z1394⟩,⟨Z2427,(R Z6624 u104 104),Z2427,Z2427⟩,⟨Z3234,Z7187,Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3270,(R Z7230 u104 104),(R u65 Z25 65)⟩,⟨Z813,Z4322,Z813,Z813⟩,⟨Z1446,Z5468,Z1446,Z1446⟩,⟨Z2449,Z6718,Z2449,Z2449⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),Z3388,Z7389,(R (R Z268 u5 5) u8 8)⟩,⟨(R u91 Z967 91),Z4722,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1628 u30 30),Z5851,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u52 Z2666 52),(R Z6886 u71 71),(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R u27 Z518 27),Z3649,(R Z7540 u104 104),(R u27 Z518 27)⟩,⟨(R u94 Z1132 94),(R Z4864 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R (R Z2009 u71 71) u104 104),(R Z6122 u71 71),(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨(R u52 Z2871 52),Z6968,(R u52 Z2871 52),(R u52 Z2871 52)⟩⟩,⟨⟨Z698,(R Z3998 u8 8),(R (R Z7769 u104 104) u108 108),Z698⟩,⟨Z1248,Z5069,Z1248,Z1248⟩,⟨(R u101 Z2310 101),Z6380,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u52 Z3069 52),(R Z7098 u71 71),(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3289,(R Z7277 u108 108),(R u98 (R u65 Z65 65) 98)⟩,⟨Z829,Z4398,Z829,Z829⟩,⟨(R u94 Z1529 94),Z5568,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R Z2485 u104 104),(R Z6756 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨Z396,Z3451,Z7425,Z396⟩,⟨Z1018,(R Z4754 u8 8),Z1018,Z1018⟩,⟨(R u98 Z1752 98),Z5982,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2764,Z6905,Z2764,Z2764⟩⟩,⟨⟨Z578,Z3743,Z7566,Z578⟩,⟨Z1154,(R Z4898 u8 8),Z1154,Z1154⟩,⟨Z2133,Z6182,Z2133,Z2133⟩,⟨(R (R Z2911 u104 104) u116 116),Z7007,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u94 Z714 94),Z4062,(R (R Z7797 u104 104) u108 108),(R u94 Z714 94)⟩,⟨(R Z1328 u30 30),Z5228,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨Z2359,(R Z6461 u104 104),Z2359,Z2359⟩,⟨(R u121 Z3142 121),(R Z7143 u71 71),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3308,(R Z7313 u108 108),(R u65 Z118 65)⟩,⟨Z901,Z4526,Z901,Z901⟩,⟨(R u94 Z1545 94),Z5749,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨Z2585,(R Z6798 u104 104),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z450 65),Z3524,(R Z7463 u104 104),(R u65 Z450 65)⟩,⟨(R Z1063 u5 5),(R Z4784 u8 8),(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R Z1814 u97 97),Z6046,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨Z2815,Z6926,Z2815,Z2815⟩⟩,⟨⟨Z612,Z3822,(R Z7612 u108 108),Z612⟩,⟨(R Z1197 u71 71),Z4941,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2195,Z6272,Z2195,Z2195⟩,⟨(R u121 Z2942 121),Z7026,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z754,Z4162,(R Z7820 u108 108),Z754⟩,⟨(R u91 Z1381 91),Z5330,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6590,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨(R u94 Z3197 94),(R Z7164 u71 71),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨Z177,Z3341,Z7364,Z177⟩,⟨Z925,Z4650,Z925,Z925⟩,⟨(R u27 Z1571 27),Z5789,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2649 52),(R Z6857 u104 104),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨Z492,Z3578,Z7492,Z492⟩,⟨Z1102,(R Z4808 u8 8),Z1102,Z1102⟩,⟨(R u101 Z1895 101),Z6078,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2853,Z6946,Z2853,Z2853⟩⟩,⟨⟨Z666,Z3875,(R (R Z7660 u104 104) u108 108),Z666⟩,⟨Z1230,Z5021,Z1230,Z1230⟩,⟨Z2233,(R Z6323 u108 108),Z2233,Z2233⟩,⟨(R u121 Z2976 121),(R Z7068 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z789,Z4238,Z789,Z789⟩,⟨(R u27 Z1399 27),Z5393,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,(R Z6635 u108 108),Z2432,Z2432⟩,⟨Z3245,(R Z7195 u108 108),Z3245,Z3245⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3258,(R Z7207 u104 104),(R u1 Z5 1)⟩,⟨(R Z799 u8 8),Z4258,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1404 27),Z5404,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2437,Z6654,Z2437,Z2437⟩⟩,⟨⟨Z187,Z3357,(R Z7375 u104 104),Z187⟩,⟨Z931,Z4674,Z931,Z931⟩,⟨(R u91 Z1586 91),Z5817,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2655 52),(R Z6863 u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨Z500,Z3613,Z7500,Z500⟩,⟨Z1114,(R Z4820 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1903 101),Z6092,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2858,Z6953,Z2858,Z2858⟩⟩,⟨⟨Z672,Z3882,(R Z7666 u104 104),Z672⟩,⟨Z1235,Z5033,Z1235,Z1235⟩,⟨Z2239,Z6341,Z2239,Z2239⟩,⟨(R u121 Z2981 121),(R (R Z7075 u71 71) u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3275,Z7259,(R (R u65 Z34 65) u97 97)⟩,⟨Z818,Z4342,Z818,Z818⟩,⟨(R u94 Z1475 94),Z5490,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2454,Z6725,Z2454,Z2454⟩⟩,⟨⟨(R Z296 u102 102),Z3417,(R Z7403 u104 104),(R Z296 u102 102)⟩,⟨(R u91 Z982 91),(R Z4735 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u94 Z1635 94),Z5869,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u52 Z2673 52),(R (R Z6893 u71 71) u104 104),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨(R u91 Z546 91),Z3692,(R Z7546 u108 108),(R u91 Z546 91)⟩,⟨Z1137,(R Z4880 u8 8),Z1137,Z1137⟩,⟨(R u57 Z2067 57),(R Z6148 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u52 Z2877 52),(R Z6975 u108 108),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4018 u8 8),(R Z7775 u104 104),(R u94 Z703 94)⟩,⟨Z1253,Z5099,Z1253,Z1253⟩,⟨(R u101 Z2320 101),Z6402,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3101 u108 108),(R Z7106 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3295,Z7293,(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z862 65),Z4446,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u94 Z1534 94),Z5628,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u121 Z2523 121),Z6766,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3475,Z7431,(R (R Z404 u71 71) u104 104)⟩,⟨Z1032,(R Z4767 u8 8),Z1032,Z1032⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6006,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2790,Z6912,Z2790,Z2790⟩⟩,⟨⟨Z588,Z3754,Z7575,Z588⟩,⟨Z1168,(R Z4903 u8 8),Z1168,Z1168⟩,⟨(R u98 Z2161 98),Z6222,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R u121 Z2931 121),(R Z7013 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z724,Z4114,(R Z7803 u104 104),Z724⟩,⟨(R u94 Z1345 94),Z5265,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2371,Z6472,Z2371,Z2371⟩,⟨Z3158,(R (R Z7149 u71 71) u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3313,(R Z7325 u108 108),(R Z162 u8 8)⟩,⟨Z909,Z4550,Z909,Z909⟩,⟨(R u94 Z1550 94),Z5764,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u52 Z2597 52),Z6812,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z471,Z3547,(R Z7469 u108 108),Z471⟩,⟨Z1073,(R Z4791 u8 8),Z1073,Z1073⟩,⟨(R u52 Z1824 52),Z6056,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R Z2831 u39 39),Z6932,(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨(R Z617 u108 108),Z3841,Z7618,(R Z617 u108 108)⟩,⟨Z1202,Z4951,Z1202,Z1202⟩,⟨(R Z2219 u108 108),Z6286,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2947 57),Z7035,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z773,Z4182,(R Z7831 u108 108),Z773⟩,⟨(R u91 Z1387 91),Z5337,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2414,(R Z6608 u104 104),Z2414,Z2414⟩,⟨(R u94 Z3202 94),Z7176,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3263,Z7215,(R u1 Z15 1)⟩,⟨Z804,Z4286,Z804,Z804⟩,⟨(R u91 Z1424 91),Z5412,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2441,Z6701,Z2441,Z2441⟩⟩,⟨⟨Z191,Z3375,(R Z7380 u108 108),Z191⟩,⟨Z935,Z4690,Z935,Z935⟩,⟨(R u91 Z1596 91),Z5828,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2659 52),Z6872,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z506,Z3618,Z7506,Z506⟩,⟨Z1125,(R Z4824 u8 8),Z1125,Z1125⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6096,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨Z2863,Z6958,Z2863,Z2863⟩⟩,⟨⟨Z678,Z3891,Z7673,Z678⟩,⟨Z1240,Z5041,Z1240,Z1240⟩,⟨Z2243,Z6366,Z2243,Z2243⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7082 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3279,(R Z7269 u104 104),(R u1 Z38 1)⟩,⟨Z822,Z4362,Z822,Z822⟩,⟨(R u94 Z1482 94),Z5503,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2460,Z6730,Z2460,Z2460⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3434,Z7408,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨Z1001,(R Z4744 u8 8),Z1001,Z1001⟩,⟨(R u94 Z1644 94),Z5954,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u101 Z2736 101),(R Z6898 u71 71),(R u101 Z2736 101),(R u101 Z2736 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3722,(R Z7551 u108 108),(R u91 Z555 91)⟩,⟨(R u94 Z1141 94),(R Z4886 u8 8),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u121 Z2102 121),(R Z6160 u71 71),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2889,Z6980,Z2889,Z2889⟩⟩,⟨⟨(R u94 Z707 94),(R Z4034 u8 8),(R Z7781 u108 108),(R u94 Z707 94)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5169,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2341,Z6426,Z2341,Z2341⟩,⟨(R u57 Z3106 57),(R Z7112 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3300,(R Z7300 u108 108),(R u1 Z90 1)⟩,⟨(R u65 Z875 65),Z4486,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u94 Z1538 94),Z5713,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R Z2537 u97 97),Z6776,(R Z2537 u97 97),(R Z2537 u97 97)⟩⟩,⟨⟨(R u1 Z411 1),Z3493,Z7455,(R u1 Z411 1)⟩,⟨(R Z1039 u116 116),(R Z4773 u8 8),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6030 u71 71),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R Z2800 u102 102),Z6917,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z592,Z3763,Z7602,Z592⟩,⟨Z1178,Z4922,Z1178,Z1178⟩,⟨Z2170,Z6238,Z2170,Z2170⟩,⟨(R u121 Z2935 121),(R Z7017 u108 108),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z732,Z4130,(R Z7809 u104 104),Z732⟩,⟨(R u94 Z1352 94),Z5308,(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2379 u102 102),(R Z6570 u104 104),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R Z3184 u30 30),(R (R Z7153 u71 71) u108 108),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3317,(R Z7335 u104 104),(R Z166 u8 8)⟩,⟨Z914,Z4594,Z914,Z914⟩,⟨(R u27 Z1554 27),Z5775,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2633,Z6823,Z2633,Z2633⟩⟩,⟨⟨Z480,Z3564,Z7474,Z480⟩,⟨Z1093,(R Z4795 u8 8),Z1093,Z1093⟩,⟨(R u52 Z1828 52),(R Z6070 u104 104),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2837,(R Z6938 u104 104),Z2837,Z2837⟩⟩,⟨⟨Z630,Z3861,Z7630,Z630⟩,⟨Z1210,Z4965,Z1210,Z1210⟩,⟨Z2226,Z6300,Z2226,Z2226⟩,⟨(R u57 Z2952 57),(R Z7047 u71 71),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z777,Z4198,Z7841,Z777⟩,⟨(R u91 Z1391 91),Z5369,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R Z6620 u104 104),Z2418,Z2418⟩,⟨Z3211,Z7182,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3267,Z7224,(R u65 Z21 65)⟩,⟨Z810,Z4306,Z810,Z810⟩,⟨(R u91 Z1428 91),Z5439,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2446,Z6715,Z2446,Z2446⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3384,Z7385,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z945 27),Z4710,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1614,Z5848,Z1614,Z1614⟩,⟨(R u52 Z2663 52),Z6882,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z510,Z3644,Z7533,Z510⟩,⟨(R u94 Z1129 94),(R Z4857 u8 8),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u101 Z1995 101),(R Z6112 u71 71),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2868,(R Z6964 u108 108),Z2868,Z2868⟩⟩,⟨⟨Z686,(R Z3986 u8 8),Z7679,Z686⟩,⟨Z1245,Z5055,Z1245,Z1245⟩,⟨Z2249,Z6377,Z2249,Z2249⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7089 u71 71),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3283,(R Z7273 u108 108),(R u65 Z62 65)⟩,⟨Z826,Z4378,Z826,Z826⟩,⟨Z1499,Z5535,Z1499,Z1499⟩,⟨Z2477,(R Z6745 u71 71),Z2477,Z2477⟩⟩,⟨⟨Z390,Z3445,(R Z7416 u108 108),Z390⟩,⟨(R u52 Z1008 52),(R Z4751 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1651,Z5970,Z1651,Z1651⟩,⟨(R u101 Z2745 101),Z6902,(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨Z565,Z3727,Z7558,Z565⟩,⟨Z1150,(R Z4891 u8 8),Z1150,Z1150⟩,⟨Z2117,Z6174,Z2117,Z2117⟩,⟨(R (R Z2908 u104 104) u116 116),Z7003,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u94 Z711 94),Z4050,Z7786,(R u94 Z711 94)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5191,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2352 u45 45),Z6441,(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨(R u121 Z3136 121),(R (R Z7138 u71 71) u108 108),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3304,Z7308,(R u1 Z101 1)⟩,⟨Z894,Z4506,Z894,Z894⟩,⟨(R u94 Z1542 94),Z5737,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2574,Z6787,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z441 65),Z3517,Z7460,(R u65 Z441 65)⟩,⟨Z1043,(R Z4781 u8 8),Z1043,Z1043⟩,⟨Z1801,Z6040,Z1801,Z1801⟩,⟨(R Z2805 u102 102),Z6923,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨Z603,Z3813,(R Z7609 u104 104),Z603⟩,⟨Z1189,Z4934,Z1189,Z1189⟩,⟨Z2188,(R Z6264 u104 104),Z2188,Z2188⟩,⟨(R u121 Z2939 121),Z7022,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z739,Z4146,(R Z7816 u104 104),Z739⟩,⟨(R u91 Z1378 91),Z5321,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,Z6578,Z2389,Z2389⟩,⟨(R u94 Z3194 94),(R Z7160 u71 71),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩⟩,⟨⟨⟨Z174,Z3326,Z7340,Z174⟩,⟨Z921,Z4626,Z921,Z921⟩,⟨(R u27 Z1564 27),Z5783,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2644 u116 116),Z6850,(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨Z485,Z3572,Z7480,Z485⟩,⟨Z1098,(R Z4799 u8 8),Z1098,Z1098⟩,⟨(R u52 Z1838 52),(R Z6074 u108 108),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2842,Z6943,Z2842,Z2842⟩⟩,⟨⟨(R (R Z644 u5 5) u45 45),Z3868,Z7654,(R (R Z644 u5 5) u45 45)⟩,⟨(R Z1224 u8 8),Z5014,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2230,(R Z6318 u104 104),Z2230,Z2230⟩,⟨(R u121 Z2973 121),(R (R Z7061 u71 71) u108 108),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z783,Z4222,Z7852,Z783⟩,⟨(R u27 Z1395 27),Z5378,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2429,(R Z6626 u104 104),Z2429,Z2429⟩,⟨Z3237,Z7188,Z3237,Z3237⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3271,Z7232,(R u65 Z26 65)⟩,⟨Z814,Z4326,Z814,Z814⟩,⟨Z1447,Z5469,Z1447,Z1447⟩,⟨Z2450,Z6719,Z2450,Z2450⟩⟩,⟨⟨Z285,Z3390,Z7395,Z285⟩,⟨(R u91 Z971 91),Z4726,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1629 u30 30),Z5853,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u52 Z2667 52),(R Z6887 u71 71),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u27 Z522 27),Z3651,(R Z7541 u104 104),(R u27 Z522 27)⟩,⟨Z1133,(R Z4865 u8 8),Z1133,Z1133⟩,⟨(R u38 Z2025 38),(R (R Z6138 u71 71) u104 104),(R u38 Z2025 38),(R u38 Z2025 38)⟩,⟨(R u52 Z2872 52),Z6969,(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨Z699,(R Z4002 u8 8),(R Z7770 u104 104),Z699⟩,⟨Z1249,Z5070,Z1249,Z1249⟩,⟨(R u101 Z2311 101),Z6390,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u52 Z3072 52),(R (R Z7099 u71 71) u104 104),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3291,Z7278,(R u65 Z66 65)⟩,⟨Z830,Z4406,Z830,Z830⟩,⟨(R u94 Z1530 94),Z5569,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R (R Z2486 u104 104) u108 108),(R Z6757 u108 108),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩⟩,⟨⟨(R Z400 u71 71),Z3469,(R Z7426 u104 104),(R Z400 u71 71)⟩,⟨Z1021,(R Z4757 u8 8),Z1021,Z1021⟩,⟨(R u98 Z1758 98),(R Z5998 u104 104),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2768,Z6908,Z2768,Z2768⟩⟩,⟨⟨Z580,Z3745,Z7569,Z580⟩,⟨Z1158,(R Z4899 u8 8),Z1158,Z1158⟩,⟨(R u98 Z2148 98),(R Z6202 u104 104),(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R u57 Z2915 57),Z7008,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z715,Z4078,(R (R Z7798 u104 104) u108 108),Z715⟩,⟨(R Z1329 u30 30),Z5230,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨Z2361,(R Z6462 u104 104),Z2361,Z2361⟩,⟨(R u121 Z3143 121),(R Z7144 u71 71),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3309,Z7314,(R u65 Z129 65)⟩,⟨Z904,Z4530,Z904,Z904⟩,⟨(R u94 Z1546 94),Z5750,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u98 Z2586 98),Z6800,(R u98 Z2586 98),(R u98 Z2586 98)⟩⟩,⟨⟨Z455,Z3525,(R Z7465 u104 104),Z455⟩,⟨(R (R Z1065 u5 5) u53 53),(R Z4785 u8 8),(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨(R Z1815 u97 97),Z6048,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨Z2824,Z6927,Z2824,Z2824⟩⟩,⟨⟨(R Z613 u108 108),Z3823,(R Z7613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1198 u71 71),Z4945,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2207,Z6274,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z7028,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z757,Z4166,(R Z7822 u108 108),Z757⟩,⟨(R u91 Z1382 91),Z5333,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6600,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3198,(R Z7170 u71 71),Z3198,Z3198⟩⟩⟩,⟨⟨⟨Z180,Z3351,(R (R Z7370 u104 104) u108 108),Z180⟩,⟨Z926,Z4658,Z926,Z926⟩,⟨(R u27 Z1572 27),Z5792,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2651 52),(R Z6858 u104 104),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨Z495,Z3579,(R Z7493 u104 104),Z495⟩,⟨Z1105,(R Z4810 u8 8),Z1105,Z1105⟩,⟨(R u101 Z1896 101),Z6080,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2854,Z6947,Z2854,Z2854⟩⟩,⟨⟨Z668,Z3876,(R Z7661 u104 104),Z668⟩,⟨Z1231,Z5022,Z1231,Z1231⟩,⟨Z2234,Z6326,Z2234,Z2234⟩,⟨(R u121 Z2977 121),(R Z7069 u71 71),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z790,Z4242,Z790,Z790⟩,⟨(R u27 Z1400 27),Z5394,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2433,(R Z6642 u108 108),Z2433,Z2433⟩,⟨Z3246,Z7196,Z3246,Z3246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3259,(R Z7208 u108 108),(R u1 Z6 1)⟩,⟨(R Z801 u8 8),Z4270,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1421 91),Z5405,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2438,Z6662,Z2438,Z2438⟩⟩,⟨⟨Z188,Z3359,(R Z7376 u104 104),Z188⟩,⟨Z932,Z4678,Z932,Z932⟩,⟨(R u91 Z1590 91),Z5819,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2656 52),(R Z6866 u108 108),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨Z501,Z3614,Z7503,Z501⟩,⟨Z1122,(R Z4821 u8 8),Z1122,Z1122⟩,⟨(R (R u101 (R Z1904 u97 97) 101) u102 102),Z6093,(R (R u101 (R Z1904 u97 97) 101) u102 102),(R (R u101 (R Z1904 u97 97) 101) u102 102)⟩,⟨Z2859,Z6954,Z2859,Z2859⟩⟩,⟨⟨Z673,Z3883,(R Z7667 u108 108),Z673⟩,⟨Z1236,Z5037,Z1236,Z1236⟩,⟨Z2240,Z6342,Z2240,Z2240⟩,⟨(R u121 Z2982 121),(R Z7076 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨Z35,Z3276,(R (R Z7265 u104 104) u108 108),Z35⟩,⟨Z819,Z4346,Z819,Z819⟩,⟨(R u94 Z1476 94),Z5491,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2455,Z6726,Z2455,Z2455⟩⟩,⟨⟨(R Z297 u102 102),Z3418,(R Z7404 u108 108),(R Z297 u102 102)⟩,⟨Z985,(R Z4737 u8 8),Z985,Z985⟩,⟨Z1640,Z5870,Z1640,Z1640⟩,⟨(R u101 Z2729 101),(R (R Z6894 u71 71) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3694,(R Z7547 u108 108),(R u91 Z548 91)⟩,⟨(R u94 Z1138 94),(R Z4883 u8 8),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u121 Z2093 121),(R Z6157 u71 71),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u52 Z2878 52),Z6976,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨Z704,(R Z4022 u8 8),(R Z7776 u108 108),Z704⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5153,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2322 101),(R Z6418 u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3102 u108 108) u116 116),(R Z7109 u71 71),(R (R Z3102 u108 108) u116 116),(R (R Z3102 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3296,Z7295,(R u98 (R u65 Z71 65) 98)⟩,⟨(R u65 Z866 65),Z4454,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u94 Z1535 94),Z5644,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2525 121),Z6767,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z405 u104 104),Z3488,Z7432,(R Z405 u104 104)⟩,⟨Z1036,(R Z4768 u8 8),Z1036,Z1036⟩,⟨Z1765,Z6018,Z1765,Z1765⟩,⟨Z2792,Z6914,Z2792,Z2792⟩⟩,⟨⟨Z589,Z3756,(R Z7597 u104 104),Z589⟩,⟨Z1170,Z4904,Z1170,Z1170⟩,⟨Z2162,Z6224,Z2162,Z2162⟩,⟨(R u121 Z2932 121),(R Z7014 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z726,Z4118,(R Z7805 u104 104),Z726⟩,⟨Z1347,Z5294,Z1347,Z1347⟩,⟨Z2374,Z6482,Z2374,Z2374⟩,⟨(R Z3180 u30 30),(R (R Z7150 u71 71) u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3314,Z7329,(R Z163 u8 8)⟩,⟨Z910,Z4566,Z910,Z910⟩,⟨(R u94 Z1551 94),Z5765,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u52 Z2600 52),Z6815,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨Z472,Z3548,(R Z7471 u108 108),Z472⟩,⟨Z1089,(R Z4792 u8 8),Z1089,Z1089⟩,⟨Z1825,Z6066,Z1825,Z1825⟩,⟨(R (R Z2832 u39 39) u53 53),Z6933,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z618,Z3854,Z7620,Z618⟩,⟨Z1203,Z4952,Z1203,Z1203⟩,⟨(R Z2220 u108 108),Z6294,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2948 57),Z7036,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z774 u71 71),Z4186,Z7834,(R Z774 u71 71)⟩,⟨(R u91 Z1388 91),Z5349,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2415,(R Z6610 u104 104),Z2415,Z2415⟩,⟨(R u94 Z3203 94),Z7179,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3264,(R Z7219 u104 104),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z805,Z4290,Z805,Z805⟩,⟨(R u91 Z1425 91),Z5416,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2442,Z6702,Z2442,Z2442⟩⟩,⟨⟨Z192,Z3376,(R Z7381 u108 108),Z192⟩,⟨Z936,Z4694,Z936,Z936⟩,⟨(R u91 Z1597 91),Z5832,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2660 52),Z6873,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨Z507,Z3619,Z7509,Z507⟩,⟨(R u94 Z1126 94),(R Z4852 u8 8),(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨(R u38 (R u37 Z1913 37) 38),Z6098,(R u38 (R u37 Z1913 37) 38),(R u38 (R u37 Z1913 37) 38)⟩,⟨(R u52 Z2864 52),Z6959,(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z680,(R Z3974 u8 8),Z7675,Z680⟩,⟨Z1241,Z5043,Z1241,Z1241⟩,⟨Z2244,(R Z6370 u104 104),Z2244,Z2244⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7086 u71 71),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3280,(R Z7270 u104 104),(R u1 Z40 1)⟩,⟨Z823,Z4366,Z823,Z823⟩,⟨(R u94 Z1483 94),Z5507,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2464,(R Z6732 u71 71),Z2464,Z2464⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3437,Z7409,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u52 Z1002 52),(R Z4747 u8 8),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u94 Z1646 94),Z5956,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u101 Z2738 101),(R Z6899 u71 71),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3724,Z7552,(R u91 Z557 91)⟩,⟨Z1144,(R Z4888 u8 8),Z1144,Z1144⟩,⟨(R u121 Z2106 121),(R Z6162 u71 71),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2894,Z6981,Z2894,Z2894⟩⟩,⟨⟨Z708,(R Z4038 u8 8),Z7782,Z708⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5174,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2342,Z6428,Z2342,Z2342⟩,⟨(R u57 Z3112 57),(R Z7113 u71 71),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3301,Z7301,(R u1 Z92 1)⟩,⟨Z878,Z4490,Z878,Z878⟩,⟨(R u94 Z1539 94),Z5734,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2541,Z6777,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z417 1),Z3495,Z7456,(R u1 Z417 1)⟩,⟨(R Z1040 u116 116),(R Z4776 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R Z1791 u33 33) u39 39),(R Z6032 u71 71),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R Z2802 u102 102),Z6918,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z593,Z3795,(R (R Z7605 u104 104) u108 108),Z593⟩,⟨Z1181,Z4928,Z1181,Z1181⟩,⟨Z2172,Z6242,Z2172,Z2172⟩,⟨(R u121 Z2936 121),(R Z7019 u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z733,Z4134,(R Z7810 u104 104),Z733⟩,⟨Z1357,Z5313,Z1357,Z1357⟩,⟨(R Z2380 u102 102),(R Z6572 u104 104),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3187,(R (R Z7155 u71 71) u108 108),Z3187,Z3187⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3319,(R Z7336 u108 108),(R Z167 u8 8)⟩,⟨Z916,Z4598,Z916,Z916⟩,⟨(R u27 Z1558 27),Z5776,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2639,Z6826,Z2639,Z2639⟩⟩,⟨⟨Z481,Z3566,Z7476,Z481⟩,⟨Z1094,(R Z4796 u8 8),Z1094,Z1094⟩,⟨(R u52 Z1835 52),(R Z6071 u104 104),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨Z2839,(R Z6939 u108 108),Z2839,Z2839⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),Z3863,Z7631,(R (R Z640 u5 5) u45 45)⟩,⟨Z1212,Z4968,Z1212,Z1212⟩,⟨Z2227,Z6304,Z2227,Z2227⟩,⟨(R u57 Z2953 57),(R Z7050 u71 71),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z778,Z4202,Z7842,Z778⟩,⟨(R u91 Z1392 91),Z5375,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2421,(R Z6621 u104 104),Z2421,Z2421⟩,⟨Z3219,Z7185,Z3219,Z3219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3268,Z7226,(R u65 Z22 65)⟩,⟨Z811,Z4314,Z811,Z811⟩,⟨(R u91 Z1429 91),Z5457,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2447,Z6716,Z2447,Z2447⟩⟩,⟨⟨(R u101 (R u65 Z239 65) 101),Z3385,Z7386,(R u101 (R u65 Z239 65) 101)⟩,⟨(R u27 Z947 27),Z4714,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1626,Z5849,Z1626,Z1626⟩,⟨(R u52 Z2664 52),(R Z6884 u71 71),(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨Z511,Z3645,Z7536,Z511⟩,⟨(R u94 Z1130 94),(R Z4858 u8 8),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u101 Z1996 101),(R Z6114 u71 71),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2869,Z6965,Z2869,Z2869⟩⟩,⟨⟨Z689,(R Z3990 u8 8),Z7685,Z689⟩,⟨Z1246,Z5059,Z1246,Z1246⟩,⟨(R u101 Z2304 101),Z6378,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,(R Z7092 u71 71),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3284,(R Z7275 u108 108),(R u65 Z63 65)⟩,⟨Z827,Z4382,Z827,Z827⟩,⟨(R u94 Z1527 94),Z5538,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z6746 u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩⟩,⟨⟨Z391,Z3446,Z7417,Z391⟩,⟨Z1010,(R Z4752 u8 8),Z1010,Z1010⟩,⟨Z1652,Z5974,Z1652,Z1652⟩,⟨(R u101 Z2746 101),Z6903,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨Z574,Z3729,Z7564,Z574⟩,⟨Z1151,(R Z4894 u8 8),Z1151,Z1151⟩,⟨Z2129,Z6176,Z2129,Z2129⟩,⟨(R Z2909 u104 104),Z7004,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z712,Z4054,Z7788,Z712⟩,⟨Z1307,Z5204,Z1307,Z1307⟩,⟨Z2356,Z6442,Z2356,Z2356⟩,⟨(R u121 Z3137 121),(R Z7139 u71 71),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3306,Z7311,(R u65 Z116 65)⟩,⟨Z896,Z4518,Z896,Z896⟩,⟨(R u94 Z1543 94),Z5747,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u98 Z2577 98),Z6790,(R u98 Z2577 98),(R u98 Z2577 98)⟩⟩,⟨⟨(R u65 Z443 65),Z3519,(R (R Z7461 u104 104) u108 108),(R u65 Z443 65)⟩,⟨Z1044,(R Z4782 u8 8),Z1044,Z1044⟩,⟨(R Z1812 u97 97),Z6042,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2806,(R Z6924 u104 104),Z2806,Z2806⟩⟩,⟨⟨Z605,Z3820,(R Z7610 u104 104),Z605⟩,⟨(R Z1195 u71 71),Z4937,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2193,(R Z6267 u108 108),Z2193,Z2193⟩,⟨(R u121 Z2940 121),Z7024,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z751,Z4150,(R Z7817 u104 104),Z751⟩,⟨(R u91 Z1379 91),Z5323,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z6580,Z2392,Z2392⟩,⟨Z3195,(R Z7161 u71 71),Z3195,Z3195⟩⟩⟩,⟨⟨⟨Z175,Z3337,Z7341,Z175⟩,⟨Z922,Z4638,Z922,Z922⟩,⟨(R u27 Z1565 27),Z5784,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2645 u116 116),Z6853,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨Z486,Z3574,Z7486,Z486⟩,⟨Z1099,(R Z4806 u8 8),Z1099,Z1099⟩,⟨(R u98 Z1848 98),(R Z6075 u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2849,Z6944,Z2849,Z2849⟩⟩,⟨⟨Z654,Z3873,Z7655,Z654⟩,⟨(R Z1225 u8 8),Z5017,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2231,(R Z6320 u104 104),Z2231,Z2231⟩,⟨(R u121 Z2974 121),(R Z7062 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z784,Z4226,Z784,Z784⟩,⟨(R u27 Z1397 27),Z5379,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,(R Z6628 u104 104),Z2430,Z2430⟩,⟨Z3239,Z7193,Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3272,Z7233,(R u65 Z28 65)⟩,⟨Z815,Z4330,Z815,Z815⟩,⟨(R Z1468 u30 30),Z5470,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2451,Z6722,Z2451,Z2451⟩⟩,⟨⟨Z287,Z3412,Z7398,Z287⟩,⟨(R u91 Z973 91),Z4730,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1630 u30 30),Z5854,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u52 Z2668 52),(R Z6888 u71 71),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u27 Z531 27),Z3689,(R Z7543 u104 104),(R u27 Z531 27)⟩,⟨Z1134,(R Z4871 u8 8),Z1134,Z1134⟩,⟨Z2028,(R (R Z6140 u71 71) u104 104),Z2028,Z2028⟩,⟨Z2873,Z6970,Z2873,Z2873⟩⟩,⟨⟨(R u94 Z700 94),(R Z4006 u8 8),(R Z7771 u104 104),(R u94 Z700 94)⟩,⟨Z1250,Z5080,Z1250,Z1250⟩,⟨(R u101 Z2313 101),Z6392,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3075,(R (R Z7100 u71 71) u108 108),Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3292,Z7280,(R u65 Z67 65)⟩,⟨(R u1 Z836 1),Z4410,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u94 Z1531 94),Z5581,(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R (R Z2487 u104 104) u108 108),Z6758,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3470,(R Z7427 u108 108),(R (R Z401 u71 71) u104 104)⟩,⟨Z1026,(R Z4760 u8 8),Z1026,Z1026⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R Z5999 u104 104),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R Z2775 u53 53),(R Z6909 u104 104),(R Z2775 u53 53),(R Z2775 u53 53)⟩⟩,⟨⟨Z583,Z3750,(R Z7570 u104 104),Z583⟩,⟨Z1160,(R Z4900 u8 8),Z1160,Z1160⟩,⟨Z2150,(R Z6204 u104 104),Z2150,Z2150⟩,⟨(R u57 Z2918 57),(R (R Z7009 u104 104) u108 108),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u94 Z716 94),Z4094,(R (R Z7800 u104 104) u108 108),(R u94 Z716 94)⟩,⟨(R Z1330 u30 30),Z5243,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2362,(R Z6463 u104 104),Z2362,Z2362⟩,⟨(R u121 Z3144 121),(R (R (R Z7145 u71 71) u104 104) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3310,Z7317,(R u65 Z130 65)⟩,⟨Z905,Z4538,Z905,Z905⟩,⟨(R u94 Z1547 94),Z5751,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u98 Z2587 98),Z6803,(R u98 Z2587 98),(R u98 Z2587 98)⟩⟩,⟨⟨Z459,Z3539,(R Z7466 u104 104),Z459⟩,⟨(R (R Z1068 u5 5) u53 53),(R Z4786 u8 8),(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R Z1817 u97 97),Z6050,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R (R Z2827 u39 39) u53 53),Z6929,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨(R Z614 u108 108),Z3824,(R Z7615 u108 108),(R Z614 u108 108)⟩,⟨(R Z1199 u71 71),Z4947,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2209,Z6282,Z2209,Z2209⟩,⟨(R u121 Z2944 121),Z7029,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z760,Z4170,(R Z7824 u108 108),Z760⟩,⟨(R u91 Z1383 91),Z5334,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R (R Z6602 u104 104) u108 108),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨(R u94 Z3199 94),(R Z7171 u71 71),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨Z184,Z3352,(R Z7371 u104 104),Z184⟩,⟨Z927,Z4662,Z927,Z927⟩,⟨(R u91 Z1580 91),Z5793,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2652 52),(R Z6860 u104 104),(R u52 Z2652 52),(R u52 Z2652 52)⟩⟩,⟨⟨Z496,Z3589,(R Z7494 u108 108),Z496⟩,⟨Z1107,(R Z4813 u8 8),Z1107,Z1107⟩,⟨(R u101 Z1897 101),Z6082,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2855,Z6950,Z2855,Z2855⟩⟩,⟨⟨Z669,Z3879,(R Z7662 u104 104),Z669⟩,⟨Z1232,Z5026,Z1232,Z1232⟩,⟨Z2235,Z6328,Z2235,Z2235⟩,⟨(R u121 Z2978 121),(R Z7070 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z793,Z4246,Z793,Z793⟩,⟨(R u27 Z1401 27),Z5399,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,(R Z6645 u108 108),Z2434,Z2434⟩,⟨Z3247,Z7199,Z3247,Z3247⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3260,Z7209,(R u1 Z9 1)⟩,⟨(R Z802 u8 8),Z4274,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1422 91),Z5408,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2439,Z6664,Z2439,Z2439⟩⟩,⟨⟨Z189,Z3372,(R Z7377 u108 108),Z189⟩,⟨Z933,Z4682,Z933,Z933⟩,⟨(R u91 Z1591 91),Z5820,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2657 52),Z6869,(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨Z504,Z3615,(R Z7504 u104 104),Z504⟩,⟨(R u94 Z1123 94),(R Z4822 u8 8),(R u94 Z1123 94),(R u94 Z1123 94)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6094,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u52 Z2860 52),Z6956,(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨Z675,Z3886,(R Z7670 u108 108),Z675⟩,⟨Z1237,Z5038,Z1237,Z1237⟩,⟨Z2241,Z6350,Z2241,Z2241⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7079 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3277,(R Z7266 u104 104),(R u1 Z36 1)⟩,⟨Z820,Z4354,Z820,Z820⟩,⟨(R u94 Z1477 94),Z5493,(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2457,Z6728,Z2457,Z2457⟩⟩,⟨⟨(R Z298 u102 102),Z3432,Z7405,(R Z298 u102 102)⟩,⟨Z989,(R Z4741 u8 8),Z989,Z989⟩,⟨Z1641,Z5871,Z1641,Z1641⟩,⟨(R u101 Z2732 101),(R Z6895 u71 71),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3696,(R Z7549 u108 108),(R u91 Z550 91)⟩,⟨(R u94 Z1139 94),(R Z4884 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u121 Z2096 121),(R Z6158 u71 71),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2879,Z6977,Z2879,Z2879⟩⟩,⟨⟨(R u94 Z705 94),(R Z4026 u8 8),(R Z7777 u108 108),(R u94 Z705 94)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5167,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2325,(R Z6420 u104 104),Z2325,Z2325⟩,⟨(R (R Z3103 u108 108) u116 116),(R (R Z7110 u71 71) u104 104),(R (R Z3103 u108 108) u116 116),(R (R Z3103 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨Z88,Z3298,Z7298,Z88⟩,⟨(R u65 Z868 65),Z4462,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u94 Z1536 94),Z5647,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u121 Z2529 121),(R Z6771 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z406,Z3489,(R Z7453 u104 104),Z406⟩,⟨(R Z1037 u116 116),(R Z4769 u8 8),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z1786 u33 33) u39 39),Z6020,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2794,Z6915,Z2794,Z2794⟩⟩,⟨⟨Z590,Z3757,(R Z7598 u108 108),Z590⟩,⟨Z1175,Z4913,Z1175,Z1175⟩,⟨(R u98 Z2163 98),Z6225,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u121 Z2933 121),(R Z7015 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z728,Z4122,(R Z7806 u104 104),Z728⟩,⟨(R u94 Z1350 94),Z5295,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2376 u102 102),Z6484,(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R Z3181 u30 30),(R (R Z7151 u71 71) u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3315,Z7331,(R Z164 u8 8)⟩,⟨Z911,Z4574,Z911,Z911⟩,⟨(R u94 Z1552 94),Z5770,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u52 Z2604 52),Z6816,(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨Z475,Z3550,(R Z7472 u108 108),Z475⟩,⟨Z1091,(R Z4793 u8 8),Z1091,Z1091⟩,⟨(R u52 Z1826 52),Z6068,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2834,Z6934,Z2834,Z2834⟩⟩,⟨⟨Z619,Z3859,Z7621,Z619⟩,⟨Z1205,Z4961,Z1205,Z1205⟩,⟨(R Z2221 u108 108),Z6296,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2949 57),(R (R Z7045 u71 71) u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z775 u71 71),Z4190,Z7836,(R Z775 u71 71)⟩,⟨(R u91 Z1389 91),Z5353,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2416,(R Z6612 u104 104),Z2416,Z2416⟩,⟨(R u94 Z3204 94),(R Z7180 u104 104),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3265,(R Z7220 u108 108),(R u65 Z19 65)⟩,⟨Z807,Z4298,Z807,Z807⟩,⟨(R u91 Z1426 91),Z5424,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2443,(R Z6713 u71 71),Z2443,Z2443⟩⟩,⟨⟨Z193,Z3378,(R Z7382 u108 108),Z193⟩,⟨(R u27 Z938 27),Z4698,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u91 Z1598 91),Z5844,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2661 52),Z6875,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z508,Z3620,(R Z7531 u104 104),Z508⟩,⟨Z1127,(R Z4855 u8 8),Z1127,Z1127⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6100,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u52 Z2865 52),Z6962,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z682,(R Z3978 u8 8),Z7676,Z682⟩,⟨Z1243,Z5048,Z1243,Z1243⟩,⟨Z2245,(R Z6372 u104 104),Z2245,Z2245⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7087 u71 71) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3281,(R Z7271 u104 104),(R u1 Z41 1)⟩,⟨Z824,Z4370,Z824,Z824⟩,⟨Z1487,Z5510,Z1487,Z1487⟩,⟨Z2465,(R (R Z6740 u71 71) u104 104),Z2465,Z2465⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3441,Z7411,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u52 Z1004 52),(R Z4748 u8 8),(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u94 Z1647 94),(R Z5958 u71 71),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨(R u101 Z2740 101),(R Z6900 u71 71),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3725,Z7554,(R u91 Z558 91)⟩,⟨Z1148,(R Z4889 u8 8),Z1148,Z1148⟩,⟨(R u121 Z2109 121),(R Z6166 u71 71),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2900,(R Z7001 u104 104),Z2900,Z2900⟩⟩,⟨⟨(R u94 Z709 94),(R Z4042 u8 8),Z7784,(R u94 Z709 94)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5187,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2345,Z6438,Z2345,Z2345⟩,⟨(R u57 Z3118 57),(R Z7115 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3302,Z7304,(R u1 Z99 1)⟩,⟨Z883,Z4498,Z883,Z883⟩,⟨(R u94 Z1540 94),Z5735,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u52 Z2554 52),Z6778,(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3508,Z7458,(R u65 Z434 65)⟩,⟨(R Z1041 u116 116),(R Z4777 u8 8),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1797,Z6034,Z1797,Z1797⟩,⟨(R Z2803 u102 102),Z6919,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z596,Z3799,(R Z7606 u104 104),Z596⟩,⟨Z1183,Z4929,Z1183,Z1183⟩,⟨Z2175,(R Z6262 u104 104),Z2175,Z2175⟩,⟨(R u121 Z2937 121),(R Z7020 u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z735,Z4138,(R Z7811 u104 104),Z735⟩,⟨(R u27 Z1365 27),Z5317,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2381 u102 102),(R Z6574 u108 108),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3192,(R (R Z7156 u71 71) u108 108),Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z172,Z3320,Z7337,Z172⟩,⟨Z918,Z4610,Z918,Z918⟩,⟨(R u27 Z1559 27),Z5779,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2641 u116 116),(R Z6848 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨Z482,Z3568,Z7477,Z482⟩,⟨Z1095,(R Z4797 u8 8),Z1095,Z1095⟩,⟨Z1836,(R Z6072 u104 104),Z1836,Z1836⟩,⟨Z2840,Z6940,Z2840,Z2840⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),Z3864,(R Z7652 u104 104),(R (R Z642 u5 5) u45 45)⟩,⟨Z1216,Z4972,Z1216,Z1216⟩,⟨Z2228,Z6314,Z2228,Z2228⟩,⟨(R u57 Z2955 57),(R Z7056 u71 71),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z780,Z4206,Z7846,Z780⟩,⟨(R u91 Z1393 91),Z5376,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,(R Z6622 u104 104),Z2424,Z2424⟩,⟨Z3233,Z7186,Z3233,Z3233⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3269,Z7229,(R u65 Z24 65)⟩,⟨Z812,Z4318,Z812,Z812⟩,⟨(R u91 Z1430 91),Z5466,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2448,Z6717,Z2448,Z2448⟩⟩,⟨⟨Z247,Z3386,Z7387,Z247⟩,⟨(R u91 Z964 91),Z4718,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1627 u30 30),Z5850,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u52 Z2665 52),(R Z6885 u71 71),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨Z512,Z3647,(R (R Z7539 u104 104) u108 108),Z512⟩,⟨Z1131,(R Z4863 u8 8),Z1131,Z1131⟩,⟨(R u101 Z1998 101),(R Z6118 u71 71),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u52 Z2870 52),Z6966,(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨Z693,(R Z3994 u8 8),Z7686,Z693⟩,⟨Z1247,Z5064,Z1247,Z1247⟩,⟨(R u101 Z2307 101),Z6379,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u52 Z3066 52),(R Z7094 u71 71),(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3285,(R Z7276 u108 108),(R u65 Z64 65)⟩,⟨Z828,Z4394,Z828,Z828⟩,⟨(R u94 Z1528 94),Z5547,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R (R Z2483 u104 104) u108 108),Z6752,(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩⟩,⟨⟨Z393,Z3449,Z7420,Z393⟩,⟨Z1016,(R Z4753 u8 8),Z1016,Z1016⟩,⟨Z1657,Z5978,Z1657,Z1657⟩,⟨Z2753,Z6904,Z2753,Z2753⟩⟩,⟨⟨Z576,Z3742,Z7565,Z576⟩,⟨Z1152,(R Z4895 u8 8),Z1152,Z1152⟩,⟨Z2130,Z6178,Z2130,Z2130⟩,⟨(R (R Z2910 u104 104) u116 116),Z7006,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u94 Z713 94),Z4058,Z7794,(R u94 Z713 94)⟩,⟨Z1327,Z5218,Z1327,Z1327⟩,⟨Z2358,Z6460,Z2358,Z2358⟩,⟨(R u121 Z3138 121),(R Z7142 u71 71),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3307,(R Z7312 u104 104),(R u65 Z117 65)⟩,⟨Z898,Z4522,Z898,Z898⟩,⟨(R u94 Z1544 94),Z5748,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u98 Z2584 98),Z6793,(R u98 Z2584 98),(R u98 Z2584 98)⟩⟩,⟨⟨(R u65 Z447 65),Z3521,(R Z7462 u104 104),(R u65 Z447 65)⟩,⟨Z1053,(R Z4783 u8 8),Z1053,Z1053⟩,⟨(R Z1813 u97 97),Z6044,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨Z2811,(R Z6925 u108 108),Z2811,Z2811⟩⟩,⟨⟨Z608,Z3821,(R Z7611 u104 104),Z608⟩,⟨Z1196,Z4938,Z1196,Z1196⟩,⟨Z2194,Z6270,Z2194,Z2194⟩,⟨(R u121 Z2941 121),Z7025,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z753,Z4154,(R Z7818 u108 108),Z753⟩,⟨(R u91 Z1380 91),Z5324,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2401,Z6584,Z2401,Z2401⟩,⟨Z3196,(R Z7162 u71 71),Z3196,Z3196⟩⟩⟩,⟨⟨⟨Z176,Z3339,(R Z7362 u104 104),Z176⟩,⟨Z924,Z4642,Z924,Z924⟩,⟨(R u27 Z1570 27),Z5785,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2648 52),(R (R Z6856 u104 104) u108 108),(R u52 Z2648 52),(R u52 Z2648 52)⟩⟩,⟨⟨Z489,Z3575,Z7489,Z489⟩,⟨Z1101,(R Z4807 u8 8),Z1101,Z1101⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6076 u108 108),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2850,Z6945,Z2850,Z2850⟩⟩,⟨⟨Z665,Z3874,Z7657,Z665⟩,⟨(R Z1227 u8 8),Z5018,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2232,(R Z6322 u108 108),Z2232,Z2232⟩,⟨(R u121 Z2975 121),(R Z7065 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z787,Z4230,Z787,Z787⟩,⟨(R u27 Z1398 27),Z5386,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,(R Z6632 u108 108),Z2431,Z2431⟩,⟨Z3240,(R Z7194 u104 104),Z3240,Z3240⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3273,Z7235,(R u65 Z29 65)⟩,⟨Z816,Z4334,Z816,Z816⟩,⟨(R Z1469 u30 30),Z5477,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2452,(R Z6723 u104 104),Z2452,Z2452⟩⟩,⟨⟨Z294,Z3413,Z7399,Z294⟩,⟨(R u91 Z977 91),(R Z4733 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1631,Z5857,Z1631,Z1631⟩,⟨(R u52 Z2670 52),(R Z6889 u71 71),(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R u91 Z541 91),Z3690,(R Z7544 u104 104),(R u91 Z541 91)⟩,⟨(R u94 Z1135 94),(R Z4876 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R (R Z2036 u8 8) u39 39),(R (R Z6142 u71 71) u108 108),(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨Z2874,Z6973,Z2874,Z2874⟩⟩,⟨⟨Z701,(R Z4010 u8 8),(R Z7773 u104 104),Z701⟩,⟨Z1251,Z5084,Z1251,Z1251⟩,⟨(R u101 Z2316 101),Z6393,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R (R Z3099 u108 108) u116 116),(R Z7101 u71 71),(R (R Z3099 u108 108) u116 116),(R (R Z3099 u108 108) u116 116)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3293,Z7281,(R u98 (R u65 Z68 65) 98)⟩,⟨(R u1 Z842 1),Z4414,(R u1 Z842 1),(R u1 Z842 1)⟩,⟨(R u94 Z1532 94),Z5582,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u121 Z2516 121),Z6761,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3471,Z7428,(R (R Z402 u71 71) u104 104)⟩,⟨Z1027,(R Z4765 u8 8),Z1027,Z1027⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R Z6000 u104 104),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨Z2783,(R Z6910 u108 108),Z2783,Z2783⟩⟩,⟨⟨Z586,Z3752,(R Z7571 u108 108),Z586⟩,⟨Z1164,(R Z4901 u8 8),Z1164,Z1164⟩,⟨(R u98 Z2152 98),(R Z6206 u108 108),(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R u57 Z2929 57),(R Z7010 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u94 Z717 94),Z4098,(R (R Z7801 u104 104) u108 108),(R u94 Z717 94)⟩,⟨Z1331,Z5259,Z1331,Z1331⟩,⟨Z2367,(R Z6464 u104 104),Z2367,Z2367⟩,⟨(R u121 Z3149 121),(R (R Z7146 u71 71) u104 104),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3311,Z7320,(R Z139 u71 71)⟩,⟨Z906,Z4542,Z906,Z906⟩,⟨(R u94 Z1548 94),Z5752,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R Z2589 u116 116),Z6804,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z462,Z3545,(R Z7467 u104 104),Z462⟩,⟨Z1069,(R Z4788 u8 8),Z1069,Z1069⟩,⟨Z1818,Z6052,Z1818,Z1818⟩,⟨(R (R Z2829 u39 39) u53 53),Z6930,(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨(R Z615 u108 108),Z3825,(R Z7616 u108 108),(R Z615 u108 108)⟩,⟨(R Z1200 u71 71),Z4948,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2214,Z6284,Z2214,Z2214⟩,⟨(R u121 Z2945 121),Z7030,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4174,(R Z7826 u108 108),(R Z771 u71 71)⟩,⟨(R u91 Z1384 91),Z5335,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2409,(R (R Z6604 u104 104) u108 108),Z2409,Z2409⟩,⟨(R u94 Z3200 94),Z7173,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨Z185,Z3353,(R Z7372 u104 104),Z185⟩,⟨Z929,Z4666,Z929,Z929⟩,⟨(R u91 Z1584 91),Z5799,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2653 52),(R Z6861 u104 104),(R u52 Z2653 52),(R u52 Z2653 52)⟩⟩,⟨⟨Z497,Z3591,Z7495,Z497⟩,⟨Z1108,(R Z4815 u8 8),Z1108,Z1108⟩,⟨(R u101 Z1901 101),Z6084,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2856,(R Z6951 u104 104),Z2856,Z2856⟩⟩,⟨⟨Z670,Z3880,(R Z7664 u104 104),Z670⟩,⟨Z1233,Z5029,Z1233,Z1233⟩,⟨Z2236,Z6338,Z2236,Z2236⟩,⟨(R u121 Z2979 121),(R Z7073 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z796,Z4250,Z796,Z796⟩,⟨(R u27 Z1402 27),Z5400,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,(R Z6647 u108 108),Z2435,Z2435⟩,⟨Z3251,Z7200,Z3251,Z3251⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43025 ok43025)
