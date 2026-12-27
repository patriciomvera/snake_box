import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s13013 : Store4 := (node (node (node (node (node (lf 286727) (lf 13893165199) (lf 7379454319987958022172) (lf 1062977062656868372)) (node (lf 88521357615255) (lf 140752589668572) (lf 127555362160676) (lf 130852622024736)) (node (lf 131403519221927) (lf 140753462165680) (lf 129749620129804) (lf 127550328799300)) (node (lf 141300197744801) (lf 3293467) (lf 8707655914397899292686) (lf 141300197744801))) (node (node (lf 2214715405) (lf 1108007568553951382) (lf 8412616112101741101100) (lf 8560081968405024210970)) (node (lf 123705863954585) (lf 61029942616135) (lf 16577790056) (lf 13288128548)) (node (lf 12953460911) (lf 9224480056518695862450) (lf 129749620391948) (lf 130855172161606)) (node (lf 98531217821735768226848834) (lf 3359035) (lf 127552879132686) (lf 98531217821735768226848834))) (node (node (lf 14429708439) (lf 51133398294557) (lf 7986610188) (lf 8707908122574102265882)) (node (lf 57727649128485) (lf 7449976939) (lf 1062927584632881164) (lf 999920069864292388)) (node (lf 1515687) (lf 17114816699) (lf 140746078945292) (lf 1153043558988234832)) (node (lf 876635) (lf 3178833) (lf 10737680404) (lf 876635))) (node (node (lf 18143888236557) (lf 123710025162911) (lf 127555362160660) (lf 891800692518862880)) (node (lf 7315267629) (lf 9298226494919463764140) (lf 1071941381091704844) (lf 1044931877553176624)) (node (lf 8254873627) (lf 9482770506747171569856) (lf 1044913185855012878) (lf 8254873627)) (node (lf 6241755149) (lf 3162479) (lf 122052099473428) (lf 6241755149)))) (node (node (node (lf 1646745) (lf 12396644407632502292552) (lf 7379562406379015110684) (lf 8117288053041151606810)) (node (lf 88521357582479) (lf 15504023779) (lf 135805658841124) (lf 9445732852826087604256)) (node (lf 131403384938639) (lf 2056437) (lf 96762392346636) (lf 14898937924)) (node (lf 106115288670369) (lf 3309861) (lf 1062927584633323534) (lf 106115288670369))) (node (node (lf 5436088335) (lf 6241869851) (lf 8412616116499787612212) (lf 999883785980379162)) (node (lf 1008911880453062808) (lf 131407143526599) (lf 1071984266676387944) (lf 120952453726244)) (node (lf 434227) (lf 16443416757) (lf 13288128524) (lf 14898937936)) (node (lf 126458200129735) (lf 3178821) (lf 8560289127390813863950) (lf 126458200129735))) (node (node (lf 101165808427158) (lf 105180088500219139439820828) (lf 135804584968204) (lf 990879885126041632)) (node (lf 15637749927) (lf 876643) (lf 96760244633612) (lf 891809487940780080)) (node (lf 1564823) (lf 141304224653533) (lf 15838576652) (lf 1071986461069115472)) (node (lf 1794255) (lf 3277139) (lf 96760244764692) (lf 1794255))) (node (node (lf 18143888187405) (lf 53332690051153) (lf 806241100657721370) (lf 8707755003485306273824)) (node (lf 26941055082509) (lf 16040911023) (lf 87966299193356) (lf 127555160834096)) (node (lf 16980074669) (lf 3178765) (lf 720654010268516366) (lf 16980074669)) (node (lf 5436465223) (lf 3309935) (lf 990900775847247892) (lf 5436465223)))) (node (node (node (lf 1207006484530167821) (lf 1744981) (lf 9150485866255372320796) (lf 990876586591158298)) (node (lf 105014032031887) (lf 59930430971941) (lf 108863664209988) (lf 990888681219162148)) (node (lf 1450033) (lf 2023651) (lf 1044931877552914444) (lf 13288210502)) (node (lf 581699) (lf 3162411) (lf 9530114062) (lf 581699))) (node (node (lf 5436219405) (lf 14967087323) (lf 8486529204579442917448) (lf 10335420442)) (node (lf 10773348927599370608674) (lf 9076870068535266164902) (lf 792711602964119564) (lf 130849266335780)) (node (lf 1482805) (lf 2040055) (lf 1062958370958917644) (lf 17180917840)) (node (lf 57729259987013) (lf 3293509) (lf 720660604922314772) (lf 57729259987013))) (node (node (lf 102815008792731) (lf 9298167940976811344028) (lf 98415820701710) (lf 1153009474127298592)) (node (lf 7181131821) (lf 1941613) (lf 122052099080204) (lf 1044931877553078320)) (node (lf 4362543145) (lf 9445872513900345131228) (lf 1071977664975962124) (lf 130856782774366)) (node (lf 5436448837) (lf 3342687) (lf 96761587040276) (lf 5436448837))) (node (node (lf 10805813403) (lf 53332689952801) (lf 806241101060374560) (lf 990879885126402080)) (node (lf 15906250925) (lf 16040927409) (lf 1071944679626637324) (lf 8560289146082511536176)) (node (lf 1135009372759752860) (lf 3293453) (lf 8707583856803861233678) (lf 1135009372759752860)) (node (lf 6375989319) (lf 3252619) (lf 127550328799252) (lf 6375989319)))) (node (node (node (lf 11678236815) (lf 16376307922) (lf 7379472340983537303592) (lf 7305703371390492999706)) (node (lf 6510092321) (lf 134155989721314) (lf 122057803939908) (lf 557092)) (node (lf 97318524526761) (lf 2056403) (lf 5369266188) (lf 120959567364166)) (node (lf 11953868503918762827842) (lf 3309867) (lf 1062927584633421838) (lf 11953868503918762827842))) (node (node (lf 46732801187861) (lf 14967070875) (lf 98417028366348) (lf 1062934181703188506)) (node (lf 15503581351) (lf 66527500754985) (lf 9529573388) (lf 15570108452)) (node (lf 134152768102578) (lf 13872496543863466164280) (lf 122052099571724) (lf 1153042459476590672)) (node (lf 15570903238) (lf 3195211) (lf 10334978068) (lf 15570903238))) (node (node (lf 119859250954395) (lf 1826911) (lf 98418102239252) (lf 8560081971703559094304)) (node (lf 1342130966965354530) (lf 13429788191944845393964) (lf 84667764260876) (lf 8191246178216592326704)) (node (lf 16711622825) (lf 9408965512754617893054) (lf 1071984262045827084) (lf 16711622825)) (node (lf 6241755205) (lf 3195245) (lf 990888681219162132) (lf 6241755205))) (node (node (lf 120957017759898) (lf 70925010214945) (lf 2023460) (lf 1071944679627030560)) (node (lf 7449485359) (lf 17248919729) (lf 5369004044) (lf 1044943972181000260)) (node (lf 17114325179) (lf 3277077) (lf 9529753614) (lf 17114325179)) (node (lf 6375989263) (lf 3219847) (lf 14764703764) (lf 6375989263))))) (node (node (node (node (lf 1161964990027153414) (lf 16040845519) (lf 7084324429206577840156) (lf 720660605190799386)) (node (lf 88521357615247) (lf 140752589668512) (lf 135805256138788) (lf 8191345248612301635616)) (node (lf 105015240155279) (lf 140753327947952) (lf 130849265975308) (lf 129749620490308)) (node (lf 12953526449) (lf 3326235) (lf 78070694838286) (lf 12953526449))) (node (node (lf 3288457229) (lf 1108003719927611542) (lf 8486403088396713525292) (lf 891797393312874522)) (node (lf 864779649745649816) (lf 128108608643271) (lf 15839158380) (lf 990900775847247908)) (node (lf 11879686313) (lf 8121131109) (lf 130849266237452) (lf 8781650087062056714310)) (node (lf 98531217785703672605851654) (lf 3350935) (lf 129751902421006) (lf 98531217785703672605851654))) (node (node (lf 1253401) (lf 68725718605853) (lf 1466380) (lf 891800691847495712)) (node (lf 57728185999397) (lf 893035) (lf 1071934784021839884) (lf 1062970465587003428)) (node (lf 1515671) (lf 2072701) (lf 14764703756) (lf 1062977062656868432)) (node (lf 12175328519692063703106) (lf 3211601) (lf 990879885126008852) (lf 12175328519692063703106))) (node (node (lf 15944730714125) (lf 122610245099679) (lf 135805256138772) (lf 108862389141536)) (node (lf 3020201997) (lf 13503584176538450182222) (lf 1153006175592333324) (lf 1062946276331094064)) (node (lf 11585104751532957909018) (lf 3162371) (lf 84671925010446) (lf 11585104751532957909018)) (node (lf 7315496973) (lf 3211631) (lf 127550328700948) (lf 7315496973)))) (node (node (node (lf 1646761) (lf 102157552558725185994768402) (lf 8265006121918684200988) (lf 792718200034066458)) (node (lf 105014166282383) (lf 15772475619) (lf 98418102403120) (lf 96761587040292)) (node (lf 131404458745999) (lf 2007267) (lf 11811553292) (lf 15838576708)) (node (lf 141300197695649) (lf 3326245) (lf 891790796914212878) (lf 141300197695649))) (node (node (lf 5436219407) (lf 6376087635) (lf 8412616123096857378880) (lf 1044919782925172762)) (node (lf 303139) (lf 131407143297191) (lf 1112519965414375528) (lf 122052099571748)) (node (lf 483379) (lf 991351) (lf 990900775847247884) (lf 15570108496)) (node (lf 126458200178887) (lf 3195205) (lf 8707908115977032499214) (lf 126458200178887))) (node (node (lf 50031738724379) (lf 105181121517887267174711324) (lf 130853897093132) (lf 999887084515000352)) (node (lf 12416589993) (lf 16040960235) (lf 4563566604) (lf 96762392510512)) (node (lf 1368215) (lf 17249050845) (lf 15972810764) (lf 1153052355081388112)) (node (lf 1925327) (lf 3277149) (lf 5369004052) (lf 1925327))) (node (node (lf 51129505521685) (lf 70925010329693) (lf 98416626008090) (lf 8781541979780278698016)) (node (lf 59926672416805) (lf 16040960233) (lf 10737680396) (lf 129754184122416)) (node (lf 1135012671697354924) (lf 3195149) (lf 720654011073822734) (lf 1135012671697354924)) (node (lf 6376005711) (lf 3342703) (lf 655380) (lf 6376005711)))) (node (node (node (lf 1171471) (lf 46734814781461) (lf 8265096193911231774748) (lf 1062934181702828058)) (node (lf 122606218076303) (lf 57731139018789) (lf 12013142084) (lf 999895880608120868)) (node (lf 35737416622121) (lf 2023635) (lf 1062946276330831884) (lf 990900775847329862)) (node (lf 680003) (lf 3195179) (lf 990869989521752078) (lf 680003))) (node (node (lf 5436219425) (lf 14832853203) (lf 9150611991234194735176) (lf 990876586591518746)) (node (lf 1368103) (lf 1908841) (lf 78069889089548) (lf 140746078945316)) (node (lf 64324987297813) (lf 2089207) (lf 1071965570347876364) (lf 999920069864292432)) (node (lf 57729796874311) (lf 3342661) (lf 84664811470868) (lf 57729796874311))) (node (node (lf 102265185861787) (lf 9298167940976811278492) (lf 12013649934) (lf 792721499911225376)) (node (lf 1342104577880981538) (lf 68726792478821) (lf 130849265844236) (lf 1062946276330995760)) (node (lf 8120639529) (lf 70927023726687) (lf 1071978764487606284) (lf 130857722298476)) (node (lf 6241787981) (lf 3309923) (lf 891809487940616212) (lf 6241787981))) (node (node (lf 121506840682651) (lf 70925010329633) (lf 98417028661280) (lf 999887084515360800)) (node (lf 15839133869) (lf 17248936113) (lf 96760244764684) (lf 108857020432452)) (node (lf 1135012671294636188) (lf 3326221) (lf 8781370833098833657870) (lf 1135012671294636188)) (node (lf 7449731143) (lf 3449251) (lf 129749620490260) (lf 7449731143)))) (node (node (node (lf 13825720463) (lf 16376365269) (lf 8412616109902717845544) (lf 792718202181648410)) (node (lf 88521357631641) (lf 134156258156770) (lf 1466448) (lf 120952453627940)) (node (lf 11879702701) (lf 1859795) (lf 557068) (lf 122059079008326)) (node (lf 11953940561512800755778) (lf 3326251) (lf 1071934784022380558) (lf 11953940561512800755778))) (node (node (lf 10182981046451145187346) (lf 1810525) (lf 98418102239244) (lf 127553684439066)) (node (lf 126455515512999) (lf 66527500738601) (lf 990869989521211404) (lf 15838576676)) (node (lf 93696104730989123072213014) (lf 1121531563521933496) (lf 127550328799244) (lf 1044957166320730192)) (node (lf 745549) (lf 3244363) (lf 990876586591076372) (lf 745549))) (node (node (lf 119859250970779) (lf 69825498701915) (lf 135801497583636) (lf 8781442900588476366880)) (node (lf 1417261) (lf 110016824868412175078228012) (lf 10334978060) (lf 11811815472)) (node (lf 16711622809) (lf 2105473) (lf 1153052355081388044) (lf 16711622809)) (node (lf 7315497029) (lf 3244397) (lf 1044931877552914452) (lf 7315497029))) (node (node (lf 1302559) (lf 123710025212065) (lf 120958292295716) (lf 120957017227296)) (node (lf 7449600047) (lf 17248886961) (lf 294924) (lf 655428)) (node (lf 12819226783) (lf 3162395) (lf 990869989521391630) (lf 12819226783)) (node (lf 7449731087) (lf 3416479) (lf 14898937876) (lf 7449731087))))) (node (node (node (node (lf 4764852231) (lf 14966972559) (lf 8264916049926136627228) (lf 720660608143589402)) (node (lf 105014166282395) (lf 140752589652128) (lf 129754385448996) (lf 8781641058972081029152)) (node (lf 131404458762415) (lf 111830139851395718072385586) (lf 96761587040268) (lf 130849266335812)) (node (lf 12953460897) (lf 3178789) (lf 9530015758) (lf 12953460897))) (node (node (lf 5435940877) (lf 1794139) (lf 9150485875051465343020) (lf 84667764604954)) (node (lf 1008911880453079196) (lf 131407277777095) (lf 1044957171353976926) (lf 1044943972181000228)) (node (lf 12953460909) (lf 8389566517) (lf 140746078846988) (lf 8707908146763358076998)) (node (lf 117661570236615) (lf 3440961) (lf 130851414065166) (lf 117661570236615))) (node (node (lf 10805780631) (lf 53332555767837) (lf 2023436) (lf 87966299226144)) (node (lf 10920940896786848227366) (lf 8255299691) (lf 1152999578522468364) (lf 1071977664975962148)) (node (lf 1466535) (lf 70926889492573) (lf 14898937868) (lf 1071984262045827152)) (node (lf 1695949) (lf 3244369) (lf 1062937480237678612) (lf 1695949))) (node (node (lf 51129237069845) (lf 9371954918371161129118) (lf 98416625745946) (lf 8117459193125526880288)) (node (lf 7315234853) (lf 13503516619794991923246) (lf 792721498568917004) (lf 120958090969136)) (node (lf 12819325083) (lf 3293443) (lf 8117261024846317568014) (lf 12819325083)) (node (lf 15906611405) (lf 3260783) (lf 108857020432404) (lf 15906611405)))) (node (node (node (lf 13423149208) (lf 14430150867) (lf 8265042150715703230492) (lf 84667764342810)) (node (lf 122606352326799) (lf 1876069) (lf 999897535378866224) (lf 96762392346660)) (node (lf 1071961176731410598) (lf 2007251) (lf 990888681219162124) (lf 15972810820)) (node (lf 141300197630113) (lf 3424553) (lf 108861181181966) (lf 141300197630113))) (node (node (lf 3288604685) (lf 8255168603) (lf 8412670170690432434248) (lf 891797393983979546)) (node (lf 811043) (lf 9076870068535266394310) (lf 720654007852449804) (lf 127550328799268)) (node (lf 1482931) (lf 974951) (lf 999907975236206604) (lf 15838576720)) (node (lf 1646665) (lf 3227973) (lf 8781695092272004923406) (lf 1646665))) (node (node (lf 10404368998033204142098) (lf 9298167940976811344076) (lf 135805658841100) (lf 1044923081459793952)) (node (lf 15637815465) (lf 15906726115) (lf 5368872972) (lf 11811717168)) (node (lf 9076653869361316282518) (lf 16980549853) (lf 17180917772) (lf 129757136912476)) (node (lf 1925339) (lf 3277151) (lf 294932) (lf 1925339))) (node (node (lf 51129505521677) (lf 53332690051105) (lf 1044933530176258074) (lf 9445624766435030515744)) (node (lf 59926672416781) (lf 17248936173) (lf 990879885126008844) (lf 130853695766576)) (node (lf 1135012671697354908) (lf 3244301) (lf 87970459942926) (lf 1135012671697354908)) (node (lf 7449747535) (lf 3482023) (lf 120952453726228) (lf 7449747535)))) (node (node (node (lf 9961593105864873598982) (lf 51132995510293) (lf 9298167905236374257692) (lf 1071941381091786778)) (node (lf 8191210140627843104918) (lf 59930162274341) (lf 2023492) (lf 108856349327396)) (node (lf 3288719401) (lf 2023603) (lf 1071953475719790604) (lf 999907975236288582)) (node (lf 811075) (lf 3244331) (lf 999877188910710798) (lf 811075))) (node (node (lf 1225005489071439884) (lf 16846135515) (lf 9150620998433449492552) (lf 999883785980477466)) (node (lf 3154452519) (lf 66527500755045) (lf 891790796242665484) (lf 14764703780)) (node (lf 11363716797751741530132) (lf 2023655) (lf 655372) (lf 1044956066809086032)) (node (lf 57729796874309) (lf 3162439) (lf 792718200033984532) (lf 57729796874309))) (node (node (lf 119857371906203) (lf 9298154428528259072156) (lf 12012781588) (lf 792721500716531744)) (node (lf 1342130966160048162) (lf 13429788191944845590604) (lf 792718200033984524) (lf 891809488611885104)) (node (lf 12416622745) (lf 140203773386943) (lf 1153043558988234764) (lf 140753327095916)) (node (lf 7315529805) (lf 3309929) (lf 96762392346644) (lf 7315529805))) (node (node (lf 14832345243) (lf 70925010313297) (lf 98418102239268) (lf 1044923081460154400)) (node (lf 1433647) (lf 17248919785) (lf 4563697676) (lf 13288128580)) (node (lf 4362592303) (lf 3162383) (lf 78069889269774) (lf 4362592303)) (node (lf 5302181903) (lf 3473785) (lf 130849266335764) (lf 5302181903)))) (node (node (node (lf 13825851535) (lf 52232641470535) (lf 8486403086197690269736) (lf 96767358402586)) (node (lf 123705863954589) (lf 134156258181349) (lf 2023504) (lf 127550328700964)) (node (lf 106114751783081) (lf 1859763) (lf 120952453627916) (lf 127556637229126)) (node (lf 11953940565911115702338) (lf 3375413) (lf 1152999578523009038) (lf 11953940565911115702338))) (node (node (lf 10671562903) (lf 68725987057755) (lf 12013043724) (lf 129752707727386)) (node (lf 1384489) (lf 13282128667113555558440) (lf 999877188910170124) (lf 15972810788)) (node (lf 1515699) (lf 1153058410315186360) (lf 129749620490252) (lf 1062971565098647632)) (node (lf 876621) (lf 3260747) (lf 87963346403348) (lf 876621))) (node (node (lf 1286173) (lf 69825364451415) (lf 12013043732) (lf 87966299488288)) (node (lf 3288703013) (lf 16980484331) (lf 999883785980035084) (lf 990888681219424304)) (node (lf 1531963) (lf 70927023841345) (lf 78070694445070) (lf 1531963)) (node (lf 5167947789) (lf 3309933) (lf 5369266196) (lf 5167947789))) (node (node (lf 52229017165851) (lf 141302345490593) (lf 122057803939876) (lf 127554087092256)) (node (lf 7449468943) (lf 140753462198504) (lf 120952453365772) (lf 120952453726276)) (node (lf 96718788228421268019740704) (lf 3244315) (lf 792711605111881742) (lf 96718788228421268019740704)) (node (lf 14966972615) (lf 3383707) (lf 15838576660) (lf 14966972615))))) (node (node (node (node (lf 4764917767) (lf 16040714383) (lf 7379481341585722294300) (lf 87971265249306)) (node (lf 122606352326811) (lf 106993846205060452603936802) (lf 130853897093156) (lf 9445723845626832846880)) (node (lf 131403519221903) (lf 2023669) (lf 891809487940616204) (lf 140746078945348)) (node (lf 17248559265) (lf 3227941) (lf 1044913185855406094) (lf 17248559265))) (node (node (lf 3288604687) (lf 6376104027) (lf 8412616113201252728878) (lf 10335322138)) (node (lf 1008911880453079192) (lf 128108608413863) (lf 1112516666208354398) (lf 655396)) (node (lf 864788446912544936) (lf 16712114389) (lf 108857020432396) (lf 14764703824)) (node (lf 126457663258823) (lf 3473729) (lf 8560280120191559106574) (lf 126457663258823))) (node (node (lf 12416458905) (lf 105181121531399715726983244) (lf 122057803939852) (lf 10737713184)) (node (lf 11879653543) (lf 909419) (lf 2416082956) (lf 1071984262045827108)) (node (lf 1466519) (lf 16980599005) (lf 15570108428) (lf 1153049056546455632)) (node (lf 1794253) (lf 3293521) (lf 1071944679626637332) (lf 1794253))) (node (node (lf 51129237069837) (lf 1843297) (lf 135800021090330) (lf 8191246169420499304480)) (node (lf 7315234829) (lf 13503584176538449985582) (lf 87965493886988) (lf 122057602613296)) (node (lf 1126004372998078618) (lf 3318163) (lf 6493974567954688507918) (lf 1126004372998078618)) (node (lf 1695823) (lf 3285391) (lf 13288128532) (lf 1695823)))) (node (node (node (lf 3020136461) (lf 14698602707) (lf 8412616103305648078876) (lf 10335059994)) (node (lf 122608365609119) (lf 59930430971973) (lf 1071955129416925232) (lf 11811553316)) (node (lf 1071961176664227982) (lf 2007219) (lf 999895880608120844) (lf 1044957166320730180)) (node (lf 565315) (lf 3457321) (lf 8781541969884674048014) (lf 565315))) (node (node (lf 5436088333) (lf 6376087579) (lf 8412724213885960978504) (lf 108861986488346)) (node (lf 10773348923201055662114) (lf 9076870068535266394278) (lf 78067741605900) (lf 129749620490276)) (node (lf 1532083) (lf 974935) (lf 1044943972181000204) (lf 15972810832)) (node (lf 44535120453701) (lf 3260741) (lf 9445777878926756741134) (lf 44535120453701))) (node (node (lf 10404369013426366930962) (lf 8265136760400524181660) (lf 806232303759261710) (lf 1071944679626670112)) (node (lf 15637881001) (lf 16846266603) (lf 163852) (lf 999895880608284720)) (node (lf 3825639465) (lf 16980484317) (lf 1044956066809085964) (lf 129757271130206)) (node (lf 128657491869900) (lf 3318163) (lf 129749620129812) (lf 128657491869900))) (node (node (lf 51129237020685) (lf 70925010329681) (lf 1112516661644951578) (lf 10738073632)) (node (lf 59926403915789) (lf 16040960177) (lf 1044923081459761164) (lf 140749300564016)) (node (lf 1135012671697289372) (lf 3260685) (lf 8560009904213916385294) (lf 1135012671697289372)) (node (lf 5436465167) (lf 3391859) (lf 122052099571732) (lf 5436465167)))) (node (node (node (lf 113811198828687) (lf 14765695186) (lf 9371954881531346681884) (lf 792718201376342042)) (node (lf 1318945) (lf 129757943210210) (lf 120958292295748) (lf 5369266212)) (node (lf 4362477615) (lf 2056419) (lf 108856349327372) (lf 1071965570347958342)) (node (lf 55531042054213) (lf 3260715) (lf 1044913185855504398) (lf 55531042054213))) (node (node (lf 1812111379) (lf 14832853147) (lf 98415820259340) (lf 1044919782925271066)) (node (lf 15503532199) (lf 57731273498665) (lf 78070694395916) (lf 14898937892)) (node (lf 16443187381) (lf 2023639) (lf 120952453726220) (lf 1071977664975962192)) (node (lf 15638012103) (lf 3162443) (lf 84667764260884) (lf 15638012103))) (node (node (lf 981886983952629915) (lf 9298167940976408625308) (lf 16576184340) (lf 96767761055776)) (node (lf 1342130966965370924) (lf 13429720636300764741676) (lf 84666958954508) (lf 108863462883376)) (node (lf 12953526425) (lf 9445881518900173848766) (lf 1062977062656868364) (lf 8781695135152958406748)) (node (lf 5436448781) (lf 3178861) (lf 11811553300) (lf 5436448781))) (node (node (lf 14832378013) (lf 70925010313249) (lf 12013043748) (lf 1062937480238071840)) (node (lf 3288719375) (lf 15906709681) (lf 108856349065228) (lf 999907975236206660)) (node (lf 4228341807) (lf 3457297) (lf 78070694576142) (lf 4228341807)) (node (lf 7449862223) (lf 3187075) (lf 140746078945300) (lf 7449862223)))) (node (node (node (lf 113261375897743) (lf 122609976631495) (lf 9150485872852442087464) (lf 8117360110635189665818)) (node (lf 106113677910169) (lf 1892455) (lf 15570722920) (lf 108857020432420)) (node (lf 11879702697) (lf 1728691) (lf 127550328700940) (lf 129755660517446)) (node (lf 1630279) (lf 3408183) (lf 120955809267726) (lf 1630279))) (node (node (lf 14429659287) (lf 53332555816989) (lf 5369126924) (lf 130852219371546)) (node (lf 57727112241189) (lf 9150634525732254580904) (lf 1044913185854963724) (lf 17180917796)) (node (lf 1564857) (lf 8389615675) (lf 130849266335756) (lf 1071978764487606352)) (node (lf 745551) (lf 3342667) (lf 87966299193364) (lf 745551))) (node (node (lf 18143888236565) (lf 105785658228184424664121374) (lf 12013142036) (lf 10737975328)) (node (lf 3288702989) (lf 16980484325) (lf 1044919782924828684) (lf 999895880608383024)) (node (lf 4228341787) (lf 70926620958785) (lf 9529622542) (lf 4228341787)) (node (lf 7315628109) (lf 3342701) (lf 557076) (lf 7315628109))) (node (node (lf 52228882915343) (lf 141302345474209) (lf 135804584968228) (lf 129753110380576)) (node (lf 97318524477583) (lf 140753462198448) (lf 127550328438796) (lf 122052099571780)) (node (lf 106115691323553) (lf 3277083) (lf 96766553096206) (lf 106115691323553)) (node (lf 16040714439) (lf 1026930672914726979) (lf 15972810772) (lf 16040714439))))))
set_option maxRecDepth 524288 in
private def p13013 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc9c14e415982b60564006414b829604321a6c0ab0ec50c861a683208f8b0fa417343eb85ca0a261cd83ea814f0a2415640438086099c05347c38196031c1f980188f7b06141bf4081810201523d7c2c70f790f3600d801d00f603d41e6409d813a0ef20b8c1ed03a20ccc1ea87ae82631dac1d8839907ba0a540ed80ab01ca0b0c3b380d905b604c40ae834302e11f060ee819885bb07940e682dd04a91efe0208220811b02341de47bd86a60b8a392c743035e1c923d6c26f0e9d088e11187ad04411eee0ed81d10a791ee60ee81d709251ede11081aa8e3f1c7c38581af0e5905be03b816e8f6b01dc1a581c68f670a54148851e8ef7076c14781b503351bd601584ae8dc7146401584b28b330e1c1be4583871216061b8801085530aa40d54557865204b2289c5570a261304015853c8aaf155c37180250b01155e01884ff80461662089c4ff052a155a062c0c50a76074428f40c583ba075c38040b582ea044c05a80c4886b008c2c1441f836606c437d4257836a06cc37a4251858207b41b241c784a2071c12b425f86a6097a1fac1e307ea004220ec07306750e36114877a86270da400842e9803203fc3ae42d383a2066215dc1b90019036616180d882a30b4c0ce40c582a2031211cc2e901720aba085c23900ad0316062838d02f9007e085808b003d05860db8160856f0c1c1898218856b0adc20f841d056a106a15bc2b705760ae421842b7886a0adc21942038462080c0e747b184d208223d7c275041108f6104823d05a9070e0e1876d048d0e2e1c583de815f02ac05747ad83fa069a1acc18f06b11d963b280ae8f1b07cc3c647ab852a06723d4c2c301a91e9e0ec821506660f2c1364359851e0d623d2c1db033101f601b807c8f470a54067c2c105ad032606480ce8f4308bc3c8c1f706c91cfe00d873f00391e0e3c880108e7f05ec39f426d84da1e0a3cfc0f5003901f603e879d845e01321f2c2c701a90a960f983e482c307fc15240038732000a0afc15f02c204ea3bcc2cb0ef11e6e07180108f330234102801a8f2f081c08483f300351e5613f825287c3081c1f0479383e60a840d047918672066a3c7c0e307df0b1c05583ee8b87170c19082cf039d1e3616383b68f1707cc0d1478980c60e92199c1d906651e1e100801c8f0b06c41a0c29303350cce10a819882f305e41a083328f07089c124475d808e1d720d1c2930362068a3c0c3b50751068e0cd82a107520ed40d147778eee1dea3bfc29501560b6c1fe80d48efb0f74001477b806e019402643b9852a00dc0ed818f058602ac0e183bf0772062c1c5821b009a02c401c819c85a70b4c125477786f60f9a3b9c0ab01a912c61b283d687ef0fdc06a43f985ae0cf41f343f787360efa1f7c0fd01a90fb6037801087cf08540ce43e58542068a1f0c10700390f4e117838e879f0b0c06b42a5854a069a1e4c0c7019605321dec20100350e8e0ee8772857b063c15e42658406099209cc063027106660c78198833b063c0ce419b831e066a0d0c1910341068e0c881a286ab12c40f4835487370e8c1cd438b87460e2a1c1c3a307050ede1fc83b686ef0fb41bb4287879e0a1a105c3e704150d961fb836486c70fdc1b143bb87ee0f82143c3d3050d082e1e4820a83870ef40e143b98776070a1dbc3b903850d961db81c280070d94001436386c6000a1acc1db07dd0d5e19a877682cf04bc0b3433386660d6218ac33306ad0ab619a82ac855f0cd415742b1866a0ac201fc337007d088619b82208213081c0844145862a05121e6c2e704be0f941f383cc871f018c01b838f00211de60ff81ce8b8708d42e14759838a0724127473f81fe05321f4c3cf07d11c8e16180e707e11c5e1a982e687df066c1cfc33d05ad0c16066800c827704ec18283ef073d0426084801c8b8708cc19044b1896207c40f9873e819f033c0a6438187320e022d8c239012601521b5c3f906d50f2e1e583e7075d0e462d8839082b70cc40ad4223866e088a2b5c4b7005a15aa1bdc37b0b630fdc1d443d984620f62258c3550e2e07dc38a435583da07ac391426586aa09921fec77507ad0dce1d18372828b051418e82ae857b0af40cd437f80ee02a20c5c3e706fd06060c0818b02990fd63ac82d887e70224045814c87e3078c008875905ad0f761e783dc86130c64184821887b309ec12943bf877e070a1eac3a107850eb61fc83d882c704ac0b143ab896200bc2be43a5806e01321d0c3f907550e3e026875b06d10ce61b983a307650cae1fe83a0826b038c3574129825204d20a9c1530656031419c838f07da0fd21c6c3a507e60e321bcc06d0b6104e603380610b8504b6096813886cf0f9c1bc433b846e015214ec33106750a5e14b830b05390af61d882bd06ce0f5219ec3db04370fc41d641598662056419e4217842e0c3410d415b82b60cf219dc15b06751dde05c8289055d1dd61fb83908ee7063c1b483a903320844008805d04a91dc60ed828f05ad1dbe1b7876d87ce0f2a3b5c18f03b60a540cd439986ce0e623b4c2cb039d1d9e0c7819b01621d961d88389879e0e221c9c3f907251d8e16380f901a90fee0608293015d0fbe1fd83ee876b0fdc1da476185860b5a3afc39107ee0da21bac3f706e91d76022814c8eb70fdc1bd475987ba0f3c1b8438787e20e1a05bc335016e053201fc03f0441) (q (ReplayFast.packedGroup 6 0x14c318404b85e2000200ac243036a0afc1218001004a0584172400181621cbc0c781dd02a2039c058819d00020b0407381dd0b220b5c16d83d680030b042bb86b303f603f416b83d707be0dd43ba83bb06ca0dcc3d480d70e2e0044000815d00961aac02e80150c1a01ec085419d906202c612580e703ba0b5414a80cf07b60f7c1c3821b06e606740088025015602c401c855e85ab00942bc42bf804a168214dc29b057d092e01285a483871db41254197868a0b040ee818f04d6089c1ce81c307ae065c16082d48487090c13e80e710390b661ee876084fb0a5414786b88487039c121815105b20bc401286b304fa1d2c1d8839907dd0b66178824303ba009413e83b107ba0fc42c682c10ff60b6414a83450d510fc60ee83b306e6004401281f90b96018c35880fd07520dd41d883990d62183416180d70f5207ec0ae8001002a01ec304427d8ed61a9a121c0e70af207e614a881c82a30bec3cf815101de1ae40da86a682a31e7c17d8803048606d414782f303ba1cbc16087710bd61a9c1ed81df07e2054410d872700ba06741a5881882a317ac0ee818f04fa09fc39487270eee07e41f6806f042a054238ec711035e1c72121c0250e5505460a882428e231cac0d8871090070bec3cf85a1036a16423cfc2fb0f3e039c012882710391fd62ab81728e6b1cd43f885f08f3f039c3cf47ab851e1fea3cfc82d05f616823bbc7ab0e4e08542f5458d8e6e1fc42fa42db8eea1e3a121c3b107520ecc1ee836506e60b6c121801085cb16440d7858c83bf01bc10a81df07da05460e0836f0eda0db410d81db02a1094e1268253042201743fa4195846e01d412940ad815a0652064c7770dd61ddc06481dd0db61a3c14a80ef100606b40da81af0dd21b5c1008161034e1bb414f81ed05820b5c1eb83bb0f3e0b92401c0ef052a1fec3b586ed0762081c1cc8802905b0b0c1ac47778eee1cb441687990eee03240ee80ed0e5217ac4198207003601ec04183d30c6120ce353820b0e5d20c614a86a68627018c3d083128c6f17c431b83d30e7520be33b82950c8920b63bb80c9005a19ba401c803003918260398608905701bc1a283f4905307c43f34827852a0a3c356481f8ffa172a162c06900c217bc04985b6845b0b1411683648c8307b440f41c780ee071a300c60100c61902412c48d08d20f4c22c476585261d923bbc031019108a61148776821b08040d380b98f0e02e40864823840e2086041801a84cb09ec11882648193032429a481f85820b921e5c3330796206a40ec2c3073d206e114821500ca092240cc211038d200607c82c701560fda0a5c1d100830a4c06e8040819320040a581ad036a06bc22284430a8e14a4045c201034e0ef4153808b011203243ae800c902f0edc1f1414b8296142a3d8c1eb0f61205626785450a8611262248332829715240e8814b040e007407a826d09f5052e2a5814b09f5112613483d4888f112422383f2867b076c0cd833d05b5204e16081f306c92046160829501ca0e7a33dc2150cf51d3e3a787e90c79203e16082d8900f09841414801900214d20a5c2c1100d05260a4814a901b0f543b5480b85860fe2404c2950ff5201e14a80eb073d1ad619986b4900b07a40f586d8900703d43fe48018a1600cc27547ff8ed60ec41cc87fd858603943b940e1851e0b0c070839e8ff70b041cf427183d609c410447e384020cda1d2c0e10ec1017e02f83a48b7700f419d43fd840a1f8a136c0eb058609b42dd420b81f20384105426d87fa1dca035c06b042a09b2304c23700ad082e1f283fd041516ee14a80eb05ad04361de810d0f0d0de61bc853b0362149a1bcc1b5035e14ba09cc13906f201a4037860886f304e41bc85ba8ff31aa41f2873682e706140b947f7877a022439f4337866a0cdc0d542dd83ca0b7417047f580220ce40cc47f38206022c00c437b80160032046c33306f60e3201fc787020603fc0468201001606dc0d381a5001a0cd401f831f0eb91d5e36282930ead1fc6199833907d91fbe0f681e90cd51a2613482750d1102de149804181561d92005c78702060ef410083e1019a032c00581a7034a051402080b68d0b192434283e581560f922e1c1e50b851936071864c8fdb038c35347eb81c61ab23f4c1eb0fcf08bc1b246358452089c31a47e583da17fa301c64900ce180a3f1c09300351f8603980830675160e0ee80e90b060fea3efc3bd0f5e06aa3eec2cd055d1ebe19b8041029901460b5805102e51e8e0f2834f00ee0f62143c2a104de0a1c104877f87760f0238bc1f70e2d16061cc858087f303943bf41df83be0fe2143c1f70f5d09460ea82508417076c3d14195832a0a1a0c9c19304150aa60ff82a88f7707743dd47b584fe1ed23d5c1db0f55007e103801e87db07841f6439f83b60e7c0cd455782aa155a3edc0a108391f5e1a787d68fb302140bf80a48f4703ac3d147d7846e01d412a43d587aa08223d3c06b0f4d014e0388165010a014a02ac07100a904360bd810c857b0a8415e4791835e1daa03ec05f00f91d963b2819a873b089c3c842a583660a92195c32b07391df616180ab0efa0b5a3eac01106e20e2405747d381c6039c35d47d18696094a3e7c7cf00c2018c2e047cf8b7201a430347cd84ea15323e5c1ed04111f260da85468f8f0a5439147638a6a164401186da864f) (ReplayFast.packedGroup 6 0x26431e80630802103420487ad016a101a09fc4010822103c1918152827b005406c83e1027a03d417b80598cfe04fc0178058827f04fc01785f2827f0774034801106e20e643a983e50d7504f6066800d002a03640ee801d0032081401e82f705f60a0c024813f02ae025409380db024219fc034801106da086c0cc821105b6077a09ac011005e01a422f41218be600bc2e240998e921cf431c806b858e0c4a00ac1ff03ba0f8400a81b500d603d435387ed0cde1cbc1f285eb00d21602035c015036a0acc3c38710802b07fc0ee83e1002a1c743c380f500c200bc33e40618be219d435687450fd601a400880518ebe0f9200ac2f7035a033400681ff00c20ef401e804902aa060c10081a70546069400a810301ea02441f082fb023601ac02887cf005e191c3e3867e80a307740288343005e1a04323867f05820fe2035c3bd100e00f40248155027a077402c8099012a096410f8121058a0044035837107321cb403c83cf026a05740b54135868e0c82090c5bf0c0a018c192409980b2201c01e804902aa0774049805104420d0c186831906a201d4090809900d601a42f941218cee202c3224061802a06b4066800d03fe1c7c07a81dd05f6046c090813500b219bc030827700220db410d87770d4d04d60d785e70cc61a8403487c680c31c7c0ee80590cde0264318806100220dc41cc87fd0d4d02660ee80750b7616c419d804905060554028834300d601a440585ca80d7100c04c8404802b06b4066800d03fe07741f0801d0f0e00640e281c9040a1c7c01e82fb02160a0c024813f0306025409380db002a017403a801106da0dbc10d876d051a07743bb83250d5201ac2e5409186620cd41838311053501660738134802b036c0488059062a05a40ca824b035e0b7c00a806900da17a200ac6690cda199c33580150cc9092e1398277105e092a13bc06900da17b2139c1dd00220c941b7876d06560ce413b82730e650ce6205841506ba105a195c7410bee01ac39c4325905e1c8c33b428d86e20f740ee828c85bf0774008837107ba0a360d7802f0cd206bc14682950c850a360d78669019e19aa12fc72f07ca1a9a125c5bf00a619c20ffc001035a07fc15981b5049507fe0d6825f05ee07fa12fc25f007e1c7a12fc1ad04861c9211fc5fd0fe21d320efc2150e99066e07185ce820b00143c54043820a097c0ef82ef05f2066c02180250e69010e0ef810504be0bbc17c8325033500ee19983af0eda0d9c10a808d006e206c03d80430075066e2b085a70b2e16b40b885ae820b0414012825f03ca077c0ee82ef05f208fc3a2874703f60cac19c828d05be066c1d883b307d20dcc008805d07b21cec1a980fd058e0b9a19cc025047e03f416381e501e20d3c03b812907b2073439d83a307761c5a195c1df020a0c9601287ea820b077c19281050add0c960ef859703be097c0ee81e501e20d3c03b83d90b5207ac17c85af01620f0c1d082dd83360664146821105b9097e0ef80d904be16aa172c7750ee50b6e03a8758857f0364396423f804a008433a41df85ee08fc0ef425f804a1d0a11fc0d9004a1cb20efc0d90b4506760718602832f038c361417781c6184a0b1c0e30c8905460a7827501c619420a7c0e30c91053611f836482530d3c0f282e0820307ec117807f04bd035e08080d6820f16dc0ce85ee81b307740738107029a066c1d98373002201a403080d90251053614a81298d4e00bc083c0e703f2000432340d983360ec41cc83890ffe0b0c05580af067a1d9c06c8325029e04a419f81770656058a082c02f0b2d035e082814c80971fc432440018002012c06b8787020e000406b80190106012c1f081dd031e039c0a881df032e0b041ce83d706d20b5c00883ed052a019c2d940d78002035c0258241835a090c083c2410e21035e000810701ea012c0ee818f0f3200fc085835501ce0544113819705820e741df836907360fb440f81af0bcd012e00083e101ae039c15f804a85b301c405140d781ae0bec07382c3073e0a5435f42d58fce0da215fc2c104fa0e7a12ac39107c9092e38882438fe60f8410087e30f0e0dec0d380ff028a1d7206bc0d706b6000416883e105f9012e025881c848306b40da81ff8e3a128424f820106f6011c3fb419d845e0fda06bc19d01ae00040ef8015032f000401f83e1032d077e01f87990215067606b80010f320f8401f835501ce1fc42ff834503ba063c160880f07ea0f5c1ed8365043609043d240d780020f8406b80e702a300043cc803f021605440cbc72f035e1c820a8c1dd031e0b040a887270bd60c4c3f0863082a307740c781af0e32179c3f083130c5d042e39481af0e35035e00083e101ce00043cc803f06aa035c35e87510ed6086c1e281dd01621cba06bc0010f320d540ee87fb052a1adc06b80b10d4d035e1a987fb052a0b0400081dd031e0f0c1e383c106d60eb41d083b707d21e84008880f0f4a0894173805d0686084407a801d0032071404182550c2102c6137820880a707741f6833907cd012e14a828f0d8d00560fb81968003005402588270d4e039c0ee80b1017a1f5412180b10196000438881ff035a069c155833501ce01742f581df00c61c9c31882370102014a058c00104861c440ff81ad034e0aac19a80e703ba0034022804700a6004416c837080a7126c2f5814d00c6))) (q (ReplayFast.packedGroup 6 0x63c00b801901ea0b1c17c8365013208bc2a240178012080417b837900a20ea404881b9001a011c0f38799031e0f8400b844700d6036c01e82c70fd2136a048c05900120bdc04880a703a20272053c0090a6a00241f0854b00120bdc17c81ed00a213ac10d854d078a09e4104409d801214d204cc4e30e2e137204ac7a10a89024e14982bc81231f2429a40798e2206d438e406983a2076429b406183a214d202cc00909f501461a08546807b02ac0c7843f099a14fc22085270a7214ec16381a306820a4c05b82a1017e001c1d883a90ece030c0568399045a0d9409983e5045603ec09d401587021dca007c1ed03d6154a004c009001e00f400a80d900a2016403081b9077a01ec0418177032e02340cd406180b20144004801501b20f8439682fb0ea6065c0cd81710ea901660288009002a036411f405180a200243e940518012005406c83e100b201443a940598012005415f405180a21f840074051801e1e64004801501b218f42fe81dd031e018c0088369058e1d3a025c08305b1002602887ed00a2002407185cc8013003c01e82f703721f8c10083e10f320ef4044804b0fee062402882f90fe61e1c00480f5010600540ee80590f7a02a402e806101c61b1401d861480c307b40ee818f01c60b1c35a83b10752086c1f48365078a0b9c104825b0d6d0146007803d05ee06e41de878701ea020c3cc81dd031e0f8402880610b9617d42f780ab058e07dc083406180a20f84007879905ee00f40dc8201077a022402587f30012020c00a81dd031e1fc417c80590f7a05642c64051801e00f417b81b90fc608041f08799077a022402587f703121fcc3c3800901ea020c03d801503ba063c17c80510fca0164054805d0bfe17ec2dc8011058e0b5202cc0f10fc608043fb8189013a0a041a7816f02e6059c09b8319062e170a028c1dd00a21d441e9863e80a307740c782c700b2018c189801100a21ada02cc63b027a183a025c31f028a1eda024c18d04fe02a2007c04900960264007404b80c2003c02c80f507c204fc025406181e20bdc0078059020603fc07a803d002a0f8417c8069009700bc0ee827700220dc41cc825e801f012c0b180db00b2040c07f803d002a0f8417c82f7001e081400d809300c205440ce8079050a085c053841280c3081400d809307c20d3c11881e50372073c16682cf055e059c0d58261043e093410c830f06521ebc0c1816a801f058c06d81dd01220a0c04a814f02a2029c0cc83af0436003c3b683c5049206fc0304095877a08040f280b5012a050c0a387df06ae0abc14581288123058c3f7809080d306e414180b28097016407a801503ba0f8402582050036024c09f80690272160209fc2050036016407f803d002a07741f081e504620d3c129826105ee06e40d587dd039d012e02c810301fe00f400a83e105ee03c417c80f503ba06e433e82830166012c0348391068102ce1de820103ba07941a780b504a602540e68143028e04a41ab87de814f19ec2e0406980961a143f88068812307740b1864d01c619443278643050e192a024c015009101663c3803d00b206e2025c04b0b79018610486890d0602c43434059802a0bdc024c0d90092036433f4049805e1cb201ec015012200f40308049023e0054048803d00c2012406c801d003207140e5807b010601643e180e308f1016606d830f063a0a64071848508ca0b841a7847b011a1152024c0db04861fcc1f0800d00d603fc158804900b21d74071848080d7006404f812680c3024401e8061023e01aa050c0830036072402a406b87c202f43cc801503ba063c00c8083014201ac0aa87c280d7020c0ee818f016e115c244846700d611fa050c01901061e641f08153027e1f0a030c091007a090c3f9801503ba063c1f0800d00c203fc15880490fe6011402380ff0f320f84050801b039201540a9815681431e641f08083002e054c09f873e80c300f43cc80910486003402387f3002a0f8400e8019038a0724041809f0142026c09380b3014e02ec024c0610eba0c3c18e829d0091029e05382ad06360c2c0968219049e05a43f8803902ba1d5a0b4c169052617320b4c42f081e10b412285f882bb07740c787f100720a4c360806b0c2100e6214840f007210b20acc2c70c660c4c39940b383ba063c0a980b302af1d7409fc4a708de12ac03584628167036408880b30176029c156830b053a04fc078860082ab02dc22a848708fa01ac232415388da1184254806b094901660718482807b00f402c8099805e1fb2030c30706220cc40244059813200f601e811f00c200f407a8091002a03641f08059005e00541f0867d0c8e0a4c078841908420d5c21182b9084a0be40ac406987ca171a030c3e103ba0054048803d01ea01840a986a703ba0d041d98373002201a42f541538cf2191409ec2550681012614c82b4807b00f4024802f0133038c32340498fda00f6024802f0122005401e80bd03ba19f405b86468093024400a803d017a1a9c0ee80b70e5500f604c8019001a00f40248157024303c409340998122005406c867f0132048205ac34f032902660ee806900220db410d802f0d5e0d043a14091802a0364066800d027a1fcc04c80ff05ee0244251875c813304f43cc80cd001a025c159801501b20f8400c8083013e028404d812701b60bdc2fe81dd031e) (q (ReplayFast.packedGroup 6 0x64a0bbc063002105d60d7852882df03242824027804e008c274416b8a12008432a416981fa03e42be416789d600a425c415380ee054a0abc1b502ad0516107814482c703943be415f81ca0ee2056c1db04d9029e05680a682bb008c2ce414f83ba094a01fc7bb007e1c2a08cc53709da046401980090a1902c60f580b080cb053c032850c82b31bac00485a2822f045c0ba817c82af0b0c072835882ab06c402040fb89ae137c07d84e082a709fc3e8406382a6018c318415380c6054401280090ac5054603180310c39053e03780630c6600c430f8009004a15920a5c3e30e2d024e0608092828f0b0c07282d680ab037402a40af852602ba0a2c2630f7d050e0b3816c826f0b0409b413f8756159a09ec1bd05ca0e1209dc2a100ab03e402a4139818206d40a5413783da08f41284135841a088a097c1ef03da130a095c1dd016f038c05b4103835e040a094c0050549049e024849a8243048427e80dd0a19048606f80e30d21019603284d4823f1964370802f0a2104761bc851e823313b429b80290975026e018809a822700bc01880250acd010e00484bf0086161a087c0a30a3d041e37180310869040e19980e784360f1407340ff840e1da201dc065007500f601e838b074902860f280a081f706c43d540cf83aa033a077c1d90795039e0e987b081b306443c640d583b208a2068c0dd0699013e0eb804e8197023c13240c783ee0f32062c12b02bd010606081d9008102b6056870a816b1b3437282150bad02ce28b80050965028e0518112815b03bc076868a814f1c2c28280eb09e9028e14782930a0102861a48794813f021c20e409d81ba2002021c0090085026e36d850b00bb00942bf4059803a05ec00d404988860094229809b088600c40e8818f00b200243cc8049091a11a404e805d091e0b1c1898458813b0024221803100b201243cc809b03a2081c00d807b00ba209204dc09b091600c421e409b801210f40128450812b0d3c0e3409181820102046c2cb03ca080a034c009019101860878126809304bc024405d81be038c23a405980b200cc018843880b3016402e8029004a10e202cc00900b10176227802f086d016e0f2877880b311c4017843a809f07840ee86fc8097039402a403f83b600fa01cc1dd00d1006615981b8801300640048494802b08bc1e98789037a005200cc01907c2002438640198012006423b803909221e1c07a843d01c60f941cc837108ba0fb424b87b9026a004423980630fc211aa01cc00908ee117421e800909261ee401c84990f3200bc2394039832204bc004803908d600bc23980498106006c0e4805a80730b1c07183128033006400485de8033024401c8049009600640eb808c803300e404680490f3200240278787003201ec04186f70c46014607183d2809f03d40248799001201441de86f7058e038c050804e80a303d43cc800900f6020c071805d00b1012e0048519058e012c3c386f280971e6405580e3009601440f081bb001203d43b9839703161bcc37e83bd0fc201ec3c4862480a300441b8839901aa03d43c380190e2a01ec041806080970024031804b0c4900e604880090072014428d403f83c6075428c4039807e01240cf81b9012a107c00480390a36027404d8018813b0a840cf87f307c203fc3ae82b1001a04640718422813701243f9800901120f24006875d013e03fc090870a80730a840f98191033e1e6400483e105a20b040728291052e0b5c210843107ae048c08d82b1055a0ed41dd8813001a00640a0831b06161e4c171809b043204b412e80390bc1025601f8009012a147c004803f0e02075c34e80490f32012c2f1870f0df218ac1de80e3013301ec1e94095807e1ae40c880490f3200fc004851f018a178c38782c701c60c4c050862a8123002434c408d8012146a035c38307a101861e9862c80ab0b1c1f583e4807f002428d805501ce01540f180490582002402585df0f3200fc0048709009e03d400c807b00bb0f4c31340598c520f940318580809f189c0318313002206441b88399009d012e0c287f301060ba402540498012146c0248009005e197a02ac00905ee1c2a028c1d70091013e1f286948093002437d403d81ca02ba00bc0170d5a06c434f4017835e06d4352400b85f61532004c05900160f84004854a8017005c408800b0012152200bc0090a6a002c00481af0a5208043c380f5035a06bc2948549034e1ff414f82890c81002e02c80910fe61e64004818f07c2005c05e80cb018e002c0668379009200f4269853f089a112c2a9855909c200dc0e887c30eba0fcc1a0822f023a0ea405580a30eb61fa43b2805d01a2013a01ec091002e0124004806100790126041811f003100f600b80cd00160024048879906f201441d4818f007a0b1c26d87e90a89005e04880170036020c03d801d01fe1fcc3cc800907c20bdc035805509a614fc226844b0aa615642708037011a0744007875d045e0d042a883a904361d6c1e2804d01620174024855a80ab0bdc0358091002e006c04187990012018402a406b8482024202ac0510752063c26d82c7012900f61bc818f0a4e14ec29c84d9058e20a41d48340802f00241f0854b0402024417b81b9001a005c07f80f100d5005e04880090392018400b808300a9005e004820105ee0de402883b107d20ea404881e70f32) (ReplayFast.packedGroup 6 0x2243664083838a07240a9407b8a3209fc03b8187014a177403d808307a61892063c0bf0a69031601585a28183030401e4041804615dc14a8040817f008c2c8408582f205b201cc08502ca00e205ec0eb01da13e205bc697015f03e402b409183ee0b1c07c8090811b023437982c701f203640a5408d84020d4c0464091902e1c5a046c2c7018d02260d786d680cb01bc1f6876f00c9015e163805701a101f6018817c80af0a24173404f836a02fa01cc07100ad00760278039003a1462033c53f0046166a032c1d90311016e06e813a80a705742a0404d8dfa09ac37f40498dde00ac01884c4802b0054013c027022500760eb81ca8023036c16e4007803a001c01680110092080a00ec0110a69001e0268007003a080a026c0110d4e001c0b0801104060124026803900b603a403286750ce20a4c02985be80cb05841038823003601ec395879901d2077c074829300a616dc03380ab0b05016e103853b09d214dc14988230036136403d80d50999013600886fa8093002436d40078022001c293804d0022001c34f820303ca03fc11281e70c5a002436a80e9040e006c03d86f303ba0122026c011000e1a7c10180090daa149c0748713009a00b4330404d83c2081c4118799003618b431a807b00930e3c2f2401d82c2081c00e40118022080c0268048803b006c02d801c809300243474011809200bc024803101120124101806500fa058400482070036007402d86e90012017c0eb834101220ecc1b980af0021016e02d8145011900460048010815f075c033879a8123002405e85b48113080c00480890f320632044c04900fa080c0188009040e006c03d82188093080c00480490066142a024c20300921e64275404980ca058410180090a3602bc02484ef02721392024c7e302c20124004820700361e5c084801d0112011c05b81390122153a05bc1d100921444287850d036a0d0410d83c501621bbc0c080ee815f058405787c9016d02be0e880090a22143c0da80e70681024602d823304420236154823903550196003820300ca02340c9406580fa080c004800700ca02bc0e880910062081c00d807b0f32002436c861907a6174a048c007040602bc0e880090a0e0bac2978379012102be004851700621b2203ec20307fa031403e8203015e034c01981611046002408f40d383a2065c10d83c5006600bc0da81d1001209c428740af80fa02bc10140c580fa080c0048033005e1412057c007011b00cc004802f0a0d01f61018823032501b60da809080cb038c06e850680bf06d43744051804615da020c59300a6157201dc0230b2d007e17984c4800f00ec103801b00f60144032800705d601040f281e7011a03fc112806d003e00b409f84f90a761464266805f018203742cc80ae803f007c346406d89d2195432e860703ba0482020c19f00fa01b401684f90a76046428c8205008101b634686e10a121b7436580e300da07fa03ec6450cea19c432a81550cb9019601d8051000e064c017803305d6047c279850503a21e141d4875b00ca079c04684d50a1e01f42644065800e064c01780510066141427982eb023e07443c283a90eb606cc01d8207003601ec08c81d30f4e0e3428783fd01790146004803b800e00ec17780148077001c0c982ef004f00a40324015804e0192003c203041e081c17588230f32006c00e807b01ea001c00a868d09f2172c34b860d0d56037c0ee83d2802b081c00d807b0f32208c0cf801f027a03a400a81dd0c6e0304095806303fd005631286ff002a177200fc6cb0a12186c36f85d503ba0142003c2eb0406083c103801b00f61e644118013003e001c01d804d806213ea01dc4f303421724305869303ae054401d8037045e0f4c026869101b60df41a7807704360b7200fc1af0366071c01886d0800f0bac0038031003e02de0e880910a8d007e018851a800f01241018207003a03d400d807b0f32208c1078109003e0bac0cf821903a202dc05e800701c60bb4288850f0dde02fe0ca8196800f0744003851107a61bc2003c03703a202ac0f481910526065c3b2876707620ea41d783b3017e030c0998399076a0d8c1b9877301a6066c003817703820b24062850f042605ea05ec1d10c42135414980e302a21e0a05bc4c908b6176c05b875d0179086628285d10c2e1b3c0eb8050827b146429d84f9040a04f2107c009040508161bc8518817b02f415d420385de026a095c5f10b96177426681b1025507fe0d8816b852607743c1409b8ec6026c0b584b883e700bc25c41e783ca08dc07f413f8c0e00b426c4121805a037c33983d30b7d019609f856b0066064a008c1210bb21434032801083c700c42a141df8bda18cc1e9873282d700ac285403b83a206bc01d4027804e05aa0edc75d060904f60608207003a03d406e80af027a02420e9c4c90996010426341cf835e146a0e6c1e50fad071e0cf81c6839707440e9851c838f06cc08e41bd801216920ddc7cd0a850696004857a81df09fc1bf403b81de00ec13a81870ddd068e0048578834315d4004868a833b162400486d283370cb419781a0832f06d41a0419389d6064c01280090ad9064e0c984ea832b086c1e280b0832700c432b418d89ce00c432941138226139401584ac831703dc05640ef835e03ba0c4c2150491060e004858482fb00ac25c417b843a)))) (q (q (ReplayFast.packedGroup 6 0x8240df81ef0036091a002c51b000600640ba8009000a075402882fb03760f54169401982ea06e4051829700a2008a00ac0030a8500160f480ee8007000c00280190192005200cc4e7004e00cc0b74005800600240b34003801e09ec093800303fa0cdc00280cb0f7a0114023875d0792035c15580ba800b003c00181fd066e049c13d8005036e069c15381db02fe023c03b80a4800b00142a34003801e044404b823b00050016007827b056606143de807700e2029404782fd00ee1ed41a583090aae050a001c1930006001427e8019001e0bc42a74019800a055c28e4005801e001427d82f103aa043c28f811d0075001613d800f05660a5c27d8291030a1ef417981b904ae056c217842b08660d7c0ab85248007064c0028003001e14742a7852b09fa03ac17d81ba800713ec267879901ca000c28b805502ea2022001c0e5013e1e640c881cf03f202cc25985230006135a002c1930f32003c0ea8005003214742a884bb020a14aa00cc69b0d8a069402b86a2800b0acc14b81930f32003c0ea827b00b21ecc02d801904ae108402e83ff05fa048c092811b06b6027c20d842b084e017c061811701f60e9c01b8377006a001400f405f8a2e1eac02a405d89961eac269405b8566003c06d87bd00ee0bf43da834b0fe9016627a8503095e13dc02bc77b0f0204a202ac58f004a14ca001c0370005014e2a182690a89014626782150a85013603b80f1069e05cc3de85570129012600380f100c1010616084b1019d00fe03f815e807b151c0ab84fa807703a43b54023842e10b200fc29102c5000e05580e500060fba008c02f0021006e1a2801e802315c40038572801f003c366803d000e008c3cc800f024e006c008808b00760102008c01b03a200f401187990026003c4028089007e0bd437780ff04120f0c1b583a10bae0b4c10880b50a1607341a78077002205da01fc01b007a001c0118799001e00fc020c05f0a1500fe01d8022807b008c034800f0d9900ae03f8037020201ac3ce40238046003c28540238036003c02e401b801e1b6a00bc1a7035204d43ac400f802e003c093801b011600ea00dc107002e003c011801b007a1bd4011803d007e01040db812f0056130c16380f90416034402a84c107260a7c17a83e3034e131438b81fd097900ae011802b0079010637a81d1005601b425f403f800e058437a802b097e055c260403d89f212dc05580dd031614f4003853f03f60fbc02a8395053e0e1c1fd853b036e0bd40d381fd0091008e093879901921e1c0458201077a001c0f28149017a02e413f8349035608840a2820d0499006e0188017001e049c06f80bf0192022c10083bd000e079405e80b904fe0d2403c81ab028a053a00bc0230a3600c401181070f32005c37986ff03e2006c00382f50e0a1c1c1a980b68037008c08385dd0f321bfc06f803f00820bfc1038823003602643124023802e008c01e87990192001c17a8355009207440ba854d0a960b1c07c85450e2e1dfc058404989f214e429f809d0a8100f60118017001e00f4026800705ea1e8c097802b009212bc261809d09790136079804d035e00ac2898077026212ba026c4b509ee062c298403d8046005c00784b709f2149c07b818b03ea14f400382f50a7e014c02b83530f4614e2011c017004600c4064800705ea1a9c3cc83550e5e1ca407c805706a61cc2011c017001e00c4028803d000e0bd43d1806700a60d540b4802300ae0d4c2ca403d89fe07740568295022a00f200bc00f002e041c01dc0bd0696061c3da807704fe049c3cc80a9056e011c19385570f2e02141b04017801e02f4026801700fa12dc27c85270a76062c0fa805b007501361a581870f6a020c03b827f0192208402c80a90142155c11a8142807714f4003853e802f00c40ee8093000e13fc00b827d018200ea020c00f00d2029c01f879900f61bfa006c7db0019003e00780650a35003e02081e3009a03240038799003a01040938065001e01bc0458079102901be02687990192001c0208065001e007403782f5010e03542aa84d1021214b2043c5330aa6040c269406f809a1e64064800700820194007801d06f22052032c0310081013603e8040802f1ae4357801701c1010600e804100ca1bf428c80870f32013437f822700de001c046870480df177438180ed00dd021e032810680df021c037406580820d6c05e801d031e031c0648799000e019429b85390a7e089c04840658f32001c093808b06aa037c032873302161fc42f740af8ebe0fb2032c0650e6e1aa404ec353015d019606f826b044e019404e85f4817b0c0c003830080831bec05e804101920bd439840418a6a02f402082f502b902f6063853501be01e4064800701ce16343e083b1073203e406880bd0ff101e6064800700f102f63f885ca81270144011859b0b16165c0d880928083144c03480bd008104260d7817081ff09bc2bf87990dcd03d60f781eb097903be0f784b481d707540f481af07aa1e42074c3b107ba051a037c06f068a0fb4415836f0382070a073c0870e4d03660da85a0810f17ac10a86fa80e3021c03880a4813b17bc2ee85cb03ee063c0ec809c81ab05d42a18449099d022e0db87e30115017e37380b500be0b4c10d83c503ae1b9437682690f9501e60d6810d00f1034e01480c90afd017e02f86cc8113) (q (ReplayFast.packedGroup 4 0xc005800901b2010c0e881a30682086c1e287cb04ce0132006c0090b0a002e0148025001613ac0068003000e006c29185030aa615640e8804f0032156a00dc51b03a207bc3e48545003215341a980b1078e0b1c07e87c48033000c17c800e8017002c275800d80060bdc007400b89d607bc001800f0016007428d87c900a2066410d83c504120be40dd400b8f46000e001800b00d20314001800d004a0562006c0030a91002e00185210062000c29080250339000e001802f0006003400b8069001615b200bc001001d0036006803100050036001802f0016003432980090ad100360058183001d002e01280038a3601a404d851b00d212e401484eb0006151400580030032014c28d806901ea150c11384fb052a063c0ea801702c2152c07280408017000c2a2851b00d212e400c80030a3601a407a84fb088a049c267800b001a136c117803e8017005c137800a802f05d400d84fa801b06dc1828045019a01cc00680170fb20a9c0ed401b83aa203200cc03d0a35000e00180190192005401980d28033000c3668033001e197a00ac00f0225001600786568007002400281fd000605840db812f034e0a7c2a584b909f603f402540038a361f240018051002a063c00481d501460b4c1d883a9075e086c1ee876d078a04dc2a582f30376) (ReplayFast.packedGroup 3 0x1cc2008c0030d4d003600185908017000c36d40058a6a000e002802f00060024007819280070014017800300290016005800500660024285400b80060032002c00b0971000e00182f7000a00640088009005e003c00180070062196a008c00b000a000c00c82d10022003c00580050006001c0de4019800a006400d80330012003c001800709e1006e0048003000e145200cc0050016000c00384c2800b0014018800500660014088800d801e13aa002c005005e142c0048005001607ca002c005001a0064005800901b2010c0e8818f03da12e40d1859f06820ea410d83c50f96038c163814d02d5006600580090ada))) (q (ReplayFast.packedGroup 2 0x14005800f005a0062003c017000e009a00bc005002e0014010c021003100c607180af0f1d00be07881cd069e01d411b8185010200e40b983c9065201240a0812c8007000c318402980061272013c0030e59009600187268047000c394401f80061bea00ec0030bd5006e001872e8033000c33740158006) (q (ReplayFast.packedGroup 1 0x1400e8021003e003c00380130002049c013802900161e8c026802f05f2008c133800300c600ac00a400b802200c40124007800e006a004c00d0012) (ReplayFast.packedGroup 0 0x12)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13013 : (runProg 6 (evenMask 217) (s13013,get4 s13013 0) p13013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4567 := (m.poolC true [35, 49] [32] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h68 h85 h94 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s13013 := ⟨⟨⟨⟨⟨(R u1 Z10 1),(R u101 Z1997 101),Z5078,(R Z7287 u74 74)⟩,⟨Z751,(R (R Z2482 u104 104) u108 108),(R Z6386 u82 82),(R (R Z7472 u44 44) u108 108)⟩,⟨Z1181,(R u120 (R Z2910 u104 104) 120),(R (R Z6956 u70 70) u82 82),(R (R Z7744 u98 98) u104 104)⟩,⟨Z1642,Z3447,Z7115,Z1642⟩⟩,⟨⟨(R u8 Z355 8),(R Z2219 u108 108),Z5467,Z7339⟩,⟨Z810,Z2600,(R (R Z6640 u44 44) u108 108),(R (R (R Z7532 u44 44) u82 82) u108 108)⟩,⟨(R u120 Z1236 120),(R u121 Z2945 121),(R (R Z6998 u70 70) u98 98),(R (R Z7780 u44 44) u108 108)⟩,⟨Z1786,Z3589,(R (R Z7154 u44 44) u108 108),Z1786⟩⟩,⟨⟨(R u91 Z557 91),Z2336,(R (R Z6071 u70 70) u104 104),Z7392⟩,⟨Z1002,(R u37 Z2703 37),(R Z6898 u70 70),(R Z7552 u82 82)⟩,⟨(R u91 Z1380 91),(R u121 Z3144 121),(R (R Z7015 u70 70) u104 104),(R Z7811 u104 104)⟩,⟨(R u37 Z1885 37),Z3689,(R (R (R Z7195 u44 44) u74 74) u108 108),(R u37 Z1885 37)⟩⟩,⟨⟨Z673,Z2415,(R Z6218 u74 74),(R Z7453 u104 104)⟩,⟨(R u21 Z1099 21),Z2804,(R Z6930 u70 70),(R Z7663 u104 104)⟩,⟨(R u21 Z1467 21),Z3313,(R Z7049 u74 74),(R u21 Z1467 21)⟩,⟨(R u37 Z1914 37),Z3818,(R (R Z7252 u74 74) u98 98),(R u37 Z1914 37)⟩⟩⟩,⟨⟨⟨(R u68 (R u66 Z182 66) 68),(R Z2032 u56 56),Z5138,Z7301⟩,⟨Z755,(R u121 Z2516 121),(R Z6396 u82 82),Z7482⟩,⟨Z1193,(R u121 Z2931 121),(R (R Z6974 u70 70) u104 104),(R (R (R Z7749 u44 44) u98 98) u108 108)⟩,⟨Z1649,Z3495,(R Z7134 u98 98),Z1649⟩⟩,⟨⟨(R u8 Z362 8),(R u37 Z2285 37),Z5611,(R Z7357 u98 98)⟩,⟨(R Z829 u72 72),Z2632,Z6694,(R (R Z7540 u82 82) u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u121 Z2982 121),(R (R (R Z7002 u44 44) u70 70) u108 108),(R (R (R Z7798 u44 44) u104 104) u108 108)⟩,⟨(R (R Z1815 u67 67) u97 97),Z3632,Z7163,(R (R Z1815 u67 67) u97 97)⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z2351,(R Z6084 u70 70),(R Z7405 u82 82)⟩,⟨(R u68 Z1025 68),(R u37 (R u21 Z2719 21) 37),(R (R Z6905 u70 70) u74 74),(R Z7643 u98 98)⟩,⟨(R u91 Z1388 91),Z3198,(R (R (R Z7019 u44 44) u70 70) u108 108),(R Z7815 u104 104)⟩,⟨(R u101 Z1895 101),Z3703,(R (R Z7203 u74 74) u82 82),(R u101 Z1895 101)⟩⟩,⟨⟨Z682,Z2437,Z6246,Z7458⟩,⟨Z1107,(R u120 Z2839 120),(R (R Z6938 u70 70) u104 104),(R (R Z7669 u44 44) u108 108)⟩,⟨(R u94 Z1535 94),Z3372,(R Z7072 u98 98),(R u94 Z1535 94)⟩,⟨(R u37 Z1959 37),Z3824,(R Z7259 u74 74),(R u37 Z1959 37)⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z2117,Z5154,(R Z7314 u82 82)⟩,⟨Z764,Z2554,(R Z6534 u98 98),(R Z7506 u82 82)⟩,⟨Z1201,(R u121 Z2936 121),(R Z6978 u70 70),(R (R (R Z7769 u44 44) u104 104) u108 108)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3517,(R (R (R Z7145 u44 44) u104 104) u108 108),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u8 Z369 8),(R u101 Z2304 101),Z5774,(R (R (R Z7370 u44 44) u104 104) u108 108)⟩,⟨(R Z908 u2 2),Z2645,(R Z6889 u70 70),(R (R Z7544 u82 82) u104 104)⟩,⟨Z1307,(R u121 (R u91 Z3029 91) 121),(R Z7006 u70 70),(R (R (R Z7802 u44 44) u104 104) u108 108)⟩,⟨Z1821,Z3639,(R Z7173 u74 74),Z1821⟩⟩,⟨⟨Z647,Z2378,(R Z6130 u98 98),(R Z7410 u82 82)⟩,⟨(R u21 Z1051 21),Z2753,(R (R Z6912 u70 70) u74 74),(R Z7648 u98 98)⟩,⟨(R u27 Z1399 27),Z3205,(R Z7025 u70 70),(R (R Z7825 u44 44) u108 108)⟩,⟨(R u37 Z1906 37),Z3757,(R (R Z7228 u74 74) u98 98),(R u37 Z1906 37)⟩⟩,⟨⟨(R u94 Z700 94),Z2444,Z6302,(R Z7462 u104 104)⟩,⟨(R u94 Z1136 94),(R u120 Z2892 120),(R Z6944 u70 70),Z7678⟩,⟨(R u94 Z1551 94),Z3378,Z7079,(R u94 Z1551 94)⟩,⟨(R u37 Z1969 37),Z3854,(R (R Z7268 u74 74) u104 104),(R u37 Z1969 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),(R (R (R Z2167 u74 74) u98 98) u108 108),Z5317,Z7334⟩,⟨(R u8 Z797 8),(R (R Z2591 u82 82) u98 98),(R Z6550 u98 98),(R (R (R (R Z7524 u44 44) u82 82) u98 98) u108 108)⟩,⟨Z1228,(R u121 Z2940 121),(R (R (R Z6993 u70 70) u98 98) u104 104),(R (R Z7776 u44 44) u108 108)⟩,⟨(R Z1734 u2 2),Z3524,(R Z7149 u104 104),(R Z1734 u2 2)⟩⟩,⟨⟨Z478,(R u101 Z2317 101),(R Z6042 u70 70),(R Z7374 u104 104)⟩,⟨(R u91 Z980 91),Z2656,(R (R (R Z6894 u44 44) u70 70) u108 108),(R (R (R Z7548 u44 44) u82 82) u108 108)⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z3076 u44 44),(R (R Z7011 u70 70) u104 104),(R Z7807 u104 104)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z3663,(R (R (R Z7181 u44 44) u74 74) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z2382,(R Z6186 u74 74),Z7430⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z2777 u56 56),(R (R Z6924 u70 70) u104 104),Z7655⟩,⟨(R u91 Z1429 91),Z3263,(R Z7032 u70 70),(R u91 Z1429 91)⟩,⟨(R u37 Z1910 37),Z3811,(R Z7232 u74 74),(R u37 Z1910 37)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z2455,(R (R (R Z6376 u44 44) u82 82) u108 108),(R Z7466 u104 104)⟩,⟨(R u21 Z1152 21),(R u120 Z2900 120),(R (R (R Z6951 u70 70) u82 82) u104 104),(R Z7737 u98 98)⟩,⟨(R u91 Z1592 91),Z3417,(R (R (R Z7088 u44 44) u82 82) u108 108),(R u91 Z1592 91)⟩,⟨(R u37 Z1973 37),Z3868,(R (R (R Z7272 u44 44) u74 74) u108 108),(R u37 Z1973 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u101 Z1998 101),Z5091,(R Z7293 u82 82)⟩,⟨Z752,(R (R Z2486 u104 104) u108 108),(R Z6388 u82 82),Z7474⟩,⟨Z1182,(R u120 (R Z2911 u104 104) 120),(R (R Z6957 u70 70) u82 82),(R (R Z7745 u98 98) u104 104)⟩,⟨(R u94 Z1643 94),Z3449,(R (R Z7129 u98 98) u104 104),(R u94 Z1643 94)⟩⟩,⟨⟨(R u8 Z356 8),(R Z2220 u108 108),Z5468,(R Z7353 u98 98)⟩,⟨(R Z824 u72 72),Z2623,(R (R Z6642 u44 44) u108 108),(R Z7533 u82 82)⟩,⟨(R u120 Z1240 120),(R u57 Z2948 57),(R (R Z6999 u70 70) u98 98),Z7789⟩,⟨Z1788,Z3613,(R (R Z7155 u44 44) u108 108),Z1788⟩⟩,⟨⟨Z565,Z2339,(R (R (R Z6074 u44 44) u70 70) u108 108),(R Z7402 u82 82)⟩,⟨Z1004,(R u37 (R u21 Z2710 21) 37),(R Z6899 u70 70),(R Z7554 u82 82)⟩,⟨(R u91 Z1381 91),Z3158,(R (R (R Z7016 u44 44) u70 70) u108 108),(R Z7812 u104 104)⟩,⟨(R u37 (R Z1888 u5 5) 37),Z3690,(R Z7196 u74 74),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z676,Z2421,(R Z6220 u74 74),(R (R Z7454 u44 44) u108 108)⟩,⟨(R u21 Z1101 21),(R Z2827 u56 56),(R Z6931 u70 70),(R Z7664 u104 104)⟩,⟨(R Z1470 u30 30),Z3317,(R (R Z7061 u44 44) u108 108),(R Z1470 u30 30)⟩,⟨(R u37 Z1915 37),Z3820,(R (R Z7253 u74 74) u98 98),(R u37 Z1915 37)⟩⟩⟩,⟨⟨⟨(R u68 (R u66 Z183 66) 68),Z2086,Z5141,(R Z7308 u82 82)⟩,⟨Z758,(R u121 Z2525 121),(R Z6454 u98 98),(R (R Z7502 u82 82) u98 98)⟩,⟨Z1194,(R u121 Z2932 121),(R (R (R Z6975 u44 44) u70 70) u108 108),(R (R (R Z7751 u44 44) u98 98) u108 108)⟩,⟨Z1651,Z3496,(R Z7137 u104 104),Z1651⟩⟩,⟨⟨(R u8 Z363 8),(R u37 Z2287 37),Z5711,(R Z7358 u98 98)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2639,Z6696,(R (R Z7541 u82 82) u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z3003 27) 57),(R Z7003 u70 70),(R (R (R Z7799 u44 44) u104 104) u108 108)⟩,⟨(R (R Z1817 u67 67) u97 97),Z3633,Z7167,(R (R Z1817 u67 67) u97 97)⟩⟩,⟨⟨Z628,Z2354,(R Z6094 u70 70),(R Z7406 u82 82)⟩,⟨(R u68 Z1032 68),(R u101 Z2729 101),(R (R (R Z6907 u70 70) u74 74) u98 98),(R (R Z7644 u98 98) u104 104)⟩,⟨(R u91 Z1390 91),(R u94 Z3200 94),(R (R (R Z7020 u44 44) u70 70) u108 108),(R Z7817 u104 104)⟩,⟨(R u101 Z1896 101),Z3746,(R (R (R Z7207 u74 74) u82 82) u104 104),(R u101 Z1896 101)⟩⟩,⟨⟨Z684,Z2438,(R Z6254 u98 98),Z7459⟩,⟨Z1108,(R u120 Z2886 120),(R (R (R Z6939 u44 44) u70 70) u108 108),(R (R Z7670 u44 44) u108 108)⟩,⟨(R u94 Z1548 94),Z3373,(R Z7074 u104 104),(R u94 Z1548 94)⟩,⟨(R u37 Z1960 37),Z3825,(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108),(R u37 Z1960 37)⟩⟩⟩,⟨⟨⟨Z300,Z2126,Z5158,(R Z7317 u82 82)⟩,⟨Z765,Z2557,(R (R Z6538 u98 98) u104 104),(R Z7507 u82 82)⟩,⟨Z1206,(R u121 Z2937 121),(R Z6979 u70 70),(R Z7770 u104 104)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z3519,(R Z7146 u104 104),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R u8 Z373 8),(R u101 Z2307 101),Z5776,(R Z7371 u104 104)⟩,⟨Z936,Z2647,(R (R Z6891 u70 70) u98 98),(R (R Z7545 u82 82) u104 104)⟩,⟨Z1327,(R u121 (R u91 Z3038 91) 121),(R Z7007 u70 70),(R Z7803 u104 104)⟩,⟨Z1824,Z3641,(R (R Z7174 u74 74) u82 82),Z1824⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2379,(R (R Z6142 u44 44) u108 108),(R Z7424 u98 98)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z2758,(R (R Z6915 u70 70) u74 74),(R Z7649 u98 98)⟩,⟨(R u27 Z1403 27),Z3219,(R Z7029 u70 70),(R (R Z7830 u44 44) u108 108)⟩,⟨(R u37 Z1907 37),Z3773,(R Z7229 u74 74),(R u37 Z1907 37)⟩⟩,⟨⟨Z701,Z2445,(R Z6310 u98 98),(R Z7463 u104 104)⟩,⟨(R (R (R Z1144 u70 70) u82 82) u85 85),(R u120 Z2894 120),(R (R Z6947 u70 70) u82 82),(R (R Z7733 u98 98) u104 104)⟩,⟨(R u94 Z1552 94),Z3380,Z7080,(R u94 Z1552 94)⟩,⟨(R u37 Z1970 37),Z3861,(R (R Z7269 u74 74) u104 104),(R u37 Z1970 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R (R (R Z2169 u74 74) u98 98) u108 108),Z5376,(R Z7335 u104 104)⟩,⟨Z804,(R (R Z2592 u82 82) u98 98),(R (R (R Z6602 u44 44) u104 104) u108 108),(R (R Z7525 u82 82) u98 98)⟩,⟨(R u120 Z1231 120),(R u121 Z2942 121),(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108),(R (R Z7777 u44 44) u108 108)⟩,⟨(R Z1735 u2 2),Z3525,(R Z7150 u104 104),(R Z1735 u2 2)⟩⟩,⟨⟨(R Z481 u2 2),Z2329,(R Z6054 u70 70),(R (R Z7379 u44 44) u108 108)⟩,⟨(R (R Z985 u67 67) u81 81),Z2662,(R Z6895 u70 70),(R (R (R Z7549 u44 44) u82 82) u108 108)⟩,⟨(R u27 Z1377 27),(R Z3102 u108 108),(R (R Z7012 u70 70) u104 104),(R Z7808 u104 104)⟩,⟨(R u37 Z1875 37),Z3665,(R Z7182 u74 74),(R u37 Z1875 37)⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z2385,(R Z6188 u74 74),Z7432⟩,⟨Z1095,Z2778,(R (R (R Z6925 u44 44) u70 70) u108 108),(R (R (R Z7660 u44 44) u104 104) u108 108)⟩,⟨(R u91 Z1430 91),Z3264,(R Z7036 u70 70),(R u91 Z1430 91)⟩,⟨(R u37 Z1911 37),Z3813,(R Z7234 u74 74),(R u37 Z1911 37)⟩⟩,⟨⟨Z724,Z2465,(R Z6378 u82 82),(R (R Z7468 u44 44) u108 108)⟩,⟨(R u21 Z1163 21),(R u120 Z2903 120),(R (R (R (R Z6952 u44 44) u70 70) u82 82) u108 108),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108)⟩,⟨(R u91 Z1596 91),Z3441,(R Z7089 u82 82),(R u91 Z1596 91)⟩,⟨(R u37 Z1974 37),Z3875,(R (R (R Z7273 u44 44) u74 74) u108 108),(R u37 Z1974 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R u101 Z1999 101),Z5095,(R Z7299 u104 104)⟩,⟨Z753,(R (R Z2487 u104 104) u108 108),(R Z6390 u82 82),Z7477⟩,⟨Z1183,(R u57 Z2929 57),(R (R Z6972 u70 70) u98 98),(R (R Z7746 u98 98) u104 104)⟩,⟨(R u94 Z1646 94),Z3488,(R (R (R Z7130 u44 44) u98 98) u108 108),(R u94 Z1646 94)⟩⟩,⟨⟨(R u8 Z357 8),Z2276,Z5470,(R (R Z7354 u98 98) u104 104)⟩,⟨(R Z827 u72 72),Z2626,Z6674,(R Z7535 u82 82)⟩,⟨(R u120 Z1242 120),(R u57 Z2953 57),(R (R Z7000 u70 70) u98 98),Z7791⟩,⟨(R (R Z1813 u67 67) u97 97),Z3616,(R (R Z7156 u44 44) u108 108),(R (R Z1813 u67 67) u97 97)⟩⟩,⟨⟨(R u68 Z596 68),Z2342,(R (R (R Z6076 u44 44) u70 70) u108 108),(R (R Z7403 u82 82) u104 104)⟩,⟨(R Z1014 u4 4),(R u37 Z2714 37),(R Z6900 u70 70),(R Z7555 u82 82)⟩,⟨(R u91 Z1384 91),Z3172,(R (R (R Z7017 u44 44) u70 70) u108 108),(R Z7813 u104 104)⟩,⟨(R u101 Z1889 101),Z3691,(R Z7199 u74 74),(R u101 Z1889 101)⟩⟩,⟨⟨Z678,Z2432,(R Z6238 u82 82),Z7455⟩,⟨(R u21 Z1102 21),(R Z2829 u56 56),(R Z6934 u70 70),(R (R Z7667 u44 44) u108 108)⟩,⟨(R u94 Z1476 94),Z3325,Z7062,(R u94 Z1476 94)⟩,⟨(R u101 Z1939 101),Z3822,(R (R Z7257 u74 74) u104 104),(R u101 Z1939 101)⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z192 u67 67) 68) u72 72),(R u121 Z2093 121),Z5150,(R (R Z7312 u82 82) u104 104)⟩,⟨Z759,Z2541,Z6474,(R (R Z7504 u82 82) u104 104)⟩,⟨(R Z1196 u85 85),(R u121 Z2933 121),(R Z6976 u70 70),(R (R (R Z7752 u44 44) u98 98) u108 108)⟩,⟨Z1652,Z3510,(R (R Z7138 u44 44) u108 108),Z1652⟩⟩,⟨⟨(R u8 Z367 8),(R u37 Z2290 37),Z5755,(R Z7362 u104 104)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2641,(R Z6886 u70 70),(R (R Z7542 u82 82) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u57 (R u27 Z3014 27) 57),(R Z7004 u70 70),(R (R (R Z7800 u44 44) u104 104) u108 108)⟩,⟨Z1818,Z3635,Z7168,Z1818⟩⟩,⟨⟨(R Z640 u5 5),Z2376,(R Z6096 u70 70),(R Z7407 u82 82)⟩,⟨(R u68 Z1034 68),(R u101 Z2732 101),(R (R (R Z6909 u70 70) u74 74) u104 104),(R (R (R Z7645 u44 44) u98 98) u108 108)⟩,⟨(R u91 Z1393 91),(R u94 Z3203 94),(R (R (R Z7021 u44 44) u70 70) u108 108),(R (R Z7820 u44 44) u108 108)⟩,⟨(R u101 Z1901 101),Z3754,(R (R (R (R Z7208 u44 44) u74 74) u82 82) u108 108),(R u101 Z1901 101)⟩⟩,⟨⟨Z686,Z2439,Z6278,Z7460⟩,⟨Z1111,(R u120 Z2887 120),(R Z6940 u70 70),(R (R Z7671 u44 44) u108 108)⟩,⟨(R u94 Z1549 94),Z3375,(R (R Z7075 u44 44) u108 108),(R u94 Z1549 94)⟩,⟨(R u37 Z1961 37),Z3830,(R (R Z7266 u74 74) u104 104),(R u37 Z1961 37)⟩⟩⟩,⟨⟨⟨(R Z326 u5 5),Z2135,Z5176,(R Z7318 u82 82)⟩,⟨Z773,Z2560,(R (R (R Z6544 u44 44) u98 98) u108 108),(R (R Z7522 u82 82) u98 98)⟩,⟨(R u8 Z1207 8),(R u121 Z2938 121),(R Z6980 u70 70),(R Z7771 u104 104)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z3521,(R Z7147 u104 104),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨(R u8 (R Z374 u4 4) 8),(R u101 Z2310 101),Z5780,(R Z7372 u104 104)⟩,⟨(R u27 Z941 27),Z2649,(R Z6892 u70 70),(R (R (R Z7546 u44 44) u82 82) u108 108)⟩,⟨(R Z1330 u30 30),(R u121 (R u91 Z3040 91) 121),(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108),(R Z7804 u104 104)⟩,⟨Z1830,Z3642,(R Z7176 u74 74),Z1830⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2380,(R (R Z6178 u74 74) u82 82),(R Z7426 u104 104)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z2774 u56 56),(R Z6920 u70 70),(R Z7652 u104 104)⟩,⟨(R u91 Z1423 91),Z3257,(R Z7030 u70 70),(R (R Z7831 u44 44) u108 108)⟩,⟨(R u37 Z1908 37),Z3799,(R (R Z7230 u74 74) u104 104),(R u37 Z1908 37)⟩⟩,⟨⟨(R u94 Z707 94),Z2449,(R Z6354 u82 82),(R Z7464 u104 104)⟩,⟨Z1148,(R u120 Z2896 120),(R (R (R Z6949 u70 70) u82 82) u98 98),(R (R (R Z7734 u44 44) u98 98) u108 108)⟩,⟨(R u27 Z1558 27),Z3382,(R (R Z7085 u82 82) u98 98),(R u27 Z1558 27)⟩,⟨(R u37 Z1971 37),Z3862,(R (R Z7270 u74 74) u104 104),(R u37 Z1971 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z2181,Z5377,(R (R Z7336 u44 44) u108 108)⟩,⟨Z807,(R (R Z2593 u82 82) u98 98),(R (R (R Z6604 u44 44) u104 104) u108 108),(R (R Z7527 u82 82) u98 98)⟩,⟨Z1232,(R u121 Z2943 121),(R (R Z6995 u70 70) u98 98),(R (R Z7778 u44 44) u108 108)⟩,⟨(R Z1737 u2 2),Z3563,(R Z7151 u104 104),(R Z1737 u2 2)⟩⟩,⟨⟨(R u91 Z544 91),Z2332,(R (R Z6062 u70 70) u98 98),(R (R Z7380 u44 44) u108 108)⟩,⟨Z989,(R Z2670 u56 56),(R Z6896 u70 70),(R (R (R Z7550 u44 44) u82 82) u108 108)⟩,⟨(R u91 Z1378 91),(R Z3103 u108 108),(R (R Z7013 u70 70) u104 104),(R Z7809 u104 104)⟩,⟨(R u37 Z1876 37),Z3666,(R (R Z7188 u74 74) u82 82),(R u37 Z1876 37)⟩⟩,⟨⟨Z671,Z2394,(R (R Z6194 u74 74) u98 98),(R (R Z7445 u98 98) u104 104)⟩,⟨(R u21 Z1096 21),(R u120 Z2781 120),(R Z6927 u70 70),(R Z7661 u104 104)⟩,⟨Z1447,Z3268,(R (R Z7045 u74 74) u104 104),Z1447⟩,⟨(R u37 Z1912 37),Z3816,(R (R (R Z7249 u74 74) u98 98) u104 104),(R u37 Z1912 37)⟩⟩,⟨⟨Z728,Z2471,(R Z6382 u82 82),(R (R Z7470 u44 44) u108 108)⟩,⟨(R u21 Z1164 21),(R u120 (R Z2906 u104 104) 120),(R (R Z6953 u70 70) u82 82),(R (R Z7742 u98 98) u104 104)⟩,⟨Z1631,Z3445,(R Z7110 u104 104),Z1631⟩,⟨(R u101 Z1995 101),Z3881,(R (R (R Z7275 u44 44) u74 74) u108 108),(R u101 Z1995 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R u101 Z2000 101),Z5105,(R (R Z7300 u44 44) u108 108)⟩,⟨Z754,Z2511,(R Z6394 u82 82),Z7478⟩,⟨Z1184,(R u121 Z2930 121),(R Z6973 u70 70),(R (R Z7747 u98 98) u104 104)⟩,⟨(R u94 Z1648 94),Z3491,(R Z7133 u98 98),(R u94 Z1648 94)⟩⟩,⟨⟨(R u8 Z361 8),(R u37 Z2278 37),Z5545,(R (R (R Z7355 u44 44) u98 98) u108 108)⟩,⟨(R Z828 u72 72),Z2630,Z6676,(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108)⟩,⟨(R Z1248 u72 72),(R u121 Z2975 121),(R (R Z7001 u70 70) u104 104),(R (R (R Z7797 u44 44) u104 104) u108 108)⟩,⟨(R (R Z1814 u67 67) u97 97),Z3617,Z7159,(R (R Z1814 u67 67) u97 97)⟩⟩,⟨⟨(R u68 Z608 68),Z2350,(R Z6082 u70 70),(R (R (R Z7404 u44 44) u82 82) u108 108)⟩,⟨(R u68 Z1021 68),(R u37 (R u21 Z2716 21) 37),(R (R (R Z6903 u70 70) u74 74) u82 82),(R Z7562 u82 82)⟩,⟨(R u91 Z1385 91),(R u94 Z3194 94),(R (R (R Z7018 u44 44) u70 70) u108 108),(R Z7814 u104 104)⟩,⟨(R u101 Z1891 101),Z3694,(R Z7200 u74 74),(R u101 Z1891 101)⟩⟩,⟨⟨Z680,Z2435,(R Z6240 u82 82),Z7456⟩,⟨(R u21 Z1105 21),(R Z2830 u56 56),(R (R Z6936 u70 70) u98 98),(R (R Z7668 u44 44) u108 108)⟩,⟨(R Z1499 u85 85),Z3326,Z7070,(R Z1499 u85 85)⟩,⟨Z1958,Z3823,(R (R (R Z7258 u44 44) u74 74) u108 108),Z1958⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),(R u121 Z2102 121),Z5151,(R (R (R Z7313 u44 44) u82 82) u108 108)⟩,⟨Z760,Z2553,Z6486,(R (R (R Z7505 u44 44) u82 82) u108 108)⟩,⟨(R Z1200 u85 85),(R u121 Z2934 121),(R Z6977 u70 70),(R Z7759 u98 98)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3512,Z7143,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u8 Z368 8),(R u37 Z2291 37),Z5768,(R (R Z7363 u44 44) u108 108)⟩,⟨(R Z906 u2 2),Z2642,(R (R Z6887 u70 70) u82 82),(R (R Z7543 u82 82) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u57 (R u27 Z3015 27) 57),(R Z7005 u70 70),(R (R (R Z7801 u44 44) u104 104) u108 108)⟩,⟨Z1819,Z3637,Z7169,Z1819⟩⟩,⟨⟨(R Z643 u5 5),Z2377,Z6110,(R Z7409 u82 82)⟩,⟨(R u68 Z1035 68),(R u101 Z2734 101),(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108),(R Z7647 u98 98)⟩,⟨(R u27 Z1396 27),(R u94 Z3204 94),(R Z7023 u70 70),(R (R Z7824 u44 44) u108 108)⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3756,(R (R Z7212 u74 74) u82 82),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩⟩,⟨⟨Z689,Z2443,Z6280,(R (R (R Z7461 u44 44) u104 104) u108 108)⟩,⟨Z1114,(R u120 Z2889 120),(R Z6942 u70 70),(R (R Z7672 u44 44) u108 108)⟩,⟨(R u94 Z1550 94),Z3376,Z7078,(R u94 Z1550 94)⟩,⟨(R u37 Z1962 37),Z3835,(R (R Z7267 u74 74) u104 104),(R u37 Z1962 37)⟩⟩⟩,⟨⟨⟨Z346,(R (R (R Z2165 u74 74) u98 98) u108 108),Z5177,(R Z7333 u98 98)⟩,⟨Z777,(R (R Z2590 u82 82) u98 98),(R Z6546 u98 98),(R (R (R Z7523 u82 82) u98 98) u104 104)⟩,⟨(R u8 Z1209 8),(R u121 Z2939 121),(R (R Z6992 u70 70) u98 98),(R Z7774 u104 104)⟩,⟨Z1726,Z3522,(R Z7148 u104 104),Z1726⟩⟩,⟨⟨(R u1 Z411 1),(R u101 Z2311 101),(R Z6030 u70 70),(R Z7373 u104 104)⟩,⟨(R u91 Z971 91),Z2651,(R (R Z6893 u70 70) u104 104),(R (R (R Z7547 u44 44) u82 82) u108 108)⟩,⟨(R u94 Z1346 94),(R u121 (R u91 Z3041 91) 121),(R (R Z7010 u70 70) u104 104),(R Z7806 u104 104)⟩,⟨(R u68 Z1854 68),Z3661,(R (R Z7180 u74 74) u104 104),(R u68 Z1854 68)⟩⟩,⟨⟨(R Z668 u69 69),Z2381,(R (R Z6180 u74 74) u82 82),(R (R Z7427 u44 44) u108 108)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z2776 u56 56),(R (R Z6922 u70 70) u98 98),(R (R Z7653 u44 44) u108 108)⟩,⟨(R u91 Z1426 91),Z3262,(R Z7031 u70 70),Z7838⟩,⟨(R u37 Z1909 37),Z3810,(R (R (R Z7231 u44 44) u74 74) u108 108),(R u37 Z1909 37)⟩⟩,⟨⟨(R u94 Z713 94),Z2451,(R (R Z6362 u82 82) u98 98),(R Z7465 u104 104)⟩,⟨(R u21 Z1151 21),(R u120 Z2898 120),(R (R Z6950 u70 70) u82 82),(R Z7736 u98 98)⟩,⟨(R u27 Z1564 27),Z3395,(R (R Z7087 u82 82) u104 104),(R u27 Z1564 27)⟩,⟨(R u37 Z1972 37),Z3866,(R (R Z7271 u74 74) u104 104),(R u37 Z1972 37)⟩⟩⟩,⟨⟨⟨(R (R Z350 u69 69) u72 72),Z2207,Z5379,Z7337⟩,⟨Z809,Z2594,(R (R Z6638 u44 44) u108 108),(R (R Z7531 u82 82) u104 104)⟩,⟨(R u120 Z1234 120),(R u121 Z2944 121),(R (R Z6997 u70 70) u98 98),(R (R Z7779 u44 44) u108 108)⟩,⟨Z1765,Z3574,(R (R Z7152 u44 44) u108 108),Z1765⟩⟩,⟨⟨(R u91 Z548 91),Z2333,(R (R Z6069 u70 70) u104 104),(R (R Z7381 u44 44) u108 108)⟩,⟨Z993,Z2697,(R Z6897 u70 70),(R (R (R Z7551 u44 44) u82 82) u108 108)⟩,⟨(R u91 Z1379 91),(R u57 Z3112 57),(R (R Z7014 u70 70) u104 104),(R Z7810 u104 104)⟩,⟨(R u37 Z1879 37),Z3670,(R (R Z7194 u74 74) u104 104),(R u37 Z1879 37)⟩⟩,⟨⟨Z672,Z2406,(R (R Z6202 u74 74) u104 104),(R (R (R Z7446 u44 44) u98 98) u108 108)⟩,⟨(R u21 Z1098 21),(R u120 Z2790 120),(R Z6928 u70 70),(R Z7662 u104 104)⟩,⟨(R u21 Z1461 21),Z3283,(R (R (R Z7046 u44 44) u74 74) u108 108),(R u21 Z1461 21)⟩,⟨(R u37 Z1913 37),Z3817,(R (R (R (R Z7250 u44 44) u74 74) u98 98) u108 108),(R u37 Z1913 37)⟩⟩,⟨⟨Z739,Z2477,(R Z6384 u82 82),(R (R Z7471 u44 44) u108 108)⟩,⟨Z1180,(R u120 (R Z2909 u104 104) 120),(R (R Z6955 u70 70) u82 82),(R (R Z7743 u98 98) u104 104)⟩,⟨Z1640,Z3446,(R (R Z7111 u44 44) u108 108),Z1640⟩,⟨(R u101 Z1996 101),Z4567,(R (R (R Z7276 u44 44) u74 74) u108 108),(R u101 Z1996 101)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13013 ok13013)
