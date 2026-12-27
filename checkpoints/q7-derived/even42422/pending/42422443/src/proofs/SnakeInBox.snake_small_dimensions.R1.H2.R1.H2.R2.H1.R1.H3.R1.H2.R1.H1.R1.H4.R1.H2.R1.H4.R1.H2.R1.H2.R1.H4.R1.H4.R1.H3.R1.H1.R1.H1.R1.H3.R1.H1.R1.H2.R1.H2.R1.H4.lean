import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s18722 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577331248) (lf 57349) (lf 57349)) (node (lf 1859747) (lf 8560081968405024210970) (lf 1859747) (lf 1859747)) (lf 14430134419) (lf 141304358969537)) (node (node (lf 9887652997285959254020) (lf 8117261021547782684680) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11879702671) (lf 127550328799268) (lf 11879702671) (lf 11879702671)) (lf 9371954918371161129118) (lf 3375433)) (node (node (lf 14429642899) (lf 6936669403027247153164) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 1153049056546455632) (lf 12416524441) (lf 12416524441)) (lf 136904835670185) (lf 7379472332187444281368)) (node (node (lf 103914386186389) (lf 8781442890692871716878) (lf 103914386186389) (lf 103914386186389)) (lf 55531042054213) (lf 16980549845) (lf 9298167936022699835476))) (node (node (node (lf 1335443) (lf 974928) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 8560289133987883630618) (lf 22542605918217) (lf 22542605918217)) (lf 1098999269653250196) (lf 3195149)) (node (node (lf 11879440525) (lf 846751500763168776) (lf 11879440525) (lf 11879440525)) (node (lf 11879702701) (lf 8117450194722365145136) (lf 11879702701) (lf 11879702701)) (lf 141302345490593) (lf 3244381)) (node (node (lf 6789122479188201341064) (lf 1071933684510392332) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 35738221977645) (lf 1024101) (lf 9297933718055750565916)) (node (node (lf 8117414155484147122316) (lf 8781695092272004923406) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 126457663258758) (lf 141303956283577) (lf 1044933528968298504))) (node (node (node (lf 10000375941) (lf 5903588682303826657288) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 8117414157129253093408) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14967070931) (lf 3375385)) (node (node (lf 1812127763) (lf 8781496930589865377800) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 107764756545596) (lf 31339638464533) (lf 31339638464533)) (lf 6778560549) (lf 3252619)) (node (node (lf 120409073901723) (lf 1071933684510752780) (lf 120409073901723) (lf 120409073901723)) (lf 8523341883) (lf 9372022478413690945710) (lf 8412471989217083588638)) (node (node (lf 87421577519247) (lf 792714903646765076) (lf 87421577519247) (lf 87421577519247)) (lf 876623) (lf 8658067549) (lf 12013649934))) (node (node (node (lf 40134926082057) (lf 8117206978352254140424) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538124849165) (lf 8781650066171335786528) (lf 33538124849165) (lf 33538124849165)) (lf 9298167940976811344076) (lf 3359031)) (node (node (lf 117108257235091) (lf 9445723832432693313544) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564823) (lf 130855037943876) (lf 1564823) (lf 1564823)) (lf 9076870068535266394278) (lf 1008911876090257472)) (node (node (lf 51131384569883) (lf 8559982882616152113166) (lf 51131384569883) (lf 51131384569883)) (lf 70922862469153) (lf 2007219) (lf 7379508373079091216430)) (node (node (lf 10625756950164884652056) (lf 8781695095570539806740) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 6376005711) (lf 115457138711704186634747966) (lf 12013748250)))) (node (node (node (node (lf 155655) (lf 12617441340) (lf 155655) (lf 155655)) (node (lf 88255274414894044227608610) (lf 8560172040397571784730) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 51132995510293) (lf 1157564759124213952)) (node (node (lf 13758734477) (lf 9445426594857286320136) (lf 13758734477) (lf 13758734477)) (node (lf 131403519221903) (lf 15570108452) (lf 131403519221903) (lf 131403519221903)) (lf 53332690051105) (lf 3195211)) (node (node (lf 7895918115861830975622) (lf 6936696424625011425292) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 140752253354076) (lf 1531963) (lf 1531963)) (lf 1117020815994978472) (lf 9297996766251510611992)) (node (node (lf 121508719730843) (lf 8560172033800502018062) (lf 121508719730843) (lf 121508719730843)) (lf 125908377215173) (lf 16443416757) (lf 806222407751811080))) (node (node (node (lf 1409359877) (lf 127555362160720) (lf 1409359877) (lf 1409359877)) (node (lf 31338833158153) (lf 87966299226144) (lf 31338833158153) (lf 31338833158153)) (lf 14967038103) (lf 3326221)) (node (node (lf 10805682313) (lf 6936768480020026228744) (lf 10805682313) (lf 10805682313)) (node (lf 12953460909) (lf 11811815472) (lf 12953460909) (lf 12953460909)) (lf 140752589668512) (lf 3162463)) (node (node (lf 828750302635278472) (lf 8191147079233580695564) (lf 828750302635278472) (lf 828750302635278472)) (lf 95509714830349899516968988) (lf 1957999) (lf 9150422815860589019164)) (node (node (lf 52229017165851) (lf 720657306655916052) (lf 52229017165851) (lf 52229017165851)) (lf 57729796874309) (lf 8523833435) (lf 1071931486091722760))) (node (node (node (lf 1105927) (lf 76974940848136) (lf 1105927) (lf 1105927)) (node (lf 15772115119) (lf 10738073632) (lf 15772115119) (lf 15772115119)) (lf 16846119067) (lf 3326235)) (node (node (lf 14161191059) (lf 9127460872) (lf 14161191059) (lf 14161191059)) (node (lf 1098981675520925874) (lf 127555966140476) (lf 1098981675520925874) (lf 1098981675520925874)) (lf 127558718603460) (lf 3506553)) (node (node (lf 981886983818403986) (lf 140746884644876) (lf 981886983818403986) (lf 981886983818403986)) (lf 17114341567) (lf 909361) (lf 8412616104405159706654)) (node (node (lf 122606218043535) (lf 882786896194338836) (lf 122606218043535) (lf 122606218043535)) (lf 12175328519692063621130) (lf 8389369917) (lf 882803943187972116))) (node (node (node (lf 9740205152083657170950) (lf 9445372551661757775880) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12685025453) (lf 882802288551657508) (lf 12685025453) (lf 12685025453)) (lf 9298154428528259072156) (lf 3522875)) (node (node (lf 6641530511650192507012) (lf 639588115316588556) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1515577) (lf 9445777908613570691140) (lf 1515577) (lf 1515577)) (lf 7047258185) (lf 7379400274593406222360)) (node (node (lf 33537319477261) (lf 846754799298052110) (lf 33537319477261) (lf 33537319477261)) (lf 141300197744801) (lf 2056403) (lf 9297996781644673400884)) (node (node (lf 10805829789) (lf 8117288053041151606810) (lf 10805829789) (lf 10805829789)) (lf 6375989263) (lf 141304358887615) (lf 12013797408)))) (node (node (node (node (lf 548883) (lf 107764152664132) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 1071941381092147226) (lf 3154452519) (lf 3154452519)) (lf 134705007206597) (lf 3195139)) (node (node (lf 9961448981879698046982) (lf 720650712538939400) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 16040583343) (lf 1044957166320730148) (lf 16040583343) (lf 16040583343)) (lf 70925010313297) (lf 3211601)) (node (node (lf 31338296188949) (lf 8560009903114404757516) (lf 31338296188949) (lf 31338296188949)) (node (lf 16845873339) (lf 140753058660456) (lf 16845873339) (lf 16845873339)) (lf 16040943843) (lf 8264852999531353325596)) (node (node (lf 103914654638221) (lf 120955809267726) (lf 103914654638221) (lf 103914654638221)) (lf 954875284611965060) (lf 974935) (lf 806241099449761800))) (node (node (node (lf 2483134469) (lf 15972810803) (lf 2483134469) (lf 2483134469)) (node (lf 89464347826477860678582280) (lf 1071944679626670112) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 6241869851) (lf 3260687)) (node (node (lf 87970460827784) (lf 8191147077034557440008) (lf 87970460827784) (lf 87970460827784)) (node (lf 417827) (lf 120958090969136) (lf 417827) (lf 417827)) (lf 15369789603) (lf 3440993)) (node (node (lf 85231410240267290920763402) (lf 8117414146134136815628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 9298023808194401697948) (lf 110621361574202983892762670) (lf 8412616103305648078876)) (node (node (lf 17044242358287) (lf 882786895388770324) (lf 17044242358287) (lf 17044242358287)) (lf 1477237857751474244) (lf 16980599019) (lf 1071933685114978316))) (node (node (node (lf 1543626759) (lf 8781280757807751200776) (lf 1543626759) (lf 1543626759)) (node (lf 128655344107682) (lf 1153009474127659040) (lf 128655344107682) (lf 128655344107682)) (lf 12839366271999406669852) (lf 3326241)) (node (node (lf 1220629) (lf 120955406614536) (lf 1220629) (lf 1220629)) (node (lf 1515699) (lf 990899676335702084) (lf 1515699) (lf 1515699)) (lf 1892455) (lf 3441023)) (node (node (lf 18143888236557) (lf 8781650055176219508748) (lf 18143888236557) (lf 18143888236557)) (lf 17114325167) (lf 860209) (lf 7379481348182792060968)) (node (node (lf 8191210140627843104910) (lf 990873288056635412) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 1794255) (lf 141304224719037) (lf 1044933529773604884))) (node (node (node (lf 7379454317793297612932) (lf 666607517010395144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 103365905588364) (lf 12616957988) (lf 103365905588364) (lf 103365905588364)) (lf 105784551419033653416149022) (lf 3440961)) (node (node (lf 7822230220957683957892) (lf 5682263784414951669772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362543145) (lf 15972810832) (lf 4362543145) (lf 4362543145)) (lf 7047028777) (lf 6641539518842936737816)) (node (node (lf 51129237020685) (lf 999877188910350350) (lf 51129237020685) (lf 51129237020685)) (lf 141300197728433) (lf 1728691) (lf 9150620987438333214772)) (node (node (lf 106113677893785) (lf 990876586591158298) (lf 106113677893785) (lf 106113677893785)) (lf 1695887) (lf 9445881521099734106302) (lf 1466404)))) (node (node (node (node (lf 1204357) (lf 1044942877702815812) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 127553684439066) (lf 15503581351) (lf 15503581351)) (lf 1098999269653364932) (lf 3211529)) (node (node (lf 10671480967) (lf 8560009900915381501960) (lf 10671480967) (lf 10671480967)) (node (lf 1450033) (lf 103365904662576) (lf 1450033) (lf 1450033)) (lf 12987084341976450695248) (lf 3424599)) (node (node (lf 84122774184073) (lf 76971182948364) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029082) (lf 8781695135152958406748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2056427) (lf 9150341751067296202780)) (node (node (lf 121506572181645) (lf 8560280120191559106574) (lf 121506572181645) (lf 121506572181645)) (lf 15503909065) (lf 2023639) (lf 12013600776))) (node (node (node (lf 4630814725) (lf 1071977665580089436) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 96767761055776) (lf 128105521160329) (lf 128105521160329)) (lf 14967087323) (lf 3195157)) (node (node (lf 96767761809544) (lf 103363220307976) (lf 96767761809544) (lf 96767761809544)) (node (lf 1466531) (lf 140749300564016) (lf 1466531) (lf 1466531)) (lf 1876069) (lf 3309933)) (node (node (lf 85232590957989897410068490) (lf 8560172032700990390284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 4362592315) (lf 1144045712696983726) (lf 9150611967044938924060)) (node (node (lf 88521357615255) (lf 999880487445233684) (lf 88521357615255) (lf 88521357615255)) (lf 15638012041) (lf 16846119099) (lf 135799215783950))) (node (node (node (lf 1171591) (lf 6493893499862860808200) (lf 1171591) (lf 1171591)) (node (lf 3288703013) (lf 130852622024736) (lf 3288703013) (lf 3288703013)) (lf 139103053766869) (lf 3375401)) (node (node (lf 83418980732527781374738436) (lf 140746616209416) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2023609) (lf 1153029265336959044) (lf 2023609) (lf 2023609)) (lf 131407277777063) (lf 1008892084880957468)) (node (node (lf 33537051025429) (lf 6493920524759159963662) (lf 33537051025429) (lf 33537051025429)) (lf 35738222010401) (lf 2023669) (lf 8412526040109193527340)) (node (node (lf 35736342749209) (lf 120956211920916) (lf 35736342749209) (lf 35736342749209)) (lf 14832738501) (lf 1153060609606779068) (lf 846775146571595802))) (node (node (node (lf 1155085) (lf 6493947543058389352456) (lf 1155085) (lf 1155085)) (node (lf 61027123585039) (lf 13153894436) (lf 61027123585039) (lf 61027123585039)) (lf 123710025162911) (lf 3227973)) (node (node (lf 10671562903) (lf 8781316788803793485836) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 1153042459476590672) (lf 12953526453) (lf 12953526453)) (lf 136904835915945) (lf 7379454317788934766616)) (node (node (lf 88521223397517) (lf 792711605111881742) (lf 88521223397517) (lf 88521223397517)) (lf 141300197630113) (lf 7852433461) (lf 9298167925027583557696)) (node (node (lf 8265006124671624773784) (lf 6936768489915630878746) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 6510223439) (lf 8658083905) (lf 130853897093156))))) (node (node (node (node (node (lf 155653) (lf 999897535378866224) (lf 155653) (lf 155653)) (node (lf 29139809902627) (lf 8117414153830718210074) (lf 29139809902627) (lf 29139809902627)) (lf 981902380739747986) (lf 1157564759124410592)) (node (node (lf 11610988677) (lf 8191047997842755108872) (lf 11610988677) (lf 11610988677)) (node (lf 16040468655) (lf 130849266335780) (lf 16040468655) (lf 16040468655)) (lf 1843297) (lf 3424585)) (node (node (lf 10671546503) (lf 8117261023746805940236) (lf 10671546503) (lf 10671546503)) (node (lf 16711622825) (lf 122060555403356) (lf 16711622825) (lf 16711622825)) (lf 1117020816129425576) (lf 8412490000317058220056)) (node (node (lf 121506572230805) (lf 103363622961166) (lf 121506572230805) (lf 121506572230805)) (lf 11953868501719538221060) (lf 16980549813) (lf 630578718045208584))) (node (node (node (lf 89070240841860) (lf 2023504) (lf 89070240841860) (lf 89070240841860)) (node (lf 57727112241161) (lf 8781650062872800903194) (lf 57727112241161) (lf 57727112241161)) (lf 1761367) (lf 3244301)) (node (node (lf 10805698697) (lf 74772159692808) (lf 10805698697) (lf 10805698697)) (node (lf 11879702697) (lf 8191237171017337569328) (lf 11879702697) (lf 11879702697)) (lf 141302345474209) (lf 3277149)) (node (node (lf 720660063086346376) (lf 6936768482219049484300) (lf 720660063086346376) (lf 720660063086346376)) (lf 95507501207548606221221916) (lf 827437) (lf 8264952078723155656732)) (node (node (lf 8117414157133615890572) (lf 9445777878926756741134) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 126458200129670) (lf 141303956185273) (lf 1044909888327450632))) (node (node (node (lf 13221601413) (lf 630578717038575624) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432255112) (lf 8560136014899087638560) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 16846151899) (lf 3162395)) (node (node (lf 5570256915) (lf 882780299124572168) (lf 5570256915) (lf 5570256915)) (node (lf 33538661720085) (lf 8560172059089269456956) (lf 33538661720085) (lf 33538661720085)) (lf 128108474425541) (lf 3424633)) (node (node (lf 837756402579759250) (lf 120955675049996) (lf 837756402579759250) (lf 837756402579759250)) (lf 4228243487) (lf 909417) (lf 6641602572536254922782)) (node (node (lf 105014032031887) (lf 96766955749396) (lf 105014032031887) (lf 105014032031887)) (lf 647179) (lf 8658067517) (lf 16577052686))) (node (node (node (lf 9740061028098481635332) (lf 8190993954647226564616) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 4094009381) (lf 8781695102167609573408) (lf 4094009381) (lf 4094009381)) (lf 8265136760400524181660) (lf 3424567)) (node (node (lf 117108257235077) (lf 8560289124092278980616) (lf 117108257235077) (lf 117108257235077)) (node (lf 2023615) (lf 140750642741316) (lf 2023615) (lf 2023615)) (lf 1908841) (lf 5829873772398985314328)) (node (node (lf 18143888187405) (lf 8781343811501069385742) (lf 18143888187405) (lf 18143888187405)) (lf 96718788228421268288241712) (lf 2056439) (lf 8412616113201252728878)) (node (node (lf 10625756967207516225564) (lf 720660605190799386) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 7449747535) (lf 115457138711704186634616894) (lf 10335739930)))) (node (node (node (node (lf 286727) (lf 16577429564) (lf 286727) (lf 286727)) (node (lf 88255274378863047984037892) (lf 10335420442) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 121510330785989) (lf 1157564758855778496)) (node (node (lf 95118293049477) (lf 720650709586149384) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745419407) (lf 15972810788) (lf 11745419407) (lf 11745419407)) (lf 70925010329681) (lf 3260747)) (node (node (lf 1253401) (lf 87970325725196) (lf 1253401) (lf 1253401)) (node (lf 11585104751533025091634) (lf 127558247841886) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 1925227) (lf 9150611964845915668504)) (node (node (lf 88521223348365) (lf 9530114062) (lf 88521223348365) (lf 88521223348365)) (lf 125907571875973) (lf 9298276040562678857908) (lf 806225706286743560))) (node (node (node (lf 2483101701) (lf 14765416540) (lf 2483101701) (lf 2483101701)) (node (lf 57727112224777) (lf 10737713184) (lf 57727112224777) (lf 57727112224777)) (lf 1108007568553951382) (lf 3162383)) (node (node (lf 11879424137) (lf 792708306576998408) (lf 11879424137) (lf 11879424137)) (node (lf 864788446912544936) (lf 990888681219424304) (lf 864788446912544936) (lf 864788446912544936)) (lf 140752589652128) (lf 3277151)) (node (node (lf 828750302635262088) (lf 8560081960708442816524) (lf 828750302635262088) (lf 828750302635262088)) (lf 139100905971885) (lf 8523735147) (lf 9297996768450533867548)) (node (node (lf 18144022421519) (lf 720657309608706068) (lf 18144022421519) (lf 18144022421519)) (lf 44535120437257) (lf 8523833403) (lf 12013633548))) (node (node (node (lf 1006706695) (lf 8117197971152999383048) (lf 1006706695) (lf 1006706695)) (node (lf 102266259734690) (lf 990879885126402080) (lf 102266259734690) (lf 102266259734690)) (lf 1810525) (lf 3178785)) (node (node (lf 10403111059) (lf 990866690986868744) (lf 10403111059) (lf 10403111059)) (node (lf 1098979476296319124) (lf 130854501072956) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1099005867797004484) (lf 3187075)) (node (node (lf 981886983952621714) (lf 8560280119092047478796) (lf 981886983952621714) (lf 981886983952621714)) (lf 12819325087) (lf 8657952849) (lf 9298059819944828796958)) (node (node (lf 122608365592719) (lf 107762072190996) (lf 122608365592719) (lf 122608365592719)) (lf 1695949) (lf 141304224768221) (lf 12013699092))) (node (node (node (lf 9740205152083657170948) (lf 5903624711100845686792) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11879686285) (lf 96762392346660) (lf 11879686285) (lf 11879686285)) (lf 9298167940976408625308) (lf 3309885)) (node (node (lf 7822122132367603810436) (lf 6493893502061884063756) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3825639465) (lf 14764703824) (lf 3825639465) (lf 3825639465)) (lf 7047258153) (lf 9297861658262689251352)) (node (node (lf 51129505521677) (lf 882783596853886990) (lf 51129505521677) (lf 51129505521677)) (lf 106115557171377) (lf 2056371) (lf 8412580087702768582708)) (node (node (lf 10805829785) (lf 882790193923653658) (lf 10805829785) (lf 10805829785)) (lf 7449731087) (lf 141304358756543) (lf 107764152565796)))) (node (node (node (node (lf 548899) (lf 13154803780) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 1153006175592775706) (lf 15503532199) (lf 15503532199)) (lf 121510330671253) (lf 3252619)) (node (node (lf 9961593097067773902854) (lf 87970057289736) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 16040452239) (lf 1071978764487606308) (lf 16040452239) (lf 16040452239)) (lf 53332555735073) (lf 3244369)) (node (node (lf 31337759285257) (lf 8781370831999322030092) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393243) (lf 140753461313646) (lf 138001394393243) (lf 138001394393243)) (lf 16846282987) (lf 6346436651858344083484)) (node (node (lf 121506840682637) (lf 127552879132686) (lf 121506840682637) (lf 121506840682637)) (lf 1026932878649892996) (lf 2040055) (lf 846775145363636232))) (node (node (node (lf 4630618117) (lf 15973376110) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289447) (lf 1153009474127298592) (lf 128104984289447) (lf 128104984289447)) (lf 6376087579) (lf 3293455)) (node (node (lf 96766553849992) (lf 8560081958509419560968) (lf 96766553849992) (lf 96766553849992)) (node (lf 417811) (lf 122057602613296) (lf 417811) (lf 417811)) (lf 15772475619) (lf 3490145)) (node (node (lf 85232590831888008332066826) (lf 8560136003903971360780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 9298023808194401632412) (lf 131407411994799) (lf 9298059818845317169180)) (node (node (lf 52228882915343) (lf 81369229459476) (lf 52228882915343) (lf 52228882915343)) (lf 1477237857751474184) (lf 16980599003) (lf 1112519959240359948))) (node (node (node (lf 2617368583) (lf 9445363544462503018504) (lf 2617368583) (lf 2617368583)) (node (lf 128655344124066) (lf 120957017227296) (lf 128655344124066) (lf 128655344124066)) (lf 12839492374438441861148) (lf 3195173)) (node (node (lf 29139004497941) (lf 122054918258696) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564857) (lf 999906875724660804) (lf 1564857) (lf 1564857)) (lf 131407277777123) (lf 3473791)) (node (node (lf 33537319477275) (lf 8781695091172493295628) (lf 33537319477275) (lf 33537319477275)) (lf 17114325151) (lf 1056849) (lf 8412616109902717845544)) (node (node (lf 8191210140627843072142) (lf 999880487445594132) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 1925327) (lf 141304224522429) (lf 1071955127537877012))) (node (node (node (lf 106507) (lf 8559955857719852957704) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 1044938474622779428) (lf 1433647) (lf 1433647)) (lf 105785658228184424664121374) (lf 3547567)) (node (node (lf 7822230220957885309060) (lf 6493920523659648335884) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362543129) (lf 17180917840) (lf 4362543129) (lf 4362543129)) (lf 66527500509225) (lf 6862900447727854010392)) (node (node (lf 51131384569877) (lf 1044913185855143950) (lf 51131384569877) (lf 51131384569877)) (lf 141300197728417) (lf 9224480056518695862450) (lf 8412616119798322495546)) (node (node (lf 12953329821) (lf 999883785980117018) (lf 12953329821) (lf 12953329821)) (lf 16040845519) (lf 9445881521099733975230) (lf 974884)))) (node (node (node (node (lf 1335429) (lf 1071964475467087940) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 130852219371546) (lf 15503515783) (lf 15503515783)) (lf 990909030104334484) (lf 3227913)) (node (node (lf 927837191354310790) (lf 8781370829800298774536) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 35737416622121) (lf 8560136023695180660784) (lf 35737416622121) (lf 35737416622121)) (lf 12987084341976316379168) (lf 3539291)) (node (node (lf 88520954912905) (lf 9395535884) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738222026805) (lf 9445777921807710224476) (lf 35738222026805) (lf 35738222026805)) (lf 876645) (lf 9297915703657241051164)) (node (node (lf 121508719730829) (lf 8781641049076476379150) (lf 121508719730829) (lf 121508719730829)) (lf 15503908999) (lf 113643749955258445950943288) (lf 990890333439754248))) (node (node (node (lf 9463472261) (lf 1044957171353976926) (lf 9463472261) (lf 9463472261)) (node (lf 828759099802173576) (lf 8117360113933724549152) (lf 828759099802173576) (lf 828759099802173576)) (lf 14832853203) (lf 3227925)) (node (node (lf 1204243) (lf 8117414143935113560072) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 8781641067768174051376) (lf 1466515) (lf 1466515)) (lf 7047258181) (lf 3285391)) (node (node (lf 120407194837147) (lf 9395896332) (lf 120407194837147) (lf 120407194837147)) (lf 4362592303) (lf 1076488969238724782) (lf 9298185919634883772444)) (node (node (lf 122606352326811) (lf 1044916484390027284) (lf 122606352326811) (lf 122606352326811)) (lf 128106595131529) (lf 9372081034554964132026) (lf 806241099852414990))) (node (node (node (lf 1237127) (lf 6936615357632695353352) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 8560280130087163756576) (lf 33538393350157) (lf 33538393350157)) (lf 121510733455517) (lf 3457321)) (node (node (lf 83418980840616371656237074) (lf 8191345235418162102280) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564851) (lf 120959433146436) (lf 1564851) (lf 1564851)) (lf 15638257831) (lf 864785690951942188)) (node (node (lf 51129237069845) (lf 8191020979543525720078) (lf 51129237069845) (lf 51129237069845)) (lf 35738221944865) (lf 2056437) (lf 9297969755648862617644)) (node (node (lf 53328528793625) (lf 127553281785876) (lf 53328528793625) (lf 53328528793625)) (lf 13758931085) (lf 1139548161054572732) (lf 882803943590625306))) (node (node (node (lf 1206980094170578948) (lf 6936669400828223897608) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11142328850567662002214) (lf 655396) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 140202699579551) (lf 3260741)) (node (node (lf 10268893319) (lf 5903651734897633214476) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 1044957166320730192) (lf 12416622761) (lf 12416622761)) (lf 128108608430249) (lf 8412471985918548705304)) (node (node (lf 103914654638235) (lf 96766553096206) (lf 103914654638235) (lf 103914654638235)) (lf 7121298999747529801888) (lf 16712114405) (lf 8412670170690432434248)) (node (node (lf 1335331) (lf 7231916395095520575514) (lf 1335331) (lf 1335331)) (lf 6510223433) (lf 8658034753) (lf 882803945067020336))))) (node (node (node (node (node (lf 286725) (lf 1044933531652653104) (lf 286725) (lf 286725)) (node (lf 55528894308389) (lf 882790194729222170) (lf 55528894308389) (lf 55528894308389)) (lf 1744981) (lf 1157564759124410560)) (node (node (lf 11611119757) (lf 8559982879317617229832) (lf 11611119757) (lf 11611119757)) (node (lf 105015240155279) (lf 14764703780) (lf 105015240155279) (lf 105015240155279)) (lf 53332690051153) (lf 3457353)) (node (node (lf 14429708439) (lf 8781343810401557757964) (lf 14429708439) (lf 14429708439)) (node (lf 16711622809) (lf 127558113624156) (lf 16711622809) (lf 16711622809)) (lf 1049465172316979368) (lf 9297933715856727310360)) (node (node (lf 103914386186381) (lf 8560136005003482988558) (lf 103914386186381) (lf 103914386186381)) (lf 11953940559313576148996) (lf 16443547861) (lf 806221308240166920))) (node (node (node (lf 1089541) (lf 120958292295760) (lf 1089541) (lf 1089541)) (node (lf 26940786647049) (lf 9445777885523826507802) (lf 26940786647049) (lf 26940786647049)) (lf 1540295949585891350) (lf 3260685)) (node (node (lf 11879440521) (lf 9127100424) (lf 11879440521) (lf 11879440521)) (node (lf 12953460911) (lf 8560172052492199690288) (lf 12953460911) (lf 12953460911)) (lf 140752589668572) (lf 3293533)) (node (node (lf 828750302635278484) (lf 792710505600253964) (lf 828750302635278484) (lf 828750302635278484)) (lf 95509714830349899919622172) (lf 1024045) (lf 8412526031313100505116)) (node (node (lf 1302559) (lf 693635708891643924) (lf 1302559) (lf 1302559)) (lf 126458200178822) (lf 1121531563521933496) (lf 1071931485487259656))) (node (node (node (lf 13221666949) (lf 6936606350433440595976) (lf 13221666949) (lf 13221666949)) (node (lf 11745468579) (lf 107762877497376) (lf 11745468579) (lf 11745468579)) (lf 14967070875) (lf 3195163)) (node (node (lf 10134659219) (lf 107761266884616) (lf 10134659219) (lf 10134659219)) (node (lf 93091568007182266614972436) (lf 12617121852) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 134705812644037) (lf 3449251)) (node (node (lf 981871590655615122) (lf 127552744914956) (lf 981871590655615122) (lf 981871590655615122)) (lf 8523341871) (lf 1056879) (lf 8412526032412612132894)) (node (node (lf 122606218076303) (lf 8560081965106489327636) (lf 122606218076303) (lf 122606218076303)) (lf 745539) (lf 70926889361469) (lf 806229005626982420))) (node (node (node (lf 9740205143286557491204) (lf 8559928836122088685576) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3020201997) (lf 9445777888822361391136) (lf 3020201997) (lf 3020201997)) (lf 9298167940976811344028) (lf 3522871)) (node (node (lf 117110136316053) (lf 8781650052977196253192) (lf 117110136316053) (lf 117110136316053)) (node (lf 2023575) (lf 8560280149878373056580) (lf 2023575) (lf 2023575)) (lf 7047274537) (lf 6346382606463792283672)) (node (node (lf 33537319477269) (lf 87970459942926) (lf 33537319477269) (lf 33537319477269)) (lf 96718788228421268019740704) (lf 2023651) (lf 9150611976940543574062)) (node (node (lf 10625756967207516225560) (lf 6936696432321592819738) (lf 10625756967207516225560) (lf 10625756967207516225560)) (lf 5436465167) (lf 141304358985951) (lf 16577151002)))) (node (node (node (node (lf 548871) (lf 990895284127760444) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 990876586591518746) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 121510330785941) (lf 1157563659344150720)) (node (node (lf 918828892453707908) (lf 6493974564656153624584) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 17180917796) (lf 16040452263) (lf 16040452263)) (lf 53332689952801) (lf 3342667)) (node (node (lf 13745439023113) (lf 8117288045344570212364) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819341499) (lf 130856782774366) (lf 12819341499) (lf 12819341499)) (lf 909419) (lf 9150620972045170425880)) (node (node (lf 103914654638229) (lf 1044913185855504398) (lf 103914654638229) (lf 103914654638229)) (lf 125908377247941) (lf 991351) (lf 806229004821676040))) (node (node (node (lf 4630585349) (lf 16577708126) (lf 4630585349) (lf 4630585349)) (node (lf 57727649128457) (lf 990879885126041632) (lf 57727649128457) (lf 57727649128457)) (lf 1794139) (lf 3211535)) (node (node (lf 11879587981) (lf 96766150443016) (lf 11879587981) (lf 11879587981)) (node (lf 434227) (lf 999895880608383024) (lf 434227) (lf 434227)) (lf 15504023779) (lf 3318163)) (node (node (lf 1269787) (lf 8781442889593360089100) (lf 1269787) (lf 1269787)) (lf 7084401006900703232156) (lf 8523735119) (lf 8265006121918684200988)) (node (node (lf 34636831121423) (lf 8781370836397368541204) (lf 34636831121423) (lf 34636831121423)) (lf 57729259970569) (lf 8255266875) (lf 16577036300))) (node (node (node (lf 1543577607) (lf 8190984947447971807240) (lf 1543577607) (lf 1543577607)) (node (lf 128654538801314) (lf 999887084515360800) (lf 128654538801314) (lf 128654538801314)) (lf 53332555817045) (lf 3211553)) (node (node (lf 14161240211) (lf 1044909887320621064) (lf 14161240211) (lf 14161240211)) (node (lf 1098981675319574676) (lf 140750105870396) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 134155788370116) (lf 3219847)) (node (node (lf 1286173) (lf 8781641047976964751372) (lf 1286173) (lf 1286173)) (lf 17114325179) (lf 1056873) (lf 9150620975343705309214)) (node (node (lf 7010483411371519295630) (lf 8560172037099036901396) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1794253) (lf 141304224768189) (lf 16577101844))) (node (node (node (lf 10268778631) (lf 6493920521460625080328) (lf 10268778631) (lf 10268778631)) (node (lf 12684992653) (lf 11811553316) (lf 12684992653) (lf 12684992653)) (lf 1826911) (lf 3350935)) (node (node (lf 7822230220957885309074) (lf 78074720927756) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3825639449) (lf 14898937936) (lf 3825639449) (lf 3825639449)) (lf 8121032777) (lf 9371648634557661675544)) (node (node (lf 51131384602653) (lf 78070694576142) (lf 51131384602653) (lf 51131384602653)) (lf 141300197728441) (lf 1859795) (lf 9150611980239078457396)) (node (node (lf 12953329823) (lf 84667764342810) (lf 12953329823) (lf 12953329823)) (lf 1827023) (lf 140204578824415) (lf 12013142052)))) (node (node (node (node (lf 77978150488493595035746308) (lf 990899682174271556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 120956614574106) (lf 11745419427) (lf 11745419427)) (lf 134705007206549) (lf 3383707)) (node (node (lf 9961593105863866925062) (lf 8117288043145546956808) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 131404458745999) (lf 1153052355081388068) (lf 131404458745999) (lf 131404458745999)) (lf 70925010313249) (lf 3260753)) (node (node (lf 10330428900450345598996) (lf 846753699786424332) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819325083) (lf 8560289170271767347292) (lf 12819325083) (lf 12819325083)) (lf 1958123) (lf 7379454319987958022172)) (node (node (lf 121508719763613) (lf 130851414065166) (lf 121508719763613) (lf 121508719763613)) (lf 1026937276696404100) (lf 2089207) (lf 882803942382665736))) (node (node (node (lf 2483200005) (lf 15972884590) (lf 2483200005) (lf 2483200005)) (node (lf 128105521225897) (lf 7231916398394055458848) (lf 128105521225897) (lf 128105521225897)) (lf 8255135771) (lf 3326223)) (node (node (lf 96767761825932) (lf 8781442887394336833544) (lf 96767761825932) (lf 96767761825932)) (node (lf 1482931) (lf 127555160834096) (lf 1482931) (lf 1482931)) (lf 15504007331) (lf 3514795)) (node (node (lf 85232590957989897477251082) (lf 8781496932788888633356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 9298010295745849426076) (lf 140203773452463) (lf 8412724189696705167388)) (node (node (lf 52228882882575) (lf 9932406804) (lf 52228882882575) (lf 52228882882575)) (lf 15638012101) (lf 17114816731) (lf 806229005224329230))) (node (node (node (lf 9597689991) (lf 5682236760618164142088) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 122056528871456) (lf 1417261) (lf 1417261)) (lf 12839492372788973043740) (lf 3227941)) (node (node (lf 46732801155093) (lf 127552476479496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515687) (lf 1044942872669454404) (lf 1515687) (lf 1515687)) (lf 15638257891) (lf 3539327)) (node (node (lf 51129505521691) (lf 9445777877827245113356) (lf 51129505521691) (lf 51129505521691)) (lf 1581121) (lf 1056817) (lf 9150485872852442087464)) (node (node (lf 8191210140077751713934) (lf 1044916484390387732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 1925339) (lf 1153060609606975708) (lf 98416625745946))) (node (node (node (lf 122891) (lf 8781316786604770230280) (lf 122891) (lf 122891)) (node (lf 61026184060943) (lf 1071960072789655588) (lf 61026184060943) (lf 61026184060943)) (lf 105785658228184424395685918) (lf 3178821)) (node (node (lf 2080579607) (lf 666609716033650700) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 1044956066809086032) (lf 3825541145) (lf 3825541145)) (lf 136904835916005) (lf 8412426949922274918424)) (node (node (lf 51131384569869) (lf 1071934784022020110) (lf 51131384569869) (lf 51131384569869)) (lf 141300197695665) (lf 2007157) (lf 9298059835337991585850)) (node (node (lf 12953329817) (lf 1044919782924910618) (lf 12953329817) (lf 12953329817)) (lf 14966972559) (lf 9408965512754617893054) (lf 120958292295716)))) (node (node (node (node (lf 1204359) (lf 655411) (lf 1204359) (lf 1204359)) (node (lf 8486285992611741450374) (lf 140747824168986) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1098999269653364884) (lf 3326217)) (node (node (lf 9597722761) (lf 9445453616455050592264) (lf 9597722761) (lf 9597722761)) (node (lf 3288719401) (lf 882802289357127728) (lf 3288719401) (lf 3288719401)) (lf 141302345490653) (lf 3178845)) (node (node (lf 101715631349909) (lf 999876089398722572) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311931) (lf 8781695136252470034526) (lf 68723839311931) (lf 68723839311931)) (lf 1024107) (lf 8412490002516081475612)) (node (node (lf 8117288054694580748428) (lf 8560289127390813863950) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 126458200178888) (lf 13872496543863466164280) (lf 999897532694511624))) (node (node (node (lf 10000343173) (lf 1071978769118249054) (lf 10000343173) (lf 10000343173)) (node (lf 1044936280432255142) (lf 8781442900588476366880) (lf 1044936280432255142) (lf 1044936280432255142)) (lf 16846135515) (lf 3277077)) (node (node (lf 1543675923) (lf 8191201120230085984264) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 8560289146082511536176) (lf 1482805) (lf 1482805)) (lf 7047258149) (lf 3309935)) (node (node (lf 120409073885339) (lf 990868890010124300) (lf 120409073885339) (lf 120409073885339)) (lf 4362592287) (lf 1144045712696787118) (lf 9150620974244193681436)) (node (node (lf 88521357582479) (lf 1071938082556903444) (lf 88521357582479) (lf 88521357582479)) (lf 127556839309448) (lf 2072701) (lf 1112485874513608718))) (node (node (node (lf 1368199) (lf 639585919246123016) (lf 1368199) (lf 1368199)) (node (lf 4094042157) (lf 8781641058972081029152) (lf 4094042157) (lf 4094042157)) (lf 139103053766813) (lf 3440943)) (node (node (lf 83418980840616371454885892) (lf 8560280116893024223240) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1466535) (lf 122058944790596) (lf 1466535) (lf 1466535)) (lf 16040911075) (lf 1008900880973979692)) (node (node (lf 33537051025421) (lf 8781316789903305113614) (lf 33537051025421) (lf 33537051025421)) (lf 70922862567473) (lf 2007267) (lf 8412724198492798189612)) (node (node (lf 53330676293663) (lf 130851816718356) (lf 53330676293663) (lf 53330676293663)) (lf 14832738445) (lf 1153060609204125884) (lf 98416626106394))) (node (node (node (lf 1206988890263601156) (lf 693629114774667272) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11879702695) (lf 120952453726244) (lf 11879702695) (lf 11879702695)) (lf 9371954918371161194702) (lf 3293509)) (node (node (lf 14429659287) (lf 693631310845132812) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 1153043558988234832) (lf 12416622745) (lf 12416622745)) (lf 136904835899593) (lf 9150341748868272947224)) (node (node (lf 121506840682651) (lf 8117360104038119899150) (lf 121506840682651) (lf 121506840682651)) (lf 565315) (lf 16712114389) (lf 8412724213885960978504)) (node (node (lf 2617548835) (lf 792718202181648410) (lf 2617548835) (lf 2617548835)) (lf 1513262256791076936) (lf 141304359002361) (lf 98418102501424))))) (node (node (node (node (node (lf 548869) (lf 12617932860) (lf 548869) (lf 548869)) (node (lf 88253503491431971867082756) (lf 107762474844186) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 46734814781461) (lf 9482770506747171569856)) (node (node (lf 13758603405) (lf 8781343808202534502408) (lf 13758603405) (lf 13758603405)) (node (lf 131404458762415) (lf 14898937892) (lf 131404458762415) (lf 131404458762415)) (lf 70925010329693) (lf 3162443)) (node (node (lf 14429642887) (lf 720652908609404940) (lf 14429642887) (lf 14429642887)) (node (lf 9150449853405299277976) (lf 130856648556636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1117020816129196200) (lf 8412553050711841521688)) (node (node (lf 121506572230797) (lf 8781496933888400261134) (lf 121506572230797) (lf 121506572230797)) (lf 11953940565910645915652) (lf 16443547829) (lf 630578722608611336))) (node (node (node (lf 872488965) (lf 122057803939920) (lf 872488965) (lf 872488965)) (node (lf 57727649128485) (lf 846764694902702112) (lf 57727649128485) (lf 57727649128485)) (lf 14967038163) (lf 3293453)) (node (node (lf 11879587983) (lf 1071931485487136776) (lf 11879587983) (lf 11879587983)) (node (lf 11879686313) (lf 8781532981377116962864) (lf 11879686313) (lf 11879686313)) (lf 123709958095008) (lf 3342685)) (node (node (lf 828746454143238280) (lf 96766418878476) (lf 828746454143238280) (lf 828746454143238280)) (lf 95509714816837451367415836) (lf 1639378441198141484) (lf 9297969746852769595420)) (node (node (lf 18144022454287) (lf 693635711844433940) (lf 18144022454287) (lf 18144022454287)) (lf 1646665) (lf 8389615675) (lf 1071955126732570632))) (node (node (node (lf 882786900221427845) (lf 630578719991365640) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 12550774947) (lf 8560172043696106668064) (lf 12550774947) (lf 12550774947)) (lf 14698569883) (lf 3277083)) (node (node (lf 10403094675) (lf 8191237149027105013768) (lf 10403094675) (lf 10403094675)) (node (lf 846777897163571348) (lf 122058407919676) (lf 846777897163571348) (lf 846777897163571348)) (lf 134155989721314) (lf 3473785)) (node (node (lf 981886983952629915) (lf 130851279847436) (lf 981886983952629915) (lf 981886983952629915)) (lf 12953575611) (lf 909393) (lf 9297969747952281223198)) (node (node (lf 122608365592731) (lf 8781496937186935144468) (lf 122608365592731) (lf 122608365592731)) (lf 876635) (lf 8389566557) (lf 806241100255068180))) (node (node (node (lf 9740205152082650513412) (lf 8781289765007005958152) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4094009357) (lf 846773490995822628) (lf 4094009357) (lf 4094009357)) (lf 9298167940976811278492) (lf 3359035)) (node (node (lf 117110136283269) (lf 9445777875628221857800) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361316282518) (lf 8560289157077627813956) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8121032805) (lf 6641530511643681980440)) (node (node (lf 51129505521685) (lf 8560009904213916385294) (lf 51129505521685) (lf 51129505521685)) (lf 141300197744817) (lf 2056419) (lf 8412553066105004310580)) (node (node (lf 10625756967207516209176) (lf 87971265249306) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 7449862223) (lf 141304358887647) (lf 990890334647713818)))) (node (node (node (node (lf 286739) (lf 1071960077420576828) (lf 286739) (lf 286739)) (node (lf 88255274414894044227608580) (lf 1044919782925271066) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (lf 117112149942421) (lf 3162371)) (node (node (lf 1171471) (lf 6936696422425988169736) (lf 1171471) (lf 1171471)) (node (lf 12819226767) (lf 1071977664975962148) (lf 12819226767) (lf 12819226767)) (lf 70925010329633) (lf 3178833)) (node (node (lf 18143619751945) (lf 8191075021639542636556) (lf 18143619751945) (lf 18143619751945)) (node (lf 12685107355) (lf 130857453863016) (lf 12685107355) (lf 12685107355)) (lf 1007723) (lf 6641539521041959993372)) (node (node (lf 121506840682645) (lf 1071934784022380558) (lf 121506840682645) (lf 121506840682645)) (lf 1026937276964864197) (lf 1040503) (lf 98415417786376))) (node (node (node (lf 1409392645) (lf 15570722920) (lf 1409392645) (lf 1409392645)) (node (lf 89464347826477860678582308) (lf 1044923081459793952) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 6376104027) (lf 3244303)) (node (node (lf 11879587977) (lf 8117360100739585015816) (lf 11879587977) (lf 11879587977)) (node (lf 483379) (lf 1044931877553176624) (lf 483379) (lf 483379)) (lf 15772459235) (lf 3342687)) (node (node (lf 32437673631771) (lf 103363488743436) (lf 32437673631771) (lf 32437673631771)) (lf 9298023808194401697964) (lf 69826438324271) (lf 9298023790048298139676)) (node (node (lf 52229017165839) (lf 792714901499183124) (lf 52229017165839) (lf 52229017165839)) (lf 57729796874249) (lf 17114833147) (lf 1071955127001006092))) (node (node (node (lf 2617319431) (lf 8559919828922833928200) (lf 2617319431) (lf 2617319431)) (node (lf 128655344124076) (lf 1044923081460154400) (lf 128655344124076) (lf 128655344124076)) (lf 68725718605909) (lf 3277089)) (node (node (lf 7748434236364146507923) (lf 1071931485487497224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123072213014) (lf 13153992772) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 134155989721284) (lf 3383707)) (node (node (lf 18143888236565) (lf 8560289126291302236172) (lf 18143888236565) (lf 18143888236565)) (lf 12819226783) (lf 860241) (lf 8412490009113151242280)) (node (node (lf 8191075032088930599054) (lf 9932767252) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1925325) (lf 141304224719069) (lf 990890334245060628))) (node (node (node (lf 13490266249) (lf 6936642379230459625480) (lf 13490266249) (lf 13490266249)) (node (lf 103915728511117) (lf 1044931877552914468) (lf 103915728511117) (lf 103915728511117)) (lf 53332690034719) (lf 3375425)) (node (node (lf 7822230218758660702340) (lf 8781289767206029213708) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639541) (lf 15570108496) (lf 8120639541) (lf 8120639541)) (lf 8121032745) (lf 6346391613663047041048)) (node (node (lf 33537050976269) (lf 9529753614) (lf 33537050976269) (lf 33537050976269)) (lf 106115557105825) (lf 1859763) (lf 9298185932829023305780)) (node (node (lf 10805813401) (lf 10335059994) (lf 10805813401) (lf 10805813401)) (lf 1958095) (lf 140204578693311) (lf 417828)))) (node (node (node (node (lf 1106053) (lf 999906881429028932) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 122056126218266) (lf 15503515811) (lf 15503515811)) (lf 134704470204565) (lf 3178761)) (node (node (lf 9961593105864873598986) (lf 8191075019440519381000) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 8781505959783715618958) (lf 7231970450385677025328) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 70925010214945) (lf 3342673)) (node (node (lf 88520954929301) (lf 882782497342259212) (lf 88520954929301) (lf 88520954929301)) (node (lf 16845856923) (lf 8781650099156684619868) (lf 16845856923) (lf 16845856923)) (lf 1925347) (lf 8412471988117571960860)) (node (node (lf 103914386137229) (lf 140747018862606) (lf 103914386137229) (lf 103914386137229)) (lf 1026937276964839556) (lf 2023655) (lf 98415418146824))) (node (node (node (lf 4630683653) (lf 16577839214) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289417) (lf 792721500716531744) (lf 128104984289417) (lf 128104984289417)) (lf 104576584825608357357961242) (lf 3178773)) (node (node (lf 96767761825928) (lf 7231970428395444469768) (lf 96767761825928) (lf 96767761825928)) (node (lf 1532083) (lf 130853695766576) (lf 1532083) (lf 1532083)) (lf 1053968771944571042) (lf 3195245)) (node (node (lf 85232590957988797898440714) (lf 107761535320076) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 9298023808193998979228) (lf 1144045712696983758) (lf 9298167905236374257692)) (node (node (lf 52231030431759) (lf 990873288056274964) (lf 52231030431759) (lf 52231030431759)) (lf 13490495625) (lf 17114816699) (lf 98415820439566))) (node (node (node (lf 1122439) (lf 5903597689503081414664) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 127554087092256) (lf 26941055082509) (lf 26941055082509)) (lf 12839492374438441811996) (lf 3309861)) (node (node (lf 83417800140907063963435012) (lf 130851011411976) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515671) (lf 1071964470836330564) (lf 1515671) (lf 1515671)) (lf 16040927463) (lf 702645109250031640)) (node (node (lf 15944730714125) (lf 666610812592488462) (lf 15944730714125) (lf 15944730714125)) (lf 35738356260897) (lf 663601) (lf 9150611973642008690728)) (node (node (lf 1318945) (lf 1153002877057892372) (lf 1318945) (lf 1318945)) (lf 128657491869900) (lf 1153060609606975676) (lf 806241100657721370))) (node (node (node (lf 221195) (lf 693629111821877256) (lf 221195) (lf 221195)) (node (lf 61026049777679) (lf 107757508788260) (lf 61026049777679) (lf 61026049777679)) (lf 140202833862871) (lf 3195205)) (node (node (lf 10268893331) (lf 8559955859918876213260) (lf 10268893331) (lf 10268893331)) (node (lf 8120639529) (lf 1071977664975962192) (lf 8120639529) (lf 8120639529)) (lf 128108608659625) (lf 9297870665461944008728)) (node (node (lf 88521223397525) (lf 7231916388498450808846) (lf 88521223397525) (lf 88521223397525)) (lf 141300197695649) (lf 8121131061) (lf 9150620990736868098106)) (node (node (lf 15100813465) (lf 1071941381091786778) (lf 15100813465) (lf 15100813465)) (lf 16040714383) (lf 2105473) (lf 122053777408036)))) (node (node (node (node (lf 1335431) (lf 1466448) (lf 1335431) (lf 1335431)) (node (lf 1384489) (lf 8560280126788628873242) (lf 1384489) (lf 1384489)) (lf 1098995421161226388) (lf 3178765)) (node (node (lf 10805698701) (lf 792708304429416456) (lf 10805698701) (lf 10805698701)) (node (lf 4362477609) (lf 107763951239216) (lf 4362477609) (lf 4362477609)) (lf 123710025212065) (lf 3195229)) (node (node (lf 101715094446217) (lf 1044912086343516172) (lf 101715094446217) (lf 101715094446217)) (node (lf 33539064504365) (lf 9445777922907221852254) (lf 33539064504365) (lf 33539064504365)) (lf 8389484645) (lf 9150359765465805717532)) (node (node (lf 8117414157133615939724) (lf 8781650056275731136526) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 117661570236550) (lf 141303956283625) (lf 1044909887320383496))) (node (node (node (lf 13221568645) (lf 5239505895649074839560) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881915957384) (lf 103364830920736) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14832853147) (lf 3326229)) (node (node (lf 1812111379) (lf 8560136001704948105224) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286629) (lf 8781695110963702595632) (lf 33538930286629) (lf 33538930286629)) (lf 57731139018789) (lf 3482023)) (node (node (lf 120407194820755) (lf 1044912086343876620) (lf 120407194820755) (lf 120407194820755)) (lf 4228341791) (lf 1144045712428351662) (lf 9298275991627431346204)) (node (node (lf 122608365609119) (lf 7231916391796985692180) (lf 122608365609119) (lf 122608365609119)) (lf 745551) (lf 8389615677) (lf 98415820800014))) (node (node (node (lf 1122313) (lf 78074452492296) (lf 1122313) (lf 1122313)) (node (lf 3288702989) (lf 8560289137286418513952) (lf 3288702989) (lf 3288702989)) (lf 123709890928797) (lf 3375413)) (node (node (lf 83418980840616371656237060) (lf 8781641045777941495816) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1466519) (lf 127556503011396) (lf 1466519) (lf 1466519)) (lf 16040911015) (lf 1116987273641484332)) (node (node (lf 51129237069837) (lf 6493947546356924235790) (lf 51129237069837) (lf 51129237069837)) (lf 70922862567457) (lf 2007251) (lf 9298167914032467279916)) (node (node (lf 10625612834976808796184) (lf 8781650059574266019860) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 120960037978252) (lf 2089087) (lf 10335182874))) (node (node (node (lf 1206988891270258698) (lf 84671522357256) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12819243183) (lf 122052099571748) (lf 12819243183) (lf 12819243183)) (lf 8265145767599913156766) (lf 3342661)) (node (node (lf 10671546515) (lf 6493947545257412608012) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 1071984262045827152) (lf 16711622837) (lf 16711622837)) (lf 136904835899561) (lf 6641602569237720039448)) (node (node (lf 86322065875085) (lf 8560081961807954444302) (lf 86322065875085) (lf 86322065875085)) (lf 1613893) (lf 16712114357) (lf 9150611991234194735176)) (node (node (lf 1368227) (lf 96767358402586) (lf 1368227) (lf 1368227)) (lf 14430150867) (lf 141304359002305) (lf 12013928496))))))
set_option maxRecDepth 524288 in
private def p18722 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ab60138bbe847301cc11c46138066184a354c02f16c91a6e1be8bd88d170df45fb429587ee0a5208fc03d023d166e1f98b928b2301dc5b6438386fa0e0a1c3c37d070d0e161be83848b1b16342cd44258b2210922f1c58f0bc517862c785e0827301dc09c413180ee04c209bc077026d04d603b8134826701dc099409780ea025a048c0750121024e03a809280f701cc03d407f80e601fa040c07301011a261fb8bcc8ce70fbc5c1466d87e62ea2334c6730cd10b3e36282ce8c9319b4324463f8cda18fa31ac66d0c69198e3668662802b1b3400a46538d9a194a342c6bf0d0919ae356866a8c231b2c308460f8d96183a343c6cb0d5110de34d843687931a2c1e446638d120f22308c68707910b3e33182ce802b184400a460f8c1e00525a8c03f07252d362008b7a8607164c1814b37875a2d322fac5950be917c62ca85f08b4b164c2d240cf8576033a109c597042513862cb84e08d770fbc59b42358b3208d2215c599085513fe27f8b508d571aec3554b6580e6055c05f8b6501012ffe010824702912ff633b861897f70fbc1eb49e5887a279235ec6ad0d792fe626184c50ae52fde01982650982184a5dfcb9700ca0bd44fc461d8cda18722eec17d0bb92c9e28a8283049929062e484529407070417349e5887615ca498cb2717991a9635285268ccb0b3c33986648c8b1b34322469f8a2e2efa330c6610d3d24262cf860c92032794484890102aa24c24f2c9e502a205ac50149e59482057c4f24bf58c321886366862097e70adc59346a38d461aec33d45b58b6a17ca5ccc027173127a6169812692070a3c17342958bd20a5429e4319856e0d2c18c48fb91f605a40a9816d120524361498b2491f724340ba816111f52436486815d13d12fc624a845297df0adc18c4bed8a3215ca3bac12f0ee90d761ae832497d714541274be987fe15ca5f3c10b01ad2f962d182e697c703540ef4be1808205fc06380f097bf0c245e4c2930a2a2f225eec3bb17012f6e5ea857297b300cc25d861297472ebc3484639838a2e8a035c6cd0c7101a6035800100d10dee170837a97af0ecc360c6b10d071b14341463b8d8218ea321c6430d9619d234cc6c50d312f5628b83d697a314645e84bd38402008a5e8c5170ae52f3e32186cb0c952f361498bac96ef10e45bb46518cda19425e5c3d70a2614442b9435b86b6078a5e4c253003e026a5e3c1bb17412f1605f80d69787042c0754bc1888a051a5dfc20104a52e4e2508b92977b179c29e4bbb88722eaa5dcc48708a52dae15e820e87870f0c1df8b6a976f00640a44bb587aa094a5d9c445029518a633686288c9f1aec3274bb18a2a09c41274baf8d9a1a7a5d6c5150a792eae28a83d6975310e42f3849d0901175e2c085d6974f031c2ee4ba58a2a094a5d1c0c7174311140a24b9f804e01f25cec5990b2a11f25cdc4d70a752e6603d861f0c421b2c36686430c3204cc0048066972f009c0334b95861e051a323c6bb0c8d2e4e2f38480972300fc03845d18b9a17442b94b8f80ae0edc1d04a79897a29e25c6c3cf07962e2e26b85368d4b1ae43524b8986d20ddc1734b8785760ae40114b859606124c52a4b8389ae0ed41d04a738d2e1a9c1fe83bf08a108e60198a72823f08e408f8070970301141ec841307212dfe039802f02c601ea35cc6ad0d712df61ed808c96f7040421542c58b2a0d3416245f38b2a17ca315c62b0d96185a5bcc2d705a607525bbc49f08cd1a3634683c896eb19dc3484b7380662dc603e83fd16df18a433686968c371b0430d46b78d9a1ada5b6c433036604ca5b5c0bf02652da6367807c96cf18b433bc6cd0ced2d960998b39965a187a539c07b07061b3e314866d0cfd199e367866694df0d4429d49f9845e0bde1678b390cb1074617b858d03a11b1e33886c38d8a1b0a32dca6f14e6096c48f42cd856a0b322cec9f902ae248a0e8c2310b3a196c35f86c6839f073c17081d096c707845b0c6210cc31b34326465f943e252c0a88a5a8c83190408a42eb840a26ea162c5b70be5088e17582ad0456088c32f82c48c2b185433082ce96bf04545aec2cf167219025adc58705952d6615b85950b6e15ca164c2b505910b2e15a82ca8b4f169c185c2af06152d5e07b81268c7b1aec31e4b5587fe107a2eec43f02890b1e15a82c68bb317742ad85d896a7166407e83ff08552d462c9857b060515762c085da86cb0cec1b282cf167219ba267c59316a112d62cb8217096a1382264c55b0ad21072095c4c90aba133a091c12b05ae048a591c1bb06eb031c0a2436786ea0d9c17346798d8219e2210c0431645106e20d855f0841090e07e8128847f08fc16a824286070c0c2d24b51860a16925a7c2830a752d361be84bb005a0e12309c07d0c46184c33c8384969718945a4c6bb0d452d1e1be84c100720e125a2c4bd0456082a5a1c02b0456019a5a0c03906fa0e141068b3f8cfa195e356865684eb09d404a4b3d888a0f5a35ac0310d6a01f259dc5c90a4d01f6039807c812b01d404a465f859e197c59cc6cf0cc12cde00f8b3589ae0e82599c10f03c12cc630f8b2f8d9618aa596c6cb0c852cae32286cd0c592ca635c86ad0c4d1ad610586558c461b0432a46b38d6a1aca593c34d0b6e0c62592c3f701352c8e1ed83928427084c270423581fa10aa119c23504660b9a590c05b0749) (ReplayFast.packedGroup 6 0x1f1c2a887d095472a8c2c8897692f32af4556854f1a3a25e42c8815915892af6692855712fe2af454d8d211389041e30086030b2a10fc21e8373068e0de421d843907aa2d3421582df020e2794100825100462f2604182708c030f541e886010a6d1d5e2cb81f906e60ddc1bc843f087a0d1c5488bc90eae27925e4c59717be2f2426985a49a4b2b144c689d515f6348e05f8d2182b2164268fca010aae283a4bcc54f0aa225e268ec54f0aa2270262fc0bf02b21644556c54f0aa22ab22c8cc73165616425efcba50d3e0ae44f24bc98a6a180a548c1f906f20f541e885cf0bfe14dc2cb84dd09ae279441785510ffd1dfe1388250842b008400f801b021208523abc81f0aae1ffa3aac4ed09e213a43ab47538ea613ac277877e8ea71d542738752937710f421f83d10526029c4dd8319013e2ec24ddc1f9068e2f2209bc43f13ea10e4548842d07a205340c781931376247c01780bf00f6187c5968c5f18ce04dc0d28bdf12e5346e28e8610987b012c61e861e9a33108c23a446b8d2219dc62a446588ca0f342354ca7829e329a68bc03319c9345622281bb08fd344e2e48454988710c46214d118d461152687c3830d461142319c6270c6601f400080929a1b0f3c1e6830f029200841284d0b805e05c403d451f8a3e114a684c03300f530de1be8033081205c403d861f0c4618943088679169230dc1c343c3821e053c05f80d90c6e2cbc59683c28a03031c279c30f02910c0e280830283a3018427981d0842b008c5c3821505cd16ce2d885b307ad341e18281289a0b0d142f04d039a06029405388929a0728e405188ac9a030ee402b8b3499ff0f641eb446387ba064c2314cfd86fa0eac3094347868e2fba08ac0d502292ee62178bb8998301d40d984331982024a67dc43907e60f5a67cc03104ca01f267bc00100f533d618c8ba499a705ac6698cd68beb0d4c2fa4cf38c362f0a658ccb106e933c621f84628d8f16343638362988b12746224cef808206640464c7f805231fa676c4170da933ae2228ce982fe0dd25b7cce716de335a673c02719cb05ac03d4cd599aa0ff2671c43f029131161f98c4499c330f430b4b2382ee2c8a66fcc3d0d1d337631a869699b71a3c5978bcc99b3069c0494cd789260ff266ac61d0d2d31760138c5c99a72dbc03d4cd18862198a638cc710ae512c625884ad00460e8c1d083ed1699333e24e8466999b0fa40d780969997136c1734cc987da0e82663c01d00e1331622281d2998719dc1c14cc18c6a1a325b3cb67070932fe0058066967f2cfc1054cbd8c3a019a655c443195532ee01c84c1070d2f0e016838300ca10145e14c97870e101464b4cb98bce14da65bc47108460e7a5e5c3ef179509d61f5827485df0bbc2c64cb39966036265ac46708c616042d885729967002403245f1817e32521a6c5b7069a17c2658c34b0291315601b8c54995f06bc2448c90995b312c64586350d4d32ae28c83d6995309ac05b43c380960f0a653c029009631fc30c86170c8a2cbc1e14ca5834e2f32651c26b011932861db8b80993f0f9c3084c6f98de0202481c63f0d4d0a2e1458902993b07240e582e6989712246254c9b8306031c0a44c8781e207046434c998192100e2138402992f02ec00780f1057a083264ac1a9086604ca62ec16318ba31fa501c1c314052f3e21881a702662f3c0f04c3b8862069c61d81328463185432c8230992706940494c9199160784647c64f0c612db60c18b6c99170fa464543c3834e0f0c0494c8d817e0362645c1af012532260498b3100f5321e17e8128990b012c0324c83806612ec640cc6f00f531fe087806498fb145459e4b3587de2cd263dc24d0036023263cc6cf181d095e12b807c98ef080425b4c7583661aa2639c3e90366025a638c0e90b1203aa637c6cf070931b6316862100f931ae07480eb0b120b22634c5870599319e05f81570b213196314868c98c7112418b814898b30fa45c14bfd87d23162079cbfd00c903b6079801901d92e5e5cf8bf5172d3186223857298bf055c61c4c5d97ea01ea62dc171081208e262cc1b30125315e25f838498ab10241c14c538c1a182c2d7c5af0be907a60f4809a98a312b42704c4f87fe10aa60fc3eb183d2ff65fe8382989b10c409b4c4b885e1142624c62900f5311e25f83ad070930d661a8c42983b166c2f38c1c988b179c23e4c43817e056c09943198b720c62620c0ff0206008a61fc1a50cea30f659780929877191c3188092987302fc0994c378a3e115261ac643181d30ce1358b269863135c1ce4b3d87e62cf2617c585098d30b601a820f01ba12e420283969857015c0114c2987aa166a613cb53073d30965fe838498470bf41644c218d3a114260fc04b04e930761ea8536983713a42758066983305dc1ba46d5881e15ca334c6690da9305e0b8802f010130561e38452982705dc5b64c11888a166a607c409070d044e0898062981b15ec27a84ad098d302e2f38608980f2cb42188c070265302616786d0980f00443084c05804e01ea601c3d9008a104c1cb4c0185fa0b9a5fbc3b517012f6628a8b9b87de2e6a5e6c04b01252efe12f8b9e9753045c08e82e697270fbc1cf4b83809602525bdc3f100b2026a5b6c0c701d5087626c821c96cb06cc2c886cd8012024a365c0590ce51b16025861f165e025235fc2810135)) (q (ReplayFast.packedGroup 6 0x209c3ee87ed0ffa08940d984c10e810a561ea8293052a2f7c15b82e6858f0f541e884d9051a14ea14ec3d507a217f45c5425b851a0a4417341f3832a174c23241ef832a0dcc2e98330813303fc03783050b2610ec1ea85a5013206541b985d30c12119420f813713ca2d6415a8330826f130c09b409981fe01bc1828593025e10f421f8099032602a40938b5705c203ec5f7802301060e2204cc3050b4a164c097843f07aa0f4404c84f503d314ec29b828317e61dfa04cc12f07aa04dc4f282b70132042209bc4d318ed03fe03785cf0afa07bc232409984a20a0c138406f81fe0f441ea843f087a01bc0ca81930132117421d843903d20a64163825f03e62ec45f7825b05c202cc2cf842b00ae0e7c13883b7049a07ec09b41f3853a01bc0ca843f087a0a445f782c703d2097c14c80ff07a20f540c9809908ba09c412881fb03e6167c09b429d80de065421f843d05222fbc0f4829901fe064c22e845b07aa0f34138825100360a741cb42c783d201bc0c98557127507a607f83d1079a0f5421f806f032a063c0c9809908ba116c21c842d068e0b1c2cf857f06960de4141860917e6093c5d2825503f6006c1cb813703d223d42a788f683d3064c22e814d087e10e420a831d123223a447e8917123a247c1b480370cea07a218ec377063910560c98195125d0c7616187670ed60c743b74377898212f449c4137829a10fc21c807f0c4e195c1bb854f0326063c0ca843f087210b409b88050062130410689db05862b221ccc54f13250dde4c5807f0c3e282c5768369965a2cbc1f48b64869725ec49380e71566270c63a89fe858f0d1c07f806f032a063c22e845b0b1618341bb82c6868f01bc22e80ff053b15ec0f9c1f30c19096e5f983470c0d07b61d4899283d312ec1d4838481ff0f4421f806f032a063c0c98099087203fc084828303d210b43f287c3101620043d687cd105a06cc12d86a883d301bc0ca80ff02120a0c1ea8193025e1dfa0dec033190104be15c820113c904260838bde81ff10fc21e806f032a11745f983470c11026614981e9003e2e9415b893080df01bc4dd806f01fe10ec21f83730ba609b40fc8465014602640de81090b1210542088331019e011c123802282130a4c0838bdf056e27941e8843b087210ac26e83a4820f0f541e881038b2e16542a040ff852610ec21f83d5049a093c00f82b904022c940f683190ba60cdc232858913ca2d642c9860681cf099c1328a6680df01bc21f843901ce041c07f834b048e31040ea40ff820e039c03780ff0b9e042423240ff887e10e414e81d505ca040c07f8bdf048a008a083c0e700de10fc21c83d5025e0c64128824f0572080414881d505ca27942e7810708c904be21f843906e6174c19b833308ca0ad42c4834b03aa0b9408180ff17a62792073c439087e01bc5bc83d5003604bc128831906e6174c19b846501ce0b8e2c482ca825f006c037843f025e09a41418cf4825f2f241b985d308ca0b8c21d812f083e15f430642ef86e6174c198846501ce0b2a171c043007e02ca048c04b01210a76171834f17bd08e614d821106c907461f28096825f00f402080b28213116403781078afa07b430640d386e61832037ca9108ca041c2c285890afa104420a85750ac215640fc843f087a0dcc1a3837906d20ddc21c81d70bee112c301806f0a6a2e945d88021003e07fc05482e70476042426b839909ca08e468f80d303a214843988749025e1dca0e8c74b0eea1cca069c2eb05de148428180d30e361cfc375829d04220742069c0d30e1204bc37b45038e4e1da4097874685df140c17787250ece04bc3a242ef85de1b24359859d0e6a0fec24d459d81a61c1c09786f48a071ce438580d30ed913963aa8752847308e427684e50ea513b668f80bf12f1139627684e90ec908e611c8d1d05d721cc4e683ab13a908e63a987630ea20bac3b0406f9522119408385850afa10442b0855903f20de41b4837707aa0f4429d828d05ce01bc054823b0a060ef402d406f9522119408385850b1215f4208841503f20dcc1bc83d507a214ec1398465080a07e421f843d068e10e41388251003e0e841d380b31a0201bc272859d047113961388465080a10fc21c84e50b3b167432d44e58e0a1c74290872084731c0c1be823909ca24aa381c9fb154602fc4df44e58976320c27287168b3b167438185510f8e12f44d7459d8e0a16744df88f30d1626ba382c25f04b2097448a459d8b3a099c0ac88fe8cb709c438687030cb609641318a9a8e071c0c06987590a421d6a381c7050a421c0a386c9c511ee273412f87d085df15dc17744e589de13943a6873d0ee21c343bb812f01a623c2402ca09131224e45738c7513991f460198b6907051d5e1ea83d10b2e165429b46018096019a1c4c3d5079a023400d8250842b057403f405b80b60e82083c1f90eae1804548843f087a0dcc1a3836906ee0f541e886030a761654139828d020e08541c482508f8f1f1c3e88805017e26fc4e2869b11e5201640288290c270df43094829937e055c5514805925223cc69089228fa328044fd869b11fd1f1e4bf88eb0d3625da1c4c6030b2a11940fc843f06e60de41bb843907a209c4054808304762c841ce83a5171200742b78c6b0f8e0e2426647c78a061f1c3e88ac510521efc62f87dc8fa3153c2ab88048f8f) (ReplayFast.packedGroup 6 0xa415644ed82aa13b20dfc4a1037d0f0e01483c2842b099c10a40e784be039a036c4a300d91dae0158c468ed30df462d4517806e303a265c03d099504de28b813683e7128c0f940fd81fa341a3b3c1bb18211d961ee8cee8607010c18142c787b60b1a3b1c51718ed039617e80e48ec316645a64139965604e23adcb7507091d5e21f817d08cd1d5621784708a5f14bc23942af82be0aba3a9c255164d1d4614184588e9b00f408d8c12855f0acc1578c4c89ef29bc29b4213895a13dc109474b806631e4685474980862df2156c2b3055a1d1e08780d68e8b060c5d34741876e2d42235c46b19ad1cfe28d86108e7b0fb41eb473587c212141fe46eb87c21baa399c04b19151c9621784528e43097c34d471d875a08b43348b368e370f740cc8041018e10fc5f080eb08d2160c61145f1829e17c2386c17f018e2f0a31fc493075600b4204810f02ce29cc30e863f19651c2e0a78c8c8e1314545a74707888a2c8a382c3e906951c0e01f83b707211bde1f28cdb19ad0c061ee83008633050418c46f5967e0e12375c48d07f9140e0d783e9091210bc28146e787ca335a364c3e9012519a665e867e8b5710bc64f453f835e32421a0c3410b560c2c33485e08a7314fc1e985388d8f031c0a145fb91f624022bbc2f109de15dc2fd86c68d67065432d46af87ca1aa661e8c048cab1954106465b8ba6119a31cc1af142d18d627581bc8c5704cc1df80928c0f181c4f3815f14a5181e0a8816b142915f61b38604899f15f426741bf8bd606fc24045038a0611c2301c16b00fd17f613680f68b3b061c04642578062095a279c43f09e50c3621f818917290a2e173828b061a092a280c1810a01164602c8022822f0fa408b458b82ce2cca2bfc5150a8115ee5d1845280a301440d580928aeb33840324559834a042c0fc4535803e12d41d045038d5e18d404944fd849600840a444ed8862069c09a44e58296008412541b9819606e40a244dd80b22cd2269c1810c71132e062811901dd11f65a5807e88bb00fc1ca445b835a2f3222cc30f049d107e2188155026510560b68489085e29021cbc02d07560e0a1bbc3bb16a10d2e2178687165e122464581af009232da1a3c25f00f90c762298c490d4d0bb659c807a822b0bb408a430387b60e42180c18719e10bbe1b4861e85c710e41f6847c85c30eac02583e50c3e188c597861b012a024c03380e301ea0d0c10882f516bd0b660ae8368858f010c1cb429d80960f9466a8064852b008400d80ee84b70b0c373424580960f945e6862b01c507d60a88d0883e301641f8839e83df0fbc61841d585c20b4c094412f87560ff2093c1a5164904761f283fc822f06cc5e6410984c20202083c3d9071d03ee07d896b097625ca07dc4c1097a262207bc3dd03360232070ccc90855026615b82b503dd020e2e7890880df0654199406d83aa174c2e7808300da10f421f83d504e201bc3ab812e810710fc1ea83d105060a54084406f83e20932036c1d50b9e174c036806f0106045c08e80990eae096a04cc107013203ea041c0a903aa174c037843d087e020c5f782e113d1020e0ea85cf00da020c2cb809989ba2792041c439087e01bc0ea85cf02120a4c22e8389048a09cc04c80ad0152174c070806d08760f5409389e518ee12e4095808301ee23242ab885910da21e44548d23116103de07b825b0602141c1d380cf004601241498273021607d40f485570e062a5c4df815913f507d6567802d184a01920f4c02d184a038a093c2e505b2049a072c0e505c50386070845903ab026403781f50c19038607081f300da01bc21f8439079a173c14e81d5015a010c04f8397098e159425680fb04e60a341488ba903d20b1c2a78aa8858f13b44e241e9887e10e42a885571a4a347a07dc43f07aa0f445ef8bf30a8103de07d80f70045075603685cf053a07cc21f83d5079a0f440f481d5072d0a761ea81370eae27920f4c5cf087a10fc1ea83d1003607a42cb81f117be0a565f9853c83e30a0c148827117de09420eac4c7040212b40f440e1813201bc23281f10c1901b603782bb057203840ea803f00da008a0eac2bb056a03840ea82d105be049c03741d5831e104c02280f081c3158415b8109052609cc037810b01c2207c3e083e500960254317861b1026038e1d5802d00c903862b082b907aa0adc128856f01c2132c084829304e601bc21f8439085a075468080e2847700cc03e40e384aa1e743c4878d0f1631d405f87850b2209b40ac879281c3158415b810905060ae41ea825105ba0b4403780e1047610ec07141d582361e6207fc3e50129038621c82df087e0b6c2b082b702120a4c0ea828305720f54128809900de10ec071831d01c20e9c28480f381e60ea41d7879481e71e841d5881881c301bc15c83d5056e09442b08109050610ec07180e100922e1c5e4856105a20adc0ca82ee81c702a408d8271083e07ca070c06f056e15840848283052609cc21c843f0216038416f82db03aa155c18e40e18f221eec40187d7068e01943158c72813301bc085843b087e10e41ea83d10b260c1407f812f0132063c08d81170b4a08d414e8465080a104c07180e100460124163829509ae30c429d83a7060613f4141829104b6075418e834b01e6155c3c840f3868e03ca1a5c5570ff50d1e016802b0fd50c763cb88110f7e))) (q (q (ReplayFast.packedGroup 6 0x182c28385df0a75063e3ce814a80df01bc0c783ab066e113c1328a7a889f0eac5cf86270c3e188c35c86791376113a237c5f503f1113e039837d14f62bc457584c1197614341f58527089e184219bc18f0756262a0c7c06f06f22754345818f0b6e29ea0c7c68b00960df45cf86130fa2187c310869114f6151c08e8337031e1134547433780e60f9439f418f965e01cc1f2811d0126146c0d28611085a1134237859b160501be0c7826500de0eac53d406f831e099c132825509460de4019806f009616dc562833700da06542e9828308ce183415583cb09f21c222dbc04b04aa00cc2db82730556087c033852318490cde2518379158a2a0c0ca85d303e60cdc1f5840501ca0e0c61f81f88b6f00cc1f28b830a462d9a037c18f04ce099412a84a306f2020c3f787b70f7225a40ca85d303e601bc19b8b270c1a18242db82010b4615cc20682ca8fdf063c13288f112d91ab62028cc2831f1ab41d5898b1376063a2f4c3ef09ae2cd4283805b00ba168c1738287850e17a429c418f806601f431186790c3e189c32b86b906f2063a232c5090a0e12b4266418f87562cbc251803300e60df45788a7b0a1a0fac2608cbb17061844293840504e610b42de81f30c1211940c78461158a05f44e783cf05862fcc10681fb04a51ab6019807d05321a2c4ea80330c46186c025806700ca187c59784e314f60f940498b8301ea0d0c10887f30fde1ab2048c1a504e602424eac68b12dd26ee1f784d70e1123c62a389748eeb1304293453b89a214c226cc059073d132e2e08bf08113094c34f8bec80ab01540448aa914da13041328cfd115a1a2c1d4829f956a0936680887881d703ac215405580aa155c4648a7b0aca093447542938d16228a02ac0a300a909361d38774843b0f9c238411f82a2078202ac55713aa0e9c02a88f10f9901562ab88eb00aa27541d380890066155c52483470c4619e4313865704be207c41183f714f6130465d84050526145459281a50aa21554344853b15de2bcc1a984d90bce2bb412689cf007a047c173821d1376132a126c3470c4e29ec312864f0c3e2cb432b825f00f2058c2f88a0b049a07ec35a820d053e2f8a10ec05505262c9440f882300e2087407c82e706a61a224eac0890aae27363458a7a8e4b1224392471b8ba61c6a0a3c17d028d2716204842f1a25063e0c78464937f25e4309498994062dea4b9c5490aa22bfa176c15105da25ca126c515174a262412649bb843e2daa1b0c48f06c207924d7c2b501dd2626187827092f3130425d8a8092ef10fc0a5497382a23252423c677168d1dd602c8b350f99027e21887748113022404f8847127525ae1f387d68833032420c48478112027c42340eb87fe03aa495c405072d1d5621181a50ea921ce2ab887885fb17240b084528113022443982fd125524be016810f058605944978b409273054c08782c3178924ae4958aa89263120c180492f801e035a495c8c90aca29ea494c10f139d15960168b4709820964112867f0aca187465f42fd90e6022417e490187c62ada17ec55705fa21e62a38ab685fb155c51c855710f20bf40168ab3122e1d6a17ec5570aa6240455c4243873e0e9426b83bc81e31d8407880eb05fa090a093c049024d248e2428896923f10e4667491b89ae0e922bfc3f70b2a165c149857e90e70274439893a922f130453640c5807a046406280ea91e706040a448cf81f20b9a454c54f156920163488677168e246a3a7c54f0a8e2afa18cc48d17090bae1dc811f19960e8211fc3f11009022645488f3122e247c45482eb0cfa195c1bf8923025608fc0448319075a152446743198a922bfa044c55107e22a044668039044a130412c874f041602240fd8515052609b45d58b7b0632094a491c8ab075a2aba48fc09d122d24760a78c38922f22a449d48fb886223ea48ac8ad0a92235a484c3ab11a919860f3866108ad24062f3868891ff0f740cd826d18f523f600780dc91f70554228459d87ba167210ec1ff043923de217848902ce102461040cb8196052a234c187087e11a2175c2eb115223ce55483a711e31374475c54915e123a635c852688e306a42198470871309b418781851a1a0e245db808c9163031c0bf80ea828f10fc0a347d780ee1f5a3c8c4450f2122a61d5887310f3155c4564873813a211e2ab89268e37062423242eb90e621e442382eb075a154445542eb847e0dfc0958a4f155e233454082591976130411284050e9e09b40428ac50e2e054c0b2816d141e0bac38d8af490f321cc04e893a90e70eac1d488d5013a25121adc16d09121054330835a908f211c1d6893e90db05a40f1482d887e326a414c35f03c5209e0b4816f135520460d18791033d0dbe218815f08a50cde1b78336900b165c2cc80590749200e218842f1105190e62a864318851ff641584090f951fee2cb83a48fdb235c2a588d88eb71d6c37547e587c21f5e21986108f9b2bbc1d688c88f8f043c63f800901ad04d621981a902691efe2298457077e0e041fe47bb85760adc0a447a1887e14023cec44918c11e5e01081428f23031c0a547898b3204141734785870a1bd65ba87348acb00e437a423985e208e2258c56509611dfe1f48cc08eef055461d4775806e30d23b9c155179d1dc603b8c068aef0a7c2bb41e9875607a23b7c43318e91db61f98c1c855b) (ReplayFast.packedGroup 6 0xec61d886c1093117c65768b7f0c4a193c30f8b2d02c617c44d949c989122baa4d9c05907e214a437283f1076a01641d084db0906207c5798a0b06a6070435f435380b20fc411f836714fa168c629860b050a0d4c5bd49398a9e23523e3c3af15bd011e2a380468e371f1c305471383ce0784178833d13f1011e49d80470b372b3c27ec0a50f9a0722023c0a51192011c49d42438502081e13484fc808f02940238207159e009c4d9807b0c4619e42cd8a7a840f081c1218ace8dcb07840d286be8487273c02c83f1014a07241d383a109aa13641be8b87047e1434087816316fe189c30f86230c4a1ae433c864f024629ec13284c11976149c20285450b7a2bcc1b88243141625ac5768427093a18240418a2e8487062438d86e509060a9c38981e0840f009c02c8b8707e208fc562876904ce01ec31386230cae186c31d8a7f139229dc4f8810f12720b0c4fa8a05048602ec00783a70046195410383a1042e12e410f82810a122dec2d18a0294ff2b14013876900f6188c31d8a7b139e009c0878267098227d400786548e270fc402c80a5034a026c150871300c2048c3724a7d94060b9c142809a8ccb031c3a28183190e2db221bc665086d29ce14089b694e310141814a6f838a026a4f7c9ef0c45299e2d9857285470a8c04d4a2f8bca15ca516c0a5119124be21881550995116613484588cf7172422b463d968e19ec31e84c104c624ba27ec43f031213f2514c359181127ee05089468fcb00fc5c3452b886606a40a8807307ce0bb403d80110c3e1a1c3f2852b08e50426018810893eb00d40b282c301ad27c62a28ad88cab05bc1618655010127be33c838693db0ea44a249e98926121448740f981f231aa4f1c15102d628324e6c479085526ce0b1816b13a126be0258c7e8e2b13ac38a49a9998a0522366c1a70d9a107a391c17d0e4513f618784fc9123057c1b442f585ea012c5c18093042222424d2c5c51771218e39a886291c30f8c4cf489181ea0d0c5af41ff83fe094a2bac3e90ae921f610080f918e1209e0d3841e8d170ee41cf45f3888a14022f4cb2f0bd1152e2a588e0837b318c2f988ca80cf06f434580668ff3172c304468b8d1627323b4c82715891a2e0e4868b0e13151c6808a8a8b2b0aec4d741bd8e1206f403389cd0d16072411b82690aa616542a3868b151516561418595151906f601981bd09760e1433f862909c609943b48c831a2e054443e8b7f11221fe44d9487d84ca320c0a8803309760e1433f86291a2e03442a789b28ed30994032887d145117a61398096837b17a41328769134a22440de49a584ca29ec3fcc26504aa06f40a6816302a2269421f830f02920084593854713791da6132825500ca28a44d48769037a28b40a6815713c610fc187814900422c9c4fd45e984ca01942f48a2f037a05443fc87a113e917a603282650bd228ac0de87f981a2099412a815102d626cc4f887f90506151c54745e993d206f40a882650bd127a613280651452072403289fb046e1fcc1b889e889e7062427949b784d21fe2448c16b02c626da438c283174917a63d089ee839301940e485e913da2244466803309760e1433f86291906345c5bf816902a221c24f6ca67166e19fc31485e90d16320c34d8a6f19ce2dfc0a889b384ce2b1453e89b30f4227b2537c0651451299e2f481c915dd28ce2f388ca941301f431086910c3e2cbc1f281bb14032f344eac1db0239232e1418bac8bd307242f4487d8d1601942a78a2e90e32b1443e88cb0f4221c20e4c1c913991fe628083d508b1113e1408b7a8393072422747c78b463272121c1630f8d072601981c900fa188434887f90dd6275402c83f10a8e1a2c1bf828116f62a2c26b82430a7211ec54347f98d16019451541c993aa0a040e441bd8a4606f20e4c2670d16151c0e489bb14e907264dd81c88b2b0dc415541c993aa2dec5008547047e095434587f91412188434885530dd6165454983710392072c11982aa941330146738b7f02a22a3c4de87a113ed28063458065137627ee2a38a3093d3154c51949d580f202c4032c0a700c91fe634587f8937f2bc41d588d691a72bb41d588d28d9f305c367851692f31434632496989ae07bc02d853709ee10ac2b485f292130fa430848d99622340446c47f385060a4e13482aa80cb0a4c03287f315e6153457748f184d22c9a149c293075201943f9885d8aa62c423f9c9bb10ba2bc442e80650fe522f62a185451601217603285470aa62c4a3f9c54515e51fbe02b83a28bab15a42ea47d1803a0e7a3b1c4d50ec515d602585748f73130425d8a888f6f153c544473f8aa62b32384c26704ca29c22cac68b1529164e21788bc852701944e6868b0aa62a320ddcb9f17ea3212037c5930b2a182a032c0af00c9019e2f489be80cb01bc384873f0f9a0a4c0198979070a19fc30e86290cea2cbc1bc804b173e1a2c03382551502087c03282ab094209cc62c8a7e812306ec0bd830f1781019625d8033070a19fc30e8675165e012c0328c8300ce042c0a6821f03f20244155473f80de1c2439f868b12d91cfe4c683ad10b91c26037854f121217a62a7868b151116de2a3886680df02bc037459b997614ee5758409139d146e2a3899480df01bc28d88c8850f0fbc26b85e900b60a1c119451b80de26ec283c54711ad113e34588a4866f)) (q (ReplayFast.packedGroup 6 0x1e6c0bf818500961f3c4068c7f021e00a41d383ab102a0c0c20287f50586037a096c7e10dce0e9c2b0857102fe0614096841d060504b624983e5025a1f24097878a825b124c09681a90b161e52096c4930c7e1024027879281c702ac3d540858f5600ec18387e0807702143d581a707ca01d4096814f017e00ec24984310eee107c0068647165a0f2434e82a480770f940718b2f194a1e6c01d835281c7185c07180ab0f35038e025810f194e0f0c07183a7080a0c0c40a412d815604b2168cbaf07ca01d424981550862198c152c51d08a504b609687cf02421e2a096c1a707ca0104096879b09260554218838b0c961a740f08451021610142ca412d905604861f281a7179a18b45d7804b00ea124c0aa84310eee114c008851d0cc5021616d82df025a07343d582a5010a0ae41358c330eca151c3e94085829e03440d382d105be02ac09080ab056e0ad41968085089a10943c7810f0de61bbc18f86f0889b0ae46198547101d109616182630e850cb615a870f0dc6043c3c982c30f1d0a9615c82b7056a066c137832d054a092a1d8c2b9056e21c21c5cb2f165a1b3219cc2db05be0adc15d8143198a1eea120c493005a1ed43e286e7053a0104348810b0cee24ac2ca41a9856e0aec0d281a7035e1f6c5d9881681e715bc2b082b50586098c26084cd0eb1030e3f487ff014a030c07981a90f310136026858a8353029416f82d105720aec02c8023008a048419c84250fe206a42b082dd05a2138c2d2824104560ec41c586f8876308ac1d84425821e1f2a1d8c6fd09ce1bea19cc3af035301644178673008e20ca079c0c30ffe204c0d480a5008e072403387a7074e137407941a985720adc02383b0818702843ff40c1886606a424683e1004e14ac17681510022030c0608c050c3e189459686870fae193c09a847108e616b40f183390bf21784368869908490ec63d7828917490d4e15c82bb18550c1e0c38306869b0ae415d803d18550cde02b87e4860f10fc3dd42ff87561f1a16ac8c50752235210ec621043a3012164c59311750a1646383a911c5011e2a38046843b05444f541c98756019a023c047145903f625c8405072901a6063831311e5011e023893a809f05b433d4047808e03f40278069004e07241f883b509b214342a2821d08f2113a10ec027057a278c03d86270d7201641f883b50742135426d84d9084e10a40228b87047e08745798371048717440e0421d958a099c579805907e20ed41d084db09b210a45c3823f06ce07042de852709720e541c9855d079a179438d8480809f01a4023802701fa072406c84a707e20ed426c8423009e278c03d861f0d0e2bb410e8a0a809f29cc562816900f629cc56285290c4a2d242a2830700b201141f883b50742136c26c8b87009e0d4a0e4c059008a2e1c1f8823f014a2e042098c0307b20ed433281c9087233fc2578c99117a10e424e84610b9e299a0e4cb81076a14342a18073141e2bec0a8843305da0f9c03d801118c903f6023850d014a03f40e48acf00b20fc411f806709fa0e9c575881f09b20e84673816b0852109c26d84d50c4e189435c8b49057a282c21884cb15e60d9c12181c108f211dc5bd8605050a2f92121c5bd0ba21154562838104850af60e2844e839301cc28684a701b207245698ad119ce05ac30f8625057a16ac5a486d9082a060456241c980e614341be806711a62bac67385ab0c3d03f62cd80a501fa0e9c0e48ace8487099c29341c18c1a18242d185eb05cd03f607e805907e208fc26c83a10852109c26d84d50a8a207c579812986ce127404185730bca1fe207ec027014a03f4505815100f6187c286812915a60cdc50241298a1a019c4698337141503f602c83f10a5202940c18745038203f41de84d9074210ac2af856d081a138416a812901da090c16440fd959e019c1d38745038220b415b81c3047e08cc0c1805907e2029426c83a10856136c2af840d14fa119407e82ff01d90af659682bd066e16ac5064337965a0af44b5430795f2105457e42bd86fa004464a8a04854709944da40478a8e011a06cc9c915d9026e25984e0808f011c034c54315dd013e082844e808f029446489cf008e24ea026c1a5089d011e023810f02c62dfc312864f009a0f9c02c83f10a52151429686e5014a048c02c83f1076a0e8426a84db09b208fc5bf86250c9e188c31d861b02c6043c5768427009e1afc23d81c5033a1bb2027c483087216c4014810f01be036415e80bb001202fc031834d043e0c1c35f404d80b20fc402383b5074213440b18b7f0c4618ec15686250c9e186c30f86270d7a01cc014810f09c61434052833718ba01a4659800d009e013430881230546143414c81e1034a026c13982a10a621c042c782650e250a8e2a28163008e0ed405281230dd210b402c83f10742135426d84d9047e2dfc31386bd0a1a120c22683b10852109c2d88af9033a209415145b1890610141ec810719fe118426285b1103e15ca1d8c5450be10cde02c83f1008e0ed41d084db09b208fc0b18b7f0c4a193c31386bd0c5201cc087837f0a1a15142f884290dca043c24183b1014a048c575881f15e60a8c505819d08621b5c34642a386ce071453e809b0546168c1398336876311b4271844b07610c1e0d281c50396077c3ee878906aa168c183434d942607140a5834d0901) (q (ReplayFast.packedGroup 6 0x53421d83d90aa6151c50e8a1b0ba601b4233443b8946154c50e438f87b210ec21e8bf9071e10441e883d513ca135425b801f07411b9637286e982ae155c4ff46e582ae1b922acc55901251b963728067140d1b961d58a068dc7055c0b88a1485a70b5c16981d2830b061413787488baf16cc2eb46d9876a102c083422f84220a6c11746b388721aca2dac42f0b691b5e1208ac48da3060c21f87450ac2074a1dcc057077201c2364c3d9056d16562898b9a848309042a78547159226ec5654433818e05fc0208594827306cc08b8433027104b608b81b3086602fc096862c89bf00b426f45a78096169a26fcc250c01017602e84df07411b161d487208d8309945cf46bf8b920c722dac07512110d261a485b4869f0d3c46740e187fe0382281c4230a051a6628683eb0d1919ee2178485063916c659881a8833f207c0cf87fe80c3018400243c3994e16c41e146738d8a2e7a289c673002e0ed40f783cf0a260e441c983ff17f10f2602583e500fa11ac1e48b9683d3012c0f4438780662da41c346658982241a32fc65f143205540af89108cc71c5c27887308c7f008412946378632294a319c3cb079a120230bc2d515aa17e616a87cc8be30f2c1d045eb8e7e2b120a1c9a9028506ee01381ba8bd3151c58c45e18bc22a9c2a38a9c8bc3155c2edc54915ad16c61d38a708793188c30d861f165e009c1e441c78852071c17545af8a3a1c921a5c3e90695140e02585028aeb06bc2ba44879662322a170c03318da322a168c01b18650ad61f281a70eee024c00882d10c590abe15a84930c3e188c5968679055e20242d788b9004e16c45608487072e102417089828b631244566880b100e151c2ab8acb09162a622d7c493147e02bc12042b58926057c03f82b504be28fc45c80af153116b61418bea81031304040420f875a019a104c02b00c500161078005041116ae53c8ade882f105c163439b8ec20e6c01145a7805a1c72183c3e5060e1b9a2d2c197077d166e1f68bba8b2b19dc679459382a20da430f81f48b23319c59581168b1f01cc21783e9186d02061328080889311242238bf885df04040af82ee8b17180430c86770ed515c627a8c5086a30d442d7433f867e169a044c317011115be3758cdd19150ade01f82b685ff00fc1db805700e108b6112822d15110b5617f82d48adb155c4b9456b8aae1d3a18cc1d70631118e24f84628ac3031c658455d88823262212c515084914ce03b8b988a5b0f5465a452b96c2342227ec40f17f10d2e1a585030c3e33da231c43908c51386063817f088a06940a244d987ca012c66f812e899b09cc5ec44b387d201d45978611001a322a175c05705d50c560af83eb034e1dc430f8ce50002000c3bb41c7838e0c543c844af8e8211741e58c26860f1a44183868e89170ed4143448783920152235c027141111962b684c6889b016c627442584d21d4220fc1750211107654f8ab10812270a16fc2df0ae210aa040c03313de0202200c167195d0f2617a8c84813714cc10c809a877f09b43a44069889201a215bc741076e015c25882b68763058c5b18b7e871705cc4e2434d81420152196c05501650c7e4088bc08637111439e43078c8a2cbc36642dd80660df403984310c22187c08042db87e628ca15dc4a118150ae65948602856f1d046178702856b057c60242a580fe189c31286b9169230542934297852e2c242428af2852f121c2458aea8483155c54c41cd87b233ea080c15f00f5033e2008101019d06a602586c8833f151c1d88832827701641f883a0825b191409940f387e62ef2071c2b90576164206ac0a500a9030e1d78b42811704ec0cf4037892600dc2358409077e343a042c2dd05b60ae415b824b04a2145414b403b8aae1ffc06187e90f820f9401d8085034e054406a808b04aa0ae415b805701c6092c3f282730fd6025c5988d0881c7095415c82b7006201ec30f85e90495035601d808b01aa019c19b881281ab00ec042815100fe022c1f281a70c3e2cbc04980010092002c312864f0c4619e43198657170e00fc5c3803d01c61f2c40987f1098232ec06a820c81c70fec0f0408b810a069c01d81510d5e1e62042c7e1010a00ec19c814d0116187c59780e30f320f9415b82bb004e012c3578b831412322c0d28273075e052c1ea84451076151c5cd883c81c7095407183b10a8e1e9a071c3e505720adc5c182730495022e0a68b7f180a01fc3c5818104ce1e4a042c03b010a187c0458339029a01ec0128352811733e43ea408587ca2cbc042808b01260694071408b8076022c071c7e1056e0aec4bb408b80ae0b6c16f82b7039a0ce441687e50312204c40382670002002c3e588070fe2130432a4085965e0f94045809300ae1f9401d81a900660212045c00100921f9401d80850a9e151c40c8d011035021604284c10fe102161a680850672053403d86230cf21ff41c340858fce1d2c3e2403b8f5602ac01d87ab010a04b407183e505720aec120817f030a0a94024804b0f161e4c011804301161e54079878e854b2cbc15c82b70576024c04a81a504e62ed40a5424180761f82096c3390fce1e3409687db0c7e0eac120412d8fce15ac2b082b7056a1d2413782a90bb61f642e4816d0e561c9c18d872e81c702143d5803b0c2e18dc325868f0d3a038c09683390fc104b60a6812d0fce) (ReplayFast.packedGroup 6 0x23aa071c23f07e2038c1c783d684b7010c071837a82cb059412d42df92761e642b885a5177e187c59783b511d607bc2cc82df0a262e6c1398c591315169636588ea8ae313d446444ff9252232227cc54915ed0f5e5e883d6821305bc08444f58a92340457842cb87760b2c17f83e716a61a2c3f783cb09ea0dda1f3c03f0e060e541e58c0d171d0b2e02b83bb09fe13e42f8837684af01cc4b6898f07ce095a072c0e5059601c21f3c3e712f1096612c825f12310e6e1db803f0e360fc41cd813a899309cc5cd409987b20264258837300de0e3a075c76101d511361da84d707de1134371437b87b60fc41da8303084201641d084d503e2086c2d983ff09b61b2c2b884a7099210ac30685a506f51e663cc8ab28f830f641dd803f0722102c1bb84c506a608fc1f88bd119fd1e662ab8aec81bb03744818454873714d41cd406d87de01b45d5448f87d632920c7c1af0e66323c2474089831e0084044452b8fb605a4295471587562dca34cc891142116c61d588488ad316c45cf407d80fa2d2c3e24563804e00cc461435d847e262212ec25d06b9110e22187c0892b0eac3cc40898ad20222248c4910929137e23680d88437166410d44198756137a201c44108050f2601383c884eb01d413a429b87b21062118c29b046102262b18088871f0ed41c7466380ea1a622d5c7b90b5513a633184e90e291ce6211834a89df0ccc56244eb8b321fea199c4eb06660ea445b44eb866622fa273c4e709de13ac39c433592aa239c0e48ae886670eac1d78ac285f30cd419982f916b51f760b6817310d518de5c284850c6d0bce249892283b3076417947db835e05a424746f587ca1bd223dc47b074914ce0af84310a651f66249890a8c57012c31547d7874e1cd23cbc4230f2d1f566808ab48e9f123456e447187c212343758471074e108c5c947198262002466c45178072145a38bc03d04591bd66728cd30c3e0e9c38246e585b62b8a28bc3a90dea1d3a228c5170d461142334c4090dc9195636789ce8c832894320815d159919065128369163d12fe17f823d05ae10aa084c2c3021200d43208622866312fc32a431386260cc2247c48f105118d60d786348203040467289e6892b1254524422d818e008a113c22d044e2332273c71709ce1c62113c22d1156089c451422d845a2abc1158a6a8bd300b4334838481bf153c2f4407f80fe188434886251692099c2498cd7074e037a1aec5c306b90bf621882fc8fa7029447647cf90a2029447747cd914e02944ba47cb91ae02944ca40df82d6172402780df0549055e2a38b06812302440ab47c98a8e2c32380c70116151e5e344879712191f1e2a98ab88f8b05d44d240f3985203ca06fc4b901bd1f061e6844117f20dda168c2d119451eee2a389808f6b01b42584319805a0c623d7c0a110b50efe0c883be8e93266405288dc82f305e45e3426f84de065c3a447ab80aa25ea3d3c05510bd0fd61fa8a6e8f3725740bf89628f3300b43ad4797834a177c23a479587ee2eaa3c9c3f707b22eea3c7c40500051e3621f8baa8f170f742cd44e584d20c3c27247898a8e251a3b8c40f00d22fe2352c5c900860f6c1818393080a12e4352804e85ef061405b42f185e20bdc117476b82fe328a2bac10f0ae91b565fc8417858e105c36a47598032331a3a8c16d02aa21ea03bc07719a11d3e1d48c568e8f0fcc6554743884a1b5a39fc311049d1cf61f98baa8df719dc37d47318a8e226a397cbf31195104620884c5058d1cae2a78a5688a3102422845c599ba1cd22bdc5c5092215ec08e4727885e121422947258d4218ec00140f784de0b4407b472184de03da0acc54714b104b60ac812c8e3b10e462246e98bce1ba2307c64313cd0ace0ba8a4082ef05dc36342b185620acc30742cb8b120bec16546418c7623f21e8c53907de0f4225ac1b307d2057c644421b8b0a2fa206dc1990eca10fc06d40df880a117206dc0c7008205142b081d317fe3102001c0df0006036a07cc2d301f2074a10bc2170436008a10cc2190ae10bce17984b50c811c6e1db81f082f70c3c0bd879704a51c4e136825080ff05a4133807e8c5705ac315470f8a8e2b821bdc2d706f51c0652b848d15dd1bf648b8a9e8cab00cc637459f8b3e15ca01ac0350ca9162e0a8858a89630654258422f85e208ba359c49d0d6517e61bf85f88df700cc1c246f9808222c202ec3ef00b9070603781c08de70fbc4b4465584c21952296c3cf0a5900de0b380368de300a43a3404783ae011a1a6c0b9069a02da31ac1b313cd07de0fb84aa8c5706bc64444f189e218d22c5c00f00162cb4597862a863308ac1d6858a81b30c6406c468b80ae1a2a377c5df1a311bb6544826504c624ca084c16f0211106621c841108160cea074c0ed083203a2315c1a70c551ba61f985368dcb344428b453b8a762b3a31fc2d50bf22b3a0a4c63f0291121e2438b7e8dc70ed40f7465b80ce210a25ac0f5067a185221dc10513990f4646584b480fb00c4130807c867732ac5ed423186760844178823082af10ec0ab83d110fd12c6251865a87a31b8c0ab816313ce02bc374435387b21c0c20584110e82015c1db803f07a210f425b8353096215ca13acb2f0a1a18440068274887710ec371c157141512de2cc85970739119e1a38b3104e910ee371816f04821b940b1815713ce))))) (q (q (q (ReplayFast.packedGroup 6 0x153c4c987c30916265a014c0ad0052067c0c2812114b20484108872a830b06144ca42b3933a0ab616d89a2830b067c1088398805300a42a78a191376286a014c19f0052010c1ed81850a9e295c108876b135908461da842109860c0c1ed86e3089a1d1c10d418580860f6c24982ad009606140b6854f0422328c0bf89e1076a26f41818263080a1a94656850b0636277a0c2c18500860f6c108876b138d0ab602183db04221e6c651421187b60842014c3db0052084452c413d84d616b4168813d1755084613585150b5a0b4409e8bfa8053043c0b3849300520f6c15985c90a9e0b7c1f2804b053a10041d38303080a013c33082d90d3a1a84353835706420b0c597861b0c761944352805101fe018c285821106361fdc15642df85ae0b0c16c840506060ed44c942d982ce1c9402742d7951226ec4ba42b3830a090213ac54704e90ab60258029021e26bc156806303ce0ebc178429f885e12ca146cbf307a109d6570826d9376093212ec4e507aa05ea12dc4d708f614e212bc54f148d09362a78ade807300e464b42438b92130465d82270cfa0f1c474423d8bee01c2113cd111975071e1f681c70d15085e222831e81c30edc02b8b8f0fde038416f421587da32aa0f9c02f021106561f1898081470f8405140ed858605bc06b40e9865603b42c080e883232ec4184825c81c72b841d48b0e819314a4071406f80de090a054c0c9047602a2071c54f0321034e1f28c888193155c05440b989aa167a054c0c91551028e1f288e080e3028c069804307b602e405480e300e20652071c411076a0c0c20580e2815302e405180d3015201c455c822704b622a205cc0d3015201c455480b9016d034e03880d3153d078e1c48a9881a71e6403880a9155228e4069805512f606bc11d84d91159014e1f48489085e1054029869d0a1a12ca029c1af085e10540b6869d0d4e2cbc34384b30ca2322c028809708e6143c0f180531a0a0d1451440a980e2028c55480a9032a0ed4181844d10f106564548aa881531e640388ab9014602a4554819515522ac41ee854700da2ada0caca9f115a0eac01686fd0f0902a605480a28167306c29340a380e2249c0598799044e028c0388215032a28e413881f3115a22a45fb897b0096121c4e141f387c2151c2a781f3156211f44bd41f3915e216445988b502d60ed41f787390dc5065606983e103e6085c1268691047a188402a8194849b0f84456812f153d08f6348868f0c422cbc5bf8cf9113e0304399895f0f42256210bca35111a0eac09787150d22148c37d41f381a607cc126823d12fa22bc55081af09b107ce1f08a35147622340198216832b33e453440d3891a28e2059c071124e085405180711572095c0598055153e174c1b984a30c12034c0f9819507b2026425884cf087a1ed42374257842a089c3cc807104ae09b4138c8a90d9621e2136c19f115a22a44bd8801009629b4360861f0a8e2cbc55b80ff0a26132212bc23d1561093602a8a9e847b2a7c24283e1006622b410bc3ab0e2a148c3c24215844e01c411d40b9849a085a051c07115721e6412b82151552028c05c819f047a12fc05a87c1073508f62f0854f1a022a92051c0a3042a2aa454f823d076a02cc26e8878847b0f64036856a814708540cf8a9f124e028c1ec8a9906a60edc02b87030e82102c10b826d047a25ea136c3d9094605f43ab81b90b9610ac5fc82598b2e0e8a10ac927042a2aa212bc071044e08ec196423d81de27fa11dc54f053d089e0388aa8842b2a6455880e703a710bc242823483231f5455b411b821e272a038c557056601c456740ef85b2187c10a40718aae01c4064834c818b0dd42b080c503a501c6579807101de046c1ee88c900da15244df85651505046e19680ef95e613d403882b3094602a402f81d70896096409587b90aa224fc3098387080a07cc138875d17ae126a04fc3ef123501c62ab82b3159e2bac0648071069902161c586a318a901c60388055131501c60648071023603bc562819104da0e2453d8055010a1e64464854909821594578882314160e9c28a84d707de06cc04f8b3500ba13dc4e78017175203aa077c79900e2032408d8a7b085e15242e484c101de23245788823103e273c28a8b9b09ae0fbc020818b05220a345d480eb074e1592075c39d00b603aa08dc2270f721544466804b0bf217a2077c1730cd1032627a837a80e3155c26682b30f32158c0388d01019215244a040c980aa0df412c823b0c3e13e4217825707d209d4578407192761e6415984cd0ac61ee402a82590476184c30f83a700e215442b68af5131a293c1f7870480e32bac3dc8259047615241c384050c260e9c30f837d00ae10bc2d2803d02361d3403880c90d32095a064c05d172608f416b82fb01de032421545a584b21ee432a45638ac634042ed44cd85661e642d28acf00aa13322d2c32d0ac7154456a44cd9276158c1a3861f165e23244c588eb07d213345c1457187d211f225fc3d90e06102c1db8b510b0a0d4c1f784b7179511f6013862a8567155c1594465891a242a1ebc5130de50f2e0f8875516f50b7e1e5870285670b7c1bd423582ea0aca10bc3b700ae00fc15b83cb073e2e3c3b08217046a0ffc1eb845c846b08d425f42b388fa0aca069c4a30ba6034a1ebc55f08c90dee2a88aee85bf0b7c1da8303089a) (ReplayFast.packedGroup 6 0x105c5f784c703aa161c14a408380da028403680290e1e055c11f80430e4202b42088bf7059a048c060854700861c8436b8083151627740c3810f02c9030605681588107286c4ee83c3132901b60148083051601b40608adb014e06144dd82570e9e26ec16a80a704ae05f41de81f105122dec0d281b904ca03c408d83b1136103c61448b7b020a10ac1ff80a7030603c400d87528373009c5b883e10a9e2b9a0becadd07c212340be418581060a2c03680c105122dec053805907ee071412d83bd148a0b540c283f905122dec1fb805904b607c4213843b025616ac3be418582fa125c372417d804e0ff45b8869104ca0872060c08300da00a414580a7030a05f41ec82130d96153c52b8a1901822c2a0c2c79302fb1b2c149406d810601b413641459376153c572406d8516020c014806c80df10fc0be814500320334037839280db067c0c2819f065601b4149819f0656153c02581b9074e2e0452b89db090e058c58586af034a154c3368b1083732a24132846b14ad01b60cf832b0526041c2a7819f06562a240cf834519f2187c5978265033e0cac1f783e5179a069403683a717022c2c4ed876f143210fc0be81b90bba08443e8406d99f2187c311861b07b2067c19580270c02154c10f83ef11962eac0368349087e1fcc32042938a9e2c12145c08305e224da138c3d9042710fc3ca410787b2166a041c70f010600a40838213047f151c14d4213833e09c414980a707e208fc1c78cff0a160ed409d84db03e20f642278519020a17d4215840b0db20e4425c8c0d0426006c2a3828b173e189c35c85270b7a11842be84a885170a0412a809905560dac1454293814e251c023890a84e3067c11f80d2820f2c1c02380a714a5020e01480830a36041c0cf81570526151c07782710542099454542a18a9e11ac53142938a8e0a4c14dc54f161d0a4e21c83ed093e2e7406941079286067c2a387b30a9e034c4a940ef87da0ed425b80d3876a0f641f6829b19560e44083801908062fe2041c02901050266132826714e9020e28d878902ae1f2404185470096153c5878bf713ba121c52c40838a8e020c2a9854f161e026458940838146154c2a78b0f17ee2c4c2a78b0f09460de404182cd01a60fec36b8a8b13ba03bc161816f0e46286a069c3790946009c36b8a8b01de1b0450d817d01a509c61d78b0e8133128c04c42598b320962069c6230c36187c597804b0ab23212014c029115a034c0148a9e81a700a413880d2848305b40b089e684231d8421584470289034e014824101a6067c10888a884eb171408b4241805221e2069c19f01a621e41f7892704821ef42a98ab90a9e25fc26b85130a6e179c038424180960f941f7819f14722dbc67383a7075e187c25b8b2f012a09cc2ca8ab481a7090443c892712f6009c02582330a9e2ad426b89ff02be034c2a981a50eda2ae2120c87904661d9c3e342338aa601c20cac3e5032908662a9805283f30a2405c8cf90f6d06360238840805309d4014818c837f149418e41a18b5e0a7a0c6c19f0a8e235c093c32b12710406133854f03a6238a07ec54f109d03ce42888e504ce074a049c7dd111e059c43740298a8e00a2037c4c517f211245e8831702910136207855c805309d4014809313f6153c58780a7004e067c52c8ce70202339c3128b490c9e154c249806f009a2772037c045076a04ec26d81f102d6124c11f8b0d16262a2c214836704ca01bc07e824080df0ed40f884270852011409d84d509b608fc26985d100de286c23c847701e623ea080c61f02d6124c039844b08da0f8421780b90cf6129c292851d05421b7430840f396f6181420282190729024e13a8029014e1b2c05080930187153c4a2409385121b2c0498ce70172154c2a782fa8127009c1448b7b0d96030c079810113ce188c30d8a550aa60a2409380931455049e16d8a6481e7071452a40c3804e0a24242842f017208d467c8101084a289a05cc48507c2187c31086870d221f5c1e54093875e08ac06181270a6500a613a802906420d340798831128e009c02583e500ea075c225819f0a9e2a2c5878835106e33e4132861f0c4618942a98b2f0c3618ec5a48b131706024c1bc81a505b212840c680d102e202e450d81b1017e06fc11982af03420b0c5f381f884672c4c1398379151609941fd8b97043e0a4a0dfc43119f218945a486270cae187c132836f0a42147430880130dc208e410540b989420fb41da84451a2a06fc2408429084e08cc2f28bf90a1202e4282418d804e154c58984a1034a20d402589dd07921c1c50d815f03620d4c0c68acb07f60bf21a9c1d703f2042c031823907f61cb216cc3e5009633e430f8b2f012606945c18273004e099458684b503a6286c12e8aca81e70b64190819f0a9e009c02583e506562a2442e8cf904ca187c5978b83012609cc0d280f3161612d40e98a19084a2b22195c35306550b660148357033e153c1ba85f705b10dd60cf832b0aa62552195c3ef076a12dc19543578052067c2a7894506a70fcc1da86e309ae12dc21484270a2614dc27b85ed04662fe4282434d84ea26540cf818485af099416b434593261f0c195c3b509160f5a11ac26704690c8601480b0863f153c4dd8a5685f72c2c16d8b1085e3067c16fc54f0aa60b663d689450916252207ec5c9009e03f415241858aa6)) (q (ReplayFast.packedGroup 6 0x13c43a89bf006d013e43383e502da33ac0d289bf0926335c3488697175e19440f0810b0df21014027408b80aa234404680c100da0154014819f0dae022c1bf80b90a2a0f7c59e80e901e61e1c3c1884d043220fa079c9bb020103a6420812f0752019a05cc7310a8e05b424988511a2e099c2e486250c420a945a486910f7d022e1bf80e9092602e428a83f707be2cf45d5808b108a2b1c4dd81f8811705b421683f70afe1454140844f1376070c0a0808b027e04ac2d6869f03fe0a9c3ce835d037a16842738235109d02e60748281011e020c68b844f0172071402388e481d30a04420888f02ea113c0e28126811b0154060806d0052046c07480a1011a0ea407988dd137603ea079c0e9014209ac07982830a2a16b45f983ef0a7904f64dd8864825f26ec44c40f38fda17dc39885b70a8e239446087a90f4a014a046c145011a0bcc40180f30b92114c5a48695023a218a079c88f10f60c1c3d7408d912a220446d808d0d1e1baa074c0b106fe0a0404780e9074e0ea4079812f09ba1d22097c3a709ba13bc080884e81e705140798895008e237a079c127008e03cc46040e980ce212c42689e907c203a2093c841112e02e4684411b80aa03040368029023604bc09387ec825f09ac0974127824e0b6c0904127814209ac09e8127025f0fcc39785ac824f04bc2a98126827b0b6c09e4145828a22ec44a8153110105161208751111d04f605088d10a8e219c4438307113504be2a588de824f227443483071111046e060806d00aa00a42fd8107023602c2090c547137d046e01483a9074e01b402a808f0236213c26e8082823700a41bf83df075201b402a8d090a8e18944df8b4905b61e54216889311a2132c46c410780ce03fa081c15d10fd03c61f680f081ff151c42882db0aa6214a07dc54711bd030603680ad018103a61fe86910cee2d1c32d40c18052015403680c100ca16c2060c0671091023646d836910c101b6456805581821f1c060802900aa02dc2fb80c10052023407d807103260f74251805506fe067c21c84630d662ddc202806d0b9e0e5c0ca867507da2cbc0748b5508fe06945e687ba81d310e41ee83ed173a103419d408d811a03ec0608029156208cc1d580ff00aa28e4074811b12f503a602a80e9005a0eac1be8cd70d2219dc1c289ff175e124c21881550a3e01da07fca39006e270a046c0ff020e03ec060802902060232074c3e512f5023643c805506fe25ec2a78ab509ae023420e83970cea154c5978ab9179a06943b6408d8a9e2ad426b83ed07561c1c4ff812115321f1c0c5804109ae0dfc2f383730eda2e3415d81eb01d20232090c43102c215ec28a8cb91571041e060823282070f943d540ff81822ac207dc029065a030606080a10052030408180fb01fe26ec08387b90929041e0e4854f129d03fe02381c912a21254260892081f7072401683ab014e243c07d83e1070a19e43498465025d03ee0e48664818303ec1358029018203ec07f81070eca049c0908127027a1254260896e827b0f741d589710c7a151c563899f03360b42090c95b0242255a093c0ad12c9041e07f80fb018200a4093826b0eca012c1d5856f005a04f408789af194e0a7430c84830cee0e0c2028301020e27ca09ec04b075615bc08389b8824f03ec2a380ad063e296207fc0c101f603fc2a3843907ba0fb45d5899481ff03ec13580fb0a8e02b4060876508720f74014873d005a0eac07f8383080a29644ee810f194e0a744988a1a81ff0f9433a867f0cf22cbc30e8693179a32144ea8a5880db127c21c83f3173a01b207dc0290392030c01481c901f6151c4dd88ee81f700a40e480c30052151c02583e500ea072401683ab06fa03ec2608b47083207a433a822104522cbc1588bcd01fe03d41a1827b0cba0b3c4dd87b081f726ec49040c18182028407d412189821252082c3bd08361dea07dc12702420414014837f137604f407d802d07561e142a7899c827b154c2a782ac824f00a40828127015a0302093c9bb0a9e2a240838a56824303040148991015a294c0838a8482370f9401683ab19d606941228bcd021618b435686f8820f0f941d584c1168e07a433a8679165e1a4c50041058a36055c06080290756012c05681050a8e046c53082750e6a279c34886930cee186c62a81071359046e02583ab006e0c1c373856f14461a44349843313bd041e020870c820b00a40608157015a04142a383ab146200dc09086f7137a13844fb41058a8e0eac5a386790d261b9c52c40c18052072406040ef87ee0a2402c825b16f503060608029020603bc4dd802d0756153c4a787b90f09040e060802902060dfc16d85530a9e0cd2081c9bb018103be060854f1376252a060c02903921e22036c3dd19f614441f7819308c6127c5bb852d0bae109c38e402980da2a7c03680290182041c11940c1818201b411940c180da00a42b5819f01dd00a60368029156101b6060806d118903c65aa839e818301b40cf812700da141a041c83f031a2142036c02900da020c060814501e20fbc1ee826b050630cc28a813d0b5a23fc14640f19376020a060c19f065602841f780c100861c841ed826b050630cc09e828d0b590306056832b07b60fbc13582831866145409e8bab0b5a080408185b901822764078854f143d03c64c8854f0786296a060c26f19da) (ReplayFast.packedGroup 6 0x468080790dda154c1f2807f03a62994049c2db14bd00ee01d801700023404052854f1332016c1f2854f0002005c1f78057076e2e4c2118d010d922a2467c861f0d0e02bc52d855316360b6c04988cb162a177c0d784748127005c0008d010d920b6c31b407385b62b1a02dc017066e000405582de8077000400b80239a021b22000c87300b6000400b803f07b2151c01d804f0d920eec1c8840b080a2f741bb8237066e015c17f825901ca042c5fc8a591516277467c80310c4618ec38585531436008c589405b8002005c01f854700761c844a3404f815e005a01dc0170156151c00b800107b21b241dd837717ba12e44a386d7002e00fc00083d9072210142a389dd0a8e00bc0848a8a8047172c1b881890625004e4c2841f151100060008017000f02bc0544001804608cc0008547151e00040118547162e2974027899b035e123441c80170156253441880a300ae0edc02f8cf904ca187c3128b2f0c9e153c06f80511916074411b800b1722042c02d81e5097208c435a4001809e008c2a3803b01262964000800704ca1eda003c16b0c06187c312854f16922c740d089a08003124c0b5801700ae0edc27182371722042c003826505ae2a4c29f842f000206fa003c017076e015c11b8b910216016c25c80a300fe124c0b5807304b2017c30182a50c4e187c31286290b7a147432b8b2f165a193c5a481e103ce06941aa833d013210bc0d78c4b0d1a261c3e684050026001c13483e70d6a08342bb86de8133267c56386cd04d2288c1558449061e09fc13e80cb18020cba049c0170156244c049854f12a5024e24988310076005c1db805704b2017c11b80ab172225443e787b10216016c0d78219126a024c0f0864d0c962ebc0d04093898a130c0a6816702aa23e448287710f3a031202dc057076e12ba011c547160e005c01d805b009e02d42a38a59013a151c00b803b00b6015c1db805f0926008c13280990f9a154c2a78a9515120dc411b8093172227dc08582b500121dca011c5470a9e2c3c04e86030c4a2d24327854f0aa6124c0b58547002e0edc02b83ed073e109c214803b00b6155c12c803f088608dc5c8810b03c2079c0d283550182008c175809f07ce101447d8a1a80470cf4067819d024a008c17483050a1212e415285c70b920d8c338866f0d86199c2c6833f0e3e091c39440c186aa016c0498b12813f142425c8bf9054a17bc2de84810c0a07da04ec547002e00ec02d894681270edc02b8b9104b2110c1f6839f084e10a40e381250b4614242628bf917a20c5c2f285bb0c16173423c8216811b0e3410a821a809f005c0528233002e02942ab89010a8e005c052803b0aae2aec51e8017014a0274496807f15321c6c2138429076e04ec02b82590aa615ac55c84db09aa1744046804f05cd02360e5828f16f501b63ec894280b70edc02b83ed073e109c5c7825907b6108418184ad0b0a32ac2b94029877e02da00bc0170aae00a202ac4d70a261ba4038404f86da168c0e084770c09005e2ab8016804b135c1f781ef00b610aa00bc08d002e01b402780f70049013e02a88d10aae013c2fc806d13760484027c557013e005c0368093009e015421280e90dce0c1c348884710ed027e049804f00aa151c44d86e70d2219dc5a388a68127155c060408d80aa141a027c055009e01b401280a100aa217a045c03300e60df40b58ce5085e19ec68d861e810f00743b08b93013e0ef2041c3dd175501562ab805480b300740248c931741013e14c87a6806f13742fc402580aa2124014806d00ce048403389bb0bf1005e01b805907ba01b4027818705a2067c014805500da030401b804f00b20f740c38ca3004a224c00b88a50242151c260875b11c9005e21f83dd030e328c00c8ce304d6005c3b2837f07da0c6c5ea84eb04921fb424e891f060214b42e7842701e20e941de84fb093a247c29682ab084e17fc1714059810e013c060806d00aa00a436b80b113760a0c02c83f501d203f402c89bb06fe05a4684861f0d0e019c1d3828503e20f842468796809f01b4027808707de0a0c28a826b0e5e093a027c0c100da0154014819f009e021c0458083111e21ec422885b0b262b1a041c0830a9e26ec427408387de019c08183a70752342425b861f010602344418855110a14ac1438888811b019c1d4837f137604f42c982848117021c0368055005203fc1bf8067075226ec30b408780aa141a041c85713ce0da444b404f818201b402a8029009e021c1bf808b01060e9c26e8332811701644dd80fd13760dfc0818d090c3e188434386910116019c1d4828508e22212045c12f0752320a043c37f01de0b54083408380ce2112027c06d00aa023c06080830052019c4df80471a0500de02a88d101160234060806d00aa00a4027803705e6028405c8093010e21bc16488a109821142043c08710be26ec2a7855311c61e8c3cf8052810f225c0978517111500de014805500da0304046808b009e03a422283f306fe0b6c5d585d901e6024c043886f137613bc01b40878b9226ec1bf87b90256021c39d40f385b6176407485eb02fe0b6c249816d0b9212ac39b40e98a9e04ba027c08b018201b402a80a11126013c2a388c10f521e94472821910cd02e602080c702fe328c1e68ce90ac203e2027c02900aa01b4060808d0116224c05085471182))) (q (q (ReplayFast.packedGroup 6 0x97c31285690ce608f45a481a504e6145407787c502f901a6012801500d201943cc858f00d9009601280f7002a03cc078807f00e2039203fc529006a03f421783e909121ccc0d7862d0c622ebc32286ab082a11cc36b8389018224bc1a084ec804b03ec012829900e100960348015006a017c012808300fe12ec1d6800102560412041c083020e027c1d68085019e028a03fc0ad00fd00960cf8069002a01b402d80250132033c090402580da04741d38025050e06042528297019217040c240cf8366190a04cc0ff015a040a034c0fb002a00d40348299047a0324087803a80d301a41d3809903de01b4281803a80d3035c03480ce81330e9c1d6809902020fbc0c340cf805a15d430780ce81af00b42ba80d7019e03fe0428742802b005407140d58546019417080e8802b00d400a812d01aa03ec12f805f0b2215a40d280870bba048206ac035002a04b414c823d01aa155407f40d5805a04b41a3861f165e189c335825f0532012c243856918b209cc06a41898132083c06b412d825a04e6032805a825b012c01d848701f5005601a80e3002e03ec1ee802d06fa012c03a83ef0f1a048405f81170efe04b409c862d0a161b5c184801503f61c4a0b9c51504a6049e0b98540821f043c0d78733191e0d8207ec0ad01d1035628a8079047a01a406a843f01fa1b5c09381908293130416183290462001207ec189061e052201ac08b01f2340407e87b90256024c04e80e301520994367806d00ce01941d3803b16fe187c59780350a9a032201ac2db01f6058c3b78c8b0242002c01a86b50dae087c0c484e881fb0634045406980d203f20c6c017015602a20c3c70511ed0516000814480e315540384185883600043c041838a2a1ba20c0c55f0ba905f60bd86d682e708f416240b3804e17240594165839e129c388415d87b6340415b41438dae1764131835f0ebe0aa43bc40a383c6028a034c1a70c71006e134830f0a0206041ea833904a2006c13480c70a0226dc0348181061e0f54223827f02861b1c12882e510f90566134873e82af2cc467c409b84a2026c125414f98d20b342c482c680ef01dc3168cd8827f0b2c09f40f581ea07620a2c2630485050622c83d509c904fe30583510c1904ee224813a809b0134250813f0c6617945fc813a827f0ed402283910726085427e413b876a01143b18ced072903f631a80fc81db00c4076406b8276005c0a281d7012601ac09081410126075c091812901c60e240c386d7027e0592035c08b009601d40eb81a7091e18b4317861b02821914035808b005604a40718209017e053c378891d04060f1400a4145815604ba0a0cca90ec904fe1ee82cd0b061624234413d81c60f0c090413b8076005c056812f8a92016a000c0010a7504a600084fe824f00043b44125800224a2090c0011415047e000881e823b0004411411b80021262084c0010765041e0008aaa8207000449e410180022bd207fc00115f903f60008a4c81f7000457640f980022b3a07bc00113a503ce00089d081e3000447a40ef8002275a074c0011355039600089c081c700044e740df80022bc206bc001146d03560008a50819f000452540c980022bca062c0011039030e0008820818300044d340a3800227f204fc001155d02760008aee813300045274093800229ea045c0011191020e000892480ff000449f40738002262a036c00115d5016e0008aa8807700045244017800224ea001c16f0005004e0d38c8880070b0c019800301ae0e0400780348003005c000803b01aa004c680851a8027016c009803b0d8a005c06a80011325016e02d8017007603540008d01002e017c4bd85470f95016e009803b002e035400081ed00ce25ea000c557002e08ec00b8057033e004c1f2803b00ce0e9c12c8001046e3404039807f0a8e33e4260861f165e2cb42a98083002e017c1f2854f098233e430f8b2f00a21894327808f0a8e20c41328067074e01940cf8835161a164c0d7848d01160b8450d81d1160e002c036805a8107340402b825907da2c4c1cf83a1084e10a426d84d502522c1c366874b1436071c4ee407f802e004c01d8709000101ce00b801300760004680806502b101b610384f3061a09f43ac82d3069d0006033854f00ca2a242a38cf90c3e1a1c52b855300da0e9c00b805707ca00043808b0b01c606bc1f78b930dde232a036c00116220b6c071403b802e000401d8d010e1d016e35a86d7046221b2009c0130466005c055805a809f098c20481730485004e00980a9002d004e00b80ab002500ee000824c802701cc009804f007601b44f6807f100a047203fc7d3002d01ce00b8d010f1100ee21c803b07e6020c02dc01700763404061403b90e6005c0558788802724dc000c557002e004c0648000803f069c08f40138026016c03c8017014a0004134842511e216b400f83090a9e0edc6808b930d922a2421180af0062197c03d861f0c421a1c348803b12c2259c238807e8077005c68080790cbe2a24018807b0c3e2cb459783ef07ca00ec2a980730d9a0d2c51282db144101ce4f38a6506d2024a01dca1f14b6069c38c40138a9e00ec00b80011a02016c0528073130a004c0ba85c90c4a2d24393807f8aa60aca039c05b0a9e005c0008d01151200c401d83ef0aa6013c03f8a43159a1bd4039407f809e00ec02d854f002e) (ReplayFast.packedGroup 6 0x9600180e30ad2009436b81390076164c3d08120804b0984049402199ca187c3438b2f07d60152005c50d04ce2cea001c02100020094017803b01be03e40b183eb06fa2dfc313861f0c4618a432b86bd0cd62cbc31d867900a21524331805b00ce0124139827904ee002c01f8487191204840d281410dae099c2a18003008e024a001c6d701860314049826702c6020402780030292101c08885bf086d002e00080df004a00ec01080f916fe189c35e861f165e0df431486630a92016c033804904ee09e41f580510cae002c02585430186031401781090d02024c30a826509820b041064049874e000406f850d07d62e0c04a8097199a01240d680fb07da0e8426885310a8a150c2d485e302121a143694055891210bc0d7829f0a5e333201fc163005e004a010c00101be00fc0b8844b004a034403c83eb0a1a00ec5bf83150a92189c30f86230242016c35c8b2f053e18ec07d805500421b5c0d182670a86172402c809d0a4e0eec11b84b901262e4422e82c302161e3a010c445023a047c1f58269061e01741398097034a052c06580e100420334128809b17a20f3c262837680bb0c3c08f84590d3e0f4c1e78543013a1c0c3a0808d0d1501560128079011e02c201fc02500f2023c058805d004a00ec5bf800101be152402d809304ca189c35c806d07b2143408e811f01a200fc1dd8377072212e426184c5080a102c29389e503e62fe45e885450b7a1b5c18885bb02b2032413482f90bca0dc422f813e804b00a41f580250096075c01780c50186015403681711a161aa430f86230c520694597861b183e2e0c02d827304ee024c132854501920de403786d704d2097409081b10862018436d866280df099468586230c76186c313866b02e200bc2e482c30652018405e810d01d901861b2823902250156030805d076a047408f806100520fac02e802501260154132861f0ce62cbc1398bcd034a01bc090859101a603ea037c3d900dd0186038806100b501c60148025009600bc233406180ca03e202ec02b0051015601286c10125014e2ad8567062e0222023c2c3168e130403080028087019456e402d979a06a41f58b0c804b00a42948025015e022a015c543013900a600080de804b02a448a402382ea1afa00cc1670049001e03980070142001c06f8047014e00ea003c12f01bd00164688a8502ae2c0c3998a528003001400082db019201742a6809c800b016c2aa805501050006014809304ca00c406280c30a2a000407d83e9000e022c02586c10ce6189c30f86230c4a09cc32b866b165e186c31d8b491916045c0d4803b024206940da81b702f61b5c00c806d085e01f40ba85c901921154002809d00ba08f2002c4bd0456082c002806303fa0afc5ae8114803300ec13280c501860f643a285dd028e038c00c80bb061205bc1618c2d06460c9c2e18238800f03ec01180070075008e0498029000233e430f83ef00460edc382806c805314540008043039a0fcc03f808f0126005c045806d00560f6c6558c7d175604842168441005a016c01486d70b92020c0b0811f023a04dc36a8bf901c60b1c05f82c3080a0372016c5150002010c0e6806d002e024c03f82db015a0324255803b005a12442e08142808701fc00b80fb008601c402d404380020f6c021808b018a030c13580ad05a216b401d802d029a0c2439986d70c5a063c3228053026a01b42ce812080ff00040ae801680ab032408f811d00aa000202ec11f06560002016c08b0076000404782f7005a04f201cc30903ba0c92016c26f016d00960aa80c0800303e4016803300720194054805b0116097c1a385a70c3e027459784d70a2a000409081170049000626b80a901160fbc000870701f615a462c81a504e6049c0bb4039805a01e404780390169009601280fa807300b401d800100ce26ec04e863f0976015c0498cf904ca187c02e812102a2162c01c405d8126099401e84bb084a08b436b81fb02d200e627886b4805b00b403f82990002005c05480410316022c2d3809d09ae145401c8121004a135c054808b0096047c08e83ef000203ec0438bfd0c5a18bc33b861b17860e9c02e86bb01d605cc1488ba880730a643838070805b01fc0008017010a022c02585a7007200b404e40258dd20092042cd010107154404e407f802e016c055808b1376027418c809280d309940494039807603ec0d7808f191618b432286530cee00e403680d906b61b5c0cb838902ca055409040398076010407d808f03321d9406d8255024217f436b809302a6130401c8c94806b339c3128b490c46186c30f8b2f0c4e19ac35c816b004e012c13385c901660f041e386a908b6014411a845503ba076c19480630af2088a00ec1690d51005600d80b8800303e4071801d0002005401a809d00d201941d6869b1906024407340698096169c1d68c5d03110076000803500be005c04e863f0b4e2cdc02d867f0c3a26bc056803a8003000400a801d00ca016c016c4d70aaa060c06440258aaa032200ec035000200b4025803b024a2dfc311861b00c626ec02d8225012500064dd8015006a009400b805b0f1601b4000801d074e1594049401d89ae2cd400e8183019217040bc81210862056c1138092804b017c04780b6802b005401a802d0096009403480f701e60fa406a847d096a039407480c1068e)) (q (ReplayFast.packedGroup 5 0xa41f58019001a004421880bf034e04cc3238631179a022a008c00902410036055802480170014071400980760e2436b8005001205b422580f9028a024a004c005071200940a780ab04d61b5c01d80e3024604a404982c304c61bfa002c0050dae00ec1c4800a800b00ec01480090242003400885c90052143401283eb011e031c00a8ba1034a2f3431686b70082328c1ed80f9000a024a008c0250156022a006c17f001704840148009801200341f5800b001310c428683eb00ee198c0048649104d002e0088776800b098c3ba4003805e0014001802907d6007c047808b00b6012c005809d17ee03e4032803b0026048400d87450dae069400e401382a2004a005c543005100162a48028800700a41f5801f000a000c06180c500da022c071850d0096009c015803b02d6339c18a86a90c4e187c3118121034a06ac0d6866b165e186c2f9879117061b5c1848277001617241338035004100ae014801f0116152402d800301c6047408f83eb000a1c1c032812101f2057c35481a50a86151404e804d01910086192832706b203d430a80630cb20814117400b84ce0ae4005401f80520094057803b003e03e408e800301c6009414c819f0a1a32840368093062a00c42a18121004202740e380fa802700cc009401f805a00cc1f5802500be000c071803d0056138c11b8067015e00ec0a8859303ea069c0848c890c3e18941dc86810d0600245978b2d0c9e042c33386b10266025c3668131003e077c21a827906160d7c08d402d806600b4090802b0006038c01e846d004a023c11b80af077200ec08c80210da201b2016c529004a000c02b8299033e038c08e812101f61c5c38385f307da00ec36b8093038e05a4130809d0a6a0e9c1984025825e00a2002c08b005214a4002802f00d2009401680fb17020e9c209804507d6009c0258003173e06ec30f862302162cbc30d8b6d17fa322c30087e30fbe0bd2016c04b15ba2e7c30f8b2f005a2ff40d28745140d009600280f900d200a40178b9f0c3e2cbc07d83eb0ce609cc0258c8b0a5200b40d2802708ce067c012811d0076014c60c813b005500160178027009600a4233800500b50096013806d05de0482002c02500520fac01c80050a1a0194303803e800b0194014802500720fac286803f008615c40024043811e294c0ba801b0dad00fe1be8d090d52187c0d785b514a500e6047806706fe0df41f580751606010c2868a5505ba339c0b58a170c4e187c31286a9018e006c35c866b0c222d240d28ac7085a002c13385c902960e0401c8456804b03ec0148025004e012c2334025804a06940d9802f0e8a0482017c00301c5) (q (ReplayFast.packedGroup 3 0x2c00380f900020054052808b004e054403d86251692003407d80030a2a0b6c0e680c9125e01b2006c001014e000c000800b002a02940458027000e03e4365803b013a0544176807b001e189c32b809304ca0032005c00b0241003600080a5011600540138b448017000400680130006004400580a5011603ec00b803b00da137c217802700461d0a009c001002603e400180a5000e005600680168027000413880028023029c000400d81420002005c2bd000100263448000800f019c1d38036800b179c11e4001800201ca001c00700030014036800101be000c047806a800b000c00b8025015a00ec0058009000a) (ReplayFast.packedGroup 1 0xe000c2aa80c900120004002400780b6000600080a70076000c0008015014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18722 : (runProg 6 (evenMask 217) (s18722,get4 s18722 0) p18722).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 51] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 43] [24] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [58] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h8 h38 h44 h54 h56 h72 h82 h85 h99 h104 h108 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have good : Claims4 f s18722 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6468 u44 44) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u85 (R u65 Z875 65) 85),Z7339,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u121 Z2106 121),Z3297⟩,⟨⟨(R Z272 u38 38),Z6773,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u85 Z1177 85),(R (R Z7542 u82 82) u104 104),(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2432,Z3652⟩,⟨⟨(R u91 Z554 91),Z6921,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),(R Z7814 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2693,Z4956⟩,⟨⟨Z703,Z7116,Z703,Z703⟩,Z1726,(R u121 Z2978 121),Z5800⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z6603 u44 44) u104 104) u108 108),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,Z7388,Z992,Z992⟩,(R Z2169 u108 108),Z3373⟩,⟨⟨(R u72 Z382 72),(R Z6795 u82 82),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u72 Z1230 72),Z7646,(R u72 Z1230 72),(R u72 Z1230 72)⟩,Z2471,Z3745⟩,⟨⟨Z612,(R Z6957 u82 82),Z612,Z612⟩,Z1511,(R u56 (R u54 Z2764 54) 56),Z5100⟩,⟨⟨Z722,Z7168,Z722,Z722⟩,(R u99 (R Z1814 u97 97) 99),Z3091,Z6014⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6716,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u82 82),Z7438,(R Z1039 u82 82),(R Z1039 u82 82)⟩,(R u101 Z2313 101),Z3432⟩,⟨⟨(R u1 Z417 1),Z6837,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1321,(R (R Z7690 u44 44) u108 108),Z1321,Z1321⟩,(R u54 Z2560 54),Z3854⟩,⟨⟨Z660,(R Z7014 u104 104),Z660,Z660⟩,(R u27 Z1566 27),Z2858,Z5202⟩,⟨⟨Z761,(R Z7230 u104 104),Z761,Z761⟩,(R u37 Z1880 37),(R u54 Z3172 54),(R (R Z6142 u44 44) u108 108)⟩⟩,⟨⟨⟨Z161,Z6742,Z161,Z161⟩,⟨Z1112,Z7481,Z1112,Z1112⟩,Z2376,Z3572⟩,⟨⟨Z489,Z6873,Z489,Z489⟩,⟨(R u91 Z1388 91),(R (R Z7752 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2642,Z4527⟩,⟨⟨Z681,Z7064,Z681,Z681⟩,Z1626,(R u121 Z2934 121),Z5511⟩,⟨⟨(R Z799 u8 8),Z7288,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u37 Z1960 37),Z3233,(R (R Z6266 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6507 u44 44) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z905,Z7358,Z905,Z905⟩,Z2135,(R Z3314 u120 120)⟩,⟨⟨(R u72 Z289 72),Z6778,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1184,(R (R (R Z7548 u44 44) u82 82) u108 108),Z1184,Z1184⟩,Z2439,Z3663⟩,⟨⟨Z560,Z6935,Z560,Z560⟩,⟨Z1447,(R (R Z7822 u44 44) u108 108),Z1447,Z1447⟩,(R Z2699 u120 120),Z5000⟩,⟨⟨Z707,Z7133,Z707,Z707⟩,Z1752,(R u121 Z2982 121),Z5958⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6614 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1003,(R (R Z7403 u82 82) u104 104),Z1003,Z1003⟩,(R u99 Z2214 99),Z3380⟩,⟨⟨(R u72 Z390 72),Z6818,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u72 Z1241 72),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u72 Z1241 72),(R u72 Z1241 72)⟩,(R (R Z2486 u104 104) u108 108),Z3750⟩,⟨⟨(R Z616 u108 108),Z6977,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1526,Z2806,Z5135⟩,⟨⟨Z728,(R Z7188 u82 82),Z728,Z728⟩,Z1830,(R u57 Z3117 57),Z6023⟩⟩,⟨⟨⟨Z88,(R (R Z6724 u44 44) u108 108),Z88,Z88⟩,⟨(R u85 Z1083 85),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u85 Z1083 85),(R u85 Z1083 85)⟩,(R u101 Z2322 101),Z3449⟩,⟨⟨(R u65 Z441 65),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1355 u82 82),(R (R Z7714 u44 44) u108 108),(R Z1355 u82 82),(R Z1355 u82 82)⟩,(R (R Z2590 u82 82) u118 118),Z3863⟩,⟨⟨(R Z669 u69 69),(R (R Z7021 u44 44) u108 108),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u91 Z1586 91),(R u56 (R u54 Z2863 54) 56),Z5271⟩,⟨⟨Z768,(R Z7249 u104 104),Z768,Z768⟩,(R (R u37 Z1888 37) u38 38),(R u54 Z3178 54),Z6194⟩⟩,⟨⟨⟨(R Z166 u8 8),Z6747,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1123 85),(R Z7502 u82 82),(R u85 Z1123 85),(R u85 Z1123 85)⟩,Z2380,Z3596⟩,⟨⟨Z506,(R Z6887 u82 82),Z506,Z506⟩,⟨Z1394,Z7765,Z1394,Z1394⟩,(R u56 Z2659 56),Z4911⟩,⟨⟨Z685,(R Z7084 u82 82),Z685,Z685⟩,Z1642,(R u121 Z2940 121),Z5596⟩,⟨⟨(R u72 Z805 72),Z7301,(R u72 Z805 72),(R u72 Z805 72)⟩,(R u37 Z1973 37),Z3246,(R (R Z6322 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z6538 u104 104),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R Z7375 u104 104),(R u27 Z941 27),(R u27 Z941 27)⟩,Z2160,Z3319⟩,⟨⟨(R Z321 u8 8),(R Z6785 u104 104),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u85 Z1189 85),(R Z7557 u82 82),(R u85 Z1189 85),(R u85 Z1189 85)⟩,Z2449,Z3690⟩,⟨⟨Z577,Z6942,Z577,Z577⟩,⟨(R u85 Z1482 85),(R (R Z7829 u44 44) u108 108),(R u85 Z1482 85),(R u85 Z1482 85)⟩,(R u101 Z2738 101),Z5066⟩,⟨⟨Z711,(R (R Z7152 u44 44) u108 108),Z711,Z711⟩,(R Z1760 u97 97),(R u57 (R u27 Z3015 27) 57),Z5982⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6645 u44 44) u108 108),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1014,(R Z7409 u82 82),Z1014,Z1014⟩,(R u37 Z2285 37),Z3386⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z6824,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z7667 u44 44) u108 108),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,(R u121 Z2523 121),Z3760⟩,⟨⟨Z639,Z6986,Z639,Z639⟩,Z1549,Z2832,Z5151⟩,⟨⟨Z735,(R Z7205 u82 82),Z735,Z735⟩,(R (R Z1839 u35 35) u44 44),(R u121 Z3136 121),Z6095⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6729,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z7467 u104 104),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,(R Z2351 u38 38),Z3475⟩,⟨⟨Z459,(R (R Z6863 u44 44) u108 108),Z459,Z459⟩,⟨(R u91 Z1378 91),(R Z7742 u104 104),(R u91 Z1378 91),(R u91 Z1378 91)⟩,Z2594,Z3883⟩,⟨⟨Z673,Z7029,Z673,Z673⟩,(R u91 Z1597 91),(R u56 (R u54 Z2872 54) 56),Z5330⟩,⟨⟨Z774,(R Z7266 u104 104),Z774,Z774⟩,(R u101 Z1895 101),Z3197,Z6218⟩⟩,⟨⟨⟨Z191,(R Z6756 u104 104),Z191,Z191⟩,⟨(R (R Z1147 u82 82) u118 118),(R (R (R Z7515 u44 44) u82 82) u108 108),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2404,Z3616⟩,⟨⟨Z510,Z6901,Z510,Z510⟩,⟨(R u27 Z1399 27),(R (R (R Z7801 u44 44) u104 104) u108 108),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u56 Z2666 56),Z4924⟩,⟨⟨Z689,(R Z7090 u82 82),Z689,Z689⟩,Z1647,(R u121 Z2944 121),Z5644⟩,⟨⟨Z815,(R Z7314 u82 82),Z815,Z815⟩,(R u101 (R u99 Z1997 99) 101),Z3259,(R (R (R Z6374 u44 44) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6554,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R (R Z7379 u44 44) u108 108),(R u91 Z980 91),(R u91 Z980 91)⟩,(R Z2164 u108 108),Z3352⟩,⟨⟨(R u72 Z331 72),Z6789,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1201,(R (R Z7636 u44 44) u108 108),Z1201,Z1201⟩,(R Z2456 u44 44),Z3719⟩,⟨⟨Z593,(R (R Z6951 u82 82) u104 104),Z593,Z593⟩,⟨Z1496,Z7838,Z1496,Z1496⟩,(R u101 (R u85 Z2746 85) 101),Z5085⟩,⟨⟨Z715,Z7159,Z715,Z715⟩,(R u99 Z1799 99),(R u121 (R u91 Z3041 91) 121),(R (R Z6002 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6667,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R (R Z7427 u44 44) u108 108),Z1035,Z1035⟩,(R u101 Z2304 101),Z3413⟩,⟨⟨(R (R u72 Z405 72) u104 104),(R (R Z6832 u44 44) u108 108),(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z7672 u44 44) u108 108),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2541,Z3816⟩,⟨⟨Z644,Z6997,Z644,Z644⟩,(R u27 Z1554 27),(R Z2854 u120 120),Z5180⟩,⟨⟨Z751,(R Z7210 u82 82),Z751,Z751⟩,(R u99 Z1854 99),(R u121 Z3150 121),(R Z6116 u82 82)⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z6736,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u54 Z1108 54),(R (R Z7472 u44 44) u108 108),(R u54 Z1108 54),(R u54 Z1108 54)⟩,Z2361,Z3508⟩,⟨⟨Z481,(R (R Z6868 u44 44) u108 108),Z481,Z481⟩,⟨(R u91 Z1382 91),(R Z7747 u104 104),(R u91 Z1382 91),(R u91 Z1382 91)⟩,Z2627,Z4163⟩,⟨⟨Z677,Z7041,Z677,Z677⟩,Z1618,(R u121 Z2930 121),Z5437⟩,⟨⟨Z783,(R (R Z7272 u44 44) u108 108),Z783,Z783⟩,(R u101 Z1936 101),(R Z3208 u118 118),Z6250⟩⟩,⟨⟨⟨Z247,Z6767,Z247,Z247⟩,⟨Z1168,(R (R (R Z7524 u44 44) u82 82) u108 108),Z1168,Z1168⟩,Z2415,Z3635⟩,⟨⟨(R u91 Z544 91),Z6915,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R Z7807 u104 104),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2682,Z4942⟩,⟨⟨Z699,(R Z7110 u104 104),Z699,Z699⟩,Z1652,(R u57 Z2956 57),Z5736⟩,⟨⟨Z826,Z7332,Z826,Z826⟩,(R u56 Z2019 56),(R u56 Z3273 56),(R Z6394 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6474,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z885,Z7347,Z885,Z885⟩,(R Z2112 u97 97),(R Z3311 u120 120)⟩,⟨⟨(R u72 Z285 72),Z6774,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u85 Z1178 85),(R (R Z7544 u82 82) u104 104),(R u85 Z1178 85),(R u85 Z1178 85)⟩,Z2435,Z3654⟩,⟨⟨(R u91 Z555 91),Z6926,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1429 91),(R (R Z7818 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2695 u120 120),Z4960⟩,⟨⟨Z704,(R (R Z7121 u44 44) u108 108),Z704,Z704⟩,(R Z1734 u38 38),(R u121 Z2979 121),Z5953⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R Z6604 u44 44) u104 104) u108 108),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z999,Z7390,Z999,Z999⟩,Z2170,Z3375⟩,⟨⟨(R u72 Z384 72),(R (R Z6798 u82 82) u104 104),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u72 Z1233 72),Z7647,(R u72 Z1233 72),(R u72 Z1233 72)⟩,Z2477,Z3746⟩,⟨⟨(R Z613 u108 108),Z6971,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1521,(R u56 (R u54 Z2766 54) 56),Z5120⟩,⟨⟨Z723,Z7169,Z723,Z723⟩,(R u99 (R Z1815 u97 97) 99),Z3096,Z6015⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6717 u82 82),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u82 82),Z7440,(R Z1041 u82 82),(R Z1041 u82 82)⟩,(R u101 Z2316 101),Z3441⟩,⟨⟨(R u1 Z424 1),(R Z6840 u104 104),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1324,Z7693,Z1324,Z1324⟩,Z2570,Z3860⟩,⟨⟨(R Z665 u69 69),(R (R Z7016 u44 44) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,(R u27 Z1570 27),(R u56 (R u54 Z2860 54) 56),Z5209⟩,⟨⟨Z764,(R (R Z7231 u44 44) u108 108),Z764,Z764⟩,(R u37 Z1881 37),(R u54 Z3173 54),(R (R Z6144 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6743,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u54 Z1113 54),Z7484,(R u54 Z1113 54),(R u54 Z1113 54)⟩,Z2377,Z3575⟩,⟨⟨Z500,Z6874,Z500,Z500⟩,⟨(R u91 Z1389 91),(R (R Z7753 u44 44) u108 108),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2647,Z4904⟩,⟨⟨Z682,Z7066,Z682,Z682⟩,Z1628,(R u121 Z2935 121),Z5545⟩,⟨⟨(R Z801 u8 8),(R Z7293 u82 82),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u37 Z1961 37),Z3234,(R (R Z6267 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z6508 u44 44) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z906,(R (R (R Z7370 u44 44) u104 104) u108 108),Z906,Z906⟩,Z2148,(R Z3315 u120 120)⟩,⟨⟨Z290,(R Z6779 u82 82),Z290,Z290⟩,⟨(R u85 Z1186 85),(R (R (R Z7550 u44 44) u82 82) u108 108),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2443,Z3666⟩,⟨⟨Z565,(R (R Z6939 u44 44) u108 108),Z565,Z565⟩,⟨(R Z1469 u21 21),(R (R Z7823 u44 44) u108 108),(R Z1469 u21 21),(R Z1469 u21 21)⟩,Z2700,Z5044⟩,⟨⟨Z708,(R (R (R Z7145 u44 44) u104 104) u108 108),Z708,Z708⟩,Z1754,Z2998,Z5962⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z6630 u44 44) u108 108),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1005,(R (R (R Z7404 u44 44) u82 82) u108 108),Z1005,Z1005⟩,(R Z2219 u108 108),Z3382⟩,⟨⟨(R u72 Z391 72),(R Z6821 u104 104),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R Z1249 u120 120),(R Z7661 u104 104),(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R (R Z2487 u104 104) u108 108),Z3754⟩,⟨⟨(R Z617 u108 108),Z6978,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1544,(R u56 Z2808 56),Z5136⟩,⟨⟨Z729,(R Z7194 u104 104),Z729,Z729⟩,Z1831,(R u57 Z3118 57),(R (R Z6074 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6725,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z7462 u104 104),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,Z2329,Z3469⟩,⟨⟨(R u65 Z443 65),(R Z6857 u104 104),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1357 u82 82),(R (R Z7716 u44 44) u108 108),(R Z1357 u82 82),(R Z1357 u82 82)⟩,(R Z2591 u82 82),Z3866⟩,⟨⟨(R Z670 u69 69),Z7023,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u91 Z1591 91),(R u56 Z2867 56),Z5275⟩,⟨⟨Z770,(R (R Z7250 u44 44) u108 108),Z770,Z770⟩,(R u101 Z1889 101),Z3187,(R (R Z6206 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6749,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1124 85),(R (R Z7504 u82 82) u104 104),(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2381,Z3603⟩,⟨⟨Z507,Z6889,Z507,Z507⟩,⟨(R u27 Z1396 27),(R (R (R Z7797 u44 44) u104 104) u108 108),(R u27 Z1396 27),(R u27 Z1396 27)⟩,(R u56 Z2660 56),Z4919⟩,⟨⟨Z686,(R Z7085 u82 82),Z686,Z686⟩,Z1643,(R u121 Z2941 121),Z5602⟩,⟨⟨(R u72 Z808 72),(R Z7310 u82 82),(R u72 Z808 72),(R u72 Z808 72)⟩,(R u37 Z1974 37),Z3247,(R Z6362 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6542 u44 44) u108 108),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),(R Z7376 u104 104),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2161,Z3322⟩,⟨⟨(R Z322 u8 8),(R (R Z6786 u44 44) u108 108),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u85 Z1190 85),(R Z7559 u82 82),(R u85 Z1190 85),(R u85 Z1190 85)⟩,Z2450,Z3691⟩,⟨⟨Z579,Z6944,Z579,Z579⟩,⟨Z1483,(R (R Z7832 u44 44) u108 108),Z1483,Z1483⟩,(R u101 Z2740 101),Z5073⟩,⟨⟨Z712,(R (R Z7154 u44 44) u108 108),Z712,Z712⟩,(R Z1761 u97 97),(R u121 (R u91 Z3029 91) 121),Z5986⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6646 u44 44) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1022,(R Z7410 u82 82),Z1022,Z1022⟩,(R u37 Z2291 37),Z3388⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z6825,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7668 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,(R u121 Z2525 121),Z3762⟩,⟨⟨Z640,Z6988,Z640,Z640⟩,Z1550,Z2845,Z5155⟩,⟨⟨Z739,(R (R Z7207 u82 82) u104 104),Z739,Z739⟩,(R (R Z1843 u35 35) u44 44),(R u121 Z3137 121),Z6096⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6730,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z7468 u44 44) u108 108),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,(R Z2353 u38 38),Z3489⟩,⟨⟨Z471,(R (R Z6864 u44 44) u108 108),Z471,Z471⟩,⟨(R u91 Z1379 91),(R Z7743 u104 104),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2621,Z3884⟩,⟨⟨Z674,Z7032,Z674,Z674⟩,(R u91 Z1598 91),(R u56 (R u54 Z2873 54) 56),Z5376⟩,⟨⟨Z775,(R Z7267 u104 104),Z775,Z775⟩,(R u101 Z1896 101),Z3200,Z6226⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6760,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1148,(R Z7518 u82 82),Z1148,Z1148⟩,Z2406,Z3620⟩,⟨⟨Z511,Z6905,Z511,Z511⟩,⟨(R u27 Z1400 27),(R (R (R Z7802 u44 44) u104 104) u108 108),(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2667,Z4925⟩,⟨⟨Z690,(R Z7091 u82 82),Z690,Z690⟩,Z1648,(R u121 Z2945 121),Z5666⟩,⟨⟨(R u72 Z817 72),(R Z7315 u82 82),(R u72 Z817 72),(R u72 Z817 72)⟩,(R u101 Z1998 101),Z3260,(R (R (R Z6375 u44 44) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6562,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R (R Z7381 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2165 u108 108),Z3353⟩,⟨⟨(R Z352 u69 69),Z6791,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1206,Z7639,Z1206,Z1206⟩,(R Z2461 u44 44),Z3741⟩,⟨⟨Z602,(R (R (R Z6952 u44 44) u82 82) u108 108),Z602,Z602⟩,⟨Z1501,Z7839,Z1501,Z1501⟩,(R u56 (R u54 Z2754 54) 56),Z5086⟩,⟨⟨Z717,Z7161,Z717,Z717⟩,(R u99 Z1811 99),Z3074,Z6006⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6674,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u82 82),Z7428,(R Z1036 u82 82),(R Z1036 u82 82)⟩,(R u101 Z2307 101),Z3415⟩,⟨⟨Z406,Z6833,Z406,Z406⟩,⟨(R u121 (R u91 Z1296 91) 121),Z7676,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,(R u54 Z2553 54),Z3823⟩,⟨⟨Z648,(R (R (R Z7009 u44 44) u104 104) u108 108),Z648,Z648⟩,(R u27 Z1558 27),(R Z2855 u120 120),Z5181⟩,⟨⟨Z754,(R Z7211 u82 82),Z754,Z754⟩,Z1860,Z3155,Z6122⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z6737,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1109,Z7475,Z1109,Z1109⟩,Z2362,Z3512⟩,⟨⟨Z482,Z6869,Z482,Z482⟩,⟨(R u91 Z1383 91),(R (R Z7748 u44 44) u108 108),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u99 Z2630 99),Z4327⟩,⟨⟨Z678,Z7048,Z678,Z678⟩,Z1620,(R u121 Z2931 121),Z5441⟩,⟨⟨Z784,(R (R Z7274 u44 44) u108 108),Z784,Z784⟩,(R u101 Z1938 101),(R Z3209 u118 118),Z6254⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6768,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1170 u21 21),(R (R (R (R Z7539 u44 44) u82 82) u104 104) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2427,Z3637⟩,⟨⟨(R u91 Z546 91),Z6917,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R Z7808 u104 104),(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2683,Z4946⟩,⟨⟨Z700,(R (R Z7111 u44 44) u108 108),Z700,Z700⟩,Z1653,(R u121 Z2974 121),Z5755⟩,⟨⟨Z830,Z7333,Z830,Z830⟩,(R u56 Z2028 56),(R u56 Z3282 56),Z6454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6478,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z898,(R Z7354 u104 104),Z898,Z898⟩,Z2117,(R Z3312 u120 120)⟩,⟨⟨(R u72 Z287 72),Z6775,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1182,(R (R (R Z7546 u44 44) u82 82) u108 108),Z1182,Z1182⟩,Z2437,Z3656⟩,⟨⟨(R u91 Z557 91),Z6930,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1430 91),(R (R Z7819 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R Z2696 u120 120),Z4964⟩,⟨⟨Z705,Z7124,Z705,Z705⟩,(R Z1735 u38 38),(R u121 Z2980 121),Z5954⟩⟩,⟨⟨⟨Z35,(R Z6606 u104 104),Z35,Z35⟩,⟨Z1001,Z7394,Z1001,Z1001⟩,(R (R Z2194 u35 35) u44 44),Z3376⟩,⟨⟨(R u72 Z385 72),(R (R (R Z6799 u44 44) u82 82) u108 108),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u72 Z1235 72),Z7648,(R u72 Z1235 72),(R u72 Z1235 72)⟩,(R (R Z2482 u104 104) u108 108),Z3747⟩,⟨⟨(R Z614 u108 108),(R Z6974 u104 104),(R Z614 u108 108),(R Z614 u108 108)⟩,Z1524,(R u56 (R u54 Z2768 54) 56),Z5121⟩,⟨⟨Z724,(R Z7174 u82 82),Z724,Z724⟩,(R u99 (R Z1817 u97 97) 99),(R Z3102 u108 108),Z6021⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6720,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 Z1069 85),(R (R Z7446 u44 44) u108 108),(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u101 Z2317 101),Z3443⟩,⟨⟨(R u65 Z434 65),(R (R Z6841 u44 44) u108 108),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1331,(R (R (R Z7705 u44 44) u104 104) u108 108),Z1331,Z1331⟩,Z2581,Z3861⟩,⟨⟨(R Z666 u69 69),(R (R Z7018 u44 44) u108 108),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u27 Z1571 27),(R u56 (R u54 Z2861 54) 56),Z5241⟩,⟨⟨Z765,Z7234,Z765,Z765⟩,(R u37 Z1882 37),Z3174,Z6170⟩⟩,⟨⟨⟨(R Z163 u8 8),Z6744,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u54 Z1114 54),Z7485,(R u54 Z1114 54),(R u54 Z1114 54)⟩,Z2378,Z3579⟩,⟨⟨Z501,Z6876,Z501,Z501⟩,⟨(R u91 Z1392 91),Z7755,(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u56 Z2654 56),Z4906⟩,⟨⟨Z683,(R (R Z7075 u44 44) u108 108),Z683,Z683⟩,Z1631,(R u121 Z2936 121),Z5574⟩,⟨⟨(R Z802 u8 8),Z7296,(R Z802 u8 8),(R Z802 u8 8)⟩,(R u37 Z1962 37),Z3240,(R (R Z6268 u44 44) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z6510,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,(R Z7371 u104 104),Z908,Z908⟩,Z2150,(R Z3316 u120 120)⟩,⟨⟨(R Z298 u69 69),Z6781,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u85 Z1187 85),(R (R (R Z7551 u44 44) u82 82) u108 108),(R u85 Z1187 85),(R u85 Z1187 85)⟩,Z2444,Z3670⟩,⟨⟨Z567,Z6940,Z567,Z567⟩,⟨(R u85 Z1475 85),(R (R Z7825 u44 44) u108 108),(R u85 Z1475 85),(R u85 Z1475 85)⟩,(R u54 (R u37 Z2703 37) 54),Z5048⟩,⟨⟨Z709,(R Z7148 u104 104),Z709,Z709⟩,Z1755,(R u57 (R u27 Z3003 27) 57),Z5966⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6636 u44 44) u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1008,(R Z7405 u82 82),Z1008,Z1008⟩,Z2276,Z3384⟩,⟨⟨(R u72 Z393 72),(R (R Z6822 u44 44) u108 108),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z7662 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u121 Z2516 121),Z3756⟩,⟨⟨Z618,Z6980,Z618,Z618⟩,Z1547,(R u56 Z2814 56),Z5141⟩,⟨⟨Z732,Z7200,Z732,Z732⟩,Z1834,(R u57 Z3123 57),(R (R Z6076 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z6726,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z7463 u104 104),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,Z2330,Z3470⟩,⟨⟨(R u65 Z450 65),(R Z6859 u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1358 u82 82),(R (R Z7717 u44 44) u108 108),(R Z1358 u82 82),(R Z1358 u82 82)⟩,(R (R Z2592 u82 82) u118 118),Z3868⟩,⟨⟨Z671,Z7025,Z671,Z671⟩,(R u91 Z1592 91),(R u56 (R u54 Z2870 54) 56),Z5304⟩,⟨⟨Z771,Z7253,Z771,Z771⟩,(R u101 Z1891 101),Z3188,(R (R Z6208 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u72 Z172 72),Z6752,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u85 Z1129 85),(R (R (R Z7505 u44 44) u82 82) u108 108),(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2382,Z3613⟩,⟨⟨Z508,(R (R Z6894 u44 44) u108 108),Z508,Z508⟩,⟨(R u27 Z1397 27),(R (R (R Z7798 u44 44) u104 104) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u56 Z2664 56),Z4920⟩,⟨⟨Z687,(R (R Z7087 u82 82) u104 104),Z687,Z687⟩,Z1645,(R u121 Z2942 121),Z5640⟩,⟨⟨(R u72 Z811 72),(R (R Z7312 u82 82) u104 104),(R u72 Z811 72),(R u72 Z811 72)⟩,(R u101 (R u99 Z1995 99) 101),Z3251,(R (R Z6370 u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z6546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z973 91),(R (R Z7377 u44 44) u108 108),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2162,Z3341⟩,⟨⟨(R Z323 u8 8),Z6787,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1194,(R Z7566 u82 82),Z1194,Z1194⟩,Z2451,Z3692⟩,⟨⟨(R Z588 u44 44),(R Z6948 u82 82),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u85 Z1487 85),Z7833,(R u85 Z1487 85),(R u85 Z1487 85)⟩,(R u101 (R u85 Z2742 85) 101),Z5078⟩,⟨⟨Z713,(R (R Z7156 u44 44) u108 108),Z713,Z713⟩,(R Z1762 u97 97),(R u121 (R u91 Z3038 91) 121),Z5990⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6647 u44 44) u108 108),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1033,Z7424,Z1033,Z1033⟩,(R u37 Z2296 37),Z3390⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z6827,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7669 u44 44) u108 108),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u121 Z2529 121),Z3763⟩,⟨⟨Z642,Z6990,Z642,Z642⟩,Z1551,Z2850,Z5172⟩,⟨⟨Z742,(R (R (R Z7208 u44 44) u82 82) u108 108),Z742,Z742⟩,(R u99 Z1847 99),(R u121 Z3143 121),Z6106⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6732,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R (R Z7469 u44 44) u108 108),Z1095,Z1095⟩,(R Z2354 u38 38),Z3491⟩,⟨⟨Z475,(R (R Z6865 u44 44) u108 108),Z475,Z475⟩,⟨(R u91 Z1380 91),(R Z7744 u104 104),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u99 Z2623 99),Z3886⟩,⟨⟨Z675,Z7033,Z675,Z675⟩,Z1606,(R u56 (R u54 Z2874 54) 56),Z5379⟩,⟨⟨Z776,(R Z7268 u104 104),Z776,Z776⟩,(R u101 Z1901 101),(R Z3205 u118 118),(R Z6238 u82 82)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6762,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1158,(R Z7520 u82 82),Z1158,Z1158⟩,Z2407,Z3632⟩,⟨⟨(R u27 Z518 27),(R Z6909 u104 104),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1402 27),(R Z7804 u104 104),(R u27 Z1402 27),(R u27 Z1402 27)⟩,Z2675,Z4931⟩,⟨⟨Z691,(R Z7093 u82 82),Z691,Z691⟩,Z1650,Z2946,Z5670⟩,⟨⟨(R u72 Z820 72),(R Z7316 u82 82),(R u72 Z820 72),(R u72 Z820 72)⟩,(R u101 Z1999 101),Z3263,(R Z6378 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z985,(R (R Z7382 u44 44) u108 108),Z985,Z985⟩,(R Z2166 u108 108),Z3359⟩,⟨⟨(R u72 Z380 72),Z6792,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u56 Z1208 56),(R Z7644 u104 104),(R u56 Z1208 56),(R u56 Z1208 56)⟩,Z2464,Z3742⟩,⟨⟨Z603,(R Z6954 u82 82),Z603,Z603⟩,⟨Z1504,Z7844,Z1504,Z1504⟩,(R u56 (R u54 Z2755 54) 56),Z5096⟩,⟨⟨Z719,Z7163,Z719,Z719⟩,(R u99 (R Z1812 u97 97) 99),(R Z3076 u44 44),Z6010⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6682,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u82 82),Z7432,(R Z1037 u82 82),(R Z1037 u82 82)⟩,(R u101 Z2310 101),Z3417⟩,⟨⟨(R u1 Z408 1),Z6834,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,Z7678,Z1307,Z1307⟩,(R u54 Z2554 54),Z3824⟩,⟨⟨Z654,(R Z7010 u104 104),Z654,Z654⟩,(R u27 Z1559 27),(R Z2856 u120 120),Z5184⟩,⟨⟨Z755,(R Z7213 u82 82),Z755,Z755⟩,(R (R Z1870 u104 104) u108 108),Z3158,Z6124⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R Z6740 u104 104),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u54 Z1110 54),Z7477,(R u54 Z1110 54),(R u54 Z1110 54)⟩,Z2365,Z3539⟩,⟨⟨Z484,Z6870,Z484,Z484⟩,⟨(R u91 Z1384 91),(R (R Z7749 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u99 Z2632 99),Z4343⟩,⟨⟨Z679,Z7051,Z679,Z679⟩,Z1621,(R u121 Z2932 121),Z5488⟩,⟨⟨Z787,(R (R Z7276 u44 44) u108 108),Z787,Z787⟩,(R u101 Z1940 101),(R Z3210 u118 118),(R Z6262 u104 104)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R Z6771 u104 104),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1175 85),(R (R Z7540 u82 82) u104 104),(R u85 Z1175 85),(R u85 Z1175 85)⟩,Z2429,Z3639⟩,⟨⟨(R u91 Z548 91),(R Z6918 u82 82),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R Z7811 u104 104),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2687,Z4949⟩,⟨⟨Z701,Z7112,Z701,Z701⟩,(R u37 (R u1 Z1666 1) 37),(R u121 Z2975 121),Z5768⟩,⟨⟨(R u1 Z833 1),(R Z7335 u104 104),(R u1 Z833 1),(R u1 Z833 1)⟩,(R (R Z2033 u8 8) u38 38),Z3291,(R Z6462 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6506 u44 44) u108 108),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z904,(R (R Z7355 u44 44) u108 108),Z904,Z904⟩,Z2126,Z3313⟩,⟨⟨(R u72 Z288 72),Z6777,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1183,(R (R (R Z7547 u44 44) u82 82) u108 108),Z1183,Z1183⟩,Z2438,Z3661⟩,⟨⟨(R u91 Z558 91),(R Z6932 u82 82),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1446,(R (R Z7821 u44 44) u108 108),Z1446,Z1446⟩,(R Z2698 u120 120),Z4996⟩,⟨⟨Z706,Z7126,Z706,Z706⟩,(R Z1737 u38 38),(R u121 Z2981 121),Z5955⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6610 u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1002,(R Z7400 u82 82),Z1002,Z1002⟩,(R u99 Z2207 99),Z3378⟩,⟨⟨(R u72 Z387 72),(R Z6804 u82 82),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u72 Z1239 72),Z7650,(R u72 Z1239 72),(R u72 Z1239 72)⟩,(R (R Z2483 u104 104) u108 108),Z3749⟩,⟨⟨(R Z615 u108 108),(R (R Z6975 u44 44) u108 108),(R Z615 u108 108),(R Z615 u108 108)⟩,Z1525,(R u54 (R Z2778 u38 38) 54),Z5125⟩,⟨⟨Z726,(R Z7180 u104 104),Z726,Z726⟩,Z1818,(R u57 Z3112 57),Z6022⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z6723 u104 104),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u85 Z1073 85),Z7449,(R u85 Z1073 85),(R u85 Z1073 85)⟩,(R u101 Z2320 101),Z3446⟩,⟨⟨(R u65 Z437 65),Z6843,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1354 u82 82),(R (R Z7713 u44 44) u108 108),(R Z1354 u82 82),(R Z1354 u82 82)⟩,(R (R Z2589 u82 82) u118 118),Z3862⟩,⟨⟨(R Z668 u69 69),(R (R Z7020 u44 44) u108 108),(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1580 91),(R u56 (R u54 Z2862 54) 56),Z5245⟩,⟨⟨Z766,Z7246,Z766,Z766⟩,(R u37 Z1885 37),(R u54 Z3175 54),Z6186⟩⟩,⟨⟨⟨(R Z164 u8 8),Z6746,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u54 Z1115 54),(R Z7501 u82 82),(R u54 Z1115 54),(R u54 Z1115 54)⟩,Z2379,Z3589⟩,⟨⟨Z505,Z6880,Z505,Z505⟩,⟨(R u91 Z1393 91),Z7759,(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u56 Z2658 56),Z4908⟩,⟨⟨Z684,Z7078,Z684,Z684⟩,Z1641,(R u121 Z2939 121),Z5592⟩,⟨⟨(R Z803 u8 8),(R (R Z7300 u44 44) u108 108),(R Z803 u8 8),(R Z803 u8 8)⟩,(R u37 Z1972 37),Z3245,Z6270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6526,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z909,(R Z7373 u104 104),Z909,Z909⟩,Z2152,Z3317⟩,⟨⟨Z300,Z6782,Z300,Z300⟩,⟨(R u85 Z1188 85),(R Z7555 u82 82),(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2445,Z3689⟩,⟨⟨Z576,Z6941,Z576,Z576⟩,⟨(R u85 Z1481 85),(R (R Z7828 u44 44) u108 108),(R u85 Z1481 85),(R u85 Z1481 85)⟩,(R u54 (R u37 Z2708 37) 54),Z5060⟩,⟨⟨Z710,(R Z7150 u104 104),Z710,Z710⟩,(R Z1759 u97 97),(R u57 (R u27 Z3012 27) 57),(R Z5974 u82 82)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6638 u44 44) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1011,(R Z7407 u82 82),Z1011,Z1011⟩,(R u37 Z2278 37),Z3385⟩,⟨⟨(R u72 Z396 72),Z6823,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z7663 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,(R u121 Z2519 121),Z3757⟩,⟨⟨Z621,(R (R Z6985 u44 44) u108 108),Z621,Z621⟩,Z1548,Z2821,Z5146⟩,⟨⟨Z733,(R Z7203 u82 82),Z733,Z733⟩,Z1837,(R u121 Z3132 121),Z6094⟩⟩,⟨⟨⟨(R u1 Z91 1),Z6727,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z7464 u104 104),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,Z2335,Z3472⟩,⟨⟨Z455,(R Z6861 u104 104),Z455,Z455⟩,⟨(R u27 Z1377 27),(R (R (R Z7741 u44 44) u104 104) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R (R Z2593 u82 82) u118 118),Z3881⟩,⟨⟨Z672,Z7027,Z672,Z672⟩,(R u91 Z1596 91),(R u56 (R u54 Z2871 54) 56),Z5321⟩,⟨⟨Z772,(R (R (R Z7265 u44 44) u104 104) u108 108),Z772,Z772⟩,(R u101 Z1892 101),Z3196,Z6210⟩⟩,⟨⟨⟨(R u72 Z186 72),Z6753,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1135,(R Z7508 u82 82),Z1135,Z1135⟩,Z2386,Z3614⟩,⟨⟨Z509,Z6899,Z509,Z509⟩,⟨(R u27 Z1398 27),(R (R (R Z7799 u44 44) u104 104) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u56 Z2665 56),Z4922⟩,⟨⟨Z688,(R (R (R Z7088 u44 44) u82 82) u108 108),Z688,Z688⟩,Z1646,(R u121 Z2943 121),Z5641⟩,⟨⟨(R u72 Z814 72),(R (R (R Z7313 u44 44) u82 82) u108 108),(R u72 Z814 72),(R u72 Z814 72)⟩,(R u101 (R u99 Z1996 99) 101),Z3253,(R (R (R Z6373 u44 44) u82 82) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6550,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),(R (R Z7378 u44 44) u108 108),(R u91 Z977 91),(R u91 Z977 91)⟩,Z2163,Z3351⟩,⟨⟨(R Z324 u8 8),Z6788,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1199,Z7633,Z1199,Z1199⟩,Z2455,Z3696⟩,⟨⟨Z592,(R Z6949 u82 82),Z592,Z592⟩,⟨(R u85 Z1493 85),Z7835,(R u85 Z1493 85),(R u85 Z1493 85)⟩,(R u101 (R u85 Z2745 85) 101),Z5082⟩,⟨⟨Z714,(R (R Z7157 u44 44) u108 108),Z714,Z714⟩,(R Z1763 u97 97),(R u121 (R u91 Z3040 91) 121),(R Z5998 u104 104)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z6648 u44 44) u108 108),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,(R Z7426 u104 104),Z1034,Z1034⟩,Z2299,Z3412⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z6829,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7671 u44 44) u108 108),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R Z2537 u97 97),Z3811⟩,⟨⟨Z643,(R (R Z6994 u44 44) u108 108),Z643,Z643⟩,Z1552,(R Z2853 u120 120),Z5176⟩,⟨⟨Z744,(R Z7209 u82 82),Z744,Z744⟩,(R u99 Z1848 99),(R u121 Z3144 121),(R Z6114 u82 82)⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z6733,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1107,(R (R Z7470 u44 44) u108 108),Z1107,Z1107⟩,(R Z2355 u38 38),Z3495⟩,⟨⟨Z480,(R (R Z6867 u44 44) u108 108),Z480,Z480⟩,⟨(R u91 Z1381 91),(R Z7746 u104 104),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u99 Z2626 99),Z4051⟩,⟨⟨Z676,(R Z7039 u82 82),Z676,Z676⟩,Z1609,(R u56 (R u54 Z2875 54) 56),Z5405⟩,⟨⟨Z777,(R Z7271 u104 104),Z777,Z777⟩,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R Z3206 u118 118),Z6246⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z6765 u82 82),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1167,(R (R Z7523 u82 82) u104 104),Z1167,Z1167⟩,Z2414,Z3633⟩,⟨⟨(R u91 Z541 91),Z6913,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1403 27),(R Z7806 u104 104),(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2677,Z4935⟩,⟨⟨Z698,Z7108,Z698,Z698⟩,Z1651,(R u57 Z2950 57),Z5699⟩,⟨⟨(R u72 Z821 72),(R Z7318 u82 82),(R u72 Z821 72),(R u72 Z821 72)⟩,(R u101 Z2000 101),Z3264,(R Z6383 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z989,Z7384,Z989,Z989⟩,(R Z2167 u108 108),Z3372⟩,⟨⟨(R u72 Z381 72),(R Z6794 u82 82),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u56 Z1219 56),(R (R Z7645 u44 44) u108 108),(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2465,Z3743⟩,⟨⟨Z605,(R Z6955 u82 82),Z605,Z605⟩,⟨Z1505,Z7845,Z1505,Z1505⟩,(R u54 Z2758 54),Z5099⟩,⟨⟨Z721,Z7165,Z721,Z721⟩,(R u99 (R Z1813 u97 97) 99),Z3089,Z6013⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6713,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1038 u82 82),(R (R Z7437 u44 44) u108 108),(R Z1038 u82 82),(R Z1038 u82 82)⟩,(R u101 Z2311 101),Z3420⟩,⟨⟨(R u1 Z411 1),Z6835,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1318,Z7683,Z1318,Z1318⟩,Z2557,Z3830⟩,⟨⟨Z657,(R Z7012 u104 104),Z657,Z657⟩,(R u27 Z1565 27),(R Z2857 u120 120),Z5190⟩,⟨⟨Z760,Z7228,Z760,Z760⟩,(R u37 Z1879 37),(R u54 Z3167 54),(R Z6138 u104 104)⟩⟩,⟨⟨⟨Z141,(R (R Z6741 u44 44) u108 108),Z141,Z141⟩,⟨(R u54 Z1111 54),Z7479,(R u54 Z1111 54),(R u54 Z1111 54)⟩,Z2368,Z3563⟩,⟨⟨Z485,Z6872,Z485,Z485⟩,⟨(R u91 Z1385 91),(R (R Z7750 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u99 Z2639 99),Z4359⟩,⟨⟨Z680,Z7056,Z680,Z680⟩,Z1622,(R u121 Z2933 121),Z5492⟩,⟨⟨(R Z798 u8 8),Z7285,(R Z798 u8 8),(R Z798 u8 8)⟩,(R (R Z1957 u104 104) u118 118),Z3211,(R (R Z6265 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z6772 u44 44) u108 108),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1176 85),(R (R Z7541 u82 82) u104 104),(R u85 Z1176 85),(R u85 Z1176 85)⟩,Z2430,Z3641⟩,⟨⟨(R u91 Z550 91),Z6920,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R Z7813 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2688,Z4953⟩,⟨⟨Z702,Z7114,Z702,Z702⟩,Z1712,(R u121 Z2976 121),Z5776⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z7336 u44 44) u108 108),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u121 Z2093 121),Z3294,(R (R Z6466 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18722 ok18722)
