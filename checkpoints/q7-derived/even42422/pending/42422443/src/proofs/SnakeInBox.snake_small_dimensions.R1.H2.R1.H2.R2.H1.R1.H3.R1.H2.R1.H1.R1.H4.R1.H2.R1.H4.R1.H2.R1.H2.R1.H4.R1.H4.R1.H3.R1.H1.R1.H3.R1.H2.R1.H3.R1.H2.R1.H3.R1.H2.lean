import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s24569 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3449251) (lf 57349) (lf 57349)) (node (lf 11142328850567662002214) (lf 12013928496) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14430134423) (lf 8707800060372300988486) (lf 14430134423) (lf 14430134423)) (lf 141303419347121)) (node (node (lf 83418980840616371454885892) (lf 8855337958876459368472) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1564823) (lf 936847140595564592) (lf 1564823) (lf 1564823)) (lf 70925010313305) (lf 17114816731)) (node (node (lf 103914386137229) (lf 8486367057400671240232) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575611) (lf 96768029491236) (lf 12953575611) (lf 12953575611)) (lf 9076843046387410583718) (lf 116061638501487749844697152)) (node (node (lf 11745419427) (lf 9150449853951027707962) (lf 11745419427) (lf 11745419427)) (node (lf 57730333745223) (lf 8117414146134136815628) (lf 57730333745223) (lf 57730333745223)) (lf 139104127639725) (lf 3359031))) (node (node (node (lf 89070240841860) (lf 1008900880973979692) (lf 89070240841860) (lf 89070240841860)) (node (lf 97318524526761) (lf 2023512) (lf 97318524526761) (lf 97318524526761)) (node (lf 6241869907) (lf 1153051255569743960) (lf 6241869907) (lf 6241869907)) (lf 2007219)) (node (node (lf 14429659287) (lf 7084324429206577840156) (lf 14429659287) (lf 14429659287)) (node (lf 12953526425) (lf 1062963873282097232) (lf 12953526425) (lf 12953526425)) (lf 123709890896033) (lf 139105067049149)) (node (node (lf 12819112095) (lf 9150666016837537234984) (lf 12819112095) (lf 12819112095)) (node (lf 96718788228421268288241696) (lf 129754184122416) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 62129454227497) (lf 9482770504547611443392)) (node (node (lf 128105521160357) (lf 9298122889031309770816) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328519692063703106) (lf 8781370836397368541204) (lf 12175328519692063703106) (lf 12175328519692063703106)) (lf 132507192090855) (lf 3342663))) (node (node (node (lf 1630343) (lf 8264898033328603856920) (lf 1630343) (lf 1630343)) (node (lf 417827) (lf 806234502648332300) (lf 417827) (lf 417827)) (lf 105181121531399715726917660) (lf 16712114405)) (node (node (lf 6107389981) (lf 8855446047466539712540) (lf 6107389981) (lf 6107389981)) (node (lf 35738222026797) (lf 103363488743436) (lf 35738222026797) (lf 35738222026797)) (lf 64328745918501) (lf 2089087)) (node (node (lf 1008894837821505688) (lf 8486367059599694495788) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7121298999747529801888) (lf 130855172161606) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 136905372803301) (lf 3440913)) (node (node (lf 4094009381) (lf 8855473093253559795784) (lf 4094009381) (lf 4094009381)) (node (lf 7583965257) (lf 7674737335355692335136) (lf 7583965257) (lf 7583965257)) (lf 70926084202605) (lf 3195229))) (node (node (node (lf 3288604685) (lf 8264952076524132401176) (lf 3288604685) (lf 3288604685)) (node (lf 6936804533563976614036) (lf 1112503467907874848) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 15101288663) (lf 70926621024345)) (node (node (lf 18143888187405) (lf 8412490009113151242280) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399599773) (lf 120956211920916) (lf 103916399599773) (lf 103916399599773)) (lf 16443547813) (lf 70927023808625)) (node (node (lf 88255274414894044227608580) (lf 8855473077860397006892) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1630279) (lf 140752253354076) (lf 1630279) (lf 1630279)) (lf 16846282987) (lf 3178789)) (node (node (lf 103915728511141) (lf 9298240003512342544486) (lf 103915728511141) (lf 103915728511141)) (node (lf 48933972369429) (lf 9445795903220870905888) (lf 48933972369429) (lf 48933972369429)) (lf 70926084153393) (lf 3162479)))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 16040452263) (lf 12617932860) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 8781641079862801956934) (lf 66526426882133) (lf 66526426882133)) (lf 132506789224625)) (node (node (lf 86321931657349) (lf 8855446045267516456984) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361316282518) (lf 891816092325429308) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 70925010313249) (lf 2072701)) (node (node (lf 846764701413179532) (lf 9371810772940340330536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12819325103) (lf 11006574628) (lf 12819325103) (lf 12819325103)) (lf 62129454243941) (lf 141304358969585)) (node (node (lf 8486285992611741450374) (lf 9298167921729048674362) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 7674737324360576057356) (lf 15638012103) (lf 15638012103)) (lf 139104127590573) (lf 3178813))) (node (node (node (lf 2483200005) (lf 7379400274593406222360) (lf 2483200005) (lf 2483200005)) (node (lf 132504104607919) (lf 16577691740) (lf 132504104607919) (lf 132504104607919)) (lf 14832853203) (lf 2023603)) (node (node (lf 14429642887) (lf 8855247889082935050268) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 1153035865829670992) (lf 16711622809) (lf 16711622809)) (lf 1859683) (lf 141304224653501)) (node (node (lf 2214846489) (lf 8855220876281263800364) (lf 2214846489) (lf 2214846489)) (node (lf 106115691421857) (lf 114361826410556) (lf 106115691421857) (lf 106115691421857)) (lf 66528037642313) (lf 3227907)) (node (node (lf 1044936280432255142) (lf 9298185939426093072448) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 7315529805) (lf 8707800032884510294036) (lf 7315529805) (lf 7315529805)) (lf 140203907735727) (lf 3244363))) (node (node (node (lf 95118293049477) (lf 9297915701458217795608) (lf 95118293049477) (lf 95118293049477)) (node (lf 1466515) (lf 936847138179645452) (lf 1466515) (lf 1466515)) (lf 123709890977949) (lf 16980549845)) (node (node (lf 1270064576834273298) (lf 9150666010240467468316) (lf 1270064576834273298) (lf 1270064576834273298)) (node (lf 33539064504349) (lf 120955675049996) (lf 33539064504349) (lf 33539064504349)) (lf 128108474425509) (lf 17249067259)) (node (node (lf 1335331) (lf 9371810775139363586092) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 127557308317776) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 132506789159081) (lf 3293461)) (node (node (lf 7315365933) (lf 9150666034429723279432) (lf 7315365933) (lf 7315365933)) (node (lf 15034097864) (lf 9445624766435030515744) (lf 15034097864) (lf 15034097864)) (lf 62129856913489) (lf 3318163))) (node (node (node (lf 149536802865164) (lf 8855274908481676066840) (lf 149536802865164) (lf 149536802865164)) (node (lf 9002857884217955877012) (lf 1153057305031344160) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 15101255839) (lf 1153058410315284712)) (node (node (lf 51129505521677) (lf 7084333443002902364200) (lf 51129505521677) (lf 51129505521677)) (node (lf 103915996946589) (lf 140747421515796) (lf 103915996946589) (lf 103915996946589)) (lf 61029808365639) (lf 70927023611969)) (node (node (lf 8412526040113757855906) (lf 9298023799943902789678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821735768226848834) (lf 130857722298476) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 62129722662989) (lf 3326245)) (node (node (lf 130304812916909) (lf 9372081032898448162936) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510330785941) (lf 8707755005684329529380) (lf 121510330785941) (lf 121510330785941)) (lf 132507192107241) (lf 3309935)))) (node (node (node (node (lf 548899) (lf 3441023) (lf 548899) (lf 548899)) (node (lf 3288719405) (lf 13289021510) (lf 3288719405) (lf 3288719405)) (node (lf 66526963769429) (lf 1153035862406791248) (lf 66526963769429) (lf 66526963769429)) (lf 8892402629997261095088)) (node (node (lf 7822122132367603810436) (lf 9372026936926361485336) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362543129) (lf 936857586157355078) (lf 4362543129) (lf 4362543129)) (lf 70925010214945) (lf 70926889492573)) (node (node (lf 990895282651824268) (lf 9150485872852442087464) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 17114325167) (lf 130852890460196) (lf 17114325167) (lf 17114325167)) (lf 66528037642343) (lf 141304224686305)) (node (node (lf 57727649128485) (lf 9298276008120105762874) (lf 57727649128485) (lf 57727649128485)) (node (lf 647245) (lf 8707800028486463782924) (lf 647245) (lf 647245)) (lf 1135037413930598572) (lf 3350935))) (node (node (node (lf 11074183301) (lf 6198817661073102192664) (lf 11074183301) (lf 11074183301)) (node (lf 132504104607913) (lf 16577822828) (lf 132504104607913) (lf 132504104607913)) (lf 1810525) (lf 1859795)) (node (node (lf 10330573028833030774806) (lf 7896071240443822080028) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1007675) (lf 1153042462899437660) (lf 1007675) (lf 1007675)) (lf 15772459235) (lf 139104664395965)) (node (node (lf 4362346521) (lf 9150395803058917769260) (lf 4362346521) (lf 4362346521)) (node (lf 106115557171361) (lf 129754989428796) (lf 106115557171361) (lf 106115557171361)) (lf 108807751488355205487820872) (lf 3326211)) (node (node (lf 1342130966160048162) (lf 9150666030031676768320) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 7315496973) (lf 8117306070738196004896) (lf 7315496973) (lf 7315496973)) (lf 140203773452463) (lf 3178833))) (node (node (node (lf 11544002701) (lf 7822194189957278826520) (lf 11544002701) (lf 11544002701)) (node (lf 33538661720085) (lf 1062947927746248716) (lf 33538661720085) (lf 33538661720085)) (lf 139103322218709) (lf 16443416757)) (node (node (lf 4093911069) (lf 8855301933377975222302) (lf 4093911069) (lf 4093911069)) (node (lf 35738221977629) (lf 140746884644876) (lf 35738221977629) (lf 35738221977629)) (lf 134706081112293) (lf 17114816751)) (node (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 811075) (lf 14764703832) (lf 811075) (lf 811075)) (lf 1925227) (lf 3195163)) (node (node (lf 59926672416805) (lf 9150666047623862812768) (lf 59926672416805) (lf 59926672416805)) (node (lf 5839167571) (lf 8781587015776552484896) (lf 5839167571) (lf 5839167571)) (lf 62129856716849) (lf 3228009))) (node (node (node (lf 5570207763) (lf 8265006119719660945432) (lf 5570207763) (lf 5570207763)) (node (lf 1564857) (lf 936847139790258212) (lf 1564857) (lf 1564857)) (lf 17114521759) (lf 1153058410315186360)) (node (node (lf 51131384569877) (lf 7084360464600666636328) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697948) (lf 108862389141536) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 128108608643271) (lf 70926889525345)) (node (node (lf 8412526040113757855876) (lf 9297996781644673400884) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 118210990497927) (lf 7305631306099873546252) (lf 118210990497927) (lf 118210990497927)) (lf 110016824881924623630434348) (lf 3195179)) (node (node (lf 130303739076749) (lf 16577036300) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 7305757426680649449520) (lf 134705007206549) (lf 134705007206549)) (lf 132507192074449) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 774702703288090648) (lf 1335429) (lf 1335429)) (node (lf 4362477609) (lf 13960110160) (lf 4362477609) (lf 4362477609)) (node (lf 103971162662587912732344344) (lf 8781695128555888640080) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 2023669)) (node (node (lf 7822230220957885309060) (lf 8855193845887406506012) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12416622761) (lf 1062958375723958342) (lf 12416622761) (lf 12416622761)) (lf 17248821457) (lf 68726792364093)) (node (node (lf 4228128799) (lf 8855464068462118993960) (lf 4228128799) (lf 4228128799)) (node (lf 35738221944865) (lf 114361021104176) (lf 35738221944865) (lf 35738221944865)) (lf 66527500754985) (lf 9482770506747171700960)) (node (node (lf 128104447402149) (lf 9298059838636526469184) (lf 128104447402149) (lf 128104447402149)) (node (lf 876623) (lf 9445777877827245113356) (lf 876623) (lf 876623)) (lf 69826438291503) (lf 3162439))) (node (node (node (lf 4764917767) (lf 6641584554839210524696) (lf 4764917767) (lf 4764917767)) (node (lf 1080969475564880040) (lf 16577839214) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 68725718556701) (lf 8389599349)) (node (node (lf 101165338640532) (lf 8855301932278463594524) (lf 101165338640532) (lf 101165338640532)) (node (lf 137451571470514) (lf 81373255860236) (lf 137451571470514) (lf 137451571470514)) (lf 1053968771944571042) (lf 9445872513900345000124)) (node (node (lf 123705863954589) (lf 8855274919476792344620) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115288670369) (lf 13288276038) (lf 106115288670369) (lf 106115288670369)) (lf 128108608659625) (lf 3244301)) (node (node (lf 3288703013) (lf 9372062987713613070400) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 8117414157129253093408) (lf 1712209) (lf 1712209)) (lf 1144046262788341934) (lf 3342673))) (node (node (node (lf 1294470) (lf 9297933715856727310360) (lf 1294470) (lf 1294470)) (node (lf 101716973625493) (lf 990890334245060628) (lf 101716973625493) (lf 101716973625493)) (lf 1135030266232520916) (lf 2040055)) (node (node (lf 6241361941) (lf 6641602578033813061672) (lf 6241361941) (lf 6241361941)) (node (lf 68723570810925) (lf 103364025614356) (lf 68723570810925) (lf 68723570810925)) (lf 15638241445) (lf 70927023841401)) (node (node (lf 55528894308389) (lf 8486529189186280128556) (lf 55528894308389) (lf 55528894308389)) (node (lf 14228717700) (lf 17180917848) (lf 14228717700) (lf 14228717700)) (lf 16040960235) (lf 3326235)) (node (node (lf 33538124849165) (lf 8855473108646722584676) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916691) (lf 8707854082677108604960) (lf 14295916691) (lf 14295916691)) (lf 70926084186193) (lf 3244397))) (node (node (node (lf 945853788350218387) (lf 9298023787849274884120) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564851) (lf 1062947929356861476) (lf 1564851) (lf 1564851)) (lf 139653010866334) (lf 17114833147)) (node (node (lf 121506840682645) (lf 9297996775047603634216) (lf 121506840682645) (lf 121506840682645)) (node (lf 8523358271) (lf 127554087092256) (lf 8523358271) (lf 8523358271)) (lf 131407143526599) (lf 70926621089857)) (node (node (lf 3154436103) (lf 9150666023434607001652) (lf 3154436103) (lf 3154436103)) (node (lf 126458200121478) (lf 8781370831999322030092) (lf 126458200121478) (lf 126458200121478)) (lf 139104396091627) (lf 3326251)) (node (node (lf 1062952877965025420) (lf 10738393120) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 48934106587207) (lf 8781587024572645507120) (lf 48934106587207) (lf 48934106587207)) (lf 132507191877809) (lf 3539315))))) (node (node (node (node (node (lf 155653) (lf 3473785) (lf 155653) (lf 155653)) (node (lf 11879702695) (lf 11812134960) (lf 11879702695) (lf 11879702695)) (node (lf 14430036119) (lf 8781587036667273412678) (lf 14430036119) (lf 14430036119)) (lf 132507057660081)) (node (node (lf 83418980840616371656237060) (lf 9150485864056349065240) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 2023615) (lf 1112510066051481648) (lf 2023615) (lf 2023615)) (lf 53332555800609) (lf 17114816699)) (node (node (lf 121506572181645) (lf 8855301938875533361192) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 103365099356196) (lf 12953575599) (lf 12953575599)) (lf 9076870068535266164902) (lf 141304359002361)) (node (node (lf 15503515811) (lf 9298023806540972556346) (lf 15503515811) (lf 15503515811)) (node (lf 57730333810761) (lf 8707709956493916209164) (lf 57730333810761) (lf 57730333810761)) (lf 139104396091621) (lf 3408183))) (node (node (node (lf 1089541) (lf 1080969471201927232) (lf 1089541) (lf 1089541)) (node (lf 106114751783085) (lf 14764703795) (lf 106114751783085) (lf 106114751783085)) (node (lf 761947) (lf 9445795936206219739228) (lf 761947) (lf 761947)) (lf 2056439)) (node (node (lf 10671546515) (lf 8855211860285916020764) (lf 10671546515) (lf 10671546515)) (node (lf 16711688377) (lf 1112518864292118608) (lf 16711688377) (lf 16711688377)) (lf 141302345474209) (lf 141304224719085)) (node (node (lf 1302679) (lf 9298239969427482083368) (lf 1302679) (lf 1302679)) (node (lf 96718788228421268288176160) (lf 130853695766576) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 66527500738633) (lf 9482761497348356702400)) (node (node (lf 128105521225897) (lf 8855446067257749012544) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925339) (lf 7674584206371291693076) (lf 1925339) (lf 1925339)) (lf 140203907735787) (lf 3457353))) (node (node (node (lf 13356032135) (lf 8486258962213521129496) (lf 13356032135) (lf 13356032135)) (node (lf 1482931) (lf 806241099718197260) (lf 1482931) (lf 1482931)) (lf 105181121517887267174711324) (lf 16712114389)) (node (node (lf 1270046982769180690) (lf 9150593952646429409308) (lf 1270046982769180690) (lf 1270046982769180690)) (node (lf 35738222026781) (lf 108861046964236) (lf 35738222026781) (lf 35738222026781)) (lf 13134604255219359170596) (lf 70927023825007)) (node (node (lf 1008911880453079196) (lf 8855301941074556616748) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9445602264933595545776) (lf 140750776959046) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 132506789388457) (lf 3178773)) (node (node (lf 3020201997) (lf 9150620998433449492552) (lf 3020201997) (lf 3020201997)) (node (lf 101553901350691461298487368) (lf 8117459193125526880288) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 62129856946257) (lf 3277149))) (node (node (node (lf 5436088333) (lf 8855247886883911794712) (lf 5436088333) (lf 5436088333)) (node (lf 9002857885867424759972) (lf 990879885126164512) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17114603739) (lf 113643749955258445950943288)) (node (node (lf 33537319477269) (lf 8855211866882985787432) (lf 33537319477269) (lf 33537319477269)) (node (lf 139101174472885) (lf 127553281785876) (lf 139101174472885) (lf 139101174472885)) (lf 9003074085041039229092) (lf 70927023808609)) (node (node (lf 125905692598437) (lf 9150620983040286703660) (lf 125905692598437) (lf 125905692598437)) (node (lf 47834058006599) (lf 129757942218856) (lf 47834058006599) (lf 47834058006599)) (lf 1126030764565946594) (lf 3195173)) (node (node (lf 97318390243469) (lf 9298276037806919712880) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327672078421) (lf 7305703376888051138596) (lf 64327672078421) (lf 64327672078421)) (lf 62129454063665) (lf 3211631)))) (node (node (node (node (lf 286727) (lf 3416479) (lf 286727) (lf 286727)) (node (lf 16040583343) (lf 12617441340) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769431) (lf 9445723866517553774662) (lf 66526963769431) (lf 66526963769431)) (lf 141303419117745)) (node (node (lf 117108525703317) (lf 9150593950447406153752) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515577) (lf 990895284127760444) (lf 1515577) (lf 1515577)) (lf 70925010280529) (lf 70926889607277)) (node (node (lf 990879889489035404) (lf 8412616109902717845544) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12819325087) (lf 120957285662756) (lf 12819325087) (lf 12819325087)) (lf 66527500755045) (lf 141304358904033)) (node (node (lf 26940786663461) (lf 9298185936127558189114) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 8117459182130410602508) (lf 128107132035271) (lf 128107132035271)) (lf 1135039063399416036) (lf 3195197))) (node (node (node (lf 10000375941) (lf 7822122132363240767512) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766697) (lf 15570722920) (lf 106114751766697) (lf 106114751766697)) (lf 16846135515) (lf 2056419)) (node (node (lf 1253401) (lf 7084387479601361141788) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 1153057308252569680) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6913040483) (lf 141304224522429)) (node (node (lf 35736342749209) (lf 6862999537914772619308) (lf 35736342749209) (lf 35736342749209)) (node (lf 141300197744817) (lf 12617187388) (lf 141300197744817) (lf 141300197744817)) (lf 66528037642281) (lf 3260675)) (node (node (lf 1044936280432255140) (lf 8855473088855513284672) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 5436448781) (lf 8781587009179482718228) (lf 5436448781) (lf 5436448781)) (lf 140203773485287) (lf 3260747))) (node (node (node (lf 94568470126724) (lf 9371702677753190219800) (lf 94568470126724) (lf 94568470126724)) (node (lf 1482805) (lf 1112503466565697548) (lf 1482805) (lf 1482805)) (lf 139103053766869) (lf 16980549813)) (node (node (lf 1286173) (lf 9372026939125384740892) (lf 1286173) (lf 1286173)) (node (lf 68723570860085) (lf 127552744914956) (lf 68723570860085) (lf 68723570860085)) (lf 15906676963) (lf 17249067247)) (node (node (lf 303139) (lf 8486403088396713525292) (lf 303139) (lf 303139)) (node (lf 9445602263833815416992) (lf 129756331606096) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136904835670185) (lf 3326229)) (node (node (lf 7315234829) (lf 9298276015816687157320) (lf 7315234829) (lf 7315234829)) (node (lf 16107839688) (lf 8117504229121800667168) (lf 16107839688) (lf 16107839688)) (lf 62129856913457) (lf 3162467))) (node (node (node (lf 1204243) (lf 9297996766251510611992) (lf 1204243) (lf 1204243)) (node (lf 516153) (lf 806241101328810020) (lf 516153) (lf 516153)) (lf 17114603679) (lf 9445854497302812360888)) (node (node (lf 51131384602653) (lf 8855220874082240544808) (lf 51131384602653) (lf 51131384602653)) (node (lf 139100905906333) (lf 90170691190816) (lf 139100905906333) (lf 139100905906333)) (lf 61029808136231) (lf 70926889590897)) (node (node (lf 8412490009117514285188) (lf 7084387492795500675124) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98530627489893313900199942) (lf 140753327095916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 110016824881924623630630988) (lf 3424553)) (node (node (lf 130304007577741) (lf 9395658764) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 8707800041680603316260) (lf 14295916693) (lf 14295916693)) (lf 141303419363565) (lf 3342703)))) (node (node (node (node (lf 9518817198302440767492) (lf 3211649) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 3288719401) (lf 13288529990) (lf 3288719401) (lf 3288719401)) (node (lf 53332287332377) (lf 8707854109065387671632) (lf 53332287332377) (lf 53332287332377)) (lf 9445818464107209818288)) (node (node (lf 7822230220957885309074) (lf 6346436651858344083484) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120705081) (lf 1112503470458011718) (lf 8120705081) (lf 8120705081)) (lf 15101305041) (lf 70926889492541)) (node (node (lf 8117414157133615890572) (lf 9298059825442386935848) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 17114325151) (lf 140748495257636) (lf 17114325151) (lf 17114325151)) (lf 62129454243913) (lf 141304224686273)) (node (node (lf 57728185999397) (lf 9372080998813587701818) (lf 57728185999397) (lf 57728185999397)) (node (lf 745549) (lf 8781587004781436207116) (lf 745549) (lf 745549)) (lf 1135039063399366828) (lf 3375425))) (node (node (node (lf 1220741) (lf 9297870665461944008728) (lf 1220741) (lf 1220741)) (node (lf 864788446912544936) (lf 15972810803) (lf 864788446912544936) (lf 864788446912544936)) (lf 68725987057755) (lf 1859763)) (node (node (lf 88520954929301) (lf 8265006121918684200988) (lf 88520954929301) (lf 88520954929301)) (node (lf 104466222637234) (lf 1062977067421630568) (lf 104466222637234) (lf 104466222637234)) (lf 15369789603) (lf 139104127525053)) (node (node (lf 6509830169) (lf 9297969755648862617644) (lf 6509830169) (lf 6509830169)) (node (lf 106115557105825) (lf 130854501072956) (lf 106115557105825) (lf 106115557105825)) (lf 132506789404901) (lf 3383707)) (node (node (lf 1342130966965370924) (lf 9298239982621621616704) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 5436465223) (lf 7674638256163890004000) (lf 5436465223) (lf 5436465223)) (lf 1144046262788374758) (lf 3211601))) (node (node (node (lf 94568470126724) (lf 8264916047727113371672) (lf 94568470126724) (lf 94568470126724)) (node (lf 64324987297813) (lf 1071955127001006092) (lf 64324987297813) (lf 64324987297813)) (lf 123709890928797) (lf 991351)) (node (node (lf 6241394717) (lf 9298023791147809767454) (lf 6241394717) (lf 6241394717)) (node (lf 68723839311925) (lf 87970862596116) (lf 68723839311925) (lf 68723839311925)) (lf 15906709733) (lf 17114718399)) (node (node (lf 1017911383462019235) (lf 8412724198492798189612) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 15369674953) (lf 15570108504) (lf 15369674953) (lf 15369674953)) (lf 7449976939) (lf 3244315)) (node (node (lf 33538393350157) (lf 9298240000213807661152) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107619411) (lf 9445669802431304302624) (lf 6107619411) (lf 6107619411)) (lf 70926084186217) (lf 3309929))) (node (node (node (lf 188435) (lf 8486367048604578218008) (lf 188435) (lf 188435)) (node (lf 1515687) (lf 1112503468176310308) (lf 1515687) (lf 1515687)) (lf 139653010899158) (lf 8523849851)) (node (node (lf 51131384569869) (lf 8855247895680004816936) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298010295745849426076) (lf 114359947362336) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 131407277777095) (lf 70926889525313)) (node (node (lf 3154452519) (lf 8265006135112823734324) (lf 3154452519) (lf 3154452519)) (node (lf 126458200129735) (lf 7674566187574735667212) (lf 126458200129735) (lf 126458200129735)) (lf 110016824868412175078228012) (lf 3244331)) (node (node (lf 130304812884109) (lf 12013699092) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416725) (lf 7674737344151785357360) (lf 16443416725) (lf 16443416725)) (lf 132507192074417) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 774704902311346204) (lf 1204359) (lf 1204359)) (node (lf 7583703081) (lf 13959618640) (lf 7583703081) (lf 7583703081)) (node (lf 103972048137830297584074776) (lf 8781713142954398154832) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 2056437)) (node (node (lf 2080579607) (lf 9150341751067296202780) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 1112518863621029958) (lf 12416622745) (lf 12416622745)) (lf 15101206689) (lf 114852675792889672658288700)) (node (node (lf 10805829783) (lf 9150611973642008690728) (lf 10805829783) (lf 10805829783)) (node (lf 70922862567473) (lf 11811881008) (lf 70922862567473) (lf 70922862567473)) (lf 57731273269289) (lf 9482770506747171700928)) (node (node (lf 128104984289447) (lf 8855392024062220468288) (lf 128104984289447) (lf 128104984289447)) (node (lf 745539) (lf 9445795892225754628108) (lf 745539) (lf 745539)) (lf 110621361578709332567834702) (lf 3211591))) (node (node (node (lf 4765048839) (lf 7084306412609045069848) (lf 4765048839) (lf 4765048839)) (node (lf 1080969475564863656) (lf 17181335680) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 105181121531399715726983244) (lf 8121131093)) (node (node (lf 101165808427158) (lf 9298023790048298139676) (lf 101165808427158) (lf 101165808427158)) (node (lf 137451705688242) (lf 87970325725196) (lf 137451705688242) (lf 137451705688242)) (lf 1876069) (lf 9445872513899808129212)) (node (node (lf 123705863938201) (lf 9297996777246626889772) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695665) (lf 120959567364166) (lf 141300197695665) (lf 141300197695665)) (lf 136905372803303) (lf 3260685)) (node (node (lf 4094042157) (lf 9372081002112122585152) (lf 4094042157) (lf 4094042157)) (node (lf 6510223439) (lf 8707709967489032486944) (lf 6510223439) (lf 6510223439)) (lf 1144045712696983726) (lf 3359063))) (node (node (node (lf 1425542) (lf 9371720692151699734552) (lf 1425542) (lf 1425542)) (node (lf 103915996881045) (lf 1112485875721568288) (lf 103915996881045) (lf 103915996881045)) (lf 1008927827197329564) (lf 2089207)) (node (node (lf 4093878285) (lf 6862963506918730334248) (lf 4093878285) (lf 4093878285)) (node (lf 95507501207548606221221916) (lf 108861583835156) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 16443613413) (lf 70927023841393)) (node (node (lf 88253503491431971867082756) (lf 9150611975841031946284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15302459524) (lf 127558113624156) (lf 15302459524) (lf 15302459524)) (lf 15906726115) (lf 3178785)) (node (node (lf 59927477723173) (lf 9150621013826612281444) (lf 59927477723173) (lf 59927477723173)) (node (lf 14430134419) (lf 8781641058972081029152) (lf 14430134419) (lf 14430134419)) (lf 70926084186161) (lf 3260781))) (node (node (node (lf 83417800140907063963435012) (lf 8265042148516679974936) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466535) (lf 1071955128611618852) (lf 1466535) (lf 1466535)) (lf 139652608213150) (lf 16980599019)) (node (node (lf 103914654638221) (lf 7379562412976084877352) (lf 103914654638221) (lf 103914654638221)) (node (lf 4228341807) (lf 129753110380576) (lf 4228341807) (lf 4228341807)) (lf 127008828350631) (lf 70926620958785)) (node (node (lf 6912598055) (lf 9298276004821570879540) (lf 6912598055) (lf 6912598055)) (node (lf 1646665) (lf 8707601870102859120652) (lf 1646665) (lf 1646665)) (lf 132507057873069) (lf 3440943)) (node (node (lf 1062952877763625100) (lf 16577200160) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 48934106488855) (lf 8707755018878469062716) (lf 48934106488855) (lf 48934106488855)) (lf 132507057856721) (lf 3252619))))) (node (node (node (node (node (lf 286725) (lf 3187075) (lf 286725) (lf 286725)) (node (lf 12819243183) (lf 16577331248) (lf 12819243183) (lf 12819243183)) (node (lf 1108003719927611542) (lf 9445669823322025230406) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303419314385)) (node (node (lf 86321931657363) (lf 8855392002071987912728) (lf 86321931657363) (lf 86321931657363)) (node (lf 1368215) (lf 1044933531652653104) (lf 1368215) (lf 1368215)) (lf 70925010313297) (lf 16846250171)) (node (node (lf 121508719730837) (lf 9150449844055423057960) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953575583) (lf 108862657576996) (lf 12953575583) (lf 12953575583)) (lf 9076870067985174806694) (lf 141304359002353)) (node (node (lf 15503581351) (lf 9371810782835944980538) (lf 15503581351) (lf 15503581351)) (node (lf 1477237857751474246) (lf 8781496932788888633356) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 132507057823917) (lf 3424567))) (node (node (node (lf 1409392645) (lf 6641530511643681980440) (lf 1409392645) (lf 1409392645)) (node (lf 132503030849709) (lf 14765416540) (lf 132503030849709) (lf 132503030849709)) (node (lf 745555) (lf 9445804952201567518828) (lf 745555) (lf 745555)) (lf 2023651)) (node (node (lf 14429642899) (lf 6862999529118679597084) (lf 14429642899) (lf 14429642899)) (node (lf 12416524441) (lf 1071971072536854608) (lf 12416524441) (lf 12416524441)) (lf 141302345375905) (lf 141304224719069)) (node (node (lf 1564831) (lf 9298275998224501112872) (lf 1564831) (lf 1564831)) (node (lf 96718788228421268019740704) (lf 140749300564016) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 66527500738601) (lf 3162371)) (node (node (lf 1044931881915957412) (lf 9150593972437638709312) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1917146) (lf 7305703368091958116372) (lf 1917146) (lf 1917146)) (lf 132507192090799) (lf 3162443))) (node (node (node (lf 1155085) (lf 8855193843688383250456) (lf 1155085) (lf 1155085)) (node (lf 1532083) (lf 846775145632071692) (lf 1532083) (lf 1532083)) (lf 105181121531399715324264476) (lf 16712114357)) (node (node (lf 1270064574955225106) (lf 8855473069064303984668) (lf 1270064574955225106) (lf 1270064574955225106)) (node (lf 68723839311931) (lf 114358605185036) (lf 68723839311931) (lf 68723839311931)) (lf 130307766132963) (lf 70927023726655)) (node (node (lf 1008911880453079192) (lf 9150449846254446313516) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545760) (lf 13959364688) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 128108474212521) (lf 3195157)) (node (node (lf 7315234853) (lf 9298194951023394340936) (lf 7315234853) (lf 7315234853)) (node (lf 132506252353737) (lf 8707755003485306273824) (lf 132506252353737) (lf 132506252353737)) (lf 62129856946225) (lf 3293533))) (node (node (node (lf 5436219405) (lf 7084387477402337886232) (lf 5436219405) (lf 5436219405)) (node (lf 9002857885867424759956) (lf 1062947929088426016) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 15101288607) (lf 113643491687329514818043960)) (node (node (lf 51129505521685) (lf 9150359772062875484200) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115557073053) (lf 129752305074196) (lf 106115557073053) (lf 106115557073053)) (lf 1892455) (lf 70927023808577)) (node (node (lf 125906229502117) (lf 9298194935630231552044) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687899719) (lf 130857453863016) (lf 56630687899719) (lf 56630687899719)) (lf 1941613) (lf 3227941)) (node (node (lf 130304007577765) (lf 9372063014101892137072) (lf 130304007577765) (lf 130304007577765)) (node (lf 51133264076821) (lf 7674638258362913259556) (lf 51133264076821) (lf 51133264076821)) (lf 70926083956785) (lf 3244399)))) (node (node (node (node (lf 286739) (lf 3359103) (lf 286739) (lf 286739)) (node (lf 1071961176731410598) (lf 16577429564) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 53332287348761) (lf 8781713137456840015942) (lf 53332287348761) (lf 53332287348761)) (lf 9445818464107210014928)) (node (node (lf 117110136348821) (lf 8855473066865280729112) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639541) (lf 1112510066856788028) (lf 8120639541) (lf 8120639541)) (lf 53332287299617) (lf 68727732019293)) (node (node (lf 990895282853224596) (lf 8486403086197690269736) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 17114325179) (lf 127554355527716) (lf 17114325179) (lf 17114325179)) (lf 57731273498697) (lf 141304358904001)) (node (node (lf 57727112241189) (lf 9298194943326812946490) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 8707754992490189996044) (lf 15638077641) (lf 15638077641)) (lf 1080994218402152620) (lf 3244349))) (node (node (node (lf 11074117765) (lf 8264843990133075312664) (lf 11074117765) (lf 11074117765)) (node (lf 132503030833321) (lf 16577790056) (lf 132503030833321) (lf 132503030833321)) (lf 1794259) (lf 2056403)) (node (node (lf 48930482233365) (lf 8264979100320919928860) (lf 48930482233365) (lf 48930482233365)) (node (lf 499771) (lf 1071977669606621276) (lf 499771) (lf 499771)) (lf 106993846205060452603936802) (lf 139104664527069)) (node (node (lf 4362346527) (lf 7084360466799689891884) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 120958896275516) (lf 141300197744801) (lf 141300197744801)) (lf 62129453998121) (lf 3293443)) (node (node (lf 3959791651) (lf 9150620994035402981440) (lf 3959791651) (lf 3959791651)) (node (lf 7315628109) (lf 9445669795834234535956) (lf 7315628109) (lf 7315628109)) (lf 131407411994799) (lf 3293515))) (node (node (node (lf 10470137988) (lf 7084324427007554584600) (lf 10470137988) (lf 10470137988)) (node (lf 33538930286613) (lf 990890333708189708) (lf 33538930286613) (lf 33538930286613)) (lf 121510733455517) (lf 16443547861)) (node (node (lf 2214830101) (lf 8855193846986918133790) (lf 2214830101) (lf 2214830101)) (node (lf 33539064438813) (lf 129751768203276) (lf 33539064438813) (lf 33539064438813)) (lf 130307497681061) (lf 141304358887615)) (node (node (lf 11208532131) (lf 8265096202707324796972) (lf 11208532131) (lf 11208532131)) (node (lf 581699) (lf 130855843250256) (lf 581699) (lf 581699)) (lf 9150666052579048063144) (lf 3424537)) (node (node (lf 33538393350181) (lf 8486529217773582450784) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107962577) (lf 8560226086891635212320) (lf 16107962577) (lf 16107962577)) (lf 70926084202577) (lf 3375461))) (node (node (node (lf 1543675923) (lf 7822284261949826400280) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123072213014) (lf 846775147242684452) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 14698602655) (lf 1153058410315284664)) (node (node (lf 33537050976269) (lf 9150368779262130241576) (lf 33537050976269) (lf 33537050976269)) (node (lf 7084401006900703232156) (lf 96767761055776) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 108203214782563847118798886) (lf 70926889590881)) (node (node (lf 8412526037914533249156) (lf 8264979113515059462196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217785703672605851654) (lf 140753461313646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 110016824881924623630630956) (lf 3457321)) (node (node (lf 103915460010125) (lf 12013633548) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482325) (lf 8707854084876131860516) (lf 16443482325) (lf 16443482325)) (lf 132507192107217) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3277185) (lf 1106053) (lf 1106053)) (node (lf 4362477615) (lf 16577511494) (lf 4362477615) (lf 4362477615)) (node (lf 66526426865689) (lf 8781641085360360095824) (lf 66526426865689) (lf 66526426865689)) (lf 9445818463007429755056)) (node (node (lf 7822230218758660702340) (lf 7084306414808068325404) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8120639529) (lf 990900781685899334) (lf 8120639529) (lf 8120639529)) (lf 17248821469) (lf 70926889361469)) (node (node (lf 1302559) (lf 9298167911833444024360) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 103365904662576) (lf 1581121) (lf 1581121)) (lf 62129454243881) (lf 141303956250849)) (node (node (lf 10920940896786848227366) (lf 8486403099391829803072) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 876621) (lf 9445669791436188024844) (lf 876621) (lf 876621)) (lf 1957999) (lf 3440961))) (node (node (node (lf 1351813) (lf 6346436649659320827928) (lf 1351813) (lf 1351813)) (node (lf 1080961229026328744) (lf 15973376110) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 53332555816989) (lf 1728691)) (node (node (lf 101715631349909) (lf 8412580074508629049372) (lf 101715631349909) (lf 101715631349909)) (node (lf 1126004373065261234) (lf 1153049059969204328) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15772475619) (lf 9445872513900345131228)) (node (node (lf 6510092321) (lf 9371756731943835041836) (lf 6510092321) (lf 6510092321)) (node (lf 141300197728433) (lf 140750105870396) (lf 141300197728433) (lf 141300197728433)) (lf 136904835916005) (lf 3178765)) (node (node (lf 1342130966965354530) (lf 9372026958916594040896) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7449747535) (lf 7305757417884556427296) (lf 7449747535) (lf 7449747535)) (lf 1080995317913796782) (lf 3244369))) (node (node (node (lf 11745353863) (lf 8855211858086892765208) (lf 11745353863) (lf 11745353863)) (node (lf 103916265447589) (lf 846775146168942612) (lf 103916265447589) (lf 103916265447589)) (lf 139103322218653) (lf 1040503)) (node (node (lf 1946329101) (lf 8486403080700132130846) (lf 1946329101) (lf 1946329101)) (node (lf 35738221912093) (lf 90169885884436) (lf 35738221912093) (lf 35738221912093)) (lf 130307766132901) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 8855446056262632734764) (lf 1351717) (lf 1351717)) (node (lf 15369576581) (lf 15838576728) (lf 15369576581) (lf 15369576581)) (lf 893035) (lf 3277083)) (node (node (lf 59927477755949) (lf 9298276029010826690656) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430150867) (lf 1062937480238137376) (lf 14430150867) (lf 14430150867)) (lf 62129722695761) (lf 3178861))) (node (node (node (lf 14161191059) (lf 8855301930079440338968) (lf 14161191059) (lf 14161191059)) (node (lf 1515671) (lf 98417297260580) (lf 1515671) (lf 1515671)) (lf 123159933796510) (lf 8389615707)) (node (node (lf 88521223348365) (lf 7084387486198430908456) (lf 88521223348365) (lf 88521223348365)) (node (lf 9298023808193998979228) (lf 10738139168) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 131407277777063) (lf 70926889394241)) (node (node (lf 6912548903) (lf 9298167918430513791028) (lf 6912548903) (lf 6912548903)) (node (lf 117661167575174) (lf 8117288045344570212364) (lf 117661167575174) (lf 117661167575174)) (lf 110016824881924623227781164) (lf 3260715)) (node (node (lf 846773498580074636) (lf 10737836064) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364884) (lf 8117459201921619902512) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303419363537) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 774706001822973982) (lf 1335431) (lf 1335431)) (node (lf 7583834161) (lf 16577593424) (lf 7583834161) (lf 7583834161)) (node (lf 103972048137830297449857048) (lf 9445795929609149972560) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 2007267)) (node (node (lf 5838725143) (lf 6641602571436743295004) (lf 5838725143) (lf 5838725143)) (node (lf 16711622837) (lf 990906279244038224) (lf 16711622837) (lf 16711622837)) (lf 17248821409) (lf 141304224768221)) (node (node (lf 12819112095) (lf 8855473075661373751336) (lf 12819112095) (lf 12819112095)) (node (lf 70922862567457) (lf 120958090969136) (lf 70922862567457) (lf 70922862567457)) (lf 66528037642341) (lf 9482770506747171569856)) (node (node (lf 101716705222821) (lf 8855401031261475225664) (lf 101716705222821) (lf 101716705222821)) (node (lf 876611) (lf 7305631310497920057364) (lf 876611) (lf 876611)) (lf 110620845065368920025317422) (lf 3227975))) (node (node (node (lf 1237127) (lf 7379454317788934766616) (lf 1237127) (lf 1237127)) (node (lf 434227) (lf 17181892736) (lf 434227) (lf 434227)) (lf 105180088500219139439820828) (lf 8389566565)) (node (node (lf 101165808427156) (lf 8486403079600620503068) (lf 101165808427156) (lf 101165808427156)) (node (lf 1548349) (lf 90169349013516) (lf 1548349) (lf 1548349)) (lf 59930162520101) (lf 9335178535360133824700)) (node (node (lf 123708011454621) (lf 8265006130714777223212) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695649) (lf 127556637229126) (lf 141300197695649) (lf 141300197695649)) (lf 136904835915977) (lf 3293453)) (node (node (lf 3288702989) (lf 8486529204579442917448) (lf 3288702989) (lf 3288702989)) (node (lf 7583965263) (lf 8781496943784004911136) (lf 7583965263) (lf 7583965263)) (lf 1974385) (lf 3227993))) (node (node (node (lf 1425566) (lf 6862972505321892069400) (lf 1425566) (lf 1425566)) (node (lf 134702859460773) (lf 846775146974248992) (lf 134702859460773) (lf 134702859460773)) (lf 1135030266232520860) (lf 2023655)) (node (node (lf 6241361933) (lf 7084324435803647606824) (lf 6241361933) (lf 6241361933)) (node (lf 95509714830349899919622172) (lf 114359142055956) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 134706081079461) (lf 70927023841377)) (node (node (lf 88255274378863047984037892) (lf 9298185928430976794668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125358554284164) (lf 129757136912476) (lf 125358554284164) (lf 125358554284164)) (lf 16846266603) (lf 3277089)) (node (node (lf 59926403915789) (lf 9150666049822886068324) (lf 59926403915789) (lf 59926403915789)) (node (lf 981902380739747986) (lf 9445723845626832846880) (lf 981902380739747986) (lf 981902380739747986)) (lf 62129722499121) (lf 3309933))) (node (node (node (lf 83418980732527781374738436) (lf 8412616101106624823320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1466519) (lf 1153019921904435236) (lf 1466519) (lf 1466519)) (lf 1843297) (lf 16980599003)) (node (node (lf 121506840682637) (lf 7896071247040891846696) (lf 121506840682637) (lf 121506840682637)) (node (lf 8523341883) (lf 130852622024736) (lf 8523341883) (lf 8523341883)) (lf 9076870068535266394310) (lf 70926084087873)) (node (node (lf 11745435815) (lf 8265006138411358617658) (lf 11745435815) (lf 11745435815)) (node (lf 48933703852103) (lf 7674638245168773726220) (lf 48933703852103) (lf 48933703852103)) (lf 139104127639781) (lf 3211569)) (node (node (lf 1433647) (lf 12013830180) (lf 1433647) (lf 1433647)) (node (lf 12618104419557713788950) (lf 8781541995173441486908) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 132507057856689) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3219847) (lf 548869) (lf 548869)) (node (lf 16040468655) (lf 12616958003) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348821) (lf 8707854103567829532742) (lf 53332287348821) (lf 53332287348821)) (lf 141303419314353)) (node (node (lf 117108525670547) (lf 8486511163792654336024) (lf 117108525670547) (lf 117108525670547)) (node (lf 2023591) (lf 1062947930162167856) (lf 2023591) (lf 2023591)) (lf 53332555735073) (lf 16846119099)) (node (node (lf 121508719730829) (lf 9298023796645367906344) (lf 121508719730829) (lf 121508719730829)) (node (lf 17114341567) (lf 114360215797796) (lf 17114341567) (lf 17114341567)) (lf 1908841) (lf 141304359002305)) (node (node (lf 15503515783) (lf 9298113878533520130106) (lf 15503515783) (lf 15503515783)) (node (lf 14027399367) (lf 9445579719443640451084) (lf 14027399367) (lf 14027399367)) (lf 139104396091565) (lf 3522871))) (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 2483134469) (lf 2483134469)) (node (lf 132503030849705) (lf 14764925020) (lf 132503030849705) (lf 132503030849705)) (lf 1810651) (lf 2023635)) (node (node (lf 14429708439) (lf 7084360458003596869660) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 1112519963803762768) (lf 16711622825) (lf 16711622825)) (lf 1153045214430625952) (lf 141304224653533)) (node (node (lf 1318945) (lf 9372080988917983051816) (lf 1318945) (lf 1318945)) (node (lf 96718788228420168508112928) (lf 108864268189756) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 57731139051561) (lf 3195139)) (node (node (lf 1044936279962468516) (lf 9298167925027583557696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 6241787981) (lf 7674737328758622568468) (lf 6241787981) (lf 6241787981)) (lf 132507192058031) (lf 3195211))) (node (node (node (lf 9887797121271134789636) (lf 9150341748868272947224) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1466531) (lf 891811141905858572) (lf 1466531) (lf 1466531)) (lf 123709890978005) (lf 16980549861)) (node (node (lf 1270064576834289692) (lf 9150620974244193681436) (lf 1270064576834289692) (lf 1270064576834289692)) (node (lf 33539064504365) (lf 9395961868) (lf 33539064504365) (lf 33539064504365)) (lf 15638241507) (lf 14093889002893577470014)) (node (node (lf 1008911880453062808) (lf 9298023798844391161900) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595480224) (lf 120960238452816) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 136905372803273) (lf 3227925)) (node (node (lf 4094009357) (lf 9371981927318366765128) (lf 4094009357) (lf 4094009357)) (node (lf 131956429430984) (lf 8781541979780278698016) (lf 131956429430984) (lf 131956429430984)) (lf 70926084202601) (lf 3342685))) (node (node (node (lf 5436219425) (lf 8264979098121896673304) (lf 5436219425) (lf 5436219425)) (node (lf 9002839869819446395028) (lf 1153019921635999776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 17114603735) (lf 141303956185273)) (node (node (lf 33537319477261) (lf 9371720700947792756776) (lf 33537319477261) (lf 33537319477261)) (node (lf 139101174472861) (lf 130851816718356) (lf 139101174472861) (lf 139101174472861)) (lf 61029942616135) (lf 70927023743041)) (node (node (lf 6641602578041397330052) (lf 9297996778346138517550) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687948871) (lf 140753058660456) (lf 56630687948871) (lf 56630687948871)) (lf 62129722712165) (lf 3309861)) (node (node (lf 103915728511117) (lf 9372081028500401651824) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832804051) (lf 7305757420083579682852) (lf 14832804051) (lf 14832804051)) (lf 111225898279995991730552880) (lf 3285391)))) (node (node (node (node (lf 548883) (lf 3383707) (lf 548883) (lf 548883)) (node (lf 1450033) (lf 13288128563) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 9445795924111591833670) (lf 53332287332425) (lf 53332287332425)) (lf 9445818464107210014896)) (node (node (lf 6641530511650192507012) (lf 9150666008041444212760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4362543145) (lf 1071960077420576828) (lf 4362543145) (lf 4362543145)) (lf 70925010280481) (lf 70926889558125)) (node (node (lf 990895282853224588) (lf 8855337967672552390696) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12819226783) (lf 129753378816036) (lf 12819226783) (lf 12819226783)) (lf 57731273498665) (lf 141304224751809)) (node (node (lf 31339370061861) (lf 9298239979323086733370) (lf 31339370061861) (lf 31339370061861)) (node (lf 127557309112518) (lf 8117504218126684389388) (lf 127557309112518) (lf 127557309112518)) (lf 1135039063399415980) (lf 3277117))) (node (node (node (lf 1155205) (lf 8855139800492854706200) (lf 1155205) (lf 1155205)) (node (lf 132504104607917) (lf 15839158380) (lf 132504104607917) (lf 132504104607917)) (lf 2056411) (lf 2056371)) (node (node (lf 48932092846101) (lf 7379562406379015110684) (lf 48932092846101) (lf 48932092846101)) (node (lf 516155) (lf 1112519964609069148) (lf 516155) (lf 516155)) (lf 15504023779) (lf 139104664527037)) (node (node (lf 6509830175) (lf 8264952087519248678956) (lf 6509830175) (lf 6509830175)) (node (lf 106115557171377) (lf 127555966140476) (lf 106115557171377) (lf 106115557171377)) (lf 66527500509225) (lf 3318163)) (node (node (lf 1342104577880981538) (lf 9298194946625347829824) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 6241755149) (lf 7674584212968361459744) (lf 6241755149) (lf 6241755149)) (lf 140203773485231) (lf 3342667))) (node (node (node (lf 11543879812) (lf 7379472332187444281368) (lf 11543879812) (lf 11543879812)) (node (lf 31339638464533) (lf 1044933529236733964) (lf 31339638464533) (lf 31339638464533)) (lf 139103053766813) (lf 16443547829)) (node (node (lf 2214830093) (lf 9297996769550045495326) (lf 2214830093) (lf 2214830093)) (node (lf 35738221977645) (lf 130851279847436) (lf 35738221977645) (lf 35738221977645)) (lf 15369789605) (lf 17249067199)) (node (node (lf 15235063971) (lf 8486457131592242069548) (lf 15235063971) (lf 15235063971)) (node (lf 680003) (lf 140751448047696) (lf 680003) (lf 680003)) (lf 8855486620552901755048) (lf 3162395)) (node (node (lf 26941055082509) (lf 9150621011627589025888) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430984) (lf 8707800039481580060704) (lf 131956429430984) (lf 131956429430984)) (lf 70926084202545) (lf 3359079))) (node (node (node (lf 172051) (lf 7896071238244798824472) (lf 172051) (lf 172051)) (node (lf 1515699) (lf 891811143516471332) (lf 1515699) (lf 1515699)) (lf 17114554527) (lf 1121531563521933496)) (node (node (lf 51129237020685) (lf 6862999535715749363752) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401697964) (lf 103364830920736) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 131407277777123) (lf 70926889590849)) (node (node (lf 8412526040113556504708) (lf 8855274923874838855732) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023060679) (lf 6936696424625011425292) (lf 127008023060679) (lf 127008023060679)) (lf 110016382146554406048989228) (lf 3162411)) (node (node (lf 130304812884133) (lf 9396215820) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832803989) (lf 9445795905419894161444) (lf 14832803989) (lf 14832803989)) (lf 132507192107185) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 702645109250031640) (lf 1204357) (lf 1204357)) (node (lf 7583703087) (lf 13959299123) (lf 7583703087) (lf 7583703087)) (node (lf 66526963769369) (lf 9445723872015111913552) (lf 66526963769369) (lf 66526963769369)) (lf 111830139851395718072385586)) (node (node (lf 7822230220957683957892) (lf 8486258964412544385052) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526453) (lf 1112510067527876678) (lf 12953526453) (lf 12953526453)) (lf 15101304993) (lf 68727329366109)) (node (node (lf 2214846487) (lf 8486529186987256873000) (lf 2214846487) (lf 2214846487)) (node (lf 70922862583841) (lf 108863462883376) (lf 70922862583841) (lf 70922862583841)) (lf 66527500755017) (lf 141303419248833)) (node (node (lf 97318121824421) (lf 9150485886046581620800) (lf 97318121824421) (lf 97318121824421)) (node (lf 745551) (lf 9445723834631716569100) (lf 745551) (lf 745551)) (lf 62129856897071) (lf 3547567))) (node (node (node (lf 1105927) (lf 6420223625954293252120) (lf 1105927) (lf 1105927)) (node (lf 1080969475564880044) (lf 15972884590) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 68725718605853) (lf 9224480056518695862450)) (node (node (lf 87971199107220) (lf 8486367050803601473564) (lf 87971199107220) (lf 87971199107220)) (node (lf 1126004373065261234) (lf 1153051258992459884) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 15504007331) (lf 9445872513900345131196)) (node (node (lf 87046201075363972919820312) (lf 7084387488397454164012) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 141300197728417) (lf 114362497499206) (lf 141300197728417) (lf 141300197728417)) (lf 128108608659657) (lf 3195149)) (node (node (lf 1417261) (lf 9298276011418640646208) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 846764696781946912) (lf 7449731143) (lf 7449731143)) (lf 1144046262788374702) (lf 3293521))) (node (node (node (lf 11678236806) (lf 9150359763266782461976) (lf 11678236806) (lf 11678236806)) (node (lf 103916265447573) (lf 891811142442729492) (lf 103916265447573) (lf 103916265447573)) (lf 139103053717661) (lf 974951)) (node (node (lf 4093878293) (lf 9298185920734395400222) (lf 4093878293) (lf 4093878293)) (node (lf 33538661785629) (lf 96766955749396) (lf 33538661785629) (lf 33538661785629)) (lf 16443580645) (lf 2105473)) (node (node (lf 55528894275619) (lf 9150593961442522431532) (lf 55528894275619) (lf 55528894275619)) (node (lf 15302557896) (lf 15972810840) (lf 15302557896) (lf 15302557896)) (lf 909419) (lf 3293467)) (node (node (lf 59926672416781) (lf 9372063005305799114848) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698586323) (lf 8560280130087163756576) (lf 14698586323) (lf 14698586323)) (lf 62129722695729) (lf 3195245))) (node (node (node (lf 14161207443) (lf 9150449835259330035736) (lf 14161207443) (lf 14161207443)) (node (lf 2023609) (lf 990890335318802468) (lf 2023609) (lf 2023609)) (lf 139653010899102) (lf 8523833403)) (node (node (lf 103914654638229) (lf 8855274917277769089064) (lf 103914654638229) (lf 103914654638229)) (node (lf 4362592287) (lf 120957017227296) (lf 4362592287) (lf 4362592287)) (lf 128108608413863) (lf 70926621089889)) (node (node (lf 3154436131) (lf 8855473082258443518004) (lf 3154436131) (lf 3154436131)) (node (lf 126457260597382) (lf 8707583855704349605900) (lf 126457260597382) (lf 126457260597382)) (lf 132507057873125) (lf 3309867)) (node (node (lf 1062952877965025444) (lf 12013797408) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1761367) (lf 8707800048277673082928) (lf 1761367) (lf 1761367)) (lf 141303419363505) (lf 3473779)))) (node (node (node (node (lf 1335443) (lf 864785690951942188) (lf 1335443) (lf 1335443)) (node (lf 91882494649641645491191848) (lf 1466456) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 1794139) (lf 9445804936808404729936) (lf 1794139) (lf 1794139)) (lf 2007251)) (node (node (lf 10268893319) (lf 6862963500321660567580) (lf 10268893319) (lf 10268893319)) (node (lf 12953526441) (lf 1112510068198965328) (lf 12953526441) (lf 12953526441)) (lf 141302345474257) (lf 139105067180221)) (node (node (lf 1319071) (lf 9150620980841263448104) (lf 1319071) (lf 1319071)) (node (lf 70922862469153) (lf 127555160834096) (lf 70922862469153) (lf 70922862469153)) (lf 62129454227529) (lf 9482770506746634698944)) (node (node (lf 128104984289445) (lf 9150548936441364922432) (lf 128104984289445) (lf 128104984289445)) (node (lf 876635) (lf 7674566191972782178324) (lf 876635) (lf 876635)) (lf 110621361578709332567638062) (lf 3293511))) (node (node (node (lf 1368199) (lf 7895963151853741735960) (lf 1368199) (lf 1368199)) (node (lf 483379) (lf 806232303625043980) (lf 483379) (lf 483379)) (lf 105181121531399715726983196) (lf 16980582645)) (node (node (lf 3959676957) (lf 8486511165991677591580) (lf 3959676957) (lf 3959676957)) (node (lf 35738222026805) (lf 96766418878476) (lf 35738222026805) (lf 35738222026805)) (lf 59930430971941) (lf 9445872510601273245884)) (node (node (lf 864779649745649816) (lf 8412580083304722071596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197630113) (lf 129755660517446) (lf 141300197630113) (lf 141300197630113)) (lf 128108608430249) (lf 3326221)) (node (node (lf 7315267629) (lf 9150611991234194735176) (lf 7315267629) (lf 7315267629)) (node (lf 7583965261) (lf 9445579730438756728864) (lf 7583965261) (lf 7583965261)) (lf 62129856946281) (lf 3178845))) (node (node (node (lf 11678236806) (lf 7379508360984463310872) (lf 11678236806) (lf 11678236806)) (node (lf 134702859460757) (lf 936847139521822752) (lf 134702859460757) (lf 134702859460757)) (lf 1135028616763703452) (lf 2023639)) (node (node (lf 6241624093) (lf 8264916056523206393896) (lf 6241624093) (lf 6241624093)) (node (lf 95509714830349899516968988) (lf 9932832788) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15906676901) (lf 70927023841345)) (node (node (lf 88255274414894044026257412) (lf 9371972904725949218860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15302557828) (lf 130856648556636) (lf 15302557828) (lf 15302557828)) (lf 16040943843) (lf 3326241)) (node (node (lf 59927477723149) (lf 9150666050922397696102) (lf 59927477723149) (lf 59927477723149)) (node (lf 1744981) (lf 8707908125872637149216) (lf 1744981) (lf 1744981)) (lf 70926084153425) (lf 3342701))) (node (node (node (lf 83418980840616371656237074) (lf 8486403077401597247512) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1564839) (lf 846775148047990832) (lf 1564839) (lf 1564839)) (lf 53332555800657) (lf 17114816747)) (node (node (lf 121508719763613) (lf 8265006128515753967656) (lf 121508719763613) (lf 121508719763613)) (node (lf 4228243487) (lf 140748226822176) (lf 4228243487) (lf 4228243487)) (lf 9076870068535266394278) (lf 116061638510497148122693696)) (node (node (lf 15503532199) (lf 8855301948771138011194) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874311) (lf 8117360102938608271372) (lf 57729796874311) (lf 57729796874311)) (lf 130307900350637) (lf 3309873)) (node (node (lf 7449485359) (lf 11811577904) (lf 7449485359) (lf 7449485359)) (node (lf 14430134471) (lf 8117504250012521594950) (lf 14430134471) (lf 14430134471)) (lf 141303419347153) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p24569 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x109c3448459152e048c1e6845d02062a643498b7106320f9c05b8b39142a2b6c5a180ad080a11cc384870d10de21c4205887696e3124c2138459152e048c08a845d02062a640658bc9173a32d467c8bc70eae1f243bb81ff199d2a6e38e8cf30d12124c213845919fa2a662138493023e2a5e661847500b20f5466b471d8e3a2cda3adc8050eb51c7667983b516e21c740338bc48e3b2ffc344811f00ba016401f803d152e1a6454d8a99181a1c746074a97823e2a5454b8c0918161c76196820b093a1b2c38e814505520a225e2cbc50d322f0a5b8cb71041e336c07e8ceb198d32562138c948ebf1e443af4cdd97160e9265ac427092a1b2c22c8c8788e62e3632f8c86971715842af863696e333cc5b88b8b00ca2e32603c11f19692ffe3498695180d2e36600869917fd2e2e5c6869917152dc66798cdd16e134366868cce9a4b1dd43aa80c699bb337434483970722109c24b845d08b2032c07c83df1a4e2e245d3802500de34940234d2780ca2b0a692c7350e7220143fd874f0e8e0324165808099f70cb414486670e452dc667d806500ce2dc2691c1f9114134862d48d1f83f2250a33cc427199619e423b4cb5893a32d268ec6d308ed346e36585b69a331c7c23b87210cfa345e31f86bc9a2b0ab416e4cf399e62c9a683c0c5001a06c2679cd0719e6032c1078cec8f17201c3c54d138b4a0e92688c2ad199e343e16e876f100a1e22681c5710faa20143b78cce99e7340c08a8d0717d20e5c6798399072215c459f4d0380ba341c5f48d029a0f2c9c67e811f1a0d3346668805c9a0320143e481fd1a0134363bb87c9055a1d5c0634d0b872e0e443ea87dd100a1f243a7873d018a000c0234d079a0e0172667c399199d3426188820c9a031dbc39e8d009a0f33746814d0598a21f52681c1fd07320e4459f85710faa2014156876f036534060238cff800a06c267ecaf100c22b0a67dcbc100c22e22672c0cb19c912962528c9a99f30e5c6484cf7894a0f3267ac57119e71f54402874f19e30ab40634cef816a0a2431a840499db0134675c051005a07da674c47d0799339e0688bc099cb016400a804c97d306dc0e681d518ce2fa2671c499079933863ed82dd19bf1f9c3c74cdd83aa074c5c6473f8f221cfa66dc06715e1336636584270206125422d8cd908e51d763f3875c8f83201c3e04cd987d2101266bc03d08093356663801500b1334e3ed8c4d088133461cc81fd199f0ab40d94ccd884e11da665c4270d96125423b4cc981d61102663c0fd009933162d186129987197c32d847a9983197c32d8472997f0ab45de4cbd84f618cc27f4cbb8be616d265cc20700b51d563f38754996f17dc2db4cb58d9611da119c1e104650cf665187c4865b0cb419e8288996709241238020996330ac2b84caf89e60e241bb477f8f921dfa656c11f08e932ae01983ef06b132a608d811d0511329e1d88025194b011c615856e99471f243ee4ca1854a02ea64fc3a308e9168e2d183a4993b0a9c0d442b3848a0aca64dc5f5079932661f58636992f18141e64c95892e11723d7c7af07410c2e39f87910f710ace18582b298bf196462f46718cb219c2406c3df08b11db63b6880c9927201c3eb466d8cb219b2648c06f0189323e3cc87d4991b0314645cc2d0e69317e2a58c5e9913029c643c3d508093216262863698fb196463e480f8c8e160c35a47bb8c5a1ae23a6c3110b691996323874c87a3194c31d83d10cca1db43dd464b84860b8c14b864b04c91db640787fc852b0a54329876c99070a5c1a14c818b0e1aea3ffc8010ffd200e32386b884d3090c13446798cf21ada3b6c1950cca1db43f788028e9b160c35b40b18e9a02c23f8c6590c8a0a7433547338e661fc430b4c7f895e14023b5c8010ed51f3e40787ce8f2b06142d385028e9b1d34400879498fb18fc33542638486098a133c24304cd31ee1d881cb0aaa15c263cc6790da9214642b841110a11afe05080b8831305340c442618486098235dc6bf0c361aea63bc6470d7a18ae31584e2920b091415947818c921af2192c32504da1e043c9434b8cba060c25b84fe817b186c31683f4816f02f413a80b6868f0d2c138834691ff242447f86e3120931d615280bb050a069a4f2c9b113c61b7c4f24c7381f20fbc22d4c7181fa31be017804c98db0a940d44c6b817602e407ac0f506751f4e045833b80560132195c33b06560a22397c72f0fa531a60f88c67805a013a632c02b020601323c2c2a30ce11dee017835a84030804136877b10021e12631c65918bd3186017804e98bf0a9c3384c5d853e0a940a241ab83c6013a0bfc17f0a0506960d282730355316e153866e98b30aa43384c57893611e262ac185095e13fa629c6410cd13146402876e868b0a5c1a24c4f8e7631363f387c298971cbc3bb4c498ab20e92623c60307991d9e3e48766988b17b42ac858c8ee3201c3b84c438be20f2a620c5fb0b1930fe2ab81ff036119b631f866c987b202c3f94799900a1e6261dc5550add1e06407878098731dbc4028734986f07f402d4c358bda0f2a619c4e7129530c630183ca985f137c2c64c2d900a1d3a615c7dd0f921cf23b2c7390d071fec3b243fd897e15ba1e8c3d107f90226042808900410c361868683056d30a60c285048a1314244ef8521123d1426284850f1241309e0d1819b0511) (q (ReplayFast.packedGroup 6 0x754107810f11460d1c35d88bb0d261a640308b9692831a4c49fc69916c124f61d2856103f21adc49e89490c7e1b8c4a24665982204bc24984270e3a0c640ea82df041e048c60983471a3e17c460a806103f224f41d285a30ac216844a486b70cca250431f893f128a1b8c2858b98982b109c22e845902120fa42d18a9d08e5304e2498c9a982304bc24984270e3a0c640ea82df041e332c23b834714d3168c68f42b5848a0ad238ec2df025e1c7453448a38bea228a534c1d5041e2f6c0ea820f068e1aec45b8a6915fd2f6e2fa810f114707e44514a698636299e0fc8946916f1a4c34c8bdc8e3b0b7c09788b7022a124c0ea8399072e0e4467a84270d121a4c6048a690e3922de249842708ee01742d483cc8e3b1a243498a6717890c3622e845907de042216fc709076e22dc16f8b69076e1c741864b95936626841e2836313311c760ea839907222e542b887db0fce1f0c1cb839118210c360ea811507320e5c1c88bdb0d3215c43ea88050e9e32fc06342df8e120edc5b48709116e0b7c6328115076e0e641c881d5061a15c43ea88050e9e33e4573430d8e120edc09788b7022a0b7c60981230d262db45ab8493079a109c3448459063231941ef8427146a28e457380b719f201bc05683e70e9e101440284730e861c34186871d00fd304e1db8afc9547018456748b78e122a8c45b83b700b200545b4804f036e0e641cb8391172a15c43ed87e70f862bf4608cb5f0882120c5ab4b958d322d7a551c12f084e330c2498477079a017454b831108b223be3828c78916f1c2416fc3b7159e018457e412f8e1222dc097811f05be3394097811f025e0b7c02e870907660edc5ca81bb03fa33544778d111822304c34a8aa298231a4c34c8bd3182d23be16f812f00b2017410589050e120ecc0dd81fd007a00fc66a839907220c6c551821911de340a5e9c059007a12743658c07173f11e454fc42d153b197c20248ef862a0b141698699153e2a7460b8289093a31740a2829b11dd2a8e02c803d1546307424e86cb180e11e42168404972b01740fe8cd507320e4460d8c1503aa1a6468142df825e047c384812f172a0ecc16f8b9f01b6037c5c74b9f8196083c24b8427199634743c7c14302820a841a142df825e1c241d98b9503760e641c88b9f158a2d2c16f8b470d3215c43ea87dd1a02017216fca1d07320e4424b8427199611d468e8b4f0d2615c43ed87dd0fce1f243c7873d05be011c1258023004a016456e801b007e00f407c8cef011d2eb634c8d10973f04bc38483b3172a0c5418d8b9f169e287424e86cb08f2016402e8145028600fc01e820b19de04425cfc31b0766332c5a74b95876e0ecc5a6412f8e1204bc45b4aa999a615c245bc3b316511fce3f986168faf0ab41cb8b9e825f1c24309812f0e121f5c068831903aa0e641c888b70ae21f6c3f3878f1a2922de1d98699168d22c600e816a8faf0754097870907660e641c88bcb0d3215c43ea88050e9e1dbc38483b3025e2f2c06f875b87320e5c15686ff8fae0322097c709025e184e1d98b4a825f1c2455480d10e1204bc37f8cd9041e0d1c5548319084e0edc1d98613172a0454234875b117222c41d283670b4222da3adc47d0766040c22a875b0d2626cc4d083a506ce16844d7475b98221d6c5d64b958632109c107834719862e5445c83a5198a16942b0847b00be00f4202861f07aa1adc22f4b958632040c22a80b7169e1a4c469c8d3025221e2554c3b315e51f5e00681b48eb733e4056874f0eb604da37fc3b315e61f5c1d983b7092a2bcc18c8427041e0e641c881d50dfe0d1c02e80d10c2607e468989428c27307c3098693117211544d9412f8e1233641d9812f179e0c640dd83b3076e306c2138397172a04540688aa90d120ab45cfc2dd018e30b43c44aa987660edc60d8aa315422f12097c42707320e440ea812f155215c43ed87e70f1e34b2554c3b707661a243498aab183e2aa45e2412f83aa04bc1db83b307320e445e98bd10d2615c43ea88050e9e33ac08a8c65173d33ae2138b9588ee0174468c5af074904be1d9842715e604bc3ebc061172104be1d983990722075409786ff822a1bfc34985710faa20143a78d268dff01845ca412f83aa0c641078347076e0ecc1cc839100ba11dc3608cf30d2615c43eb880710261bfc675812f0b522342679c3471a42307a66cc709076e0ecc6798aa318362f3c6658319022a048c0688061172233646048ba90d1233e43a788050f1206ec68a4cf38e1233cc67e8391073207542b887db0fce1e3c3ea88050e9e34a4696c3191a57034468a4d29876e0ecc5308bd1199604540918cd9173f2e7c06b8cf899fb1c240ea8391073233cc2b88ceb0faa20143a783b31996045467e8d27872e03446784cfd96e6036c6854ceb876e0ecc6754cf38d121c241db83b318122d32675cb9300c22f42644c6cb19112a66250842715321162384c709164d336e21e8cd78f821eca65ac7d7100e1eca644c71f0e320a8c1a08125041611dc1d185b698170fdc20c4c099996048c65a4bff8932326a3a2c8070e891c2659f8cf30e121a6459d4bc5978a11625f4c3ed07ce2e2a0bec17d04192f26019835e978b0fb45cec3e719b92dc636584730cbe322254dc4730cbe21be05384048e8f1fec3a3471d85962192384ccf30e3a2a6c5f48b3f0926) (ReplayFast.packedGroup 6 0xd9c384871c8f0f00a43a8c25101011cde13687970f0d1c761db8b4c86cf1c2424a80b90b7a083c0a08ccb0376322408a868919ce0d9a384c3bd01711afe38f8d170e411a7640387508cf3037c0688bca8b77197c065845b07aa2e2c0688a5e86cf2f0418c87d6856f0adc60085e5181d0ade2ed85dd180905060a08c01076a30320a0c5c50bba300a05cc2b7019602e40978709076e083c0a08ced019616ec1cc84270926116c5ff845d079a192438e86b702460d9a2ddcb85019e2ef21ccc31516de034c5c04315819e03745dc430d900e1cda15bc0b9025e1c2435f82b70936047c1e6805d00b21a742d4803d06290ade0978709017219e41868b31037e16ec1e2847d0d7e17c41078bff068e1aec15b83988e9f2a2c5468288856f2cb459a8b2f16560c7c34882b682c7058c0d2430d825e1c2405c830d0cf21afc1078bff0d7633b4086802b009e06dc598874f041e0d1c59a8b2d063e122434889a68e9f2ee45df839909022eda2ddc6bf17fe1aec59881bf079a11f4107834707322cd43e18b2c87330e641cb83910b7519e6097830d0172109c2498c65079a19e438e81150246168c2398b8d08b21a24598874f036e07446338b028e9f0e641c885710faa20143a78cf915b119e605c86bf0e110c3605c812f0e12083c186849b0cf21afe1db8b32861b0c3405c812f0e12083c35f878f16de2e045c181bf17b60d1c35d8b87063e1a4453347c3863e1a444d9478f81721e3a2ddcbb90b762aa23c7c06115dd1dbe01a835a8b772efc3488bb8861b02e409785bb0ede0c340308bba8edf02e4560430d884e04bc2498709017216ec35f83cd0d3a04541cc839103ae0c343448d0b0ae10c36213830c8d7f0edc5de80611709074e213845a8173074c097820f0172032c0a0c49b023e017402c814102860c0c01f803d05421e3c1e6870d18ae197c67786be8c1f1a642b840b9825e074c24d811f00ba016401e83cd01721a742d48315885a2a7462b4211924a24543718926817304bc0e9849b04220f2408f8059002a0f342dd803d007e017410780b9071a183a05cc709076e2da409781d30936013c0db81fd0e120edc3b786991a2204bc0e9849b01ea083c18a8145041a09c405c476f841e2ab4557832d028a31ac138820c842304bc0e9849b041e084433cc3cd0936047c02e820b17fe1e3c2dd8059007a00fc00a801b0b52315c088865f171a33bc0a28c830129084638483b716d204bc0e985bb023e017438483b703aa2d7c34c8acf07220e642b887dd0f921cf43ea88050ede0842311c49b079916ee08f805d0936109c54c83cd08ee330c34e831111dd1016366820b0b6d084602381fd19fd074e0978709076e083c0e980cb0422124c2024211841e0844065840599da0b7e06880df01b62dd2108c0cb084e117422d864905be19e45b886b70c4618b4368821086cf1b4464342df81a2036c5bc8c6501ae2e8215bc38113310846437847283a7101409781d305be1c241078bff068e1aec15b85bb08d2084418c8b9512821f0a1b1c399072e0e4434c8aa884232ffc35d820f068e21e45f08bd906361a541b1896904220d9a43ccbff03aa0d9a2ddcbff0d76083c1a3805d00b2005402781b706ce0c641b185bb0f8726145b545bb8d2616ea1b1c9b31a260f1423083628b770c645ff85bb078a16941d2846116c21a641b1c99906c626822ddc319127e26ca1b3cafb08fa0e641cb8391116e15c43ed87e70f86110457b42b7880a04bc16f8bff0d76083c1a38709079a17c449e8319128a049443c8949074610bc237846d135e0d9c02d85bb007e19742808633056e228c4d3848916b90d9e2d3890506ce228e15688a2935f308c55b82b706320ab44be84831841252618c8bff0d762dac4a489858d2a2d7243cc20f025e0b7c0e98405128a048c092893d06320f342f88bff0d760d1c4c283a308de11b44d78693134e26ec09986e310f226dc532c65918b126be18c812f079a17c435d820f068e1c244d7805b0b76005400e803f0cba31fc280804f009a18cc086828916c207dc34c8259134e05b40998c6d10f126be18c85a716c21a641b3c9af06ce26824c2c31917fe26143498948930b0c645b08699134e120c5ac4945928a0f3249ec12f05be10145ff86bb041e0d1c384893d063626145ec8695134e12045ea498586360f342f8820f17fe0d1c45b89a7128a2524237846d137626843718367136e26bc2d3805b12d200fc1098c9d120d25264d383cd0be2083c68985a300b625a44dd803f04261b8c4838c9d136d251602e869d00b216a4216803d153a11e249ecbff07320e5c1c88bdd17c21a640ea85710faa20143a7876f19a2045467848a392fa1b744c2440585be109c0978493079a1a7409185f5074a168c2b084730cbe2e3422c86b70c3e101234ec05d0b5211da332c4890881074e0e9866505be2bec18c81bb0d3a04ba38ecd1300b91a761078bdb068e043c69141d38376083c09782df0cca1c740e98c13068e048c18c8493084e347c60a85a300c224f45cd41d38e3a045409784930cca0b7c1078b77024a048c0e9869d068e2f8418d8d1f182a1a243eb469d94ca30242fa869d056e07e415689388e3b04bc24984270cca0b7c1078ccb08ee0d1c38e8319041e06ec534471d841e0d1c5bb8be103a60c6c534466585be04bc38e86650632))) (q (ReplayFast.packedGroup 6 0xd7a69bc1fd00b934d62ae855b07da0f9c31b4d338e561ec2698c06f08462dda697c1c5075217542aa84bf0ade05743b4c7690fbd1e9e40285530f4d34b6353845898af137c451415d829605725fec5590bde081c1b38c570b192fc621187a4976b0ecc1da8bb517fa30345f8443388660f0a694c49508b9349e2ac85b69a47117c33d856294cf299c3c14d2197b2032268fc1ff1a0f15543d787590ef2341a62cc3b718b134763f481238246016268cc4af0c6d345e217842d19e9345621783a49a27155439547a78f3a1e9a688c5550f4934362aa81bf0361340e2aa81b09a031a44244844499fb117422d86490cf618da67dc1eb009d33e6017810d009933d626584db0c6d103e62683a0880f103c203836a99e713640b64cf18f3a1d4a677c755002533b601781aa99d71cfc0234ce787da0f9c63c8c529817302c1bc47e980b21fa402d4ce58e961f1a104c20904160a2266cc3e918f1335602f8cd38246049414447e9861e1fa2668c3db1539333e08a80589997107c1d24cc5801201f2661c42708b10a6e14d8096880310041ee4cbf80ea0ffc1ee4cbd8aae06c2656c03d007e0a22402c3b71009327663c83a4993700740b64c8787ca321a646c3df191301bc03e4c87815a01f2642c6ad07e2117a5edc4df17b5320e26f87fa85370a6c05d461389a61dea158cc4b0e590abe15782b10c2531fe0f8802d00a5301663c814f18092586273896086d30edc273836898f31574636c55b0c6d31ae327826898bb1a2421d4c5b856e18dc2ae83a4984717a42ac84d5184531662ab87a498af26142da4c558ab2314e21383a4987b01d41ee4c29803e05aa04cc4df0edd024e04c80170125308e2648c1e856b10ac15a4c218996136c1a982b708be15f41d2411b8fee081c1b3811d023632a461383390471307e2c586ad1809307606a8c9097b715640f28bda983316743f187e50ee21e7461f8c1780160db260ac6a70b15099614c865104c930460f58c60981f00d426f835e981b047c3fb4c0989a23212602c2b70749300e1c7894a97f732a402c805d007a08141444be180b200f41444bdd8ab22f6e2f7858c97b31d541d04bd58ab217a42c64bd38cfa0e925e5c42301912efe2fe84d50b192ef6324835e9777192435c4bb787be01f25d6c02b012d0f661ec807897431b2c2394b9b99461cb25ccc06f01b2031207ec0fd00a12e5e0a581b0972b13cc1b94b878c9a138a0b0c02902c202045c2c4bb07be0d7a5bcc3ad0d22176c2b84b778aaa052c39887ae955f1ebc3bc8731036200dc5574b7396e606c25bac72b0f7e10f25b9c7790f5d2dc60db8c608993053c2644b6f88461caa55bc62d15392abe0fe805e955305340104a998846031a546c33f0bee08e2545c0ef004a011a534c4cf09c218da21bc4370ae1299e3e4859c902b30b421188150189249e616842301922056007872a9017108c403c06f01912016273836c90030db42ce87c90f3d1fee01983ef06bd1fe61c48caa816702cc05a82888993132427784b88fef081c02e47f58082017a3f9c4f306ed1fbe0208cae8fcf010402c47ab833e08ea331c025124d0f4620483d089db195c27646538ca6198a363c6550d8d0da61a6836886db0d341b6436b869a0daa3c8c8010f551cc63c887308ef31e443bc47698f221da23acc7910eb11d2e3c8874a8f4b201c3d24727900e1c9a3b1c8070ec51e8e3f787a28fc3202c3f947d18fce2052394c7fb0e511f2e3fd87d08f7b1fec3de479d8ff61e72256c80509591cae402872a8e4b201439247ad900a1f8230bc7f90c2d1eae3fa86168f531fdc30b44ad8f9612b21d0c7ab07411e9e3d483a08f4b1e9c1d047838f5a0e82395c7a5074109b63c1826c80271cac00947278e4e004a398c73100251cb639680128e531ca400947258e4a004a4d7c65b18f11e5632e8794930b197463f49698cb2314a3c2c6590f09252632c8c5a928b197462a417f8cba05fa15dc24505750ae612282b88dab196c36a466f8cb219ba335c6590cd519a632c866880f3092403c426584860992280c65d0a01250632e8c288a0b197428244fd8cba13f227fc65d09fd140e32e850282a7091c0a946298c5232f249fc041127b047c02c492781aa01bc6468046924b00d41f684e106bd0ade21582b6922b080c0c447e984060a223e4c7c90fd123be26384d70c6d050e08f8142916f0e3c65548a3871e0d6a43cc5550396329a437c427092e32b23eec2070b691dde2a9859e8e3b115c5e247098c8e1ada0a0c49f079902e60a080b91651184e1368617187a1e0a05cc0b9076617745fd45bb872e34320b8c1a1051105a60b8801902d10d9e01f820900b50ade2148636828302e415b8367023e016401e803f00ba02e438485bb17a6127405c85bd02820edc5528c1b154e0cb42eb8c191a32127419681450d9e1b241448cfb18ba0aa435e861d0c8e30a42a645bb823e332c2dd436781720d9c15bc2b70766184c2ed8b4e86cf0d9c3848679017206ec38e8115072e0ab406387570f921ddc10b8cce8f1f0cf42b9471d81721c240dd836700ba07f410e8b47175a2d2a2ddc71d02810d9e05c85bd041e109c24a870906ce1b2c64484730d4a1e3c2dd83a48faf034406d8b728f1f12541b3820f017216f46448ccb022a06ec3c747c383661e5e62587568f1f1a2410e87d686cf) (q (ReplayFast.packedGroup 6 0x36ac2804dc7871a310a6e2c3df003d370e23585b89b8312ec1ab4dbf8066228a690c38d1553134c1ad46778c06188a1ccc37f10090c862a985bf0add0bf615685571a41010e0218aa885230b7c1cc40b185fa19da04dc09b052202c41904dbd8ece1cb2336c70f054619b25cdc55502962e6c2b746c78c7e19a2339c6df0ce61b1a184c309057534c60148d309b77314461681b3035e0e7c00680c88f57181c3d547658eca057a6dcc6ab08b919de33b86c69b6f01bc0404263853a19141314db583960dc61d88046815302a41b88b8c9b671c0c33641218d9e048423b479788460ab46c187971a9536c617283469b43041c6d04daf829630fa358c6b10c6d369e2138da69b5b01040104dab8abe0e926d4c0550041068612a81a102cd369e24984769b4300b46d04da5805a07b40274da388460ab46c1800d1af136860f68052873b0c6c1ce4d4b8aae352a6cfc49b079136762ab814b038616746c681b09b370ab42ab89268f1701bc3a2869d0f1601ec6ccc0c302560b6a6cbccd70881365610389be9b270764023490d89ce2432699cd33078522c600a88b09b2300741a58376935b26b437489ce9b1f16746c6c7790fd5362e25784fc9b130054027439d8d2a0b721cdc39b001e0e746c182ad1b0f1d5c6c2cc4b0369360e15680df01911fce12d8166866f01043f942f581ee0cdc17a44dd89ba133431b4d818d32154c6584cbb840e32ea6bfc5fb079509760b58169029e097431b4d7d8aaa072415683a10f061d5462580c9001a2f4a6bdc1f300a1031621180d3018935e66168c51018e06bc08a8d369aef32d42b74d75874615e422f4d73870e0f2a6b8c49307910cb6181820c828b01640a2803d007e0cb24a2c533128935661c383589a5b35640234c9b8c920fd2645c6a90b252dee197819d047525ae21384951a5922b615688ac803f00bc1af4019803e006404a494780820dd249dc28104e202ea499c015193524b62b183a4913b0414049445188a2192435a4549820e014a16bc549071d0b5653482d1806a0d7a166c2d505ae0b344b542c985a20b0c44e82bf11410b0e16882c3059224b2294c52912221444486492b80de00940648c8b008d0b4644f892b05a224da2bac5751266071c0e08b7a926707242bac575128e24cc15f893a8aeb15d449b82cb125915d616282d3125515b62b683950ae935be07c83ef0066025a6b6c5a706ed2eb61218249175935262f58d489ad7064457144c5898a0ada6b4c4f906f1359e28c88c48a5314ac28a89c28a27144c294852d123d359632e865b0b65358e1be8b529ac335846b183811689358e59b8d6186fe0e0c59c4d5f8bea0f1a6aec553076a1caa65bc6cb196d356e06e842301893566627843c9aaf00bc027804d03ce04326aac10703ce01426a9c73f0fd532c61d88cb1008d2e661998236877b108c5cc43bb87760ef41b14d518e6a011a5e9c555036906060108cb303020a2233dc67b17a50aa615480ba9a9f005400e816e9a9b082c08e805c9a9707fc0d944a189420f324dfc04100b51c1638283110b5226ba190c2f7064126f62d186d4921726f4488890d0a16242a4dec9bf0a4a14644de49bf9386143c4df4d498ab2163a62bc03518ad16d62f785b48f4f0d343d34d478d9616e25c2c4850b9a0f0a5bbc68908b11c9e39587d50ae11c8664f847306261b5208dc5f3023515163658720880f109c23a41e3874616320d5cb29071e101c5938b1500c62b040d583a707522cb45ba8b3083570dec58a834d07662cac2468063158200bc5048a0d0356078c581814b18ca2cb46378c61019606dc0f58b31084615543c183a10f4a312c62687b3036210f422083c303fa0f7c34885bd0b860d7c59a8b330a8a0d9c11c805b065700f419541ab962a018c560812715b233e405683b3091a018c560802f16ea2cc42aa8c6f18c206ac06581b7160600a4037872707861ecc64987450ade2e1403e472782960ecc1a685d90b862cd4599820700b600dc3938b770f36107c1b583f7174312545d04bb58056040c0294b838aba156c5c0c3f319312dd62fe802f03d6134c5c041e3805e13640cf835f03c605a40468052880f2ca45da8407164e2c54577834d01ea31c46088ad9165a31bc5988b2b08fe0e9c1f280cb0aaa108c5ba4b8180a60d7c22b85928a7f0d9c10387f700b600f41958239184e14fc18985b8880f2ca45da838f06f6101c5c08a0d15822c9c58a8a0915de0d340198b2b1706351c1e187b31a922cc426985fd06be046c1f983eb166631e46658c589a93324c2aa81cb0ade1e9425d87fb08462cb26a3c033141228342de811b1666155c2e18b3109a61fec1af8b2d07be0fcc1f58d3d98f2162c3448ccb1a8931ce06e842308792e0e23e847f18e62cb25c0c3a707560ea45c08d3d170535161d08c4d087531ce2138c729a8731b46a0c6590a9931b62c9858d0cf631b269ec4d30ff5101e5948bb5071e0dec5608ad9164e2c545778b2b1a7a0d3401283ab01aa01bc6a080470e6a1ce418687990e8e1ecc1e18d3f080d34f60db81cb03862cc4581864b8bfa134c2c9819f1a7a192c0b44d418756282450685bd02362ccc2e185cd16622cd419f8d3d16062f5469fc037127934f60cf81e504752f560e1814b008e1ca439c440d89a62f52203c36b080e103403e4d3b8c62158a69cc03509b2) (ReplayFast.packedGroup 6 0x1f7a73fc3ad1cfd2f662118bd9077934c64028c8f0add305e1d68d308fcb1a64222479d8aa60edc2ce87e30fca1dc43ce8c171a053b5663c8e9e9d2f009474b4ed3875235de0e28d768e97123405683c30e963b0a6bbc555097e17546bb83c29c33108c1d68e189da3036c6c9c0271b25378e2ab814b1bc53b3e08a812a92df0944156896e9d9b12c42b1861b09c53b2e4d5813111193b260378ec29b1f155c6c78cbc8a5b14840ad451f8a3e14b40ae48e1897e2382763c62d0d6d3ac625f8eb09d8700a40718ec2925f24bc46f815912a53b166f983c29d87094403d4ec1829637aa6c3c2ad0296155c0e08d87100d3606128815e8ecb07a46c040ed81da09443b280468097079c0254ebf838a057275ec20503013aee0e48e869d73139c33085c713bd25860848d2892b317244b048e192b2238428c895a8f77187c3dd4eb7838629e275ac55d0da93ace4ca813110fd3ac60ee85530b7e329a358c6a10d613abe24c8c469d2303dc12d82ec97bb3a445ee8ad29d5b0fa403a80909d3b033c74e49c98a2627244e08519121d3aae57781d915d50ba617480949d5306740cb82888c9707943254ea3838e3a8a5eece9101da2bba4a0c4150826255a11dc5fd0b2616345ee823b046a156c33689410a99122e246848b15fd37860f485930d5e31b207cc42701f23782753c493188d322e0f48c8a9d4b0e8c22f41d38926074a751c1c316053a860e18aea9d3f1acc2c84e9d81ba2bda6ffc5fd1bfd35d63598d749d373a0465a811c9d331e64272803706d93a5e07080469d2b12641e74e938486091c0b347ab866a1eaa748c0e101ce2b6272dc03d060a396a747c0e901c22b82746cc270469396e6a08e5a9d170cbc11c4e5b82da090c72d4e8983c21fca0c4c03f03113a1e1568bd3001a030a742c06315fd3a0e6a88a089d031a4c71a4ca983c232a2119c333046539fe3488e34945728b451582889cfb154c2df856a9cf7196c2dc4e79878a183273bc4851c1539d608a80c29ce7122c2ec83c286170c2c1e14e358b8238d2738c1e11ac539be3d98c931cd539b618580469cd7154c2e185709cd3154c2e1856e952f03cc54b4d51855a036c6dd8d508ccb1a443324e678c0a050232ac6550cae166a661c493198539960a481b09cc71a446584e6180c22bca72fc14f004139561da8e549cbb018c5764e5b852e0a2272cc04106ee26fc0c28dd69caf0ab46a545b18b5216c42a64e558aa61672729c33d0ad9023e02c801b011e0a5c09f4e51996a0f0a727c65f0cb611e2726c1ff0aae052c5b94e4b83fa37c2724c69901be1102723c2ad113d1c1e38389ae9c8b108c6be4e438aa60edc3954e418aa60edc3d2472783aa1a643934e3b8bb6122471d4e3f81be368a71ec685057138ee18f86910e0138e60a784b89c6f15540df857099c30c6c6704d29884e34a271ac5530ae138ce081845e8ffb1ccc3fe4e318846357270dce1b07851f0e3e180c29c5f090c123816c9c5b041c0fb4e1189ce3842025c101009538ae34e80c49c53041422d4e278aaa07145cb4e258846037c6be4e118aae3842711c1d50c1d30ee0df8c3a992303346484e1d88463872707ce0f15f138863b485728e4f154c2e2872699c307542ed869319c215c270fc25b05dd092e0b7824b01013876069843c9c3735743d8425584aa059a0b8c19902e113d60338b16831313d40c44e1981a235f219bc33700820ddc27b8dd69c2f019c57d4e1599fa0e926ebc7e71bae26fa709c1fd137d38460ff859c9c1f019c58f4c29840a01741828236802f005c6144e0d8486091c0b74259833a09640b4431588da0de216fc04505be0c52091c03d0245382e21180dd0881353e32d865f023e11ea5fdc3a30b1d015e0188bfb02d2353c0b78197033a015c1238be097f7090c12c8bfb050a1fa601f87e89c13081402e4e078cba197c02083789c0707942fe84d5033e35040b482431c0535d62c98d750b2104761da85cd09160f0a02bc205023a015a702c3b507662d02701ce030673080c1028be10672068c11d4e0380b6017411a803d023a309a700c1e91bff1acc2c94dfd95fe121457b4dfb95fa173457f4bc7876a0ecc5e34cbd829632f26fcc3b50b920f0a6fbc1691a9e089c02d4ca9833a32a26fac3a30b2137ce3bc87b89be3047c02e4ca984aa05a25f0cca917c137be32f80a70511350632e8d409b3703dc059813e9b0708d411b829f034d325635980ff19293606197823a9ac7096c0b44bd581be366a54bc1df1b011e5e0138bd482571f9c54b409b8256026a166c1bb0f2d0b0e16682c2925703544954d5d875235725c2c3b517090e6e2118d8282431274090401180220e6a294c37f1ac5144e2898528977f182c0a0467383ca2efa256c35109590be617c8672855302841544a8b875e2a2a405c0d9101537b60178358899302845c642418abe132211fc23f048237ae2ab81b49bd30e2c6bf4de78b8a16726f2c79b1009378e0e18b728e9b1d342d94de1892e116a3f9c0310fe51d2e3a587b89bbf00bc0254ddd885633d26edc1f3009d376624983cc9baf0c3c1064dd587ca10f26e9c6830ee52026613823a88370fdc20d469b8e66202434d4ccf806e333a6e8c1f10b21373e0668c888c87190c334444787ce111c66e4dcd871a372e26c876e9b9317e41e54dab879a0f2c6e18465071a)))) (q (q (ReplayFast.packedGroup 6 0xf0c248848d02662c2405b8b2b16b20944131448b83922c0a212cadd09161094579463d82963b92245cd57007510960ab803b18de3b84583415799da00ee0ab8ac502ae00ec2128af315ba03845a4836118ae122c5a584bb0b7e21e230bc38f06b117361a6825c89570d8462b448b871e1dba212c03b02ae2bcc56e803509b2192c0708025169636d439c874706be2d141ef80ad1911097639a84231c85055e01d83610b2a055c245825d15722b2c27385c906fe315c05b8ac7071e1234056887b10fe22040bf8d8b0c1a1c5441e887d0a4a220a12ec48b02ae00ec12e841d86fa2b1a12ec64b159a0ea42e18ab9076e0d3405b8ac7091a02b41e187b104ba38c4564425d87520edc1a685c307861ecc688841f0f6a1ef43db87c91926155c26c803513de27b44f589f1033e141c0aa835f07be0f9c20c841d07ee0fe41d284c315a210940db81c902d62b040a68ca904ba334c33f847a884b0ea42e18e690ae2109436c84ab0b35130e30384951111122e0ab8aba8867249401a835f0976133c2b582b716ed10961d485c31cd215c433a863d0e661f34261415780c6055a210c5c30b922d8a0abc03b06c216544fd8ad313ee00d42108afb0b86055c57c84e706fe109457b838f06b60d6425d8d8b07ce2704534867b0c1a34a40658878884b0dfc2e18553076e0d340e580ef004a0eac5458cb10e6a0c3439587b30865055e2e1855315a6009401a83ab076e0d341b084d903962bd41be815715ee0d7c1f3842509160f0c3d9830d09fb03540234425833e10945ee81e10f55109656981cb02ae2bdc01289f713f60eac6588db50d121cd4186872b0f66107c1e1847d08ba048c5c6847302121b240f0825c82af0eac0ab44218132192c1c7403b80762c1c575806315790f8633d863687a30ea45c28cb51cfd0c5e2148ddc85170f0c71887b084c7181c431826184d2193c130403b862e098c1458ad315762bdc07783ab005200ec2ca8af506fa11fc1e883e115f237e43d9830d1d42011a1f0c1e915ee2bd423f84d30bfa322c7508dfb094e25521e8caf715a60f9455d80ef00523aac5778a8b04a236da1dfc34d08463162145c03b06c2165405b806315722b2456380e5090e0df4056828b077e2b2c1c785c910f6220430084a6877f134c2fe8c8b094e2b442e6888885172b2455c8ac707ca02dc0898ac1105a20a44158251094e0e3c1a988250c020982131c31707c22ae455d803b06c2165405b8ac706fa02b413181e90d6637fc565838f09ce21fc6c584fd0ab61642131cab915762b1c056837d016e00ec1b085951582094430b838f09a617f41458261077e218a130c26304d2098414c854d0c3a09cc282428b958217f42838ab915762b1c05b83b70516173456886a712c10a2e12880e3015a12341be874b078622244178863001201b43d8845304c609843cc8885111e0a2c1e8836a87c30c5c01d806306c2165457a837d07c207a46ff8af9071e139c21383a50ab63a8427e894a87c30eac0138bdd1d562bbc185c0470e7a312c76c403b80760c2c55d8ab9159a27ac4f78ac9158e121c07283a90b8600a41db837d015a0f941e187b30f621ed43e087450f321ef4222843d00fa020c20e86970d1a1a442108009049e0db4402865309d21ff2185c80d07560edc2e181dd00c62b4c57a8af706fa055e23f830b151500ee1f08abb15722b3439b8ac7038a27bc4f5843107520edc2e1837d091a0f0c3d98c931cd2130425e8e6b0f721d7c3a287b1015a00a41a680cd00de357403d8675084a093c0ab803b0d351cde56383a90b860edc1be806f0e950f861f0880d0e6e018c57a80d506fa27d44fc81dd0b86154c15e83ab004e10c41a68cb1008e329c39a830d097a13046ae87b30cea0474212869a87c30f84406c06315f50f865ee83ab004e0edc1a685530b86077465880470d121cd46ae83e10e6f018c56943e1883e009c1d58047061a1ecc39c874700c62bd4577837d04a20f0c037847d101a020218bc361158a0c5c5a583e10e6d213e26983568e6f2b145a383af15e62b7401380b7168a02b41f28e8f03d21cdc5a4838f1ac2070c427473783d22d1c5798b450906134c2fe8c8b0386129c42943e196960f8456e8af306c2165405b8b45015a1cdc0f48dff16920e3c273887f1b1613f42ad8e9e9bff07a42698dfe8e6f2b745a280ad1652076476c87730e8e3b2230bc85f04d2136c328835687c32bcc56e80e106c20dec56e8af31432287405b8d61168a2d2405684d30bfa0d5c70083ed07ce2ca41348c7904a2209422b858a862f2bcc5628add01c2009c50b8a1b069a154c1d881dd1d2e1cf439a87390e76328c72187470eba107c6e08b45015a3b0c5948c8d169e170471a848f194e1a3c33a84bd00de01ec03e824f02ae0f8401dc7250c2e00ec01c8737062e046409b4ec38762077474b87390e8e02b47644dc188462d1a646c6ab092a323422c40ed8762077474b87390e8e038401382511d86020c00683df1b8203b2772c06f055a1ca43b98ec09dc7070476c4ee1819635545948edf83823666128806f055a3b043b987750e8e1d5466f8d991d852dbe1db834d0aae070c0238b6f0e693a3e5628af31d1e2b7459482511b2636de39c87471b6d3b760a5855319461d9c625857302be0b2c7604edb965a3b661568ec09daf1f542b74ceb99d6) (q (ReplayFast.packedGroup 6 0x1ac0108d9106960dec6054137968a02b401a8b490b7e286450e85530aca16543f3811500de01f41ef843306be11f424a846b097604dc5a7860d11221b7c73e40ed896a13fa038cadd158a0ec4070804b0e7631340388b47168a0f942418dc1087901c656e803b166e0ec402587390f7a1d1c39e8ca30712251c1fb80e1004a285c50d85070aa6372c58381dd168a02b40768b29084e32345a785c1091e38d42b7868f0d1612ec25e835707be01f420c8071070a1e8c3d4419580c62b0a025c0e1004a36d201dc34d007609740ca8c650056012c67d8af315ee2bbc57d83a903920a2a11fc47f0785065612e803b06c216545798abb13f627dc0ca8af904c608fc575802704b22bec12981e91b7e2bdc6c58ea106fe139c1d5894b12b20d4c3008583129e2bfc4b28b85087239b212cc37f0b92139c1d583b703ba12fc73487d50fb2328c3cc87cb0f6e0da42988259078508fe0ca825d00760d8411f825d06c200ec1318595006606540f0817f15e62be455d81cb06fe139c1b08c0284c70974579819515f20dfc2e484e715760eac01d83b706c21654577840b15d6109457b80f304c6364c57d830d0f6636fc1e18d8b1bfa180408788c488172bcc57c837f0b92139c1b0842515ee098c11fc23f15f5098e1d583b703be2a5c34c80011cd6323c1b6425988162bd20cac25d15762bcc4fb89fb00761654131819515ee0edc0af8aeb13f627dc12c8afb03ba170c2a9802707560d3421b87b309860df457a44c38b860f0c260c47f15e910de1868c930f4a10dc6da419584b20652131c25d15762bcc1d589f713f600ec577826315f617f401984d30ff60d7c57a8af707be0fac1f9847f01e631e4339858b15d61a246c98c4f0889098e12e8abb15e60eac01d81df04c612ec26c8e6915d61f7c39f8ed084c7170c1db87fb15ee2bd434c837d08fe098a185cccb0e550a2e34c8e6b1c621f5212ec03b076e0d3412e8c650056012c67d8ced18de318406581b707a60a2c5ae83a706150a2e1db834d09820a2c1be8e1916550a2e24383a90b860edc1a6828a89830ea42e183b716162d4476d837d091a3b121e9cb47165238645a5430b805633ec2ab8c6516ba012c5988423055a1ebc17e8779001a37aa12ec03b061609741be8063158d09761bd8361158a09741dfcd6116910976019825d15522d2a12ec1cb19562d1c07483af069a0efc26c8b07004e09721dfc55319562d1c07483af00660edc1a6835d168a0f7c24183bf1652057c583802716dd0efe1d7869908463512185c03b06160efc0318acb084a2b2424383a707a50efe03183b7098200cc1a689f113da2b2424383a7077e2b3426985fd06be0f7c1f583f30aae34f21dfc3b709822b241d384870b860f0c3d983a7077d13061f787fb0976134c26c84c709ae018c4f889ed158e2b3455e82b7091a154c2e183a907861ecc649856f0ad6076c3448ac1095b041422f430b80762b141858b49084a2d1c07484ad169612ac5838ac5004e2d1c1d78b6e895b072c1d785cd01d20edc023800108461e9a212c361116d0c2e5628a19143a00ec2128b47075e03a42568b07004e13045a582591d460c2c59444c1804e0ebc1a681dd04bb097402344ad943228740af84ad1696303c5c18672895b2ca41db834d1c31109601d87fb09a62d2c56284d9160e077401383b10976286450e8595032a2ca43eb8d931dba1cf21e9cdf9077e1eca157c4d1098905fe0bf8d8b069605aa130c1fd1979096601984d30bfa0d7c1f58de084a704146558c210ff508fe26f8dbe832b04141f787fb098e135c15b8d230749057e0cf84d91ce1055e26c838e810300ac0254017806209640b588b1002e053475e8cd480d3067c26a823a807700ec0408069015f304457d40698102055c212803b15d6052c0e2848b15d62b4c01483a90b8601141b08595041e2bbc128815f097612fc2608af90ef60dec05b8af51d362bfc303826110c601a405787410ffe1dac32989790a9614f4479897709d606520c6c38f0ef5057e1d48e690ed2057a040c15700760204261867518de318406581b703d6079c6cc8b30810302040ab842500760ea434d818d15c631840e284bf03ce39a456c87d518a23b620c6c03b084a055c040869b1aae14a46aa8c6f038a052c01483a90b86154c1db834d01961cdc27384bf1a5e39a40c9818d0faa1f6462887990f5a1cac25686831bd608fc40283690caa057c01c83d304a60aba39bc1c51b322cba34dc5c3161a2b546ab84e706fe31bc6308d55019606dc581879d00de0ab40fe805b00ba00dc08a880519e2030a33acc1115c9130e6088b0e810300ec0408d568917079c63042639cde0f0a040c157084a00ec6aa826306fa2c2456f808116ea2d52040c37d075231bc014837b019631846f6877b036e2cac1ef84bb00de09440408edd0e91098e01d8157084a098c1c983a918de122c5ba8ae48917122c6aa80cb16ea361c5984263807635540ab8425076e098c56a8ad903822dd45728adf0b86123415683c31be63b02131c03b02ae098c63780cb091635545ba8edf1661122e5ba8b0e84c700ec637803b084a055c2e185531aaa0d8410780cb04c61ecc6498745091600a40378c61036e15bc25d877b003e06ac1ef87508917170c581848b16123a0424680ad162602dc26142638b8635541db83610b2a) (ReplayFast.packedGroup 6 0x6660cb8914831306640c4487d875239a243dc0651cc121e60328e5c907b07845bd482f86ba2862416c34d18b120ae0dc8dae895b03ec2564259806a0962414c42d197d02960528cd0904b0d7452f481784ba2a823c5c0e30f151e9e1db87a690230e8c67e47ff8cfe0e923afc9bf07361d7c1e547fd870e19ca3fac3a708fe37523f9c3671a9a2f823f2c34d1c851f5e0fb8c608fa332e401e82070be630a474647cd997201045fe46cd9972081c4df832b007a08dc11c81ab033e309c0fd877b0d9a14e42dc432b99720d9c19547cb995e005425e47bd8c62138a3dcc02f1a411ed618f8b348f5b18243d5c38d07951ea6318861d07e9015e26f80568f4725a43218bc88f230fbc3b5c0331ab11d7e2d389448ebb139c4ef475b81e6364a2d4c5a906221b523a8c60d04191d2e39189e50e831c8c3a047378e96279439187368e971b8437386db136d1d0637989e88e471be437287228e6f1b8436c89b28e471bbc4f345ad8b5a06140764017802e1efa22fc01f1bbe162422f471b803e162c1ef8c5c8e03081c54646ff837e2de2358c3d506e91a960f985488d4734d41d2433b892638a207cc3ef01f10406080833a8d37154c1d685c51c451a3e216842f07461b2c2f58d490b1a16cc3518d188d172fa462946858932357a33acd6d079519ce3f383c908d2251a32ac5ed079914ee1d78e0a89ff0ab46dd82cf8f120b6a164c1b91c990b1e29d86690ce2187413984fe858715044b442c185920b0c16388a50582229a163c2cf058e22aa1ecc03104b605ba051c0a3010e0f62306c05b061e01622dac46307490f6e1ed80a500f114f629e821d042e23a229ec8eb042a240a29ac7590ef21bfa0cac035033e06521cdc04106ed0bce00a8cb884bb0d7412e82f3073513de2a883a4873727b407a89f285e709741ae824304920eac0328a2f140227cc6b78033144a0bcc50481c701e6098c4fe8d930e6a30b46d142f381ee13da12ec53d00ca28bc500825d038e070c50483e313f9097601283ab06ba09741798e4b1d0509765128a8b0e6a1cec6168c4d144a0eac1ae8245048601bc1cd8a09066607a4177825d0d1214d229eca2f06ba27b41a583e109d631c4630803713fa06dc0a5802914122894156853c8b3f3034529454b82960ab4014853d80de0044677880a8a6b289473b8a3a89ef0914121833303d20bb2179c1e905e513ae07d8d7a89a306f454244c5848e09246d644ad848a090c0f384ac82db09ec137825902da07940d4425d848a090c0f4825c82db091c12184df02d9130e310863509b20fd400f44bd89a60e241ad44ad86660bb2179c24504861acc07f82f2887306f40e18a6a886f06f4528443389a6162a20dc44f021d0f8e01a81ef04b10d761ae806713ed0f8601781f104b101ae1f7806a87a71a0c0ad435d94020f4c1ae8c11145d0f4e4fb806313d90d76500835d19da27f21aeca0113ee0d2c630804103ce2844504834d07660d7470c8a2486bb0104508834d006e07140a58c6513e60ab4014806f05630ac45e9434b805e32ca197c14b00523602131c1e504b1097635482ee84b3091c12184df02dd0656123824319e502c61c4884e80e3081c2ac85b480d7040c5d64017985a0e6a007c00f002e012e01d8194801f005c1d485c3076a012c2a98e07001e01ac4f589ef15962b1c24683831bf21ecc3db87b10f82324c3e48071159238c421180d306a20d3c21e86650882249c40a83e30d1a04543c887f5102207f4058859e80e327b41f787fb084e106c65f84bb074a2b042b584b10d260964568406b80c6005a007c041002e0ea42e183b50096154c1c48cab06ee13940318ac908461f9c4df811503fa395453387e3001e38aa00bc03b166e012c2a985951c0e2b1450c83b100d6033c20d8b45168e120c0388b490b7e005c583802703ba12fc652401783c2005a038ce071432106c5a3842300660ec4020838902be251c1bb8b07080613dc01381dd008e1cf439d8ca3189a39fc705843d169e1a241ef8607066a01c41ae84670a6a1c6a0cece131b3901ae70385530aca2ca407381df168a01ac5a485bf033a2d1c2418a9706c6001c1e9419d94320fbc3fd8427197e12ec1d2825d09621f6c12c87d1169e123c18e86930cc21c02035cb4501ce0ec41c48cab168e1a6424183e11c1500660038046802f01040ce87f31b220d2c1bc819d0fe6096c703840307fe005c534842f06a6006433d83a501761a14197806a833b01047038197033a098a212c4690fcd106e1f787fb020a109c65f83a508be12c43584419875a1f543df856f087a12ec1ef835c8817133c2b143e18f8a1efc6258385985a0eb40e4875b17a90a2e07587e484c7334c02c425d876215bc2b581df0d1212b45944259884e125422c86a507c101c6391871f0cce1b3c144406b83c2387a025c03b0096065402583a9076a154c7038041016e018c55c89ed158e123405680cd0fce26fc68e811503fa080c035810b1592205c5ec406b958e0ea42e183b50b2a109c1d28071159603b41c18379078635dc23487b5157a221c3de819d00d6210209bc3891b9501c61c48dcb06ee2af427281c51b1d01ae272851908360de2025cadd00e200ec2ca8ac5166e2d241d8802501c201040258eb10e7a1ce439d8b0719461d1c3de875d006a02dc5a280ad026e2d1c1f2848300fa))) (q (ReplayFast.packedGroup 6 0x1496473852512bd14be0a786368a57037c59445279592036c596452381be2c5228dc1c71aa105360a6816a8a2f00ec57845158cb2196c38c45138a36272428985170a5e2472288c5150a46225c28888988a4714ac6b345159136232428a88c68a37272428989df0a362482286c90b0a17142c28685270a46247a285c50b0a2e146c48d450b922e14bc4ed45098a1614244ee891913b5148601f80588a3f0ea470d451d871a0f22276c661122112ce016804c82bb052c6de815c89630e1c6ac8453079112be1d68d0089530a5472c445f8cc21a444ea4415874611ec64f85af0622126436a43d38ac20e921cac499192d0c0624086910a750bde21381030ff60fbc22f845b1c66125433d8708852b010433a89be832719a44b4863f0b1505ce0a582ad09fe0b6c10983d30f19046e0828d7481130e1c59c406d80da3044598406d80da15542b2820f16520a541d48089164e0d34180841f005e31bc67681ab06b60d64581864d02e60bdc0fe8df100762ccc08d83a50abe138a08dca0d1412046c1d28b8b07ce0fac086417398a21f541ca40899652010465c8b330b8626fc0fe83a9052a15546308ced05ee06dc5818c511b1e1f54272856f073612fc1c48b2e80db01b459383870ebd01b66768b0301122b64014814b18c2105403683ad165a2efc59a8b2b00de37641a685f90c1208945998b2f00b612fc27383810cc200dc298872f0e5901b620a8c61036e33b42aa856500da37241e5877b1bda2ccc30484bb0c9a138c2b784b10faa0e9420f87e480db10541a68ced1606022456c8029029631840db8555041e281c505837b071a2cbc25f856f0faa1f6462887990d060bdc0da8ebf03fa0bec0b9819300b600dc4028b9b00da080220ac5bd07960e3459785bf0ba62ccc5ff8b3486031cac3ea8301072a33b4581439598222cc4594820f141a28240e281ab0ef612ec43e856f166616f42ec85d5166a1b3459743018f06312c4df81fd05ef318467681b7172e2c0a14ac3b507662ccc6ca8b26835f1b3c187847682a72d6c0c88b1c81931a743b88e8680e7022403980c90d321a4c63281530c162d820a9cce316c103260158cfb18ca013406580730112013c0648b5d02960ab40db869508460a54063875718963b040d781b502a607f42a883cd12c2017214ac11500ba0894115cce316d5054e30585f9184903266768bed0d2a03245f74089805602040398c65165a33ec598869101922cd2039c0810f5a02245978ced010201cc044802b19f608aa044c153055a0222115cb31097e2c0a0a9c081013f0ae43438e3d0749022603984bb0f5a1af4015804d0196013c0db8c6519f603d4044801f010a0f7c3e9886b013e1dec4c783c50c1626243d18991082e2bd204fc09f17be2f5c2b48567084614d43e38442813f14742908991129223e2044c07309761eb435e802b009e33b400f802b009a1f4c046886b12e204c44c1822f0456263c47c852102b102161f9801e80e71eb435e802b009a013c0408cfb19da083c07a83b900e60bdc04f83010572021411782230456263c4b388f902e60e5427186190c420fcc3208987132214ac14a886b12760a84442828902a602221cac173095212c4257898d0b2e145427687cf0fda179c36b87a313221bdc37089890b6a264a042c02b010233b467d87ad0d7a01cc17b809f06020ae404289828603186c31540858f5a00ac67680810d7a01cc17b809f009a03d40968131026a0c04159886b13121f4c0428359078a31d4442823902a636a2180c0810d7a01cc17b80f5119e105449d8904813f262c48282b30602027a17bcc6501020ab4596808100560134065807319f62cc41d68423072a1f1465182f6872b0eb4220866508fa25dc59a42f7805633ec0408b31009e06dc17b41538966054a1c8c975057e269a16ec2a30cdd01ce07a802b010231943d682dd00e50bde2aa857285bb0ab4577407399f601cc57d40c98c16338a039c04d0196013c0db8ced041e01cc06485550ae605d63ea8c2d18a206d40068bca81932ec42aa814b0ae634140da407387220e4c1ca83ad14c62ec45dc8bd7029614d40da87df0f421dcc3ba856d0d061d5466f85bd0ba6031c06482dd1ae6000c004807305ee2f0c28f8ebf02ea0db204fc9a9025a235a044c09f01111056469812d026220ca14ac63b082a0a524bcc18700b5246628a891a8a1725e44d989190a1624724d9c5250a3227624bcc52b0a22147448b49778c160f3235ecc65010200ac67d86bd0c8e192400f46bd8cf61af225bc183096e054a4b2c52702b30564586496188ca0e923b4cebf0ed230ea4accd171939255629a87c6929f345c0f149478f7e25166168e3e924f345c2bf83a4922b24fc147c49b023e048c147805c91d70d641ad83eb07e62e2c68a8a688afb16dc2d981850a010cee21387fb07de0cec66183a50c8e19ec2be86b6884b10944a348b7806633d41ad48b1806612f2452c5350f5d224665587fb020630823afc75f0ef5223e1eb892c86472e2c629428f879a0c8c54e828e88eb02b46e7432798de3184192c0fb03ed0c8e316842d0b5211da147c47508f210bc2d441758cae0a3c0ba83248533090c14c828884d70c9c13583228e471cdc4f287231369221613982850175220e2ff8ce291032cbc0c88b028e6f1b0439b4263806a098a0b6c03502d9) (q (ReplayFast.packedGroup 6 0xa3c0b7416782b206dc123824302ce0a3e01681bf14a109661148159036e09ec13782ec84630a3c114823102b206dc12c8438851f08c41148159051e072c543428f846201140ac81d7086d08c62838231051e0d0c1148159036e09ec13781bf05da29aa1a1c22902b206dc13d826f14f20bb60d48574851f08c40ac828f07a206ec1a182ed14890f461148a4318d229aa1a1c231051e0bb41f18a4085db141c13786210bfe19ac13c85ed045209ec10681a918d229ec53e86bd03fe23b43308a74851f159412e86df149108c611481590462159412e82ed051e06e454042ed845205640dc81c114fd0a3e11882ed09d60a3a176c22902b206e4521428f846209e42f6822902b206dc13d820d00b60a3c00a804f147d0a3e11885ed045209ec13c8159036e083402d8015009e1cbc52142318452056411681b9150d08b60e28158845305641168603068608a411881c514a108c60ac822d0c0608a40aa81dd1d6d08a61168603145e08b430586030c5e188414786b5051e0d0c0ac81b70a1e15d4118822d045205640db824504860bb4227822d0c0617e4317863312590a3e1a18159036e091412183d10aea08c417781cb051d15d61238243006a059a1e8c3430a1e0562116c22d0aca097450c422d82b22dc4116881702b20f44287c1cb14810f460ac81c5102d0d0e5b88158845b098c116428f83922912116c81702b233b40e589ec82b30a3c0ac825d0ce908a631786210c06182c35b41598cb2284414781590c0e1594310862f06860af435b8599045a0f4431e8245048626fc11482250ae90d0e32c83d106ba08b414781590c0e15941a18a6f14da26fc19982250a1d0d0e32c859907a20ed41a1837b0b7a1d7c54489bf073607f42728d8e8ebf1964147815907a20d7430385650666143c11286cd937e284232cc34307a20df450f463d876a0d741a584ad01ea142c01b834d00da27f44f980290c790f4614781590c1228621a1c28f0b32056430482790c5e0d0c30386d507a22862287c62f0c42091412182ef05da03fc35a450b805e0d2c25680f518e2131401b8a8914ae2a545378011182d0f4651d83d1144a0d74117c497023e3332116c28f032a05662b2875f045a0564137827b04fa09e4515422d851e0d0c319862f0c4218d4676807318de138c2b1801f074a11341fa4159851e056411289bf14220a3c0ac82250ebe016c01b826f0c42182c335822d045e0d0c31485990aa615942de8633076e139c28784e30a1a142c1e288050f3e1f242cd84e70cb212fc4ed86cd1475196653e8a750cc226b2287c599051e056411289bf0aca0d0c2de86330c5e19642b184bb0a1d1d7e50c828f02b208946f8835c8ddf0dfc5084525801e20920acc27b04f209bc13e8a2b0a4a0d7449f81588cb712ec43e4159868618a42cc815914220dfc619415982b20e3a292ca1902b331841a186290b3215942de86330c5e056425d878d0ac6143e1d2841f0aa627b450883b1069a390c76b415984de1884147860b0cd60d0c314827b048637dc0d381590a4a2ad44708a7c82b3256c472893112c6143c0ac4525851e09ec13782431bee069c13c862f0686182c36a865b12be24d4473852502b1196e147827b04de090c6fb81a70c16159436c86e30cb61884317895d12a6124c35a46df98d229c233aca190c0628ba32cc0350cb208b47064599868628d2261c4c5137e00d40fe8e2714f50a3e14786df137d0a3e13c834304f61d7c137827909861f3c2ff828f069217ec31783430daa18a4500827b03521bbc35e8833009e376c1068a3b0b0e19d42cc472f80c227b2147c4c3051e1f3a377c72f1c5d1b7e13d827906860832108c8ff04221b7c37786f513ad0a3e2ff828e8f9f28bc13c834304f608343f48dd700ba04543f6886b13da289421180dd0686280451a87cf142121ae1d883ad149920ce4f6806113ed1fb61a1862f0c66158c6294769897e1da23f4c3430c6618bc2b183a5145e109c13c834304f6083402e805b002a0134065841f022a375c5008a35144a28441d687cf869a0edc68f4599848a090c47488f5120223c448489070b320b2c54747a1871a367a3c6c38707351d7e00a820d00b51cbe2c28e928e1300b40f68e0c89870d0c50c825d0aca184431d825d0aca130a1c2cc51070919d618d831f14b9196e25d827b04f209bc13e8a2b097e27f432cc0351c5d185612e8a80868716f41a185f70bea17ac40b863b143228041ae83a9069631bc6388041019603ec512812f1412004472243438c2a083c1a1863b13da018433a89f686870d0c12e8a190bda28ba1a1c6590c2a09bc13d820f03520d0c32d86bd0c4219ac13c827d147628ac4fe84bf0d9a246a35ec27b04f209bc13e8a2b032227f21a1c26f04f6083c310866b0c6618bc13c827d0d7a138c6d286b7068628bc5048a3b14561a4c18d89b70d9b198450f46bd8b0a318232dc02d1c5d185630a865a8ceb0a3c254c3870951196e50c85f91401185632c825d0aca0ee430a8c0d06b919662f985e90be218ec50c84c386ba0c9607a8c7118de318426183248c77280450c806513d918ae07d8c6e8c4f0df41e145e7995e00541c48b950ac20d641ad83d511dd16be26d89588ae7070c580456d8c4e0fd22b3c567163915a643c887b1631159e57b80611591154614387e88a632aec43d88791765) (ReplayFast.packedGroup 6 0x1cbe2138ba08e43137c2c9460f8ab2183c60f46798d320ea42b883631ca1194e08a83bc84ab3aa412a451783ca137c6df819f047510ee28b8afc830f156c1d2408399ae10ea03fc083000601fa0c1c183030e008227ec02509f90be61d88320852718e414986530eda0be22cbc679165105ee0bd859704011c761758c808e1f071c58a470996c62cbc34c8b5a8e0f09d414281a8814f2a7405384768e071d4402d438581be0e12380c3a30e41128e0dd8e5687c303fc251428f875a0a3a07dc34d01f508861f082208d9b1b9c366445585d611520ccc03f0331090e31f82428ddf0c1c38340b5819a3662047c0b5011d1b7e1d48e9a8d9b16f43a046bf81ca321a145c3ad0515003e093800e8ccb0eb43324345869a3902171c2e306891af60308afe8d3b1a743b88eba8d6f018459246b59d0a2b42357c65104d1056e006815a82e70ab40a58173043208540ad8dbb0ec10f4e21783d28d3f187c7634677884603643fa46758bfe33da335c5df164906160c289850b65197e1d7844284871c3c12144dd885e137232cc70318fa09c44d7464585d6105a31ec3ad1bda1dec1ef84bb1ca6110a31ac389172905e60bc81770e5118ce1db88008c5f035406c8b7e882f115c5dd441390a2104c20b8950860b0c14181805c8c531ea45c3445588aa18a22d2c5a5137d18a63888c808a3f115c3c042e1876a147a159c2e10565188e33d86b688bb109c22e46158ffe26f202fccad00bd06162d981850b6d183e1578c488b3f047c09542f58d52096c0f782f48b3b07bc2c945998cf61ad2297c1ef1da910e621c8ea480631fec0188a68827f047c09f43d98d3e1abc60784df07d614bc1ec44a3894636e22bac7b3192631ea292c9690c860d7a289c5030f2a25e2287c2b71c290dce32f865d06e513c618b8df4885334d42194377885210ac477835707da0e8c15b84f1097200741bb450b89f238e2271c03509a3249426c824106be0ba615b8b9c81230ba404844c39a2e3122250c36109ce362c4ef41418bfe05021ecc1ef07b109fe13f82710351064e2ac85ed0325014e0f5805281fb331c25080fd002a089402d40699bd201a2256cb8b0c8e2f121f4cd35182906b62b48abe812f06b4405403180ea00c4082825b07d2025a223c42d074910e61d18c8519b110de1c3809887a3278c33d8450877719844904355874e336c1e1434389ce07fc6c7430b89ce07fc3ce42ef9b1a30fa176c64907ae0fd2147c5550392183a137c453089a1c72133c5530b7e0e04698426387da111a12cc03306be20a42d742499cbe18da123c5eb1a3501a60f280688313081c0c485f3033e32e402e8239002a007472d423580b600f411a8c291d510916122821b043222e2122c899043a2252121c2a30cd508c6322829d04cd08b60dd8d4a844331fc26f8c0f1a6a115c6e8419598c238b46374167820e35ea07dc557076e1eba028c0fb00a200b413d827904de09f41e5838d145503ee028827b04f209bc13e8a2b1402286412e8167008a065407d81dd0a1d03ee50081671432065407d825d04421cf462587c9045a284402089bf071232e41bb81fd0986155427283b50b861672110c25d07520d741218249008e03741108d6f144908b61d9834d04ba15941ae83a90c6618bc39a8c0d0ac61554185422181aa27ca0d3c6cb0d7d03ee01389fc80a328040288c0d01f6081c36640fb840e00b4319850704f60d8428085b906ba00b450c83cd08d60172028c507140200b4310826f0c52014407d8d73079a19bc5088a35143e139c11089df0b8e069a110c661034f126451d40fb86ba141c3148167008a00b4310827b04de2a9401d85251522205c262839b02da0d540d380fa80a32804028856504ba19dc50c40519402014449f822102ce00b4311837b102e28942118a3514220ec469f87a680a324fc01683cb00a2098c40b8a190a0e18a401685d50dde270450884e7146901462838629005a188413d826f034e0142114c1cb0cc508860168dd9044224fc4174221805a376431a827d153a21bc417416782ce27b43108635005e2864608807319da0134110822908a60fd2114c02d07990886319862106be0d641c684e282cf059c110835d005e01340658c61036e33b463884ad04ba13142858a9507762a22110c16706ba24fc523416782ce005449e835c82cf059c4f68cb3006e0d746308cc701ea12b402680cb045208b41108df0845308a4016827b04f209bc13e8245048629dc3a7896f14b108b612e835d0b8617641148ab10e022ab2114c22908460ecc1a6825d0752305c6be8a5484530ecc1a6825d075239145364167996600dc1ae8ced032a293c1bf825d0752059c12e856506ba18cc317841f181a24b20b3c7a70b3d056639b874b137503ee337850880a319bc289402d8452014407d8a8704622a140ac81b702ce29ac0e581c914862c5401687090a863a4a0b3c051045203ec1168a8681f708a41188051150a15942fd861480a305640dc80510aca09740b38231161a17ec538405182b206fc1238167046208a40ac81b70c5e188413c826f048a090c40b8ab314f2294430281cd1662014408380fb0d6a0d24177424782ce08a421c815882cf05640b3856518d2097412385fb037a2922123c231045205642688a4e82cf05640b381d7145d059e12c8159036e091c12181670a86))))) (q (q (q (ReplayFast.packedGroup 6 0x17a42ac8d6506ce35341a6863b055e2f84470814715ae18bc153cabf07562c0458e806f0386108c152c6630f2d091658a8ea31c8d051e2f4855900ca2af455c8ac901b205cc5608331081a10cc17586a9048a2b4415282a70bca051c46488b90b6a1b944654173837205ca470cb190bd215646b2863b055e0d3456e8ac511af235c0de8b07168e2a2c0a5806f075e108c39a87250cc7333c331475380ce03ca394c02902960ab40e0872900de1d4a3d4c2510f522c6246bc027004a2e8a157cc23055d233e4678bc891a710cc60788cf8cf62e02463c4d3003e0f5c26984331936007a176c3a508660bb460741859b7e132c01985591aca06143688b810c2d1c1e5c0835e85330c7c24489a284ff1c1c13f829880f301e40c0489b83222af244bcbff16d522064408b1490fb21f45a448858ab23594261887a90fb2c640c88b0690f7007c2c586490cf61ae214cc29902dd1c3e2f9870e82ef00d40bb48798ab207bc617486b86f6372c29448518132137c60781e5071e0fac1f9819f0bfa350a387c20f00a200d40cf84d91a8213422cec4df0b39149e06e85268a0b06f43874183830614121eccc0f07e60fac63c84df07b11676359859c87e30fc466c48338ab217ac2d947958bd61e52417c4231c9120961f38c0e902f157468a480b8ab638e2403c0d3084619923f6c86f171a25aa3f0c427181a37c411783a5040a3ad233fc427181a048c437822f0cfe0e923efc49d028919fe54e867f1a7508ee613823a8fbb07a45cc419b8336068c02f47cf89e20e923c5cd5b022a11e2369c37d163513be1ac835b07da131c174424d989a14ea123c559048d05de3b684d1071d046636985b6822f13bc2af84b881930ab40e48555019a1ecc3d88771019236ec0da8119022e05dc0028201049a1e2a3e6c42719821a2a3dbc319037634aa0d3c3d3034d1d4e396839f1b09058624380f282b700a407881cd04a2056c0e6825102c1193e327801e8e53035c037814b055a1ca43a9880680a7040c0158053140a22423dac2ad1af11d2e34c8b348e37037c3a5460f8bee351a1eec1ef1ac50abe2ac85e90c1e31246b2871b055e0f7231cc6390fc11e562ac8c148f1f07fc27f4761886a2c9418e8b148e8300ec5ab44398b0210e2145c55503921a640178ded06b60f7c25d878f05151cae34c8cc88b2311dc6f784728aeb23bc042c01f010a32622b7c03b16d114b60f58740895b1e543c4407f84a20f94056807e88eb00a423a443586321ed2079c0f315e10f76359858a86d70eac73986930ae903ce079852d0ec22be41bf85910f9e0eac1ae8cb913f62bec00d8015006e175421a81cb0aaa1a2c1d9834d06be12ec2b787d519461e6439587b706d6107c1e183f7074a11f41ee84ac886b1644296820700ba04540798afb197200f400e89fb0f9e0eac1d9834d06ba2bdc21a8aeb039604947548e250846198c5778e8915a510d657b80f315f61d8457c837f0f9e0ecc1a68555086903ce1dc852d0ec22be41bf85910f9e0eac1d985ef0ab22f6c2b287dd18920d9c65c87cd15d6261400a81e906be162c22580f287fb07741fe443583960eac0138ed307fa1f543ef872b0e7e10d41b847618b2214b43b089fb0a5a16442f9812b06ba1f441b3820700ba1fb42b2880183f61e063c08cd28fdb27ec296859106ba0ee43e88af506fa2bac3e783ab07662bec30781e901e5164629683b908750f660f783d90b2114b6095852c8fd315547138d0507f91f3e0958aba8f5f07f428d478d837607fc2ab8c188e3717a462482af03ea078a079cafb15de2bdc079843b1b2617bc2ac8cb90fba3a6439a452d877214c21fec3a90baa0ff2197c52d065d16e62aa81c10b71135e1f684d7003d122e0ff80051a1910162118011001a2dca0abc37d047d04ae1dc812b08762bc465c834d002a00dc67d8afb02ae2bdc6328d5519da013c5698aef15d606dc156806f029600a4158415782560ee421d8cb9002a33ec57d8af102ae122c577415787520ecc1a68e24825731bc095835d077227ec2028c5504de065400f81571bd9101657883b3069a31840db802f15ee0e9c2028ddb1b4a040457d8aeb15a615540a58c17084600dc61b8b72880b2bbc57b83a715e20ecc1a6812b18c22bb463780cb036e108c15689451c4a1e243df8afb18d20e742ac8aeb15fe17ac20289050e362be40d285e3032223da38dc55915ee0e9c269871b09822bda15cc68705711e1e0088e2488330dec20c412b98de032c630802f0f0e15945e38aed15fa2bc42ee834d0f5e2be43e78af718ca06540838ad309b22bbc037835f09460ab422684530eea1e3409547cf95da0ea4712842315de0b240f68aea8f5f06fc1bf830a8f0f31bc0658c61036e00bc5e38aed15fa2bc457d85d118d2376c5758aef10560d0c3b98c4b15f21d1c3db84d306b60d7c57a837b07be08fc57b8c6515a601bc3c3423f874e08fa0b9c02904a205ca3d4c0d702e51e5662881b48f1b1d5473a478183463a2a3b6c92506b60d6426782e88ec313640c445b99c420cba238c2070be6131c26b8cbb0b720adc5c5847107b91d7e1c78dec8ea3081c02e85ef040e1d3e693855908de0e923a5c55708460ab429a80fa8cbb197473d47419b1232e22a4c1e70a91183e2ac85fd00e23594277860e8c97070419745178a2e192a02fccd300bd) (q (ReplayFast.packedGroup 6 0x16ec1bb44a18c3e1ef2237c3b1075a2e3a236c3a50b5a0de2227c45318dd0cde1c48336885702b45a244139716142a206c38106150bc617886a3016110065918065159d0f8e13b8be085732b3c120c06315f908c61a387611345082e599809315cd06ee3ee8205040620f45f0413f882608c208cc1e50e4104463218c0e810b082c08c4013837617a408882410ab202142b280130572359462a813e87c3011429343d98b9638421c8c3ad0e550dde1d68786861706fc185430f83720c3a0b4c96902d10d0e1d6882e86830f8c1ec4293838a1fa213dc6e50525064e0c981ba84ef09ec13b4077885a01da18bc4cd10150c56237805c86271654250430b8b8a0c2a187c5cb06850b862e182e0816b070405a42f187120dda169c3a91ce509de142855080ef01dc20041a984ee0a1c0d442b984ba2a42157c0f3178106ee042838f03750a9e1bd809882d31fc463181688463214c4a0894c83d710b426e41bb813204420c4c3db004105ce0b98391131105ce0b982d3059625f20b9c96d058a25ca0acc313061e16da095c73702b21c8c36686eb137104460888013166e021662a808480d701ac448408583d608c462485590082381c1a5808509860bc443d411198aa05cc118811109d62bac2968067160104460098173160a1f2c0b98b0d0462159412e8189189224fc15c808502560d1c5898b0b16062c0434a831b055a06ec4c189370b0e25fa042ce070462312421683d30ab217ac36585b3005e33d427c8085022107ae0d6823082e708c40d68172831315641d283d30bde07ac6b282a682e70abc11880130a5a062427a80f301ea24f400a8037009a032c18a8b2702e62b6a18acbf5162a152c5d242af846231242b2825d0ab2010470387e705e211b46b4802f09860abc08842a7881a0a9a178c041137e0bc43f342a78b1a200c5fd4231854e08c40098b3685e3169c18a42af919e162a118c231054f010465c82a5927e051a118c231048a004c0328b16848b303411ac06301e508c60098ac2835709cc1a0418983122f8c0dd8be6831307040dc8b14830b1904337412b8bc619aa088c5591aca0e9426183e080e301bc18b40138ab2004c0388c69028e083c2f781e5040e01446b2823480e3315408883610256004c0388147143a286463081f318de04342618dbe82bb19844c0407182560d9c1b08071197200544c288a28223044400981471892107c1b080f300ce04ac58f837f0aca09741d98c6f18c2315406581f3163a2c5424382ed164a17ac0c2810c8223004c1b080f300c6019c2b2825d07660d9c09585590bde01c465c852d1aca13944c28501002a00dc56586310c3a0dfc1b6879b0ec62b2c55e83a51b7e0d6c1af858b1bc22ae40d5844b04d2044c0718251065e22a2009c013025612aa049c0d702e5004e60683671a9a04ac1b08559074a0444275801301ee06946df863b0996261407f8be101660cc412b82ab01262e043218681106503fe50e82451409004e08884eb00262b140098c0d16322b741a68c5511ad004e606811109d615641d2863b0256069415e83671a9a0d341b083b30c5e0a940328abd13e22b2c5f0837f03220cc40098ac908561acc07f82af05760bc4568838f158e08c42764013823e03641d381b9029601bc2f181910052017402c81fd002a00dc3968725002605743bf87430f621d5425d821f047e06241de835f01362eda152c4eb0ab20e9420f834d157e2c0406a806f0756070c152424580ca27c2088cc0d1a9a04ac08880f503ea24141228b29034a21f415381bb0a450a9e59481f516fa2f940e18522848b044407a8c0d054e35340888905181a03d42ac83a5025606942b2825d03ea107c122844f09a9148e15688da89ab2c0455f8b1d0a46052c15681c10756364c6bc8734822330340888c61036e135459485e515b913562b2825d0766044463780cb1a9a24146308c71181a04ac0d28559074a107c26a8b1511022cb4597837f0bc614c459a8885090a16146e283548a6304ac1b085eb071e243a26acc61036e31bc0658c71034a0d3426a853115aa2c2c0378317161114c60b98ae315c235ac2f18945055a23dc3c485eb073a2ba226acad716020ad669f872882233034095863b02222ca45628b19160e2b740e785e4822315641d28d4d054e044415a8245854e07d40d28245089f0194565889b055a2af40e088da848b0a9c0fa8a05157e13c406d844f04890a9e58a8065158104461a68111157a019458041118c5e07d40d280d702220a9c03281cd1126110644d8aca881b156434783a487c310b41af8c9b0b150cbe0a581c104a200a41974317802e19da176c3a70d2a365c0c442af8f2a0c5c1f04189890a177c1e1412b825631a426a82af0312051a157c12b048231a42f485591c06359431d82af027f234c176412b8256081c02e85e90e9d04ae09f8147025606b60178dda825704fc0a385e906c21564206812b00ce2c545808c4918aa107c58e83a7090e03ac0e089450f7e06b4220440d963204fc624841f0bd22ca40dd855915e62c1c068814b055a35e43c487b7035b1a2421941478ad214c40d68067158904fe0a380f5028e17a42ac863b1a9a0d9c6b280b317c2103419880f7027d198e1d7842301ba34b2206c1f5081918be56b80651571051e2f481471892156462a88c68bcb2c1c01487a8828f) (ReplayFast.packedGroup 6 0x24fc58b834d1be207f450280111bc62c541a08b0081232e3416a408381a6108c0e485de80e31a6458a405f85aa29a41f98413170100663f389bf00821194234846c800f10c41dc80510032001c630802f182206dc0f3804d00da032c03883b3010600ec0b08091040e1fdc65c8367003600746ab812507a6026c2f9865d00be066c11c82a1052e02542a784c7022d026e1d983b90a5236fc4c2860f01361a642d382908137108c09c409198c2079c0368c110469020e0388c0d076631840f3806d036e304467683a70106055c11a4071805e01340658c6103ce01b40db8c11074e285459f855500e203cc0b0828b06f619e42de85c30baa17645a08b3d0a7e2d0a038cc6103ce01b407a8adb00e22ce2003c3a70772001c1a683b30136004c1038cb900ba006c00a803d022a3034079816100c62b340d085550846034c40a83a10f7e1d5470e8807077a0f7c35a8ab90bee0cd411b8239194202420d0c0f300c60ee400980a882730ecc5988b6302722daa054cac10b6e2b3204dc0070772026c01d82b88137001c1d9834d074e014404d8333037602a451c842303422da46f8811f0a4208146cd8d13039608ec57341a1877206842798b108343037451c8333069a0e9c6f8811f127a148410280371b361e5c0378ae6815301440548df1127a048c0fe8205002a007401b824503c2068420f8d4f04aa0f8a0d0c557074e20b407d879b0e7e1de41cc80dd0342072c67f8db4834307845188b6303420f8a122c93d002a37c40fe8423069a03741228b09161e072c23f8354848b0ecc1a683a71bc508ee39a84fc83c7009c0ee837081530ee40f48df1127a205c27981fd040a005401b823b09a617f41af835b03c602a425b423b8aae0ecc1a683a708462fc46f1879b07322c320ddc34d074e2b3c0dd8acd0b8638c43d88ac708fe14c20ddc9f1066607a46f8811f024614841028d9b0662134c11d409b800e0ecc1a683a70772014404d81bb1666108c2ab882d07421e6c6268df1127a2cac0fe803708fe0df433b8de305c20db456c8b0307c2139442841bb81360ecc1d381bb046a0f840e581578b8615d40ab8350846b16dc5b441bb81360e9c1dc8df103fa13cc0dd8b11004e146a0ddc3b3074e004209cc37f05d9026e1d9834d074e0ee45678ac101be108c2f485b705fa20b456680090f36145c1cc8aca800f2b0c1228ac31c0a2d0411a8051024e0d3c15e833303762cfc1358b05006a0784003847f1671001e0e585530b860af406e842306aa001c40f881b104232c46da80f7027204ec348873b15b6207440c8c4d0a16026a1aac5530b86108c718841905c109ae0e585530b8603745098a0f004e0d546588db50d2e1a44346873504d638c21aac3a7004e07741fe8cb1167a1a443038b4283770d3c06e8423142a155c1b482a70376303c2de860107be2d0c242835486d303741d38b05004e070c023873d1896392c5cb434f874e2c9c008c0dd08460042148c5b7165d08a61a684230aa60e843aa83450fc61e6c27387a706d2166c00483f70d821e2a058c47f158d0066020801918c200bc6768021182232e40db81e7009a0dec1c4893f00da032c24380830d320d8c21085d516c9020e1d38b69076a0d3a00ccd9500a224fc00c808305720e9c1dc843d0846018c3f38afb15a604541144083852224fc21880b105720ed4198806315a62bd40418af886630ed45638ab91596020e2e483308033014449f82b9052224fc70383a708620ee41da8487010610f474e842300c626fc3f38afb03fa04542a981cb102a341c39a8018810712f41d38187102e07a412c85af083e253c6fa88b707be16f4344837b01060f0a21ecacd001e2aea148c93f052217ac0318aef15a601c457a4291927e0ae424384310522381c1d383b9076a10f41f0800f0c4d0f8621183e0887b0ed425e83a7030e205c4588259083e22dc1ef837b087a0d543df85c90bcd17a62f48ac08bd717ac56043e188622b3459883e10023155c0e382ad00222292313c5b715dd16e634c84bf0b7117be1a886270baa17ba313cb2f00e22b8a2f7c3830ad20cc456c44c195ca01c45aa435196aa0ddc595434f9662178c587426b86a20d3c13543fd804e077467583fc890f121c26045eb957201c456345e98bc62af22f3cbd5165d15d65ea87b0830f205c12c81871701153e1f58574897b0fac41440b18bfa0e2405884bd1162134c27680150d62378228fc6910e9509ae39988230f2609aa059c0b3028912de08f859f08f6127436a433983d20ce43ee4021873601040178ced1bda013425b80210fcd13ce28b8c56880719ec28f8c77003d0dce2f983890c6a13cc1b9840307fe179c2d9874d0da2309c477854e8bbf177c1c845e59c3a33946e745e38846155c77181c1189600443c145df855a25522dbc1c906ed169e2ea83628adb064425f8029172e374c75f4021814600822b4c69908fe0d8a2a8c3d508b10cc61c183308a97324c71b4363875219e41b1839f1b2e0f0a298c3b30c4d0dd60c88768866311fc1f2842301b20d52194c33106520a220c4c3751b220622202c55703fe1014166452d905a1eca293c06f0599073e01381cf008d0f061bd83c10c79148e59187ef163d142e07787f489f31efc1a144f595ca2d540568afa89db18642b644dd98e21d4a26ac77b003e0f7c1bd83548957))) (q (ReplayFast.packedGroup 6 0x48c0518273030103260648b2d01a22bda064c0df01a62bba041c93d045e37c401f8d0880a7040c21c8bb4804317f4404401b8aaa020a00cc1970299001e1dc8051000e006458e8a0500a6006c0bb80190042001c58e80531b422c546348b21003607240178051140a134458f85d50eda0dec2ca83a918e22bb450189ff163612340688c65137e1f9c56b81fd022a03242dd83c2803700640108007163a03b458b805318c236846348b21164631c45768c6515ae314c71e8b15055a06dc4358b1b016e123405686df0036219a076c019000e2c74010805318d22c8459185c31b4231c457683b9026e2c6c308848d05ee2b5c05b80ad111212540314053804200640038b1d0772014c59180130329014e00c8b01000e2c740108c7115da00bc02880ed1642014c3528ad7016a2c52076c019000e2c7401085650329008600c8007163a0ee40a3804b077200640a38007163a03e40768021164103b600c8b23157e001c58e81cb01d903e600c8007163a2afc1d583b9028e2c8c58080f9164232540608b1481f300640038b1d157e2c8c58081dd01db170c1da83b9028e0eac1178df101f21b040fe862f0eee354c27e4063868e1d8443a404b884e37c4468822e8043303c21384970b3d006e24a8b248033001c1dc80510032008402580630026006c0c68ced18de08d43af40638772018c0c68ced18223b3462940639c0a31c4079802f0a920ee45ba84d719da01b46328269016e018c01d856f0e8228dc5198b1115ce0df42468251015a03241698861092a2db2031cb41160a02d456d404b800e006401083b900a2012c60680f301da018c65c89f1002a1a2c30b40ed840e17cc32e870f0772004c1b3805d10021f42025c019077203b4079804b057103b600380190042058433f4021877201445148b3b076600840098b5d01da33b46308b0b03ce3034079811d16b60dfc769847d09222d842fb832b034d047659d8a2916a20df42f983b30772004c5ae8c6103ce31bc06587f7022a0d9c1038b2d0d3a334c3d981a305a608e41958b6081db2b240318c0d15ed008659d834d07722d7c0108ced18c22c2c0f38b2d007603d415a8ae080432d7c0288ac90756018c57b802116ba03b45ad85c91676139c0318af707660ee42798b0b1c963672076ca291c0617f45858339165a03060cc8ed080432cec564806315ee2d7c2e1802116b60dfc27381cb1c961e72010cb5f1592072c2a985c31676018c57b83ab076601445a8837d004200d426c819f01820dac08e8b2d0f660784119877102d607f473240c195ee2cec5148b61067e181c11c81fd040a1e74272854d0cce0f8a010cb5106fa2b240318af707560d34585802101822b8406a806f1a7e1e5a060c06315ee0ccc0138b5106fa072c2e183ab069a03dc076853105c21ecc3b8830d1d82030402340ed88fa050a010cb0b1592009c0e5856507562cb40fd86df16c20cfc30387af046d00666ca8019000e03b409c8ced004102be24a8afe804300bc2a480af02ae0084608806d16d22c3c05a8ae4804302bc0178549033631c405b8c6118de01b401089bf0fce0dec0fe822504460acc0ce820316ca0a4c58842038aca0ed42108203015a04cc5a98ed31611080e4318875057e21a20cecae305262b520abc389004102be017854918e22bf45698aeb15de02bc1d481db00420e2457c84bf06421f64341864a827300640038c6501db36546768b5f161624fc57b83b516a212340108c1106f60e245ae8ed316b500666ca801880e332a4144401980a2001c11d80191c0e055a00cc071127e203449f807107720674122824100320ee400789bf03fa0a4c5758035137e080c3f38041084e0e940c480ed02720de20cec93f00e20ae41c4839b09ca04dc1dc83b50b86003c0ce8aea80e301c456689f102af0bc42138157074901c656783b90aca24fc21e4019803203e403883ef101a381c12c407187de27c412c8acc803315943fd83ef0ff2109c25e80191c0e01c476683a4848b2d940078af884772b2449f806315ed08d61378625170d006e2f9802f040e32e43fb865d003631bc277826f003e14dc23841bb981a355a0d0c3d300bf12f402f419b84d20fb4327419998723b8a0b0c1230fda1f820abcd350ab6109c7038041137e1f9c2d6837907fe11a462d86ad08b104e64928035084e24fc703804107fe11a41b783db00e2066472f835319a6143c654810880e30b5433d8458800f0ee41d3800700e2004c59081390846055c58b834d076631840db855506ee0e8458a87550c5604046d28aed15ae2c040378c910052052c08a8aae82af0ee40098b210b2a148c49f8b1b0baa2bb41c180d318c226fc0db81fd0ad20a4c58a8da5160104e600383b900e2004c59083a7157e108c06e8147127e37c458b81fd069a0ecc0e585550137344c5b98735012f00141b84071800e0e9c59183b5012e00bc6308c6f036e032c211809b1642154c2e18117162e0d343f283550faa05842b8862b00e1045e2e18553084631bc0658c61036e0ed41d387e7127e0454243881509aa1f5432d409b9bb62c5463485e31601025e0038b23076a0e9c1dc80971642170c2118147127e2c5c1a287b316361b4c11f4097800e2afc59183b5074e0ee40a3893d127e00dc58b834d0846026c317802500de03ec39f87590e62025c27e409b8846) (q (ReplayFast.packedGroup 6 0x255a176c0ef07ca0bb454543b58f8a328c71b43a98cc21a441d443b39396271428c891287571a442e9856a8753174c4f143a79b8e2be21d0c10f07370cc42ac833905d6162a0c2c559066216cc2c5871f0e3214dc15181848733123c2418b608727124c2138a9b1b4d0c8e0df856c84bf0fbc082889d1d5a097c1914389815a2ae21c1c525091e1984445437f867a12ba1bec7db189a201a1bbc5610abe1c1a1b9c59913c50dbe0398d5686db007c6f6838d1d990dae5b18381167d0da62f88dd886c7124c570435d80a20dca1adc101047d0d560198d20800f10c41d78007046d0d463028e9485f330ac17c411b9d3e0fc408d434f90a62164253871110a909a663582690ca2007a1a5c4470b5d0bfe27383811179069e00d81a68463154c6f3417b85fe05ea078c127046101fe078807e80230ebc0084345876e0f6216ac62105a90cfe198887884ef09cc13b4339988a004a19bc65500250cd661a8012866317b4009417b8cae05ea174c3ed05d10ca61d68726864b0edc3c64321806a1db2187c381162d08a62df822885ab186430f861b07e60b52132c64312d20b420b7c16b04ca05ba186c48108bd0c0e6048c4085fb136c1f98bc885ef2d6c1c08b3a85e30ebc3ad42ed989e0b862228393087d06ae18181aa85a70a2c0cb42c9815a2b5215fc3b7061d0ae61c68d7e856b0e3442742b395860e0456542a5959616fc566429d8926117214bc4e70702252a149c44f1bd9001e003846e8523001c1df428b800e10aa13dc0070b2d09ae003852a84bb001c50b4255800e2862122c007183509060038a1c847f001c594423b800e2e4a11bc007172108d60038bd08467001c5624223800e2aaa105c007154d08260038a608407001c5a541fb800e2faa0d3c007180106860038bce833f001c5d4419d800e2fda0cdc00717f106660038baa832f001c56e418d800e2d320b8c007176505860038b4882b7001c5e64157800e2e9a0a6c007166d050e0038b888273001c5f94137800e2a4a097c007168d04760038b4e822f001c57940ff800e2d1207cc007163103ce0038a1a81db001c5f240df800e2c1a06cc007175d02f60038a728163001c5be40af800e292a054c38115e901ae62584a280cf182c67b4065805e12c46374049804a146a021c10718dd001e0038065008601ac003820f00ce03cc08f8df10a420124564822f00963422024c06b0162010c0358ac3076601242b280a90086001c03380f3041e0ee4035893d002a047c290812315860ecc1a689ed01fe01242ee83a90652108c0578acf1a9a366c31781bf0aaa344c06c84191a6502be021806b15860d34024841d05c101ae021800709ba01ac59d834d00ce03cc637862b165a289451483b9015e11f402485dd0aca04bc065820f0752047c0918df1017a0c9c0488d7d083e2342035c06b017b0124003804300ce03cc057847d023e24f401f8df1024615943158c61041e393c0fb820d04f20c4404840af815e0d341dc8049000e17742b2804300ce03cc315812f18de032c26e83a9017a037c59682ad1afa1554670841f180e2d8206fc0bd00d7010c003806701e60ee402485dd0aca18ac0978c6f019631840db80f509ba083c03585ee817b010c003806701e624f401f8df10246047c05783b9009217742b2862b025e31bc0658c61036e137410783a903ee083414182790622024424e80bd165a2d7c5b082ad0aa63382048c47708f210b404840bd809215941a68555000e17741d483510a622fc43d940af8086001c03380f318de032c63081b70c56137402485dd16762c9c34c842307820d8a021c9bf03fa001c0338e07041e01241d48565127e2aec1ae8c6f01960cdc70780430aaa0a4c57581a11b4a043457780bd055a33840574043800e083c49f8337005e26fc02080490aca2bf408b8af718a631942d68379032a375c1ed8042817b381c020834b0d16007c2138bc508b6191c08380bc812310bc04840bd884e0c8c5e283ff0e5e1a7a051c85b04f6215a049c0bd111e0fd2035cd4d0246047c02e893d01ea0c9c19284d9003e2e34276820902e224cc14e86510b620fd41eb847a809301ac003804900ce03cc0328acd0c562cc426e8b5d01ea1302041c20f064d01ae02480070772004c702806b00ce03cc0418c6901ea13ac051809301be082c58840df874e31840db800701be101458140df869a03b2051c049000e1374041c049000e019c07980650772004c10780a301062b22051c06b01f201241dc801301be381421183a7000e019404c837b0ba2028c56340f9800e083c1dc804900ce03cc0098083000e01ac0328abd00920ee400980df069a381456483a701db108c164406b81da31a402480ed005e001c1dc80131682174450a820f160a03e459e81a50322047459d806b0d4a063456d8b27033609440e688f30b0a236208ec007009203e459e819101da00bc1dc8013168220ac3b980670e8e1a0c6ed80f3164e03d40ad8ada81f30124076800701f2137459d40f9809203b459c861306f6001c1dc801316821744702823f0f661dc441540ed809203b45614049800e012449f8e16809303e412e83b90026001c1078e0718de31844938049003d03e61dc8007041e0a92076c065000d037e200820f000d024e5968b0b01262b82051c52d047d01260208e07009226fc3f38dd70c1a) (ReplayFast.packedGroup 6 0x9343ed40978eae1d54625873b012e2f4a094c129163a04bc3d68129163a2d440978137188e2d740be8b3b04ee16545ad850309ce25dc1e68b610cc2053c4e7826505862c2c25f89cc829f04bc1cc891515ed04de09b8b5d02fa2cec0948b1d025e09dc2ca849b09322d445b085c10f5a2d6c17b850309ce19840a787a313860f144ef414f95ee04bc57080b7015a22341e2887e826f04a458e813718222b2209bc17d02522c7413b8595029e140c0978129163a3abc5b08b51029e2d6c33085c702fa2cec2738603186204dc0fe89df18be1e1411c414f82522c743d6812e826f2d840948b1d16a204bc301817d16760edc5ad84e70b8e19846ce89df04ca2c2a094c14f16ba2d440be8b3b025210345ad4129825e147409787ab025e0f140be8b3b16a2061c1fc83fb02d62bdc24c8b61063e083c2b3814f16ba04a45118a271b9a04dc6378c610ef62c2c3be87e308aa36c429985410a86062c109890106ca23ea0c5c3b70b8a1ddc10f82310d8a1b0c0c7818b06ca13a413689990c72265a0c3c16b15ee04bc24c8b61063e048c0be8b3b076e083c2b3814f16ba17140c383c51bda04dc6378c610ef62e343f184551b6215042a1899f134223f436c82130eed061e3d5812e82fb1ff4097416b82d624fc59d416b9a7e0d845a8814f16ba17142a9816b16b60bdc2738e4b0c6505ae3d0812e829f04bc0a781578cea24520a7c12f041e053c2548b3a829f083c2b38c691616053c15f8b5a829f04bc10787b90acd052633089ab0f0a277a0a1c1bd05de0d1209bc12f0ee237344158b0a825306dc0eb81d11592319c58540eb81d60e9207bc6a7068d03b618b814f099a05fc27d827f02d503ae38080eb08e5029e316842f01d6029c23940eb885e1ffa06ac6310ac6111a060cafb06522bba05ec3ad0846103c40340b9867a39fa058cd0f036502be1aa82b5193610ca051c0d51961026e2e285bf163d023e29e8239162900ee2418e1c8043009c0ee84bf05f2011a00bc69b067a0e42003c12f01fe026c003803b002e049c6ab401781fe026c003803b0042304421d862b18c208fc13581b704060eb434c8423011e0f9403780170885023e0cc871b02ad00ee0108c11010208fc07a843b0906069c01d80ec804300840938d57010208fc01080eb09061f9c08a8c1119da006c12281fb08460ab46928ee28043008449f8d56804326fc0fe87e7022a3044040893f034208fc0e4827b0955001e07f809b0042001c02bc203001e0632003c007022d0086003802104660ebc0cb811707ca02b401284830bc900861198007004201260c6803b02990086003820f00a201047038117031a120c01081e90fce26fc68e8257030e0d042328d17129e037c11381c3125d008606e83af047e043c15680c1038e037c0f2809f113d001e02b8021000e24fc11980dd032e080c0c6814d004a17346da4021809208cc0f48333041e01441d78df1127e24f40918205006e0634120814d0aae0084211834d076e1e941488de502c1012602b823f04660ebc6f881fd0092065a02bc057014600cc07b820f00a237c408f812304ee023c10282410511028e11f8007127e028c11b823b02860edc2db40a3847e080c0c681cb07e9015e01980570146015c07b8033041e01440578df1023e09dc047820517c1028e1d780f70666083c0288df1023e24fc091881704ee023c0fe820506120a241e0820b1a9e04dc05e841f069a0edc6f14057846608fc1d7818d0482030406f81e500ad026e09780f901fe026c0c680b10252052408b8203037e02dc16981470906171405181ed032e037c1f280b908e9028e4298855069e129c30887170e161c5428380a3109905260588101028d04a605881ad028d02c6058812902e2120c11f819d003605c2076c01b048902c609480b1047e120c07682030fb631341a140b1847e02c43ea8235070a0682094c0f9025208fc08b814718d2065c0c680df017201fa094c117047e0c640758147031a0954120802b18d2013c06f82ad10561dd43aa8a99013e249c08a81291792017429087d3065a219205cc0b90e9103b6101869b031902c611a869b0341026e09780b1013618ac119409b81da03e40c681ff0406072c2ab83af01ba108c49f814d069a0edc04d4139875e31ca076c0b101da13ac11940ed831a02c407680f903de04e426f8c0f006a0f7c0cb80ef004a155c0ff81bd15161cf439c8c4b0e8e06c40068149049504e60f782f509be02641a083dd0506381c11182d702fa07fc0de85cf125103b60cd80ed004e0ebc21180dd0aae070c023873d0e7e312c07d8b971c2604e20cdc3af01ba066a0cfc7e70299066e06f81cf0e7a02e6625882a81630b34097823f0162066c122893f017216da058c3ed016203e411f83f70a4e067a058c0f5046e03d405883f7847e1a6c1c287d487db063407c823f04061a6c2e287d5152e314424542cd87da31a4119812f031a08fc16680f887eb1c6c0a642cd83fe0ebc16680030a350fb60c683ed025e08fc1fa80f90a4e065a055c0ab0fbd0fd607a823287db08fc06f83ed025d05be602816e87e3251439a43ed875e03021f1cb5518222b1a1f0cb5116122b7c5a983ad0b710eae403833d07550f6e5a9819116110f660308b1e87af110455f43c38d220bb21e0c1ef1d210efe3218969003d0ee64ea88c30e3a)))) (q (q (ReplayFast.packedGroup 6 0x6f42a98b790fb631341808af480830e1c02080350311007e1c18b24803b014c08b4013811e0074029801d0026001c00f8055005a31c41048ce680ab023c00e8013000e31bc63081f1003e115c2268c711822095402a8053002605c4104842901b1007e00e8013000e00bc00f83590996136c269838f1c0e131415b83a50afe318202ace070d45007607b801f18c200bc026808f057a007402a857b0bfe0e94226891502190156017804d01ee007c00e808f057a0f3422980f2803b03dc00f802f009a023c15e801d0ab20cc42c5867b19c6105a00ec08f057a027c07b801f005e0134043808b011a0fac17e80f50ef634843fe8c6118d2304404782bd102e01541e6802d0af6161c2ff8513068e05cc06f8637097200740a8870281bf023c15e8c11005e31a4690804d18c21ff407b801f0ef603d417e808d0116021c02a83cd0bfe319406f8b2514b6122454140df811e0af4608802f18d234840268c610ffa03dc00f877b01ea0bf4046808b010e01541e685ff18ca288406f8481145101560918b8d102e06941e28499068e19a432282ab0b16156c0c1850900aa016c02e803f024a28aa02ac415024a01541068287030103de630802f009a032c6908c1118d2069404782bd09b615fc2c48585074a0f341e5835301ee03d404f812b19c6118423283470cd201740fe811c82570144502834a823b04741ed8219043626c44ce8409133504760db811d02560b1410e89228257087447b411d91ea241c16584fe81ef023c15e8c610afe0e942c283cd005e013422480f382ae043206fcb6701be2db2047c02f1bb608fc04788831669023e11f8c69005e34846088881034a1b5c0268817122a0efc1a380f3079a3764047810d05fa1ae409584670b6a11ac20a40f38dae00bc69083bf102e31842bd85870b0a0e943bd83c5042216a418a40e38622017206fcb43057e2c4a068c12916bd02d624c854481030d1c4ca407d8b3227541e289ca80ef0b443b7807b078a01dc4ea407b87a2274203bc6490b31015e32186c71985012622d82e708b1010e34884890bb60a6446082e713a500e61bf8e7e801f003c024804300a608fc0068d5500ae01f46ca838e801f003409380490086014c11f8d5500ae090412a868b07a6003c0cb81050ff600cc477825f00ee01d414d400f801a010c024820300a608fc6aa823300ae1c3c06f820f06ba052c0a6834d004e072c1d8800f01e6097414580e11d2e1cf439c8c4b0e8e389c5e982fb00de01ec3cb8179049e00e4100407d80a608fc00680431aaa012402b824104aa1a2c17983588087049c0a38053047e010c0064049824e014c11f800d0092059c0a3404980fa037c1208053047e00340098127009201040f4818d0d6609546ff8253182213c41d28161046634d40e18459010204742e380ff05a602dc330885510ae1f9c163846906f102060068053047e1acc0f48255048213c41d28d3512d501f6029823f03d20034359824104aa303c69a87ce80c7164c07b894280bf06ac1964053857a003412a824100a6037c03e8925006a02041af84cf056e0e9409780b509c60584009820301f2175c0bb80410ac2049c1ff805f06f21cbc16980b70b42018a05ac24104aa003402980df00fa05dc6ca807c81030c8449283e705d20d4c209817680fb014c06f8035001a24941208255057a01f46768057181e209464184df03ca05ba03ec00d00a6037c12080f900fa0884040407d831a014c06f8035024e080c05a8d3906b205841bd855301f20754006814718de3194065819700de0ab40ff830b00fa1f0a05ac0f9031a080c2a981d5001a0fbc0cb80e302b607fc637844d08a60ab40378ecf0f85014e00680530406076c0a58555055a03440da877318961d1c39e81e3046631941698ec9032d014e009818d0482095409380d1016a03e40e683190f1e09442138197074a014c0a340b58026049c0248c53002606341208255016a34d412c819682b7049c0a3414f8aaa05d4147413787ca02b42f2412f89c23372077c68706110366157815b01b20afc11a40ab8bae0dd2048c483015a00a41f285e481030184119407d822a067a006c007025e004c10180ff0102065c1f2800d037603e403e811d0d2212042ed801304060eb463780cb076a0b8203ec6cb01020034097801304060eb4120825518de048c05587e700fa1274048832680fb03fc097819707ca045c24182d3022e065c097807d021902ae07f812f032e0f9408f8117021a120c169807d9b4a179401480de801b03fc0978197046601f4006811c80fb004c10186910902072c176400d832e08cc012812f01de03fc1f280130406090412a80b301f2075c545873d0e6a1ce46258c2d0e8e053c0fe8d0d001a1afc03e81170ca602aa059c367040e17dc3078d950656017465b84b50472334c0d185008103090412a8033010204dc1b380b3028e081c2fb860f1b2a0cac65b84b504720ddc29c850081670d9c08f849d1a9a02ca0a7cdf1028d04de09780f5022e03fc24180130406006c1ad408181fe004c101812f023a120409b823301ea045c40387c51946155400d823f01021bfc07c4137825e03fc08e84810026080c09b80f9181a045c07481cb0d2214ec00d87c50f8e08fc651873f18f60dc42e9802702c2057c06f41378026080c0e58555025e0474240869116f2) (q (ReplayFast.packedGroup 6 0x1c1418a85a2817f1bdc37e8847048620ea05dc6590dde211c37d883a816b1b7437186e901272124423866d107502062fa80d1093e0f22037c00f0aca0f240578335002602640378093084a144c0598061163e0c3c04040b3834a2b2c5678ac305660f5c486406f80de2c6a057c093001e2d8c1e48425167e2d541c0849916aa2c845b1812716d60c7c33080a10153318463783bf1b62265a049c00f0bf62c841e48061159a37b43bd8293098e19342f885fb1b9a021404940a3868a2cfa050c0611599025e35e8ad08103003c0938abf163e2c8406785ff066a0f245928b23084a2c5c28984e7117a020458a8097132a04c4096887f11aa11ac53289c70dca270a04bc30506920a8c14f82e70a1a270c1d985770db20e9423189c68103049c15e831d010102561af864713c5023e3d1810a8117033c0668ab880df0184563406b8026042430185ff068e1d8403583c5016e22cc099882680d717ec3018099115e069444a888100d61abc4538965116a16142c188a105b222ea035c09906ae1614635809f058101660df855506fa2de202ac1251c11014e0308031822e00c457e80551576014c57b8dd918a627ec4fb80591a6a15e46614059822e00c457e80551576014c57b8d71070e124c0538af515e20e3457c842702462bec06a840d153a2bb45df80ea80ab31bc065803115fa015408a805915de0ab4035810315a601bc0618757189608b47718aed19da2baa035caef055a032c0188afd022e2bdc0868a9900e61d5c0358aec80b300c457e82bd1b4a0404083808f15d62b4c57b8afb038a0ef421183ad0eae1d6462580fb011632f202ac11700622bf402e80590fce148400a803715e2013c1a683b700aa2bb410683111b4e2bdc04a8da503e604045758afb182e2b4a04ac42300622bf41db834d0026030202ac22500e6079c6ec810c8063045c04b8aed0bf2376408b809715da081c02e82770bf200c457580a11576009c02a8afb012a2bfc0e2855513f627dc57b8e9d0d22078c65887350ba6251457c878115dd025e08b805515f6028455d83b100622bac0138096814300c402a80a1032a02840188aeb022e01540428ad3005201bc0a58afb038a355465c8d9515de00dc57882ad069a0ac2050c11700aa00c40428af70142355c57640a180aa2bec1d6803115d6045c0428ad30052025e05583a6812b2ffc08b4085820200ac03981f7009d00c602a8afb022e27ec4fb803115de373404f8af9010a2aec06d809515fe025c2eb80b315d9025e08b85f515de0ab402a8afb0392053c49c8af7177e07e204ac2ad0392025c2aa86930ba632c404380031ce9021608b8dcd15f200d457782ad00aa2bec0e48ced09662bb406585d7029e2bdc57a8c1315fe0d1c292831b02b901d64a284f88063369455d803100ea3a7457b842300aa2bec08b8da51576072c1d88dcd012a02a402386910e6a2bfc61685f501422b4c60e81150d0a021424c86cb08ee0e1c30e83a30af9028608b8dcd05aa021204ac1171b9a009456982d5012a00d44fd89f711d5025657a8af9022e2bdc02a8afb010a17d41e28aff0cd20c32042caf515f22bdc02a8afb022e01dc57f84990d961c6416e871e80ef1b5c34885d30cc219a41b94075822e00c44fb8cc309261f32018c1171b4a2aec03a86a100ee1aac57f868900aa2bec0e5855513f627dc6e6803115f22b4c2e980a280ef369455d89fb13ee00940188ad280eb01dc57b868900aa045c4fd89f71d3a02a4011802515a6096c16a83a50cf616642af8b8b010a2e0461e8075012a0aa405080bb054202d2054c05515f6072c1d68555022e32c402385bd015101de57b805515f60eb434481170cfa369455d81cb1d3a021403b804701531cec6268ce90a7501de08b8055004a01dc56940878396155463d8cb10faa00146288d371a05021602a8afb03961a242aa81170b7a17d44078cb10b32008c5de407785aa2ffc2cc4055866215646248055022a01dc042833f15dd02166348abb083e0ab406d80c7185a1efc60784df07be162c344844b0cbe2bda03bc0130ab20cc402a815900ee19ec15d875115da2bac0dc8c491576021457781f5055a036c20d889e80ef156419880770b1502163a88aed0d121acc57b8e9d075e073c39d8337189a11f429d4055822e2ffc02a88170ab20cc404282bb18a61d445768c4913f627dc57f808703e207bc0f58abb07422bbc1a382df055a0c6c45540878ab2045c6298447066201dc0578aeb0ea22bb41988af9034a06442f088cd11ee0ab405f8aef0736226203bc9fb13ee130a02ac559022e111c40b875115da312419889fb13ee0ce4347830303d62bfc57c81a515d606442f081b911c5014e02981170572045c02a8aed15f21ff42e58af109ce02a40ff85570017050c005863280ab045c02980dd086201147578aff15ea045c13b8603186216543d68d7315f22bc428185c70cc2139c46289df18be19c43d187650225014e1d78431022e2bec0438aff0d22170406e805315da01543048af900422bac1328af50ffa12043308af100ee02a4270807c80ab021c02a8afe811b1b5409280e28117384c5784087822e1264043897715d9021e08b8499072a1ff41e48af915e20dec18540558b2a045c36b85c10d22014c57683cb04ee0e1c1c68af515e2140c57c84e70cc2277c36389e080a7) (ReplayFast.packedGroup 6 0x34211801f00531efc3f287fd162d007e0038031002e006c06880051636120c1d683431c3a00441f2810115ad006e00b800d18c206dc002801b0b7a17e42fa8b1d164a0eb42aa86910ae21f6c6268007100e00c200dc017001a006c00f8017001a0f346e38565000a2c6c58f8b1d19c60f4c59283bf08a20ea200fc017001a0f346e38c61005e013400280510aca0d7c25d801f140a2c7c0b18555005200c43f984a5064e04f409d83bf02ca0aaa014c005002e2c741d6800d19c60eac592401f802e003400dc0730375005e0028051005e31c4018800f010201941c6801704ee006c2fc82070fee0f3432e8dc304c626141af401b98e200c4007801719da00bc026856500360f34229844906da0e9200dcc710062003c0408017177e01942b283c50079005e6388031001e02041c68c65016e00bc032800516362c5c56b8b1f015a109c2498dd90246007c60985131646139c443813510e61c343898473171a330a008c06d1629001600980070052083c018800f006e0014080802b0022032402781b700b6120c211805f002e006c598809116d20c6415681ff0aae02c429a83871b9a1c243f580a2803700c40078005020200dc008805b0906017c107801b166601e46718605165e10342548b26802f2c3c58180171621017e018800f006e0014080802b009e06dc02d80c900be2cc44a282ad0f120e7444b405f80620044241805f003601e602c8b3480bf00c45ff800e80b700c4007820f01a22cb418c809f055a2ffc5968b5d068e1aec5b086931305001601b800500b60434259405b817e001602d80370062003c0148da5161e2c245858ad505920eb424183e5037e179470e80050f8a312c5ff8c3f1621016e01b80310052016c6d28b0f16122c2c56a8b13075a03941f285db0d220ed4257405b806e33e2008cb5116aa004459540378062003c1078c65016e00dc609805b0966319c6d8800f1826016c6d284b3013e10d403c8c651b8e017a03ccb5516b22cac4928693055a188c4c1405f801e304c21a843100be02b456c8ae9055a0d8c247897c80bf003c609826510ee124c0078c13079a21c40168411091e21b451e826e80b7083c0ca40378062003c632820f005e31bc040838d070e041c04f805f010600dc02d860d0e06048c24980a7050e09cc06a807880bf02dc018820f15c62d4c5b2805f165d020e018800f070e02dc107808516d22b9c5ab8b33017602b4156831910ca21a424980a7068e1c34041408586f600c40078387016e083c0428adb01122c9c02fc0ad055a0c640ff886500be2172042c8050f3e1f241a2408381aa0e4a014c20f02aa004c0ca8028810331c414980310792003a014c00d01020e34014820f02a62d6c0aa81a516a2004c5ae8083006200346378c61010a07dc05b8ae105ca15540568323042a20ea040c02916a203440418031001a083c1e58c43052a02045ad82f716c20c7c33080a8805300a4006801302aa02140418031001a004c0aa820f09522cfc048838d16c6069427a80b703220afc049889716d1024605783ca8053020c01880c1020200a41d6805915d202445ac4029810600c4060800d041e12a4080801302aa00a41e58ded0ef618143144029875a0dec1c680c3005202440558b5281872b8c56d830b17fe2b9a060c01302aa02fe10787d6817716f42e285d707960e345b2408380260554041407581ae0ab43da82ce802303fc05f8b1b01762b1c0ef801116ae17e41e6847d00e9004607f87fd167202ec56383b7002102fe05d80b5158d02ee34c83ad017e1f1465180c1163602ec71b40c1886203fc0398ced0f5a0f8205fc0ff08620d0c23e83cd017e2c6c0398ced0c120f8205fc0ff068611f41e685bd0d320eb40ea8e37128a1f5205dc0ff0b7a175c1e5838d16a502d60038052814b001c018404b876e08a201ec42701d6029c06a803c807f109c66081d307aa204201eca9d07260a0436a40158d3e1542003c007002a2452003c93f0096001c01e886f002a012c0918ab7011900f6025822f000d005600a8051041e09e40524015893a047c0258015000e33343648427007a393c49f8123028a2a74264863112d624b201ec04b002a047c24e8407000d005608f849d127e048c6f88015035e0c445cf4015893a047c7278521028a37c40258015016a083200ac93d002a12740918675127e00f42648a9d079a1814250835e807b00fc01e893f02462a7c0908067014b37c408f85210096083201ec03f0176047c24e8e4f006a02fc66689250d9224fc1ea80a5171a09f401e8248817f012c00340bb823e12740258035181e001c2138ccd06be0e94364840a807f02d401f893c816b127408f8407009625dc003403f893a047c23c86cf009637c401f820c809702d4025800c816b2ffc48a409d8aaa398a049c6d7016a21041e288450126212437586f3108e20ec1c68784812702d442083c5108a024c42586d708d620c405d88470df220ec377846708c60c1c24d85b5107e234417185ab013a20dc41c8843042e08f4146817a817736cc31f8271135e124c2da85590b31024e37086db0dce024a05ac0bb016a212a05dc0bb017e212406088470dee1bec422883b0be21bba060c0bf1092151c33688450dfa20ea05fc6ed0de2211c2a3884481771b5c05d88490dda1bd44238785107502ee05d80bf108a))) (q (q (ReplayFast.packedGroup 6 0x273a008c34d000e00c4004800b01a2182c06986090b7a048c2aa81cb0792029c1bd80d5011a2a7423c81150022004c5b68691017a342c63d4013875e012a008c34d16ca2d9c006c3b70179002e5df8dd9092617e401e40098016001c018800f001200440f2801701a20ae400681ef000a00ec0098acf15962b042e58319158e011424185ff0932043c4604013800e00c4004801103ca004a008c007006200440028abd0026001c018800f0022002c5858005157a00240db8c47003611f424c8b130d2a251c29d4009800e00c400780110012006400e80090032004458480070062003c3018277009e2c442838d83004e164c2c685ad003e2c4c36387fd0cc2171c3ae8b04804f002400880070062003c0278b110032180c5848507003e2c4c4b487fd0cc2171c1898b04803f001c0188eaf001d00660048011000e00c400280131579002615380070062002c0078019002e03440138005001a007c15c8acb158e002421b8ac28013172c00289f103fe155c003803109ce0d1419286330fc62b0400080090e8a1afc1a08ab8804f0064015401f800e00c40078019002e00340028aa28033002c00f80070062003c301820f00a2046460784df006a30bc3248a21003231e44418c29024601c43dd401f8016001c018800f0c06083c0278c4704ee205c24c8c2900d2048c0b487fd0a06014408c8c0f09be2eec6548289145628f451c8eb9142900763d68b0c8017017c005401b802207940f48b028017003400380310022001400580611579002e00580070062003c00b82b9000a249426f8035104a320c0b6809900360f1400e852f0ec2022c084804501da143a00ec00700620034002806113e1006e0038031001e0ae40b68825006a137c21b89250222303c0068017003e0014017859d0b1a31b4031859302fe15744f88a2d0352039c20b85108017001c018800f002e0ae400680110bfe127c35383cf0a2a0dec026800b181e137c0b683e88017001455e8b0d16222c142e5855703fe139c0054011803a0ae400e888300b600740088155000a006c5608ad11592013c0038031006e1224013800d034a0f5c18f8045008e014c0dc88de80a700141e28ac70ce6144c0594047804e001c0028ad10062003418f80451596013c56785c71132240c17380670b25009e0028acb15a2013c56785c713da27c430183cb04ee048c02a87fd158e0a2456185030cc21d942738c5f13bd006e0e1801d016a003413b801b0c061ff402d812901ba0ebc0138011008e1cf439f8c4b00a607a4593842301f5014e0aa82611b05006e00e801b003a014c0068603004e016c0088155009e034451a8a39166609dc1d780e903d2360c0e181fd008e1cf46258b97129e13da02dc01d0282017c006805b00620184032806b0af6314a035c00500222b0402f815507ae27c4032802d034a003402d803118a615dc08d81b9158e0e2405b883480cb017c006801d009e007c0aa81a500b60044002802f00c601941eb8067800a2b44565896907762b1a032c05f0055014e02d805280c700c400285930d662b04282876100c5017e753801c80b7055c00ec00f014900460088007003901361c383c6802301340ec804f00223a9c06883f105e10046008804d800a08cc026804f8ea2005a026c0051596055c0188acf009a311c30182771ae6140c5618ac709ce126456885c7063a0522026c005159e2b2c0ab8031057a055400681a507ae073418c85cb009a0d1c46e803b008901362ff81f511c501160068005000e025c017857b18a600bc003803100de0f1400b80d10912001c01880170572003400283c900c22b2c567804503de2af415f8387158501161a3810f116500be01783cc803f007c5b385cb16d900ee065803b006e034201dcc530b020a72017c0070062005c15c800d000a124c068802b158e2b2c56885e10cc20c7c01b802f0c86318c3c2896912060b441eb4037800e034c018402f936236c4464402b800e004c018401f8b9e17845b2401b82ae00c200bc00d000e00c4030800700620cc42ac8d65000a2b1c4f683a518aa2b2424180d3002e126434286cb048e1a3c0c280ef0b121aa41d088ad1581005e0038031000a315456480d305722b2c5638559066200340c98ad1063e178433089b111920d1c1738db10b1d004e030800c802300340ab8052801b003407c8a01140a001455f8157095200c458b80cf00222c741d7842300262b5c1a080330ae62c0458d80270906011c331873f07be03ec1af84c31645004e0028abf004a0ebc07c81570062220c5928b1b091204da008c0f9140228143598ce71985003607c8005157e2c5428280db001a2c740a08157006200440358dd880230cec07c400d855a03e40028abf075e108c4a2892b0e6a1efc56b8ed11602055c26f8bc900622c6c1ef803a800b001400b8011001a004c5904011802e004c101400d801a00443a886031bb20342008cced00e6003400b800516ba2c3c5728d55177e03f40a5801116d6035c018825103820c74156807505b60e7c256400d802e00140228431001a01cc676801318c231bc3d68b0f15ca2d8c0f387fd002209a4201825107c60dac00d803100ce2dac1df86610d2a25ea00dc251024e120c056807f016e21843a4885f078a1d9c1978862802f005c006801b000e0dba00dc01b000a2c8c00b80d1075a) (ReplayFast.packedGroup 5 0xf2c00740018026001c00580050ace001c0188061000e00c4074800f0006004c0008bff002e1ff41cc800d0016002458b8b2507021a442e983c30cc22b5c3d18019003a006c03b401d80660f1403e83f306b100661dc83cc802f001c018800b07b1004e00080070062003c62980130b4a3762009c001000e00c40078c530abe000c00b8057084e124c004801d005a168c0098473072600fc5c68015020a02dc00c401d800e00c46ec800e8033124c66182eb027d005e00380311826003a001c007006201840058b1a8003002c05a8b1b0016003405a8b230136154c58f83b1000e00c4007800115ae00940708eb11d2e02b46538b010e6a1ce425d80410f321d1c3b782d1162e0dec1ef8cc51009000600580b5163e2c8c006809b0aa60ec40038031001e000c3fd83ef0f22033c25d8cc3162e1a2413380011961000e05a800b164600341d88b1f000e00c406880e900422c042418a01140a003c004842300062c9424c801707be00a409c401785aa2f243b584cf014e035431b401384ea0a0414286150b21003600380310016002459080050141002e0038031001e00343fe800a801b001c018800f1b2a09dc2fc82071b560172005c0090016001c018800501a20034009801715862d04069800319c62d0a001c1cb000e00c434885c11cfe021c04e87d5022a000c61680c4802f034400982770032007400b8b56803b03443488009000a1eb4281801d159e2b2c15284e70cc201dc4f0863f13bd0076003803101a2122434886d70012072c176801716ca2b9c2e9866100ee1e8c00dc03300f6025200bc34d076e005a00cc0d100260eb402a8123000e09dc00283cd09322db45688a3b147a037414487ad0a062d9c27380210b7e2c4c462883d021d004e003803104ee00243d6822b0dae00245b48b55167e140c5b185c709ce19844ef878514ca3b2a006c0090016001c01886090c16144c0068e7900262cfc5aa8b6b16d22d8c1b584e70cc2270c3c28a651d65004e30586090b7a03440038031000a15541d68013069a00645678b6d01ba072c34880170ae20e5c3ed8c4d0cc90066002801915962b44563838109ce198434889c30d8e271200cc3b7069a0eb406e81cb002e2d9c5ac838109ce008414b82ff16261c740f0851f1389005e0038555017a00c2009c007006200145618b411686034c0e5809d0072004601183df06b100363058009001603440038031000a003459f8ac316822d0c0e580b9100d003600380310c16002400580d1000a0d340088acd159e2b442aa800c8023002400580d1000e00c430580d30c12144c002801116aa2dac5b48b630732198427388bf011e)) (q (ReplayFast.packedGroup 3 0xc55f800f0be22b2c3308e3b10261f044034009800600040028ac700162afc0038031001e0024249842718a6376460983690b461694568805715960e4c2398661063e123c00a83e700922692001c00500022b3c563800b157e00340038031001e000c565840d0ffa2b0a001c0050002001c018800f00162afc00680090022000c2b38059072a2b42008c38b1cb1000e2498e670079000600681cb000e00c40078003071a0002001c001000e00c400783510002001c018800f000617c42de800d0016004c05a8b230aa6005c06880e90d2200e40088cb0802f001c0188d71001d004e003803100161ada001c0070062) (ReplayFast.packedGroup 2 0x50016000455f800d000e00c40078ac70012159c1d6801109322b442ed869100062b2c3308e3b0a96204a001c0070062003c6e380028023001c0018031001e2ffc0008005158e001c018800b0012159c2418037157e003456885db0022010c0784011801a001c00580050012159c0008ac70062))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24569 : (runProg 6 (evenMask 217) (s24569,get4 s24569 0) p24569).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h8 h13 h21 h68 h71 h85 h98 h102 h103 h108 h111
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u72 := (R u8 Z353 8)
  have u77 := (R u13 Z618 13)
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u37 := Z1871
  have u101 := Z1872
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u13 (R u1 Z212 1) 13) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24569 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3861,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1173 u7 7),(R (R Z5982 u4 4) u68 68),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u111 Z2209 111),Z7773,(R u111 Z2209 111),(R u111 Z2209 111)⟩,Z2900⟩,⟨⟨Z484,Z5017,Z484,Z484⟩,⟨(R u91 Z1388 91),Z6462,(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2447,(R u121 Z3143 121)⟩,⟨⟨Z714,Z5368,Z714,Z714⟩,⟨(R u91 Z1580 91),(R (R Z6794 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2644,Z3290⟩,⟨⟨(R u91 Z973 91),Z5660,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1826,Z6986,Z1826,Z1826⟩,Z2788,Z3572⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4343,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z1228,(R (R (R Z6004 u4 4) u68 68) u108 108),Z1228,Z1228⟩,⟨(R u37 Z2281 37),(R Z7831 u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u91 Z548 91),Z5091,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1426 91),Z6618,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2476,Z3194⟩,⟨⟨(R u111 Z760 111),Z5412,(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1629,(R (R Z6826 u4 4) u68 68),Z1629,Z1629⟩,Z2660,Z3315⟩,⟨⟨Z1030,Z5730,Z1030,Z1030⟩,⟨(R u37 (R Z1888 u5 5) 37),Z7200,(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,Z2833,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6046,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2353,(R u121 Z2974 121)⟩,⟨⟨(R u13 Z628 13),Z5174,(R u13 Z628 13),(R u13 Z628 13)⟩,⟨Z1502,(R (R Z6720 u4 4) u68 68),Z1502,Z1502⟩,Z2559,Z3211⟩,⟨⟨(R Z825 u72 72),Z5459,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1653,(R (R Z6854 u4 4) u68 68),Z1653,Z1653⟩,Z2684,Z3394⟩,⟨⟨(R u21 Z1100 21),Z5779,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u8 Z2030 8),Z7453,(R u8 Z2030 8),(R u8 Z2030 8)⟩,Z2861,Z3743⟩⟩,⟨⟨⟨(R u8 Z367 8),Z4984,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1354,Z6320,Z1354,Z1354⟩,(R u111 Z2409 111),Z3069⟩,⟨⟨Z682,Z5321,Z682,Z682⟩,⟨Z1534,(R (R Z6758 u4 4) u68 68),Z1534,Z1534⟩,(R u98 Z2587 98),Z3269⟩,⟨⟨Z909,Z5499,Z909,Z909⟩,⟨Z1765,(R (R Z6873 u4 4) u68 68),Z1765,Z1765⟩,(R u101 Z2740 101),Z3488⟩,⟨⟨Z1132,Z5864,Z1132,Z1132⟩,⟨Z2121,Z7487,Z2121,Z2121⟩,Z2877,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z1193 71),(R (R Z5986 u4 4) u68 68),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨Z2226,Z7785,Z2226,Z2226⟩,Z2904⟩,⟨⟨Z496,Z5038,Z496,Z496⟩,⟨(R u91 Z1393 91),Z6498,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2451,Z3158⟩,⟨⟨(R Z718 u77 77),Z5372,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R u91 Z1590 91),(R (R (R Z6799 u4 4) u68 68) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2648,Z3295⟩,⟨⟨Z985,Z5691,Z985,Z985⟩,⟨(R u98 Z1847 98),Z7001,(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2797,Z3598⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4911,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1236,(R (R Z6008 u4 4) u68 68),Z1236,Z1236⟩,(R u101 Z2307 101),(R u121 Z2938 121)⟩,⟨⟨(R u91 Z558 91),Z5123,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z6626,(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2488,Z3199⟩,⟨⟨(R u8 Z782 8),Z5427,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1635,(R (R Z6831 u4 4) u68 68),Z1635,Z1635⟩,Z2664,Z3321⟩,⟨⟨(R Z1040 u68 68),Z5741,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u37 Z1908 37),Z7269,(R u37 Z1908 37),(R u37 Z1908 37)⟩,Z2841,Z3665⟩⟩,⟨⟨⟨Z290,Z4950,Z290,Z290⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6070,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2359,(R u121 Z2978 121)⟩,⟨⟨(R u13 (R Z643 u5 5) 13),Z5187,(R u13 (R Z643 u5 5) 13),(R u13 (R Z643 u5 5) 13)⟩,⟨Z1506,(R (R Z6725 u4 4) u68 68),Z1506,Z1506⟩,Z2571,(R u111 Z3240 111)⟩,⟨⟨Z830,Z5463,Z830,Z830⟩,⟨Z1657,(R (R Z6859 u4 4) u68 68),Z1657,Z1657⟩,Z2692,Z3418⟩,⟨⟨(R u21 Z1104 21),Z5783,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7460,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,Z2865,Z3756⟩⟩,⟨⟨⟨(R u8 (R (R Z374 u4 4) u7 7) 8),Z4998,(R u8 (R (R Z374 u4 4) u7 7) 8),(R u8 (R (R Z374 u4 4) u7 7) 8)⟩,⟨Z1358,Z6348,Z1358,Z1358⟩,(R u111 Z2415 111),(R Z3099 u108 108)⟩,⟨⟨Z686,Z5329,Z686,Z686⟩,⟨Z1543,(R (R Z6763 u4 4) u68 68),Z1543,Z1543⟩,Z2606,Z3274⟩,⟨⟨Z931,Z5540,Z931,Z931⟩,⟨Z1786,(R (R Z6881 u4 4) u68 68),Z1786,Z1786⟩,Z2765,Z3496⟩,⟨⟨Z1136,Z5872,Z1136,Z1136⟩,⟨Z2150,Z7536,Z2150,Z2150⟩,Z2886,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3883,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u8 Z1204 8),(R (R Z5994 u4 4) u68 68),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2235,(R Z7802 u108 108),Z2235,Z2235⟩,Z2908⟩,⟨⟨Z507,Z5053,Z507,Z507⟩,⟨(R u27 Z1400 27),Z6570,(R u27 Z1400 27),(R u27 Z1400 27)⟩,Z2455,Z3172⟩,⟨⟨(R Z722 u77 77),Z5379,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u91 Z1597 91),(R (R Z6804 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2652,Z3304⟩,⟨⟨Z1002,Z5705,Z1002,Z1002⟩,⟨(R u37 Z1873 37),Z7013,(R u37 Z1873 37),(R u37 Z1873 37)⟩,(R Z2804 u102 102),Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4921,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1245,(R (R Z6020 u4 4) u68 68),Z1245,Z1245⟩,Z2329,(R u121 Z2942 121)⟩,⟨⟨(R Z590 u4 4),Z5140,(R Z590 u4 4),(R Z590 u4 4)⟩,⟨(R u21 (R u13 Z1467 13) 21),Z6670,(R u21 (R u13 Z1467 13) 21),(R u21 (R u13 Z1467 13) 21)⟩,(R u121 Z2519 121),Z3203⟩,⟨⟨(R u8 Z794 8),Z5440,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨Z1644,(R (R Z6836 u4 4) u68 68),Z1644,Z1644⟩,Z2668,Z3327⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5747,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1915 37),Z7405,(R u37 Z1915 37),(R u37 Z1915 37)⟩,Z2850,Z3689⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z4957,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1324,Z6090,Z1324,Z1324⟩,Z2367,(R u121 Z2982 121)⟩,⟨⟨(R u13 Z674 13),Z5264,(R u13 Z674 13),(R u13 Z674 13)⟩,⟨Z1512,(R (R Z6730 u4 4) u68 68),Z1512,Z1512⟩,Z2578,(R u111 Z3251 111)⟩,⟨⟨(R u65 Z872 65),Z5478,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R Z6863 u4 4) u68 68) u108 108),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2700,Z3443⟩,⟨⟨Z1108,Z5847,Z1108,Z1108⟩,⟨(R u57 Z2067 57),Z7466,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2869,Z3795⟩⟩,⟨⟨⟨(R u1 Z415 1),Z5005,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1379 91),Z6370,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u111 Z2427 111),(R Z3103 u108 108)⟩,⟨⟨Z690,Z5341,Z690,Z690⟩,⟨Z1549,(R (R Z6784 u4 4) u68 68),Z1549,Z1549⟩,Z2623,Z3278⟩,⟨⟨Z935,Z5596,Z935,Z935⟩,⟨Z1800,Z6937,Z1800,Z1800⟩,Z2777,Z3519⟩,⟨⟨Z1140,(R (R Z5956 u4 4) u68 68),Z1140,Z1140⟩,⟨Z2162,Z7634,Z2162,Z2162⟩,Z2891,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4063,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u8 Z1218 8),(R (R Z5998 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2245,Z7813,Z2245,Z2245⟩,(R u121 Z2930 121)⟩,⟨⟨Z511,Z5084,Z511,Z511⟩,⟨(R u91 Z1422 91),Z6590,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u111 Z2469 111),Z3178⟩,⟨⟨(R u13 Z727 13),Z5404,(R u13 Z727 13),(R u13 Z727 13)⟩,⟨Z1620,(R (R Z6821 u4 4) u68 68),Z1620,Z1620⟩,Z2656,Z3311⟩,⟨⟨Z1019,Z5715,Z1019,Z1019⟩,⟨(R u37 Z1880 37),Z7033,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2824,Z3642⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4939,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1252 u72 72),(R (R Z6024 u4 4) u68 68),(R Z1252 u72 72),(R Z1252 u72 72)⟩,Z2348,(R u57 Z2947 57)⟩,⟨⟨(R (R Z615 u68 68) u108 108),Z5144,(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R (R Z1498 u77 77) u85 85),(R (R Z6714 u4 4) u68 68),(R (R Z1498 u77 77) u85 85),(R (R Z1498 u77 77) u85 85)⟩,(R Z2537 u97 97),Z3207⟩,⟨⟨Z807,Z5450,Z807,Z807⟩,⟨Z1649,(R (R (R Z6849 u4 4) u68 68) u108 108),Z1649,Z1649⟩,Z2677,Z3375⟩,⟨⟨(R u21 Z1096 21),Z5751,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z2011,Z7438,Z2011,Z2011⟩,(R Z2857 u103 103),Z3696⟩⟩,⟨⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),Z4964,(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨Z1347,Z6210,Z1347,Z1347⟩,(R Z2376 u102 102),(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u13 Z678 13),Z5314,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨Z1518,(R (R Z6753 u4 4) u68 68),Z1518,Z1518⟩,(R u98 Z2583 98),Z3265⟩,⟨⟨Z898,Z5494,Z898,Z898⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R (R Z6868 u4 4) u68 68) u108 108),(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,(R u101 Z2729 101),Z3449⟩,⟨⟨Z1112,Z5853,Z1112,Z1112⟩,⟨(R u121 Z2100 121),Z7476,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2873,Z3813⟩⟩,⟨⟨⟨(R Z455 u77 77),Z5010,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1383 91),Z6390,(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u111 (R Z2433 u103 103) 111),(R u121 Z3132 121)⟩,⟨⟨Z710,Z5361,Z710,Z710⟩,⟨(R u27 Z1560 27),(R (R Z6789 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2632,Z3282⟩,⟨⟨(R u27 Z953 27),Z5647,(R u27 Z953 27),(R u27 Z953 27)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6944,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,Z2781,Z3525⟩,⟨⟨(R Z1145 u85 85),(R (R Z5971 u4 4) u68 68),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2172,Z7665,Z2172,Z2172⟩,Z2895,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3862,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1180 71),(R (R Z5983 u4 4) u68 68),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u111 Z2214 111),Z7774,(R u111 Z2214 111),(R u111 Z2214 111)⟩,Z2901⟩,⟨⟨Z485,Z5018,Z485,Z485⟩,⟨(R u91 Z1389 91),Z6472,(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2448,(R u121 Z3144 121)⟩,⟨⟨Z715,Z5369,Z715,Z715⟩,⟨(R u91 Z1584 91),(R (R Z6795 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2645,Z3291⟩,⟨⟨(R u91 Z977 91),Z5661,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1835,Z6989,Z1835,Z1835⟩,Z2790,Z3574⟩⟩,⟨⟨⟨Z35,Z4539,Z35,Z35⟩,⟨Z1229,(R (R Z6005 u4 4) u68 68),Z1229,Z1229⟩,⟨(R u37 (R u13 Z2285 13) 37),Z7841,(R u37 (R u13 Z2285 13) 37),(R u37 (R u13 Z2285 13) 37)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u91 Z550 91),Z5098,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1427 91),Z6620,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2477,Z3195⟩,⟨⟨(R u111 (R u71 Z768 71) 111),Z5413,(R u111 (R u71 Z768 71) 111),(R u111 (R u71 Z768 71) 111)⟩,⟨Z1630,(R (R Z6827 u4 4) u68 68),Z1630,Z1630⟩,Z2661,Z3316⟩,⟨⟨Z1033,Z5734,Z1033,Z1033⟩,⟨(R u101 Z1901 101),Z7207,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2834,Z3656⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4947,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6054,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2354,(R u121 Z2975 121)⟩,⟨⟨(R u13 (R Z639 u5 5) 13),Z5175,(R u13 (R Z639 u5 5) 13),(R u13 (R Z639 u5 5) 13)⟩,⟨Z1503,(R (R Z6722 u4 4) u68 68),Z1503,Z1503⟩,(R Z2565 u34 34),Z3213⟩,⟨⟨(R Z827 u72 72),Z5460,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1654,(R (R Z6855 u4 4) u68 68),Z1654,Z1654⟩,Z2686,Z3412⟩,⟨⟨(R u21 Z1101 21),Z5780,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2032,Z7455,Z2032,Z2032⟩,Z2862,Z3746⟩⟩,⟨⟨⟨(R u8 Z368 8),Z4987,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1355,Z6325,Z1355,Z1355⟩,(R u111 Z2411 111),Z3074⟩,⟨⟨Z683,Z5323,Z683,Z683⟩,⟨Z1539,(R (R Z6760 u4 4) u68 68),Z1539,Z1539⟩,Z2589,Z3270⟩,⟨⟨Z922,Z5500,Z922,Z922⟩,⟨Z1770,(R (R Z6878 u4 4) u68 68),Z1770,Z1770⟩,(R Z2748 u85 85),Z3489⟩,⟨⟨Z1133,Z5869,Z1133,Z1133⟩,⟨Z2129,Z7503,Z2129,Z2129⟩,Z2878,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3875,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z1194 71),(R (R Z5987 u4 4) u68 68),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨Z2229,Z7786,Z2229,Z2229⟩,Z2905⟩,⟨⟨Z498,Z5039,Z498,Z498⟩,⟨Z1394,Z6510,Z1394,Z1394⟩,Z2452,Z3160⟩,⟨⟨(R Z719 u77 77),Z5376,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R u91 Z1591 91),(R (R Z6800 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2649,Z3298⟩,⟨⟨Z990,Z5696,Z990,Z990⟩,⟨Z1850,Z7003,Z1850,Z1850⟩,(R Z2800 u102 102),Z3599⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4912,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1238,(R (R Z6014 u4 4) u68 68),Z1238,Z1238⟩,(R u101 Z2310 101),(R u121 Z2939 121)⟩,⟨⟨Z565,Z5127,Z565,Z565⟩,⟨Z1446,Z6628,Z1446,Z1446⟩,(R u57 Z2490 57),Z3200⟩,⟨⟨Z783,Z5431,Z783,Z783⟩,⟨Z1641,(R (R (R Z6832 u4 4) u68 68) u108 108),Z1641,Z1641⟩,Z2665,Z3323⟩,⟨⟨(R Z1041 u68 68),Z5743,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u37 Z1909 37),Z7270,(R u37 Z1909 37),(R u37 Z1909 37)⟩,Z2843,Z3666⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4951,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1307,Z6072,Z1307,Z1307⟩,Z2361,(R u121 Z2979 121)⟩,⟨⟨Z671,Z5189,Z671,Z671⟩,⟨Z1507,(R (R Z6727 u4 4) u68 68),Z1507,Z1507⟩,(R u98 Z2573 98),(R u111 Z3245 111)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z5468,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1658,(R (R Z6860 u4 4) u68 68),Z1658,Z1658⟩,Z2693,Z3420⟩,⟨⟨(R u21 Z1105 21),Z5786,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z7462,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,Z2866,Z3765⟩⟩,⟨⟨⟨Z406,Z5000,Z406,Z406⟩,⟨(R u27 Z1363 27),Z6354,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u111 Z2418 111),Z3100⟩,⟨⟨Z687,Z5336,Z687,Z687⟩,⟨Z1546,(R (R Z6779 u4 4) u68 68),Z1546,Z1546⟩,Z2613,Z3275⟩,⟨⟨Z932,Z5587,Z932,Z932⟩,⟨Z1787,(R (R Z6882 u4 4) u68 68),Z1787,Z1787⟩,Z2774,Z3510⟩,⟨⟨Z1137,(R (R Z5953 u4 4) u68 68),Z1137,Z1137⟩,⟨(R u98 Z2152 98),Z7543,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z2887,Z3825⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3888,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u8 Z1207 8),(R (R Z5995 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2236,Z7805,Z2236,Z2236⟩,Z2909⟩,⟨⟨Z508,Z5073,Z508,Z508⟩,⟨(R u27 Z1401 27),Z6572,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u111 Z2463 111),Z3173⟩,⟨⟨Z723,Z5380,Z723,Z723⟩,⟨(R u91 Z1598 91),(R (R Z6805 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,Z2653,Z3305⟩,⟨⟨Z1004,Z5707,Z1004,Z1004⟩,⟨(R u37 Z1875 37),Z7014,(R u37 Z1875 37),(R u37 Z1875 37)⟩,(R Z2805 u102 102),Z3614⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4935,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1248 u72 72),(R (R Z6021 u4 4) u68 68),(R Z1248 u72 72),(R Z1248 u72 72)⟩,Z2332,(R u121 Z2943 121)⟩,⟨⟨Z592,Z5141,Z592,Z592⟩,⟨(R (R Z1494 u77 77) u85 85),Z6690,(R (R Z1494 u77 77) u85 85),(R (R Z1494 u77 77) u85 85)⟩,(R u121 Z2523 121),Z3204⟩,⟨⟨(R u8 Z795 8),Z5441,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1646,(R (R Z6837 u4 4) u68 68),Z1646,Z1646⟩,Z2674,Z3341⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5748,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1959 37),Z7426,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2853 u103 103),Z3690⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4959,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1327,Z6094,Z1327,Z1327⟩,Z2368,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u13 Z675 13),Z5266,(R u13 Z675 13),(R u13 Z675 13)⟩,⟨Z1513,(R (R Z6749 u4 4) u68 68),Z1513,Z1513⟩,(R u98 Z2579 98),(R u111 Z3257 111)⟩,⟨⟨(R Z878 u85 85),Z5488,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u98 Z1752 98),(R (R (R Z6865 u4 4) u68 68) u108 108),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u37 Z2703 37),Z3445⟩,⟨⟨Z1109,Z5848,Z1109,Z1109⟩,⟨(R u57 Z2076 57),Z7467,(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2870,Z3799⟩⟩,⟨⟨⟨(R u13 (R u1 Z417 1) 13),Z5007,(R u13 (R u1 Z417 1) 13),(R u13 (R u1 Z417 1) 13)⟩,⟨(R u91 Z1380 91),Z6372,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u111 (R Z2429 u103 103) 111),(R u57 Z3106 57)⟩,⟨⟨Z691,Z5348,Z691,Z691⟩,⟨Z1551,(R (R Z6785 u4 4) u68 68),Z1551,Z1551⟩,Z2626,Z3279⟩,⟨⟨(R u27 Z941 27),Z5601,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6938,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,Z2778,Z3521⟩,⟨⟨Z1141,(R (R Z5962 u4 4) u68 68),Z1141,Z1141⟩,⟨(R u98 Z2163 98),Z7652,(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z2892,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4131,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u8 Z1220 8),(R (R Z5999 u4 4) u68 68),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2248,Z7815,Z2248,Z2248⟩,(R u121 Z2931 121)⟩,⟨⟨(R u27 Z518 27),Z5085,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),Z6592,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u111 Z2470 111),Z3181⟩,⟨⟨(R u71 Z755 71),Z5405,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1621,(R (R (R Z6822 u4 4) u68 68) u108 108),Z1621,Z1621⟩,Z2657,Z3312⟩,⟨⟨Z1022,Z5721,Z1022,Z1022⟩,⟨(R u37 Z1882 37),Z7035,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2827,Z3644⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4941,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1253 u72 72),(R (R Z6026 u4 4) u68 68),(R Z1253 u72 72),(R Z1253 u72 72)⟩,Z2350,(R u57 Z2949 57)⟩,⟨⟨(R (R Z616 u68 68) u108 108),Z5146,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R Z6716 u4 4) u68 68),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,Z2541,Z3208⟩,⟨⟨Z816,Z5452,Z816,Z816⟩,⟨Z1650,(R (R Z6850 u4 4) u68 68),Z1650,Z1650⟩,Z2678,Z3376⟩,⟨⟨(R u21 Z1097 21),Z5752,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u8 Z2020 8),Z7441,(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R Z2858 u103 103),Z3716⟩⟩,⟨⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),Z4965,(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨Z1350,Z6304,Z1350,Z1350⟩,(R Z2377 u102 102),(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u13 Z679 13),Z5315,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1521,(R (R Z6755 u4 4) u68 68),Z1521,Z1521⟩,(R u98 Z2584 98),Z3266⟩,⟨⟨Z904,Z5496,Z904,Z904⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R Z6870 u4 4) u68 68),(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,(R u101 Z2732 101),Z3469⟩,⟨⟨Z1113,Z5854,Z1113,Z1113⟩,⟨(R u121 Z2106 121),Z7477,(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2874,Z3814⟩⟩,⟨⟨⟨Z480,Z5014,Z480,Z480⟩,⟨(R u91 Z1384 91),Z6394,(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u111 (R Z2434 u103 103) 111),(R u121 Z3136 121)⟩,⟨⟨Z711,Z5363,Z711,Z711⟩,⟨(R u27 Z1564 27),(R (R Z6790 u4 4) u68 68),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2636,Z3283⟩,⟨⟨(R u27 Z954 27),Z5650,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1818,Z6956,Z1818,Z1818⟩,Z2783,Z3539⟩,⟨⟨(R Z1146 u85 85),(R (R Z5972 u4 4) u68 68),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2179,Z7702,Z2179,Z2179⟩,Z2897,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3866,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1182 71),(R (R Z5984 u4 4) u68 68),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R Z2220 u108 108),Z7775,(R Z2220 u108 108),(R Z2220 u108 108)⟩,Z2902⟩,⟨⟨Z486,Z5025,Z486,Z486⟩,⟨(R u91 Z1390 91),Z6478,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2449,(R u121 Z3149 121)⟩,⟨⟨Z716,Z5370,Z716,Z716⟩,⟨(R u91 Z1585 91),(R (R Z6797 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2646,Z3292⟩,⟨⟨(R u91 Z980 91),Z5662,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R Z1841 u4 4) u34 34),Z6990,(R (R Z1841 u4 4) u34 34),(R (R Z1841 u4 4) u34 34)⟩,Z2792,Z3575⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4908,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1231,(R (R Z6006 u4 4) u68 68),Z1231,Z1231⟩,⟨(R u37 (R u13 Z2294 13) 37),Z7852,(R u37 (R u13 Z2294 13) 37),(R u37 (R u13 Z2294 13) 37)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u91 Z554 91),Z5115,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1428 91),Z6622,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2481,Z3196⟩,⟨⟨(R u111 (R u71 Z770 71) 111),Z5415,(R u111 (R u71 Z770 71) 111),(R u111 (R u71 Z770 71) 111)⟩,⟨Z1631,(R (R Z6828 u4 4) u68 68),Z1631,Z1631⟩,Z2662,Z3317⟩,⟨⟨(R Z1038 u68 68),Z5735,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z7229,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,Z2836,Z3661⟩⟩,⟨⟨⟨Z247,Z4948,Z247,Z247⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6058,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2355,(R u121 Z2976 121)⟩,⟨⟨(R u13 (R Z640 u5 5) 13),Z5183,(R u13 (R Z640 u5 5) 13),(R u13 (R Z640 u5 5) 13)⟩,⟨Z1504,(R (R Z6723 u4 4) u68 68),Z1504,Z1504⟩,Z2568,Z3220⟩,⟨⟨(R Z828 u72 72),Z5461,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1655,(R (R (R Z6856 u4 4) u68 68) u108 108),Z1655,Z1655⟩,Z2689,Z3413⟩,⟨⟨(R u21 Z1102 21),Z5781,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2054,Z7458,Z2054,Z2054⟩,Z2863,Z3747⟩⟩,⟨⟨⟨(R u8 Z369 8),Z4991,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1356,Z6338,Z1356,Z1356⟩,(R u111 Z2412 111),Z3076⟩,⟨⟨Z684,Z5324,Z684,Z684⟩,⟨Z1540,(R (R Z6761 u4 4) u68 68),Z1540,Z1540⟩,Z2594,Z3271⟩,⟨⟨Z927,Z5501,Z927,Z927⟩,⟨Z1773,(R (R Z6879 u4 4) u68 68),Z1773,Z1773⟩,Z2753,Z3491⟩,⟨⟨Z1134,Z5870,Z1134,Z1134⟩,⟨Z2130,Z7504,Z2130,Z2130⟩,Z2879,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3880,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1196 u85 85),(R (R Z5988 u4 4) u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2230,Z7794,Z2230,Z2230⟩,Z2906⟩,⟨⟨Z504,Z5047,Z504,Z504⟩,⟨(R u27 Z1398 27),Z6512,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2453,Z3166⟩,⟨⟨(R Z720 u77 77),Z5377,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u91 Z1592 91),(R (R Z6802 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2650,Z3299⟩,⟨⟨Z993,Z5700,Z993,Z993⟩,⟨(R u98 Z1856 98),Z7006,(R u98 Z1856 98),(R u98 Z1856 98)⟩,(R Z2802 u102 102),Z3601⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4914,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1240,(R (R Z6016 u4 4) u68 68),Z1240,Z1240⟩,(R u111 (R u101 Z2313 101) 111),(R u121 Z2940 121)⟩,⟨⟨Z578,Z5131,Z578,Z578⟩,⟨(R u21 (R u13 Z1455 13) 21),Z6666,(R u21 (R u13 Z1455 13) 21),(R u21 (R u13 Z1455 13) 21)⟩,Z2511,Z3201⟩,⟨⟨(R u8 Z785 8),Z5432,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1642,(R (R Z6833 u4 4) u68 68),Z1642,Z1642⟩,Z2666,Z3325⟩,⟨⟨(R u21 Z1047 21),Z5744,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨(R u37 Z1913 37),Z7271,(R u37 Z1913 37),(R u37 Z1913 37)⟩,Z2845,Z3668⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4955,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1319,Z6078,Z1319,Z1319⟩,Z2362,(R u121 Z2980 121)⟩,⟨⟨(R u13 Z672 13),Z5204,(R u13 Z672 13),(R u13 Z672 13)⟩,⟨Z1508,(R (R Z6728 u4 4) u68 68),Z1508,Z1508⟩,Z2574,Z3246⟩,⟨⟨(R u65 Z859 65),Z5474,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6861 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2695,Z3434⟩,⟨⟨Z1106,Z5838,Z1106,Z1106⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7464,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z2867,Z3775⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5003,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u27 Z1377 27),Z6358,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u111 Z2421 111),(R Z3101 u108 108)⟩,⟨⟨Z688,Z5337,Z688,Z688⟩,⟨Z1547,(R (R Z6781 u4 4) u68 68),Z1547,Z1547⟩,Z2616,Z3276⟩,⟨⟨Z933,Z5591,Z933,Z933⟩,⟨Z1788,(R (R Z6883 u4 4) u68 68),Z1788,Z1788⟩,Z2775,Z3512⟩,⟨⟨Z1138,(R (R Z5954 u4 4) u68 68),Z1138,Z1138⟩,⟨(R u98 Z2160 98),Z7554,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z2888,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3890,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1209 8),(R (R Z5996 u4 4) u68 68),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2239,Z7806,Z2239,Z2239⟩,Z2911⟩,⟨⟨Z509,Z5077,Z509,Z509⟩,⟨(R u27 Z1403 27),Z6578,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u111 Z2464 111),Z3174⟩,⟨⟨Z724,Z5401,Z724,Z724⟩,⟨Z1606,(R (R Z6818 u4 4) u68 68),Z1606,Z1606⟩,Z2654,Z3307⟩,⟨⟨(R Z1014 u4 4),Z5712,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1876 37),Z7015,(R u37 Z1876 37),(R u37 Z1876 37)⟩,Z2806,Z3616⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4937,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1250 u72 72),(R (R Z6022 u4 4) u68 68),(R Z1250 u72 72),(R Z1250 u72 72)⟩,Z2333,(R u121 Z2944 121)⟩,⟨⟨Z603,Z5142,Z603,Z603⟩,⟨(R Z1495 u85 85),Z6698,(R Z1495 u85 85),(R Z1495 u85 85)⟩,(R u121 Z2525 121),Z3205⟩,⟨⟨(R u8 Z797 8),Z5442,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1647,(R (R Z6838 u4 4) u68 68),Z1647,Z1647⟩,Z2675,Z3372⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5749,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1961 37),Z7435,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2855 u103 103),Z3691⟩⟩,⟨⟨⟨(R u71 Z343 71),Z4962,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1344,Z6190,Z1344,Z1344⟩,Z2371,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u13 Z676 13),Z5272,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨Z1514,(R (R Z6750 u4 4) u68 68),Z1514,Z1514⟩,Z2580,Z3259⟩,⟨⟨Z883,Z5490,Z883,Z883⟩,⟨(R u98 Z1754 98),(R (R (R Z6866 u4 4) u68 68) u108 108),(R u98 Z1754 98),(R u98 Z1754 98)⟩,(R u37 (R u21 Z2710 21) 37),Z3446⟩,⟨⟨Z1110,Z5850,Z1110,Z1110⟩,⟨(R u121 Z2093 121),(R Z7471 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2871,Z3810⟩⟩,⟨⟨⟨(R u65 Z441 65),Z5008,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1381 91),(R Z6374 u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u111 (R Z2430 u103 103) 111),(R u57 Z3111 57)⟩,⟨⟨Z708,Z5352,Z708,Z708⟩,⟨Z1552,(R (R (R Z6786 u4 4) u68 68) u108 108),Z1552,Z1552⟩,Z2627,Z3280⟩,⟨⟨(R u27 Z945 27),Z5636,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6940,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,Z2779,Z3522⟩,⟨⟨(R Z1142 u85 85),(R (R Z5969 u4 4) u68 68),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2166 u108 108),Z7654,(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2893,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4195,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u8 Z1221 8),(R (R Z6000 u4 4) u68 68),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2249,Z7816,Z2249,Z2249⟩,(R u121 Z2932 121)⟩,⟨⟨(R u27 Z531 27),Z5089,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1424 91),Z6606,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u111 Z2471 111),Z3187⟩,⟨⟨(R u71 Z758 71),Z5408,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1622,(R (R Z6823 u4 4) u68 68),Z1622,Z1622⟩,Z2658,Z3313⟩,⟨⟨Z1026,Z5728,Z1026,Z1026⟩,⟨(R u37 Z1883 37),Z7193,(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2829,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4942,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6028 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2351,(R u57 Z2951 57)⟩,⟨⟨(R (R Z617 u68 68) u108 108),Z5152,(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1500,(R (R Z6717 u4 4) u68 68),Z1500,Z1500⟩,Z2548,Z3209⟩,⟨⟨Z819,Z5457,Z819,Z819⟩,⟨Z1651,(R (R Z6852 u4 4) u68 68),Z1651,Z1651⟩,Z2681,Z3378⟩,⟨⟨(R u21 Z1098 21),Z5774,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u8 Z2021 8),Z7442,(R u8 Z2021 8),(R u8 Z2021 8)⟩,Z2859,Z3727⟩⟩,⟨⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),Z4967,(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨Z1351,Z6306,Z1351,Z1351⟩,(R Z2379 u102 102),(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u13 Z680 13),Z5316,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1524,(R (R Z6756 u4 4) u68 68),Z1524,Z1524⟩,Z2585,Z3267⟩,⟨⟨Z906,Z5497,Z906,Z906⟩,⟨(R u98 (R Z1762 u97 97) 98),(R (R Z6871 u4 4) u68 68),(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u101 Z2734 101),Z3472⟩,⟨⟨Z1114,Z5857,Z1114,Z1114⟩,⟨(R Z2112 u97 97),Z7478,(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2875,Z3816⟩⟩,⟨⟨⟨Z481,Z5015,Z481,Z481⟩,⟨(R u91 Z1385 91),Z6398,(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2435,(R u121 Z3137 121)⟩,⟨⟨Z712,Z5365,Z712,Z712⟩,⟨(R u27 Z1566 27),(R (R Z6791 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2641,Z3284⟩,⟨⟨(R u91 Z967 91),Z5656,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1823,Z6974,Z1823,Z1823⟩,Z2784,Z3546⟩,⟨⟨Z1148,(R (R Z5974 u4 4) u68 68),Z1148,Z1148⟩,⟨(R Z2193 u47 47),Z7703,(R Z2193 u47 47),(R Z2193 u47 47)⟩,Z2898,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3868,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1184 71),(R (R Z5985 u4 4) u68 68),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨Z2224,Z7784,Z2224,Z2224⟩,Z2903⟩,⟨⟨Z492,Z5037,Z492,Z492⟩,⟨(R u91 Z1391 91),Z6482,(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2450,(R u121 Z3150 121)⟩,⟨⟨Z717,Z5371,Z717,Z717⟩,⟨(R u91 Z1586 91),(R (R Z6798 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2647,Z3294⟩,⟨⟨(R u91 Z982 91),Z5678,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u98 Z1845 98),Z6991,(R u98 Z1845 98),(R u98 Z1845 98)⟩,Z2794,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4910,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1234,(R (R Z6007 u4 4) u68 68),Z1234,Z1234⟩,(R u111 (R u101 Z2304 101) 111),(R u121 Z2937 121)⟩,⟨⟨(R u91 Z557 91),Z5116,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z6624,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R Z2487 u108 108),Z3198⟩,⟨⟨Z777,Z5417,Z777,Z777⟩,⟨Z1632,(R (R Z6830 u4 4) u68 68),Z1632,Z1632⟩,Z2663,Z3319⟩,⟨⟨(R Z1039 u68 68),Z5736,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u37 Z1907 37),Z7257,(R u37 Z1907 37),(R u37 Z1907 37)⟩,Z2839,Z3663⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4949,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6066,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2356,(R u121 Z2977 121)⟩,⟨⟨(R u13 (R Z642 u5 5) 13),Z5184,(R u13 (R Z642 u5 5) 13),(R u13 (R Z642 u5 5) 13)⟩,⟨Z1505,(R (R (R Z6724 u4 4) u68 68) u108 108),Z1505,Z1505⟩,(R u98 Z2570 98),(R Z3234 u47 47)⟩,⟨⟨(R Z829 u72 72),Z5462,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1656,(R (R Z6857 u4 4) u68 68),Z1656,Z1656⟩,Z2690,Z3415⟩,⟨⟨(R u21 Z1103 21),Z5782,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R (R Z2058 u102 102) u103 103),Z7459,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,Z2864,Z3749⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4995,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1357,Z6346,Z1357,Z1357⟩,(R u111 Z2414 111),Z3096⟩,⟨⟨Z685,Z5326,Z685,Z685⟩,⟨Z1542,(R (R Z6762 u4 4) u68 68),Z1542,Z1542⟩,Z2600,Z3273⟩,⟨⟨Z930,Z5530,Z930,Z930⟩,⟨Z1782,(R (R Z6880 u4 4) u68 68),Z1782,Z1782⟩,Z2754,Z3495⟩,⟨⟨Z1135,Z5871,Z1135,Z1135⟩,⟨(R u98 Z2148 98),Z7513,(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2884,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1201,(R (R Z5993 u4 4) u68 68),Z1201,Z1201⟩,⟨Z2234,Z7795,Z2234,Z2234⟩,Z2907⟩,⟨⟨Z506,Z5051,Z506,Z506⟩,⟨(R u27 Z1399 27),Z6526,(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2454,Z3169⟩,⟨⟨(R Z721 u77 77),Z5378,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u91 Z1596 91),(R (R Z6803 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2651,Z3303⟩,⟨⟨Z1000,Z5703,Z1000,Z1000⟩,⟨(R (R Z1869 u68 68) u108 108),Z7010,(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,(R Z2803 u102 102),Z3602⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4917,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1242,(R (R Z6018 u4 4) u68 68),Z1242,Z1242⟩,(R u111 (R u101 Z2316 101) 111),(R u121 Z2941 121)⟩,⟨⟨Z581,Z5138,Z581,Z581⟩,⟨(R u21 (R u13 Z1461 13) 21),Z6668,(R u21 (R u13 Z1461 13) 21),(R u21 (R u13 Z1461 13) 21)⟩,(R u121 Z2516 121),Z3202⟩,⟨⟨(R u8 Z786 8),Z5436,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1643,(R (R Z6835 u4 4) u68 68),Z1643,Z1643⟩,Z2667,Z3326⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5745,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1914 37),Z7403,(R u37 Z1914 37),(R u37 Z1914 37)⟩,Z2847,Z3670⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z4956,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1321,Z6086,Z1321,Z1321⟩,Z2365,(R u121 Z2981 121)⟩,⟨⟨(R u13 Z673 13),Z5256,(R u13 Z673 13),(R u13 Z673 13)⟩,⟨Z1511,(R (R Z6729 u4 4) u68 68),Z1511,Z1511⟩,(R u98 Z2577 98),(R u111 Z3247 111)⟩,⟨⟨(R u65 Z866 65),Z5476,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z6862 u4 4) u68 68),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2696,Z3441⟩,⟨⟨Z1107,Z5844,Z1107,Z1107⟩,⟨(R (R Z2062 u72 72) u103 103),Z7465,(R (R Z2062 u72 72) u103 103),(R (R Z2062 u72 72) u103 103)⟩,Z2868,Z3784⟩⟩,⟨⟨⟨(R u13 (R u1 Z411 1) 13),Z5004,(R u13 (R u1 Z411 1) 13),(R u13 (R u1 Z411 1) 13)⟩,⟨(R u91 Z1378 91),Z6366,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u111 Z2424 111),(R Z3102 u108 108)⟩,⟨⟨Z689,Z5340,Z689,Z689⟩,⟨Z1548,(R (R Z6782 u4 4) u68 68),Z1548,Z1548⟩,Z2621,Z3277⟩,⟨⟨Z934,Z5594,Z934,Z934⟩,⟨Z1799,Z6935,Z1799,Z1799⟩,Z2776,Z3517⟩,⟨⟨Z1139,(R (R Z5955 u4 4) u68 68),Z1139,Z1139⟩,⟨(R u98 Z2161 98),Z7565,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z2889,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4051,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u8 Z1211 8),(R (R Z5997 u4 4) u68 68),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2242,Z7807,Z2242,Z2242⟩,(R u57 Z2929 57)⟩,⟨⟨Z510,Z5083,Z510,Z510⟩,⟨(R u91 Z1421 91),Z6580,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u111 Z2465 111),Z3175⟩,⟨⟨(R u13 Z725 13),Z5403,(R u13 Z725 13),(R u13 Z725 13)⟩,⟨Z1616,(R (R Z6820 u4 4) u68 68),Z1616,Z1616⟩,Z2655,Z3310⟩,⟨⟨Z1016,Z5714,Z1016,Z1016⟩,⟨(R u37 Z1879 37),Z7026,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2813,Z3620⟩⟩,⟨⟨⟨Z88,Z4938,Z88,Z88⟩,⟨(R Z1251 u72 72),(R (R Z6023 u4 4) u68 68),(R Z1251 u72 72),(R Z1251 u72 72)⟩,Z2339,(R u121 Z2945 121)⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z5143,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R Z1496 u77 77),Z6706,(R Z1496 u77 77),(R Z1496 u77 77)⟩,(R u121 Z2529 121),Z3206⟩,⟨⟨Z800,Z5443,Z800,Z800⟩,⟨Z1648,(R (R Z6848 u4 4) u68 68),Z1648,Z1648⟩,Z2676,Z3373⟩,⟨⟨Z1095,Z5750,Z1095,Z1095⟩,⟨(R u37 Z1970 37),(R Z7437 u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2856 u103 103),Z3694⟩⟩,⟨⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),Z4963,(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1345,Z6198,Z1345,Z1345⟩,Z2374,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u13 Z677 13),Z5301,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨Z1517,(R (R Z6752 u4 4) u68 68),Z1517,Z1517⟩,(R u98 Z2581 98),Z3264⟩,⟨⟨Z892,Z5491,Z892,Z892⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R (R Z6867 u4 4) u68 68) u108 108),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,(R u37 (R u21 Z2716 21) 37),Z3447⟩,⟨⟨Z1111,Z5851,Z1111,Z1111⟩,⟨(R u121 Z2096 121),Z7475,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2872,Z3811⟩⟩,⟨⟨⟨(R u65 Z447 65),Z5009,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1382 91),Z6378,(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u111 (R Z2432 u103 103) 111),(R u57 Z3118 57)⟩,⟨⟨Z709,Z5359,Z709,Z709⟩,⟨(R u27 Z1559 27),(R (R Z6787 u4 4) u68 68),(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2630,Z3281⟩,⟨⟨(R u27 Z947 27),Z5643,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R (R Z1814 u97 97) u103 103),Z6943,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2780,Z3524⟩,⟨⟨(R Z1143 u85 85),(R (R Z5970 u4 4) u68 68),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2170,Z7664,Z2170,Z2170⟩,Z2894,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1223,(R (R (R Z6002 u4 4) u68 68) u108 108),Z1223,Z1223⟩,⟨Z2276,Z7817,Z2276,Z2276⟩,(R u121 Z2933 121)⟩,⟨⟨(R u91 Z546 91),Z5090,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1425 91),Z6608,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2475,Z3193⟩,⟨⟨(R u111 (R u71 Z759 71) 111),Z5409,(R u111 (R u71 Z759 71) 111),(R u111 (R u71 Z759 71) 111)⟩,⟨Z1626,(R (R Z6825 u4 4) u68 68),Z1626,Z1626⟩,Z2659,Z3314⟩,⟨⟨Z1028,Z5729,Z1028,Z1028⟩,⟨(R u37 Z1885 37),Z7194,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2830,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6042,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2352,(R u121 Z2973 121)⟩,⟨⟨(R u13 Z621 13),Z5173,(R u13 Z621 13),(R u13 Z621 13)⟩,⟨Z1501,(R (R Z6719 u4 4) u68 68),Z1501,Z1501⟩,Z2554,Z3210⟩,⟨⟨(R Z824 u72 72),Z5458,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1652,(R (R Z6853 u4 4) u68 68),Z1652,Z1652⟩,Z2683,Z3380⟩,⟨⟨(R u21 Z1099 21),Z5776,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u8 Z2027 8),Z7443,(R u8 Z2027 8),(R u8 Z2027 8)⟩,Z2860,Z3742⟩⟩,⟨⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4981,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1352,Z6318,Z1352,Z1352⟩,(R Z2380 u102 102),(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u13 Z681 13),Z5320,(R u13 Z681 13),(R u13 Z681 13)⟩,⟨Z1526,(R (R (R Z6757 u4 4) u68 68) u108 108),Z1526,Z1526⟩,(R u98 Z2586 98),Z3268⟩,⟨⟨Z908,Z5498,Z908,Z908⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z6872 u4 4) u68 68),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R u101 Z2738 101),Z3475⟩,⟨⟨Z1115,Z5863,Z1115,Z1115⟩,⟨Z2117,Z7483,Z2117,Z2117⟩,Z2876,Z3817⟩⟩,⟨⟨⟨Z482,Z5016,Z482,Z482⟩,⟨(R u91 Z1387 91),Z6450,(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2446,(R u121 Z3142 121)⟩,⟨⟨Z713,Z5366,Z713,Z713⟩,⟨(R u27 Z1570 27),(R (R Z6792 u4 4) u68 68),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2642,Z3288⟩,⟨⟨(R u91 Z971 91),Z5659,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1824,Z6976,Z1824,Z1824⟩,Z2786,Z3550⟩,⟨⟨(R u21 Z1152 21),(R (R Z5981 u4 4) u68 68),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u111 Z2207 111),Z7770,(R u111 Z2207 111),(R u111 Z2207 111)⟩,Z2899,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24569 ok24569)
